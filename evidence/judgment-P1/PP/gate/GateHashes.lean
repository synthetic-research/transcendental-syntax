import Lean
open Lean

/-!
# GateHashes: the cumulative gate's comparison of ported declarations with their research forms

One run reads one build (a research build, or a gate worktree) and prints, for every row of the
promotion map in scope, a line `final name, kind, type hash, binder signature, value hash, module`.
`gate_compare.py` compares a research run with a ported run.

Both sides first **erase proofs**: every subterm whose type is a proposition becomes one
placeholder (in `MetaM`, on the well-typed term, before any rule below). Types and values are thus
compared up to proof irrelevance, so a bound proof elaborated differently, or a nested proof that
`abstractNestedProofs` named after another declaration, is not a difference.

On the research side the type (and the value) is then brought to the form the plan promises:
- **R3** (discharged rows only): remove the top-level binders typed by a statement proposition
  (`hyps.txt`) once they are non-dependent; the names removed must be exactly those of
  `discharged.tsv`. A row outside `discharged.tsv` with such a binder is reported (`R3-UNLISTED`).
- **R2**: erase the `hM` argument of `homOfFamHom` and `famHomOfHom` and the three arguments of
  `bt_l4T`, then remove every non-dependent binder typed by `MIffInMStatement`, at any depth.
- **R1**: unfold the inlined statement propositions (`inlined.txt`), repeatedly; R2 is applied again
  to what each unfolding exposes.
- **R4** and the renaming: `renames.tsv` (the map, the resolved copies and the G2 vocabulary), exact
  names first, then by prefix (auxiliary constants follow their declaration); private names are
  compared without their module; research-namespace constants the map does not list are renamed by
  the module's namespace fallback and reported (`UNMAPPED`).
Then `Expr.hash` is taken, after removing metadata. The binder signature lists the top-level binders
with their binder info; `Expr.hash` ignores binder names and binder info, so the signature is what
catches an explicit argument made implicit. The value hash covers definitions (their value, with the
auxiliary definitions under their name: structural recursion keeps the body in `f._f`) and
inductive types and structures (parameters, indices, constructor types, constructor and field
names); theorems have none.

Usage (with `LEAN_PATH` set to the build's `.lake/build/lib/lean`; `run_side.sh` does that):
  lean --run GateHashes.lean --side research|ported --work DIR [--tree T] [--prs P1,P2]
       [--import M1,M2 | --import @FILE] --out OUT.tsv --report REPORT.tsv
  lean --run GateHashes.lean --selftest
-/

namespace GateHashes

structure Opts where
  side : String := "research"
  work : System.FilePath := "work"
  prs : List String := []
  tree : String := ""
  imports : List String := []
  out : System.FilePath := "out.tsv"
  report : System.FilePath := "report.tsv"
  selftest : Bool := false
  shown : List String := []

partial def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--side" :: v :: r, o => parseArgs r { o with side := v }
  | "--work" :: v :: r, o => parseArgs r { o with work := v }
  | "--prs" :: v :: r, o => parseArgs r { o with prs := v.splitOn "," }
  | "--tree" :: v :: r, o => parseArgs r { o with tree := v }
  | "--import" :: v :: r, o => parseArgs r { o with imports := o.imports ++ [v] }
  | "--out" :: v :: r, o => parseArgs r { o with out := v }
  | "--report" :: v :: r, o => parseArgs r { o with report := v }
  | "--selftest" :: r, o => parseArgs r { o with selftest := true }
  | "--show" :: v :: r, o => parseArgs r { o with shown := o.shown ++ v.splitOn "," }
  | a :: _, _ => .error s!"unknown argument {a}"

structure Row where
  pr : String
  tree : String
  research : Name
  final : Name
  category : String
  kind : String

/-- The context of the research-side transformation. -/
structure Ctx where
  env : Environment
  renames : Std.HashMap Name Name
  inlined : NameSet
  /-- The inlined propositions' values, with their proofs erased, and their universe parameters. -/
  bodies : Std.HashMap Name (List Name × Expr)
  hyps : NameSet
  miff : Name
  erase : Std.HashMap Name (List Nat)
  fallbacks : Std.HashMap Name (Array (Name × Name))
  researchNs : Array Name

def readLines (p : System.FilePath) : IO (Array String) := do
  return (← IO.FS.lines p).filter fun l => !l.isEmpty && !l.startsWith "#"

def privatePrefix : Name := .num (.mkSimple "_private") 0

/-- Rename by the map: the exact name, else its longest renamed prefix. -/
partial def renamePrefix (m : Std.HashMap Name Name) (n : Name) : Option Name :=
  match m.get? n with
  | some n' => some n'
  | none => match n with
    | .str p s => (renamePrefix m p).map (Name.str · s)
    | .num p k => (renamePrefix m p).map (Name.num · k)
    | .anonymous => none

/-- Private names lose their module part, so that `_private.Probe.M.0.n` and
`_private.Experiments.N.0.n'` compare. -/
def renameName (m : Std.HashMap Name Name) (n : Name) : Name :=
  if isPrivateName n then
    match privateToUserName? n with
    | some u => privatePrefix ++ (renamePrefix m u).getD u
    | none => n
  else (renamePrefix m n).getD n

partial def renameExpr (m : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun e => match e with
    | .const c us => some (.const (renameName m c) us)
    | .proj s i b => some (.proj (renameName m s) i (renameExpr m b))
    | _ => none

partial def stripMData (e : Expr) : Expr :=
  e.replace fun e => match e with
    | .mdata _ b => some (stripMData b)
    | _ => none

def proofConst : Expr := .const `GateHashes.proof []

/-- Erase proofs: a subterm whose type is a proposition becomes `proofConst`. -/
def eraseProofs (e : Expr) : MetaM Expr :=
  Meta.transform (stripMData e) (pre := fun e => do
    if e.isSort || e.isBVar then return .continue
    try
      if ← Meta.isProof e then return .done proofConst else return .continue
    catch _ => return .continue)

/-- R2, first half: erase the listed argument positions of the listed constants. -/
partial def eraseArgs (spec : Std.HashMap Name (List Nat)) (e : Expr) : Expr :=
  e.replace fun e =>
    match e.getAppFn with
    | .const c us =>
      match spec.get? c with
      | some idxs =>
        let args := e.getAppArgs
        if args.size > idxs.foldl max 0 then
          let kept := (List.range args.size).filterMap fun i =>
            if idxs.contains i then none else some (eraseArgs spec args[i]!)
          some (mkAppN (.const c us) kept.toArray)
        else none
      | none => none
    | _ => none

/-- R2, second half: remove the non-dependent binders typed by `MIffInMStatement`, at any depth,
in `∀` and (for values) in `fun`. -/
partial def removeMIff (miff : Name) (e : Expr) : Expr :=
  e.replace fun e =>
    match e with
    | .forallE n t b bi =>
      if t.isConstOf miff then
        let b' := removeMIff miff b
        if b'.hasLooseBVar 0 then some (.forallE n t b' bi) else some (b'.lowerLooseBVars 1 1)
      else none
    | .lam n t b bi =>
      if t.isConstOf miff then
        let b' := removeMIff miff b
        if b'.hasLooseBVar 0 then some (.lam n t b' bi) else some (b'.lowerLooseBVars 1 1)
      else none
    | _ => none

/-- R3 on a discharged definition's value: the top-level `fun` binders typed by a statement
proposition, once non-dependent (their uses are proofs, erased). -/
partial def removeTopHypLams (hyps : NameSet) : Expr → Expr
  | .lam n t b bi =>
    if (headIn' hyps t) && !b.hasLooseBVar 0 then removeTopHypLams hyps (b.lowerLooseBVars 1 1)
    else .lam n t (removeTopHypLams hyps b) bi
  | e => e
where
  headIn' (s : NameSet) (t : Expr) : Bool :=
    match t.getAppFn.constName? with
    | some c => s.contains c
    | none => false

def headIn (s : NameSet) (t : Expr) : Option Name :=
  match t.getAppFn.constName? with
  | some c => if s.contains c then some c else none
  | none => none

/-- R3: remove the top-level binders typed by a statement proposition, when non-dependent. -/
partial def removeTopHyps (hyps : NameSet) : Expr → Expr × Array Name
  | .forallE n t b bi =>
    if (headIn hyps t).isSome && !b.hasLooseBVar 0 then
      let (b', ns) := removeTopHyps hyps (b.lowerLooseBVars 1 1)
      (b', #[n.eraseMacroScopes] ++ ns)
    else
      let (b', ns) := removeTopHyps hyps b
      (.forallE n t b' bi, ns)
  | e => (e, #[])

partial def topHyps (hyps : NameSet) : Expr → Array String
  | .forallE n t b _ =>
    (match headIn hyps t with | some c => #[s!"{n.eraseMacroScopes} : {c}"] | none => #[]) ++ topHyps hyps b
  | _ => #[]

/-- R1: unfold the inlined statement propositions (their proof-erased values), applying R2 to each
unfolding. -/
partial def unfoldInlined (ctx : Ctx) (e : Expr) : Expr :=
  e.replace fun e =>
    match e.getAppFn with
    | .const c us =>
      match ctx.bodies.get? c with
      | some (ps, v) =>
        -- R2 erases the body's own arguments before the (already erased) arguments are substituted,
        -- so that it is applied once to each occurrence.
        let v := (eraseArgs ctx.erase (v.instantiateLevelParams ps us)).beta e.getAppArgs
        some (unfoldInlined ctx (removeMIff ctx.miff v))
      | none => none
    | _ => none

def biStr : BinderInfo → String × String
  | .default => ("(", ")")
  | .implicit => ("{", "}")
  | .strictImplicit => ("⦃", "⦄")
  | .instImplicit => ("[", "]")

partial def binderSig : Expr → List String
  | .forallE n _ b bi => let (l, r) := biStr bi; s!"{l}{n.eraseMacroScopes}{r}" :: binderSig b
  | _ => []

def kindOf (env : Environment) : ConstantInfo → String
  | .defnInfo v => match v.hints with | .abbrev => "abbrev" | _ => "def"
  | .thmInfo _ => "theorem"
  | .inductInfo v => if isStructure env v.name then "structure" else "inductive"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `«(this file)»

/-- A definition's value hash, with the values of the auxiliary definitions it uses under its own
name, recursively (structural recursion puts the body in `f._f`, well-founded recursion in
`f._unary`, a match in `f.match_1`): the value of `f` itself is then only `Nat.brecOn x f._f`. -/
partial def defValueHash (env : Environment) (xf : Expr → MetaM Expr) (root : Name) (depth : Nat)
    (v : Expr) : MetaM UInt64 := do
  let aux := v.getUsedConstants.filter fun c => root.isPrefixOf c && c != root
  let mut h := hash (← xf v)
  for c in aux do
    if let some (.defnInfo w) := env.find? c then
      if depth > 0 then h := mixHash h (← defValueHash env xf c (depth - 1) w.value)
  return h

/-- The value hash: a definition's value (with its auxiliary definitions); an inductive type's
parameters, indices, constructor types and constructor names, and for a structure its field
names. Theorems have none. -/
def valueHash (env : Environment) (xf : Expr → MetaM Expr) (rn : Name → Name) (ci : ConstantInfo) :
    MetaM (Option UInt64) := do
  match ci with
  | .defnInfo v => return some (← defValueHash env xf v.name 4 v.value)
  | .inductInfo v =>
    let mut h := mixHash (hash v.numParams) (hash v.numIndices)
    for c in v.ctors do
      match env.find? c with
      | some cc => h := mixHash h (mixHash (hash (← xf cc.type)) (hash (rn c)))
      | none => h := mixHash h 1
    if isStructure env v.name then
      for f in getStructureFields env v.name do h := mixHash h (hash f)
    return some h
  | _ => return none

/-- The research-side form of a proof-erased expression: R2, R1 (with R2 after each unfolding), the
renaming, and the namespace fallback for research constants the map does not list. -/
def researchForm (ctx : Ctx) (e : Expr) : Expr × Array Name × Array Name :=
  -- E12's fix: the callers have already applied R2's erasure; a second pass would erase the next
  -- argument of `homOfFamHom` and `famHomOfHom` where they occur directly.
  let e := removeMIff ctx.miff e
  let e := unfoldInlined ctx e
  let left := e.getUsedConstants.filter fun c => ctx.inlined.contains c || c == ctx.miff
  let e := renameExpr ctx.renames e
  let unmapped := e.getUsedConstants.filter fun c =>
    ctx.researchNs.any fun ns => ns.isPrefixOf c
  let fb : Std.HashMap Name Name := unmapped.foldl (init := {}) fun m c =>
    match ctx.fallbacks.get? (moduleOf ctx.env c) with
    | some pairs =>
      match pairs.find? fun (rn, _) => rn.isPrefixOf c with
      | some (rn, fn) => m.insert c (c.replacePrefix rn fn)
      | none => m
    | none => m
  let e := if fb.isEmpty then e else renameExpr fb e
  (e, left, unmapped)

/-- Run a `MetaM` computation in an imported environment. -/
def runMeta (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "<gate>", fileMap := default, maxHeartbeats := 0 }
  let (a, _) ← (x.run' {} {}).toIO ctx { env }
  return a

def outLine (final : Name) (kind : String) (ty : Expr) (vh : Option UInt64) (mod : Name) : String :=
  s!"{final}\t{kind}\t{hash ty}\t{" ".intercalate (binderSig ty)}\t{(vh.map toString).getD "-"}\t{mod}"

def run (o : Opts) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let w := o.work
  let mut rows : Array Row := #[]
  for l in ← readLines (w / "rows.tsv") do
    match l.splitOn "\t" with
    | [pr, tree, r, f, c, k] =>
      if (o.prs.isEmpty || o.prs.contains pr) && (o.side != "research" || o.tree.isEmpty || o.tree == tree) then
        rows := rows.push { pr, tree, research := r.toName, final := f.toName, category := c, kind := k }
    | _ => pure ()
  let mut mods : Array Name := #[]
  for spec in o.imports do
    if spec.startsWith "@" then
      for l in ← readLines (String.ofList (spec.toList.drop 1)) do mods := mods.push l.toName
    else
      for m in spec.splitOn "," do mods := mods.push m.toName
  if mods.isEmpty && o.side != "research" then
    mods := #[`TranscendentalSyntax, `Calibration, `Experiments]
  let env ← importModules (mods.map fun m => { module := m }) {} 0
  let out ← IO.FS.Handle.mk o.out .write
  let rep ← IO.FS.Handle.mk o.report .write
  if o.side == "ported" then
    let (lines, reps) ← runMeta env do
      let mut lines : Array String := #[]
      let mut reps : Array String := #[]
      for r in rows do
        match env.find? r.final with
        | none => reps := reps.push s!"{r.final}\tPORTED-MISSING\tFAIL\t{r.pr} {r.category}"
        | some ci =>
          let xf : Expr → MetaM Expr := fun e => do return renameExpr {} (← eraseProofs e)
          let ty ← xf ci.type
          let vh ← valueHash env xf (renameName {}) ci
          lines := lines.push (outLine r.final (kindOf env ci) ty vh (moduleOf env r.final))
      return (lines, reps)
    for l in lines do out.putStrLn l
    for l in reps do rep.putStrLn l
    IO.println s!"ported side: {rows.size} rows, {reps.size} missing"
    return (if reps.isEmpty then 0 else 1)
  -- the research side
  let mut renames : Std.HashMap Name Name := {}
  for l in ← readLines (w / "renames.tsv") do
    match l.splitOn "\t" with
    | [a, b] => renames := renames.insert a.toName b.toName
    | _ => pure ()
  let inlined := (← readLines (w / "inlined.txt")).foldl (fun s l => s.insert l.toName) NameSet.empty
  let hyps := (← readLines (w / "hyps.txt")).foldl (fun s l => s.insert l.toName) NameSet.empty
  let ls := `TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
  let erase : Std.HashMap Name (List Nat) :=
    ({} : Std.HashMap Name (List Nat)) |>.insert (ls ++ `homOfFamHom) [0] |>.insert (ls ++ `famHomOfHom) [0]
      |>.insert (ls ++ `bt_l4T) [0, 1, 2]
  let mut fallbacks : Std.HashMap Name (Array (Name × Name)) := {}
  for l in ← readLines (w / "fallbacks.tsv") do
    match l.splitOn "\t" with
    | [m, rn, fn, _] =>
      fallbacks := fallbacks.insert m.toName (((fallbacks.get? m.toName).getD #[]).push (rn.toName, fn.toName))
    | _ => pure ()
  let mut discharged : Std.HashMap Name (Array Name) := {}
  for l in ← readLines (w / "discharged.tsv") do
    match l.splitOn "\t" with
    | [r, _, ns] => discharged := discharged.insert r.toName ((ns.splitOn ",").toArray.map String.toName)
    | _ => pure ()
  let researchNs := #[`TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00, `TranscendentalSyntax.MLL.ProbeR00,
    `TranscendentalSyntax.MLL.ProbeFamM, `TranscendentalSyntax.MLL.R00Obstructions,
    `TranscendentalSyntax.SourceStellar.R00Obstructions]
  let (lines, reps, nOk, nR3, fails) ← runMeta env do
    -- the inlined propositions' bodies, proofs erased once
    let mut bodies : Std.HashMap Name (List Name × Expr) := {}
    for c in inlined do
      if let some ci := env.find? c then
        if let some v := ci.value? then
          bodies := bodies.insert c (ci.levelParams, ← eraseProofs v)
    let miff := ls ++ `MIffInMStatement
    let ctx : Ctx := { env, renames, inlined, bodies, hyps, miff, erase, fallbacks, researchNs }
    let mut lines : Array String := #[]
    let mut reps : Array String := #[]
    let mut nOk := 0
    let mut nR3 := 0
    let mut fails := 0
    for r in rows do
      match env.find? r.research with
      | none =>
        reps := reps.push s!"{r.final}\tRESEARCH-MISSING\tFAIL\t{r.research}"
        fails := fails + 1
      | some ci =>
        -- R3 on the top-level binders, after R2's erasure so that `hM` no longer occurs
        let ty0 := eraseArgs ctx.erase (← eraseProofs ci.type)
        let mut ty1 := ty0
        match discharged.get? r.research with
        | some expected =>
          let (t, removed) := removeTopHyps hyps ty0
          ty1 := t
          nR3 := nR3 + 1
          if removed == expected then
            reps := reps.push s!"{r.final}\tR3\tOK\tremoved {removed.toList}"
          else
            reps := reps.push s!"{r.final}\tR3\tMISMATCH\tremoved {removed.toList}, expected {expected.toList}"
            fails := fails + 1
        | none =>
          let hs := topHyps hyps ty0
          unless hs.isEmpty do
            reps := reps.push s!"{r.final}\tR3-UNLISTED\tFAIL\t{hs.toList}"
            fails := fails + 1
        let (ty, left, unmapped) := researchForm ctx ty1
        if o.shown.contains r.final.toString then
          let pp ← Meta.ppExpr ty
          reps := reps.push s!"{r.final}\tSHOW\tINFO\t{(toString pp).replace "\n" " "}"
        unless left.isEmpty do
          reps := reps.push s!"{r.final}\tR1R2-LEFT\tFAIL\t{left.toList}"
          fails := fails + 1
        for c in unmapped do
          reps := reps.push s!"{r.final}\tUNMAPPED\tWARN\t{c} (module {moduleOf env c})"
        let isDis := (discharged.get? r.research).isSome
        let xf : Expr → MetaM Expr := fun e => do
          let e := eraseArgs ctx.erase (← eraseProofs e)
          return (researchForm ctx (if isDis then removeTopHypLams hyps e else e)).1
        let vh ← valueHash env xf (renameName renames) ci
        lines := lines.push (outLine r.final (kindOf env ci) ty vh (moduleOf env r.research))
        nOk := nOk + 1
    return (lines, reps, nOk, nR3, fails)
  for l in lines do out.putStrLn l
  for l in reps do rep.putStrLn l
  IO.println s!"research side: {rows.size} rows, {nOk} hashed, {nR3} R3-checked, {fails} failures (see {o.report})"
  return (if fails == 0 then 0 else 1)

/-- What `Expr.hash` covers, checked on small terms. -/
def selftest : IO UInt32 := do
  let nat := Expr.const ``Nat []
  let body := mkApp3 (.const ``Eq [1]) nat (.bvar 0) (.bvar 0)
  let e1 := Expr.forallE `x nat body .default
  let e2 := Expr.forallE `y nat body .implicit
  let e3 := Expr.mdata {} e1
  let e4 := Expr.forallE `x nat (mkApp3 (.const ``Eq [1]) nat (.bvar 0) (mkNatLit 0)) .default
  IO.println s!"binder name and info ignored by Expr.hash: {hash e1 == hash e2}"
  IO.println s!"binder signatures differ: {binderSig e1} vs {binderSig e2}"
  IO.println s!"metadata changes Expr.hash: {hash e1 != hash e3}; after stripMData equal: {hash (stripMData e3) == hash e1}"
  IO.println s!"a changed subterm changes Expr.hash: {hash e1 != hash e4}"
  let m : Std.HashMap Name Name := ({} : Std.HashMap Name Name).insert `A.B `C.D
  let priv := Name.num (Name.mkStr (Name.mkStr (Name.mkSimple "_private") "Probe") "M") 0 ++ `A.B.foo
  IO.println s!"prefix renaming: {renameName m `A.B.rec}; private {priv} becomes {renameName m priv}"
  return 0

end GateHashes

def main (args : List String) : IO UInt32 := do
  match GateHashes.parseArgs args {} with
  | .error e => IO.eprintln e; return 2
  | .ok o => if o.selftest then GateHashes.selftest else GateHashes.run o
