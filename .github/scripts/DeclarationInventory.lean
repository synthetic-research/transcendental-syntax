import Lean

/-!
# Declaration inventory, for the migration invariant

Prints one line for every constant declared in a module of the project's three
libraries (`TranscendentalSyntax.…`, `Calibration.…` and `Experiments.…`, the
bridge and the FiniteModel modules it imports included):

    name<TAB>modules<TAB>kind<TAB>type hash<TAB>value hash<TAB>axioms

- `name` is the constant's full name as Lean stores it, so a private name reads
  `_private.<Module>.0.<name>`.
- `modules` is the module that declares the constant. A constant that Lean
  generates on demand, such as an equation lemma `eq_1`, `eq_def` or
  `congr_simp`, is declared by every module that generated it: they are listed
  in alphabetical order, separated by commas.
- `kind` is `axiom`, `definition` (or `unsafe definition`, `partial definition`),
  `theorem`, `opaque`, `quotient`, `inductive`, `constructor` or `recursor`.
- The type hash covers the universe parameters and the type, binder names and
  binder kinds included. A binder name's macro scopes name the module it was
  written in, so they are erased first.
- The value hash covers the value of a definition, theorem or opaque constant,
  and is `-` for the other kinds. It is Lean's own `Expr.hash`, which ignores
  binder names and binder kinds: they do not change what a value is.
- Before hashing, a name that embeds the module declaring it is normalised. A
  private name `_private.<Module>.0.<name>` hashes as `_private.0.<name>`.
  An auxiliary name's `_aux_…` component writes the module with `_` for `.`
  after its `_aux_` and after each `_private_`, and hashes without it there.
  Moving a declaration to another module therefore changes no hash.
- `axioms` lists, sorted and separated by commas, every axiom the constant
  depends on, transitively, or is `-`. A constant depends on the constants its
  type and value use, and an inductive type on its constructors, as for
  `collectAxioms`. The sets are computed once for the whole dependency graph,
  over its strongly connected components, so they are exact also inside a
  cycle such as an inductive type and its constructors.

Attributes, reducibility hints and compiled code are not recorded.

`compare_declaration_inventories.py` compares two inventories, for instance
from before and after a move (`docs/architecture.md`). Run from the repository
root after `lake build` and
`lake build TranscendentalSyntax.BinaryUnifierCorrespondence`:

    lake env lean --run .github/scripts/DeclarationInventory.lean > inventory.tsv

The counts and run times go to standard error.
-/

open Lean

/-- Modules of the project's three libraries. -/
def inProject (n : Name) : Bool :=
  (`TranscendentalSyntax).isPrefixOf n || (`Calibration).isPrefixOf n ||
    (`Experiments).isPrefixOf n

/-- The constants declared in the project's modules, each with the modules that declare
it, sorted. A constant that Lean generates on demand, such as an equation lemma `eq_1`,
can be declared by every module that generated it. -/
def projectConstants (env : Environment) : Array (Name × Array Name) := Id.run do
  let modules := env.header.moduleNames
  let mut index : Std.HashMap Name Nat := {}
  let mut project : Array (Name × Array Name) := #[]
  for i in [0:modules.size] do
    if inProject modules[i]! then
      for c in env.header.moduleData[i]!.constNames do
        match index[c]? with
        | some j => project := project.modify j fun (c, ms) => (c, ms.push modules[i]!)
        | none =>
          index := index.insert c project.size
          project := project.push (c, #[modules[i]!])
  return project.map fun (c, ms) => (c, ms.qsort (·.toString < ·.toString))

/-- `n` with `f` applied to each string component. -/
def mapStrings (f : String → String) : Name → Name
  | .str p s => .str (mapStrings f p) (f s)
  | .num p k => .num (mapStrings f p) k
  | .anonymous => .anonymous

/-- The name `n`, declared in `module`, without `module` where `n` embeds it: a private
name `_private.<module>.0.<name>` becomes `_private.0.<name>`, and a component `_aux_…`
drops `module`, written with `_` for `.`, after its `_aux_` and after each `_private_`. -/
def normalName (module n : Name) : Name :=
  let mangled := module.toString.replace "." "_"
  let dropModule (s : String) : String :=
    if s.startsWith "_aux_" then
      (s.replace ("_aux_" ++ mangled) "_aux_").replace ("_private_" ++ mangled) "_private_"
    else s
  mapStrings dropModule (n.replacePrefix (.mkNum (`_private ++ module) 0) (.mkNum `_private 0))

/-- The project constants whose names `normalName` changes, for the modules that declare
them, each with its normal form. -/
def renamedNames (project : Array (Name × Array Name)) : Std.HashMap Name Name :=
  project.foldl (init := {}) fun renamed (c, modules) =>
    let c' := modules.foldl (fun n m => normalName m n) c
    if c' == c then renamed else renamed.insert c c'

/-- A number for each binder kind. -/
def binderCode : BinderInfo → UInt64
  | .default => 1
  | .implicit => 2
  | .strictImplicit => 3
  | .instImplicit => 4

/-- The hash of a binder's name, without its macro scopes, and of its kind. -/
def binderHash (n : Name) (bi : BinderInfo) : UInt64 :=
  mixHash (hash n.eraseMacroScopes) (binderCode bi)

/-- The subterms of `e` that its type hash combines. -/
def children : Expr → Array Expr
  | .app f a => #[f, a]
  | .lam _ t b _ | .forallE _ t b _ => #[t, b]
  | .letE _ t v b _ => #[t, v, b]
  | .mdata _ b | .proj _ _ b => #[b]
  | _ => #[]

/-- The type hash of `e`, given the hashes `sub` of its `children`, in order, with names
normalised through `renamed`. -/
def nodeHash (renamed : Std.HashMap Name Name) (e : Expr) (sub : Array UInt64) : UInt64 :=
  match e with
  | .bvar i => mixHash 11 (hash i)
  | .fvar x => mixHash 13 (hash x.name)
  | .mvar x => mixHash 17 (hash x.name)
  | .sort u => mixHash 19 (hash u)
  | .const n us => mixHash 23 (mixHash (hash (renamed.getD n n)) (hash us))
  | .app .. => mixHash 29 (mixHash sub[0]! sub[1]!)
  | .lam n _ _ bi => mixHash 31 (mixHash (binderHash n bi) (mixHash sub[0]! sub[1]!))
  | .forallE n _ _ bi => mixHash 37 (mixHash (binderHash n bi) (mixHash sub[0]! sub[1]!))
  | .letE n _ _ _ nonDep =>
    mixHash 41 (mixHash (mixHash (binderHash n .default) (hash nonDep))
      (mixHash sub[0]! (mixHash sub[1]! sub[2]!)))
  | .lit l => mixHash 43 (hash l)
  | .mdata .. => sub[0]!
  | .proj s i _ => mixHash 47 (mixHash (hash (renamed.getD s s)) (mixHash (hash i) sub[0]!))

/-- The type hash of `e`: structural, with binder names and kinds, and with names
normalised through `renamed`. Each shared subterm is hashed once, found by its address,
and the walk is iterative, so deep terms do not exhaust the stack. -/
unsafe def typeHash (renamed : Std.HashMap Name Name) (e : Expr) : UInt64 := Id.run do
  let mut done : Std.HashMap USize UInt64 := {}
  let mut stack : Array (Expr × Bool) := #[(e, false)]
  while h : stack.size > 0 do
    let (e, expanded) := stack[stack.size - 1]
    stack := stack.pop
    let key := ptrAddrUnsafe e
    if done.contains key then continue
    let cs := children e
    if expanded then
      done := done.insert key (nodeHash renamed e (cs.map fun c => done.getD (ptrAddrUnsafe c) 0))
    else
      stack := stack.push (e, true)
      for c in cs do
        unless done.contains (ptrAddrUnsafe c) do stack := stack.push (c, false)
  return done.getD (ptrAddrUnsafe e) 0

/-- `e` with the names in `renamed`, of constants and of projected structures, replaced
by their normal forms. -/
partial def normaliseExpr (renamed : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (renamed.get? n).map (.const · us)
    | .proj s i x => (renamed.get? s).map (.proj · i (normaliseExpr renamed x))
    | _ => none

/-- The value hash of `e`: Lean's own `Expr.hash`, with names normalised through
`renamed`. -/
def valueHash (renamed : Std.HashMap Name Name) (e : Expr) : UInt64 :=
  (normaliseExpr renamed e).hash

/-- `h` as 16 hexadecimal digits. -/
def hex (h : UInt64) : String :=
  let digits := Nat.toDigits 16 h.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- The kind of a constant, as printed. -/
def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo v => match v.safety with
    | .safe => "definition"
    | .unsafe => "unsafe definition"
    | .partial => "partial definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- The value of a definition, theorem or opaque constant. -/
def value? : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- The constants whose axioms `c` inherits, as `collectAxioms` reads them: those its type
and value use, and an inductive type's constructors. -/
def successors (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | _ => #[]

/-- The state of the axiom computation: Tarjan's algorithm over the constants reached
from the roots, with each strongly connected component's axioms as a bit set. -/
structure AxiomState where
  index : Std.HashMap Name Nat := {}
  low : Std.HashMap Name Nat := {}
  onStack : Std.HashSet Name := {}
  stack : Array Name := #[]
  /-- A finished constant's own axiom and those of its completed successors' components. -/
  partial_ : Std.HashMap Name Nat := {}
  /-- The axioms of each constant whose component is complete, as a bit set. -/
  axiomsOf : Std.HashMap Name Nat := {}
  /-- The axioms met, by bit. -/
  axiomNames : Array Name := #[]

/-- The bit of the axiom `c`, numbering it if it is new. -/
def AxiomState.bit (s : AxiomState) (c : Name) : Nat × AxiomState :=
  match s.axiomNames.idxOf? c with
  | some i => (1 <<< i, s)
  | none => (1 <<< s.axiomNames.size, { s with axiomNames := s.axiomNames.push c })

/-- Adds `v` to the depth-first search: numbers it and puts it on the stack. -/
def AxiomState.open (s : AxiomState) (v : Name) : AxiomState :=
  let n := s.index.size
  { s with index := s.index.insert v n, low := s.low.insert v n,
           onStack := s.onStack.insert v, stack := s.stack.push v }

/-- Computes the axioms of every constant reached from `root`, if it is not yet known. -/
def AxiomState.visit (env : Environment) (s : AxiomState) (root : Name) : AxiomState := Id.run do
  if s.index.contains root then return s
  let mut s := s.open root
  let mut frames : Array (Name × Array Name × Nat) := #[(root, successors env root, 0)]
  while h : frames.size > 0 do
    let (v, succ, i) := frames[frames.size - 1]
    if h' : i < succ.size then
      frames := frames.set (frames.size - 1) (v, succ, i + 1)
      let w := succ[i]
      if !s.index.contains w then
        s := s.open w
        frames := frames.push (w, successors env w, 0)
      else if s.onStack.contains w then
        s := { s with low := s.low.insert v (min (s.low.getD v 0) (s.index.getD w 0)) }
    else
      frames := frames.pop
      let mut mine := 0
      if let some (.axiomInfo _) := env.find? v then
        let (b, s') := s.bit v
        s := s'
        mine := b
      for w in succ do
        mine := mine ||| s.axiomsOf.getD w 0
      s := { s with partial_ := s.partial_.insert v mine }
      if s.low.getD v 0 == s.index.getD v 0 then
        -- `v` roots a component: pop it, and give every member the union.
        let mut members := #[]
        let mut stack := s.stack
        repeat
          let w := stack.back!
          stack := stack.pop
          members := members.push w
          if w == v then break
        let all := members.foldl (fun acc w => acc ||| s.partial_.getD w 0) 0
        s := { s with stack,
                      onStack := members.foldl (·.erase ·) s.onStack,
                      axiomsOf := members.foldl (·.insert · all) s.axiomsOf }
      if h'' : frames.size > 0 then
        let u := frames[frames.size - 1].1
        s := { s with low := s.low.insert u (min (s.low.getD u 0) (s.low.getD v 0)) }
  return s

/-- The axioms in the bit set `bits`, sorted by name. -/
def AxiomState.names (s : AxiomState) (bits : Nat) : Array String :=
  ((List.range s.axiomNames.size).filter (fun i => bits &&& (1 <<< i) != 0)
    |>.map (fun i => s.axiomNames[i]!.toString)).toArray.qsort (· < ·)

unsafe def main : IO UInt32 := do
  let start ← IO.monoMsNow
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `TranscendentalSyntax }, { module := `Calibration },
    { module := `Experiments }, { module := `TranscendentalSyntax.BinaryUnifierCorrespondence }] {} 0
  let loaded ← IO.monoMsNow
  let project := projectConstants env
  let renamed := renamedNames project
  let mut axioms : AxiomState := {}
  for (c, _) in project do
    axioms := axioms.visit env c
  let axiomsDone ← IO.monoMsNow
  let mut infos := #[]
  for (c, _) in project do
    let some ci := env.find? c | throw <| IO.userError s!"{c} is not in the environment"
    infos := infos.push ci
  let mut types := #[]
  for ci in infos do
    types := types.push (mixHash (hash ci.levelParams) (typeHash renamed ci.type))
  let typesDone ← IO.monoMsNow
  let mut values := #[]
  for ci in infos do
    values := values.push ((value? ci).map (valueHash renamed))
  let valuesDone ← IO.monoMsNow
  let out ← IO.getStdout
  let mut modules : Std.HashSet Name := {}
  let mut shared := 0
  for h : i in [0:project.size] do
    let (c, ms) := project[i]
    modules := ms.foldl (·.insert ·) modules
    if ms.size > 1 then shared := shared + 1
    let value := match values[i]! with
      | some v => hex v
      | none => "-"
    let axs := axioms.names (axioms.axiomsOf.getD c 0)
    let axs := if axs.isEmpty then "-" else ",".intercalate axs.toList
    out.putStrLn s!"{c}\t{",".intercalate (ms.toList.map toString)}\t{kind infos[i]!}\t\
      {hex types[i]!}\t{value}\t{axs}"
  let finish ← IO.monoMsNow
  IO.eprintln s!"Inventory: {project.size} constants in {modules.size} modules; {shared} \
    declared by several modules, {renamed.size} with a private or auxiliary name \
    normalised. Import {loaded - start} ms, axioms {axiomsDone - loaded} ms \
    ({axioms.index.size} constants reached), types {typesDone - axiomsDone} ms, values \
    {valuesDone - typesDone} ms, output {finish - valuesDone} ms, total {finish - start} ms."
  return 0
