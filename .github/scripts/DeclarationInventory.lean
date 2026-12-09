import Lean

/-!
# Declaration inventory, for the migration invariant

Prints one line for every constant declared in a module of the project's three
libraries (`TranscendentalSyntax.…`, `Calibration.…` and `Experiments.…`, the
bridge and the FiniteModel modules it imports included), sorted by name:

    name<TAB>modules<TAB>kind<TAB>type hash<TAB>value hash<TAB>axioms<TAB>reducibility<TAB>attributes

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
- In both hashes, a literal name, such as the syntax kind a macro matches, is
  hashed as the name it builds, however the literal builds it.
- `axioms` lists, sorted and separated by commas, every axiom the constant
  depends on, transitively, or is `-`. A constant depends on the constants its
  type and value use, and an inductive type on its constructors, as for
  `collectAxioms`. The sets are computed once for the whole dependency graph,
  over its strongly connected components, so they are exact also inside a
  cycle such as an inductive type and its constructors.
- `reducibility` is the constant's reducibility attribute (`reducible`,
  `semireducible`, `irreducible`, `implicitReducible` or `instanceReducible`),
  followed, for a definition, by the kernel's reducibility hints (`opaque`,
  `abbrev` or `regular <height>`).
- `attributes` holds `instance` for an instance and `simp` for a simp lemma or a
  definition that simp unfolds, separated by a comma, or is `-`.

The inventory does not record any other attribute (such as `@[ext]`), compiled
code or the attributes that steer it (such as `@[implemented_by]`), notations,
macros and parsers beyond the constants that declare them, or other environment
extensions. It is not a complete equivalence check: for a pure move, the source
check covers the syntax (`docs/architecture.md`, §8).

**The module map.** With `--map FILE`, the inventory is taken as if the modules
had been renamed as the map says: the base of a move, so that its inventory
compares line by line with the head's. CI passes only a map that
`migration_check.py` has validated. Each line of the map is
`<old module><TAB><new module>`; lines starting with `#` are comments. Every name
that embeds a mapped module is rewritten to embed its image, wherever it occurs:
- a private name's prefix `_private.<old>.0` becomes `_private.<new>.0`;
- an auxiliary component `_aux_…` writes its module with `_` for `.`, after its
  `_aux_` (then `___`) and after each `_private_` (then `_0_`): the new module is
  written there instead;
- a name with macro scopes, `<name>._@.<old>._hyg.<scopes>`, gets `<new>` there.

This covers constant names and the literal names in types and values. The modules
column is mapped too. No module is erased, so names stay one to one, and the
inventory fails if they would not: if the map is not injective, maps onto a module
that it leaves in place, names a module that is not in the tree, or maps a module
whose written form an auxiliary name could confuse with another module's; or if
two constants would get one name. Without a map, no name is rewritten.

The modules are those whose source files lie in the current directory's tree:
each library's aggregate root `L.lean` and every file under `L/`. They are found
from the files, not from what the roots import, so the same script takes the
inventory of a commit before a move and of one after it. CI does so for every
pure migration (`.github/workflows/migration.yaml`), and
`compare_declaration_inventories.py` compares the two. Run from the
repository root, after building every module, which `--modules` lists:

    lake build $(lake env lean --run .github/scripts/DeclarationInventory.lean --modules)
    lake env lean --run .github/scripts/DeclarationInventory.lean [--map FILE] > inventory.tsv

The counts and run times go to standard error.
-/

open Lean Meta

/-- The project's libraries. Each has an aggregate root `L.lean` and its modules under `L/`. -/
def libraries : List Name := [`TranscendentalSyntax, `Calibration, `Experiments]

/-- Modules of the project's three libraries. -/
def inProject (n : Name) : Bool :=
  libraries.any (·.isPrefixOf n)

/-- The modules whose source files are under `dir`, at any depth. -/
partial def modulesUnder (dir : System.FilePath) : IO (Array Name) := do
  let mut found := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      found := found ++ (← modulesUnder entry.path)
    else if entry.path.extension == some "lean" then
      found := found.push
        ((entry.path.withExtension "").components.foldl Name.mkStr .anonymous)
  return found

/-- Every module of the libraries in the current directory's source tree, sorted by name:
each library's aggregate root and the modules under its directory. -/
def projectModules : IO (Array Name) := do
  let mut modules := #[]
  for lib in libraries do
    modules := (modules.push lib) ++ (← modulesUnder ⟨lib.toString⟩)
  return modules.qsort (·.toString < ·.toString)

/-- The constants declared in the project's modules, each with the modules that declare
it. A constant that Lean generates on demand, such as an equation lemma `eq_1`, can be
declared by every module that generated it. -/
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
  return project

/-- `n` with `f` applied to each string component. -/
def mapStrings (f : String → String) : Name → Name
  | .str p s => .str (mapStrings f p) (f s)
  | .num p k => .num (mapStrings f p) k
  | .anonymous => .anonymous

/-- The module `m` as an auxiliary name writes it: its components joined by `_`. -/
def mangle (m : Name) : String :=
  m.toString.replace "." "_"

/-- A module map: each module before a move, with its module after the move. -/
structure ModuleMap where
  modules : Std.HashMap Name Name := {}
  /-- Each mapped module as auxiliary names write it, before and after: after `_aux_`
  and before `___`, and after `_private_` and before `_0_`. -/
  patterns : Array (String × String) := #[]

/-- The image of the module `m`. -/
def ModuleMap.module (μ : ModuleMap) (m : Name) : Name :=
  μ.modules.getD m m

/-- A string component `s` of a name with every mapped module that it writes as an
auxiliary component `_aux_…` writes it replaced by its image. All the replacements are
made at once, through markers, so no image is replaced again. -/
def ModuleMap.renameAux (μ : ModuleMap) (s : String) : String := Id.run do
  if !s.startsWith "_aux_" then return s
  let marker (i : Nat) := s!"{Char.ofNat 0xE000}{i}{Char.ofNat 0xE000}"
  let mut out := s
  for h : i in [0:μ.patterns.size] do
    out := out.replace μ.patterns[i].1 (marker i)
  for h : i in [0:μ.patterns.size] do
    out := out.replace (marker i) μ.patterns[i].2
  return out

/-- `n` with every mapped module that it embeds replaced by its image: the module of a
private prefix `_private.<m>.0`, the modules that an auxiliary component writes, and the
module of a name with macro scopes, `<name>._@.<m>._hyg.<scopes>`. -/
partial def ModuleMap.rename (μ : ModuleMap) (n : Name) : Name :=
  if μ.modules.isEmpty then n
  else if n.hasMacroScopes then
    let view := extractMacroScopes n
    { view with name := μ.rename view.name, imported := μ.module view.imported,
                ctx := μ.module view.ctx }.review
  else
    let n := match n.components with
      | first :: rest =>
        let (parts, tail) := rest.span (!·.isNum)
        let m := parts.foldl (· ++ ·) .anonymous
        if first == `_private && !tail.isEmpty && μ.modules.contains m then
          tail.foldl (· ++ ·) (`_private ++ μ.module m)
        else n
      | [] => n
    mapStrings μ.renameAux n

/-- A failure to read the module map `file`. -/
def mapError {α : Type} (file : System.FilePath) (message : String) : IO α :=
  throw <| IO.userError s!"{file}: {message}"

/-- The module map in `file`, checked against `modules`, the project's modules in the
current tree, before the move. -/
def readModuleMap (file : System.FilePath) (modules : Array Name) : IO ModuleMap := do
  let present : Std.HashSet Name := modules.foldl (·.insert ·) {}
  let mut map : Std.HashMap Name Name := {}
  let mut images : Std.HashSet Name := {}
  for line in ← IO.FS.lines file do
    if line.isEmpty || line.startsWith "#" then continue
    let [old, new] := line.splitOn "\t"
      | mapError file s!"expected <old module><TAB><new module>: {line}"
    let (old, new) := (old.toName, new.toName)
    unless present.contains old do mapError file s!"{old} is not a module of this tree"
    if map.contains old then mapError file s!"{old} is mapped twice"
    if images.contains new then
      mapError file s!"two modules are mapped to {new}: the map is not injective"
    map := map.insert old new
    images := images.insert new
  for new in images do
    if present.contains new && !map.contains new then
      mapError file s!"a module is mapped to {new}, which stays in place: the map is not injective"
  -- An auxiliary name writes a module after `_aux_` or `_private_`, and before `___` or
  -- `_0_`. Where another module's written form could match there, the renaming is
  -- ambiguous.
  let confusable (a b : String) : Bool :=
    ["___", "_0_"].any fun t => (a ++ t).startsWith (b ++ t) || (b ++ t).startsWith (a ++ t)
  for (old, _) in map do
    let o := mangle old
    for m in modules do
      let w := mangle m
      if m != old && confusable o w then
        mapError file s!"{old} and {m} are written alike in auxiliary names ({o}, {w}), so \
          their names cannot be renamed without ambiguity"
  let patterns := map.fold (init := #[]) fun ps old new =>
    ps ++ #[(s!"_aux_{mangle old}___", s!"_aux_{mangle new}___"),
            (s!"_private_{mangle old}_0_", s!"_private_{mangle new}_0_")]
  return { modules := map, patterns }

/-- The functions that build a literal name. -/
def nameBuilders : Std.HashSet Name :=
  Std.HashSet.ofList [``Name.anonymous, ``Name.str, ``Name.num, ``Name.mkStr, ``Name.mkNum,
    ``Name.mkStr1, ``Name.mkStr2, ``Name.mkStr3, ``Name.mkStr4, ``Name.mkStr5, ``Name.mkStr6,
    ``Name.mkStr7, ``Name.mkStr8]

/-- The name that `e` builds, if `e` is a literal name: `Name.anonymous`, or `Name.str`
(`Name.mkStr`), `Name.num` (`Name.mkNum`) or `Name.mkStr1`…`Name.mkStr8` applied to
literals. `builders` is `nameBuilders`. -/
partial def nameLiteral? (builders : Std.HashSet Name) (e : Expr) : Option Name := do
  let .const f _ := e.getAppFn | none
  guard (builders.contains f)
  let args := e.getAppArgs
  if f == ``Name.anonymous then
    guard args.isEmpty
    return .anonymous
  if f == ``Name.str || f == ``Name.mkStr then
    let #[p, .lit (.strVal s)] := args | none
    return .str (← nameLiteral? builders p) s
  if f == ``Name.num || f == ``Name.mkNum then
    let #[p, k] := args | none
    return .num (← nameLiteral? builders p) (← k.nat? <|> k.rawNatLit?)
  -- `Name.mkStrN` takes its `N` components.
  let strings ← args.mapM fun | .lit (.strVal s) => some s | _ => none
  guard (f == .str ``Name s!"mkStr{strings.size}")
  return strings.foldl .str .anonymous

/-- A literal name as the hashes see it, whichever way the literal builds it. -/
def literalName (n : Name) : Expr :=
  .app (.const `_literalName []) (.lit (.strVal n.toString))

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

/-- The type hash of `e`, given the hashes `sub` of its `children`, in order, with the
constants in `renamed` renamed. -/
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

/-- The type hash of `e`: structural, with binder names and kinds, with the constants in
`renamed` renamed, and with each literal name hashed as the name it builds, renamed by
`μ`. Each shared subterm is hashed once, found by its address, and the walk is iterative,
so deep terms do not exhaust the stack. -/
unsafe def typeHash (renamed : Std.HashMap Name Name) (μ : ModuleMap)
    (builders : Std.HashSet Name) (e : Expr) : UInt64 := Id.run do
  let mut done : Std.HashMap USize UInt64 := {}
  let mut stack : Array (Expr × Bool) := #[(e, false)]
  while h : stack.size > 0 do
    let (e, expanded) := stack[stack.size - 1]
    stack := stack.pop
    let key := ptrAddrUnsafe e
    if done.contains key then continue
    if let some n := nameLiteral? builders e then
      done := done.insert key (mixHash 53 (hash (μ.rename n)))
      continue
    let cs := children e
    if expanded then
      done := done.insert key (nodeHash renamed e (cs.map fun c => done.getD (ptrAddrUnsafe c) 0))
    else
      stack := stack.push (e, true)
      for c in cs do
        unless done.contains (ptrAddrUnsafe c) do stack := stack.push (c, false)
  return done.getD (ptrAddrUnsafe e) 0

/-- `e` with the constants and projected structures in `renamed` renamed, and each
literal name replaced by the name it builds, renamed by `μ`. -/
partial def normaliseExpr (renamed : Std.HashMap Name Name) (μ : ModuleMap)
    (builders : Std.HashSet Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (renamed.get? n).map (.const · us)
    | .proj s i x => (renamed.get? s).map (.proj · i (normaliseExpr renamed μ builders x))
    | e@(.app ..) => (nameLiteral? builders e).map (literalName ∘ μ.rename)
    | _ => none

/-- The value hash of `e`: Lean's own `Expr.hash`, after `normaliseExpr`. -/
def valueHash (renamed : Std.HashMap Name Name) (μ : ModuleMap) (builders : Std.HashSet Name)
    (e : Expr) : UInt64 :=
  (normaliseExpr renamed μ builders e).hash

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

/-- The constant's reducibility attribute, and for a definition its kernel hints. -/
def reducibility (env : Environment) (ci : ConstantInfo) : String :=
  let status := match getReducibilityStatusCore env ci.name with
    | .reducible => "reducible"
    | .semireducible => "semireducible"
    | .irreducible => "irreducible"
    | .implicitReducible => "implicitReducible"
    | .instanceReducible => "instanceReducible"
  match ci with
  | .defnInfo v => match v.hints with
    | .opaque => s!"{status} opaque"
    | .abbrev => s!"{status} abbrev"
    | .regular height => s!"{status} regular {height}"
  | _ => status

/-- `instance` for an instance and `simp` for a simp lemma or a definition that simp
unfolds, separated by a comma, or `-`. -/
def attributes (env : Environment) (simps : SimpTheorems) (c : Name) : String :=
  let flags := (if isInstanceCore env c then ["instance"] else []) ++
    (if simps.isLemma (.decl c) || simps.isDeclToUnfold c then ["simp"] else [])
  if flags.isEmpty then "-" else ",".intercalate flags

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

/-- With no argument, print the inventory; with `--map FILE`, print it as if the modules
had been renamed by the map in FILE; with `--modules`, print the modules it covers, one
per line, for `lake build`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let modules ← projectModules
  let mut mapFile : Option System.FilePath := none
  match args with
  | [] => pure ()
  | ["--map", file] => mapFile := some file
  | ["--modules"] =>
    for m in modules do
      IO.println m
    return 0
  | _ =>
    IO.eprintln "usage: lake env lean --run DeclarationInventory.lean [--map FILE | --modules]"
    return 2
  let μ ← match mapFile with
    | some file => readModuleMap file modules
    | none => pure {}
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules (modules.map ({ module := · })) {} (loadExts := true)
  let loaded ← IO.monoMsNow
  let builders := nameBuilders
  let project := projectConstants env
  let renamed : Std.HashMap Name Name := project.foldl (init := {}) fun renamed (c, _) =>
    let c' := μ.rename c
    if c' == c then renamed else renamed.insert c c'
  let mut owner : Std.HashMap Name Name := {}
  for (c, _) in project do
    let c' := renamed.getD c c
    if let some other := owner[c']? then
      throw <| IO.userError s!"{other} and {c} would both be named {c'}: the names are not one to one"
    owner := owner.insert c' c
  let keyed := project.map fun (c, ms) => ((renamed.getD c c).toString, c, ms)
  let project := (keyed.qsort (·.1 < ·.1)).map (·.2)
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
    types := types.push (mixHash (hash ci.levelParams) (typeHash renamed μ builders ci.type))
  let typesDone ← IO.monoMsNow
  let mut values := #[]
  for ci in infos do
    values := values.push ((value? ci).map (valueHash renamed μ builders))
  let valuesDone ← IO.monoMsNow
  let simps := simpExtension.getState env
  let out ← IO.getStdout
  let mut declaring : Std.HashSet Name := {}
  let mut shared := 0
  for h : i in [0:project.size] do
    let (c, ms) := project[i]
    let ms := (ms.map μ.module).qsort (·.toString < ·.toString)
    declaring := ms.foldl (·.insert ·) declaring
    if ms.size > 1 then shared := shared + 1
    let value := match values[i]! with
      | some v => hex v
      | none => "-"
    let axs := axioms.names (axioms.axiomsOf.getD c 0)
    let axs := if axs.isEmpty then "-" else ",".intercalate axs.toList
    out.putStrLn s!"{renamed.getD c c}\t{",".intercalate (ms.toList.map toString)}\t\
      {kind infos[i]!}\t{hex types[i]!}\t{value}\t{axs}\t{reducibility env infos[i]!}\t\
      {attributes env simps c}"
  let finish ← IO.monoMsNow
  IO.eprintln s!"Inventory: {project.size} constants in {declaring.size} modules; {shared} \
    declared by several modules, {μ.modules.size} modules mapped and {renamed.size} names \
    renamed by the map. Import {loaded - start} ms, axioms {axiomsDone - loaded} ms \
    ({axioms.index.size} constants reached), types {typesDone - axiomsDone} ms, values \
    {valuesDone - typesDone} ms, output {finish - valuesDone} ms, total {finish - start} ms."
  return 0
