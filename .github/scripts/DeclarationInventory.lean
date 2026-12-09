import Lean

/-!
# Declaration inventory, for the migration invariant

Prints one line for every constant declared in a module of the project's three
libraries (`TranscendentalSyntax.…`, `Calibration.…` and `Experiments.…`, the
bridge and the FiniteModel modules it imports included), sorted by name:

    name<TAB>modules<TAB>kind<TAB>type hash<TAB>value hash<TAB>axioms<TAB>reducibility<TAB>attributes<TAB>parent<TAB>origin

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
  written in, so they are erased first. With `--moves` or `--realised`, the type
  of a shared auxiliary is `shared:<key>` instead (see below).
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
- `parent` is the constant that a generated constant comes from, or `-`, and
  `origin` says how it was found, from the environment:
  - `declaration`: the constant has a declaration range, and it lies in no other
    constant's range in its module. It is a declaration of its own, and its parent
    is `-`.
  - `realised`: Lean realises the constant on demand (`isReservedName`: an equation
    lemma `eq_<n>` or `eq_def`, `congr_simp`, a matcher's equations and splitter,
    ...), or generated it while realising its parent. The parent is the constant
    whose name is the nearest proper prefix of the constant's, in any module; for a
    private name `_private.<m>.0.<n>`, each prefix `p` of `n` is tried as
    `_private.<m>.0.<p>` and then as `p`.
  - `constructor` and `projection`: the parent is the inductive type, or the
    structure.
  - `range`: the constant's declaration range lies in another's, as for an instance
    that a `deriving` clause generates, a `where` clause's auxiliary definition or a
    notation's macro: the parent is the constant with the outermost such range. Of
    constants with one range, the first that is not internal (no component starting
    with `_`), then by name, is the outer one.
  - `prefix`: the constant has no range, and its parent is the constant whose name
    is the nearest proper prefix of its own, among those of its module (tried as for
    `realised`), as for `f._proof_1`, `f.match_1` or `T.rec`.
  - `orphan`: none of these applies. The parent is `-`.

  A constant's owner is the end of its chain of parents among the project's
  constants: a declaration of its own, an orphan, or, for a constant realised from
  one outside the project, that constant.

The inventory does not record any other attribute (such as `@[ext]`), compiled
code or the attributes that steer it (such as `@[implemented_by]`), notations,
macros and parsers beyond the constants that declare them, or other environment
extensions. It is not a complete equivalence check: for a pure move, the source
check covers the syntax, and for a declaration move nothing does
(`docs/architecture.md`, §8).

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

**Declaration moves.** With `--moves FILE`, the inventory is taken as if the
declarations had moved as the list of moves in FILE says: the base of a
declaration move (`docs/architecture.md`, §8), so that its inventory compares line
by line with the head's, which is taken with `--realised`. CI passes only moves that
`migration_check.py` has validated. FILE is the list's header
`declaration<TAB>from<TAB>to`, then one row per move: a declaration, the module it
leaves and the module it enters. Each row must name a declaration of its own
(origin `declaration`) of the module it leaves, by its name as the inventory prints
it, or a private one also without its prefix `_private.<from>.0.`; no declaration may
be listed twice. A move carries the declaration and every constant it owns. Each
constant a move carries is renamed as `--map` would rename it under the map that
takes the module it leaves to the module it enters, and its modules column is mapped
likewise; no other constant is renamed. A literal name in a type or value is renamed
if it is the name of a constant that is renamed. The inventory fails if a row does
not name such a declaration, if a module it leaves is written like another in
auxiliary names, or if a constant that a move carries, other than a realised one, is
declared in a module other than the one the move leaves.

Lean realises a constant in each module that needs it, so its modules record where it
was needed, and the name of a privately realised one, `_private.<m>.0.<n>`, records
the module `m` that realised it, which the values of other realised constants use.
With `--moves` or `--realised`, a realised constant whose realised ancestors end at a
public parent, and that has a private name, is named `_private.«*».0.<n>`, in its row
and wherever it is used; its realisations in several modules then give one row, with
their modules joined, and the inventory fails if they differ in another column. A
realised constant of a private parent keeps its name: only its own module can
realise it. `compare_declaration_inventories.py --moves` compares a realised
constant's every column but its modules.

Lean also reuses an auxiliary within a module: an auxiliary theorem (`_proof_<n>`,
`_simp_<n>`) for any later proof of its statement, whatever the proof, and a matcher
(`match_<n>`) or a sparse case split (`_sparseCasesOn_<n>`) for an identical one,
binder names aside; further `_<n>` suffixes may follow. So a move can change which
of two such auxiliaries a declaration uses, and which of them exist: one that moves
into a module after a declaration with the same auxiliary uses that one, and one that
stays gets its own when the declaration whose auxiliary it used moves away. Only the
auxiliaries that Lean generates are shared: they have no declaration range, while a
declaration written under such a name has one (origin `declaration` or `range`), and
is compared by its name like any other. With `--moves` or `--realised`,
these shared auxiliaries, and the constants realised from them, are hashed by
content: the key of a theorem covers its universe parameters and
its statement, and that of a definition its value too, each as the value hash takes
it, without binder names. A shared auxiliary's type column is `shared:<key>`, and
wherever a type or value uses one, the hashes take `_shared.<key>` for its name. The
comparison then accepts a shared auxiliary that one side lacks, if the other side has
one with the same kind, type, axioms, reducibility and attributes, its twin; a name
that is a shared auxiliary on both sides with different keys counts as one that each
side lacks, since a declaration's next auxiliary takes the number of one shared away
(`compare_declaration_inventories.py`). Every declaration's axioms are still
compared: an auxiliary theorem whose proof uses other axioms changes them.

The modules are those whose source files lie in the current directory's tree:
each library's aggregate root `L.lean` and every file under `L/`. They are found
from the files, not from what the roots import, so the same script takes the
inventory of a commit before a move and of one after it. CI does so for every
pure migration and every declaration move (`.github/workflows/migration.yaml`),
and `compare_declaration_inventories.py` compares the two. Run from the
repository root, after building every module, which `--modules` lists:

    lake build $(lake env lean --run .github/scripts/DeclarationInventory.lean --modules)
    lake env lean --run .github/scripts/DeclarationInventory.lean \
      [--map FILE | --moves FILE | --realised] > inventory.tsv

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

/-- A failure to read the module map `file`, or the list of moves `file`. -/
def mapError {α : Type} (file : System.FilePath) (message : String) : IO α :=
  throw <| IO.userError s!"{file}: {message}"

/-- A module of `modules`, other than `old`, that an auxiliary name could write so that it
is confused with `old`. An auxiliary name writes a module after `_aux_` or `_private_`,
and before `___` or `_0_`: where another module's written form could match there,
renaming `old` is ambiguous. -/
def confusableWith? (old : Name) (modules : Array Name) : Option Name :=
  let confusable (a b : String) : Bool :=
    ["___", "_0_"].any fun t => (a ++ t).startsWith (b ++ t) || (b ++ t).startsWith (a ++ t)
  modules.find? fun m => m != old && confusable (mangle old) (mangle m)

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
  for (old, _) in map do
    if let some m := confusableWith? old modules then
      mapError file s!"{old} and {m} are written alike in auxiliary names ({mangle old}, \
        {mangle m}), so their names cannot be renamed without ambiguity"
  let patterns := map.fold (init := #[]) fun ps old new =>
    ps ++ #[(s!"_aux_{mangle old}___", s!"_aux_{mangle new}___"),
            (s!"_private_{mangle old}_0_", s!"_private_{mangle new}_0_")]
  return { modules := map, patterns }

/-- A declaration move: the row of the list that gives it, the declaration it moves, the
modules it leaves and enters, and the module map that takes the one to the other alone,
for the names of the constants it carries. -/
structure Move where
  line : Nat
  declaration : Name
  source : Name
  target : Name
  map : ModuleMap

/-- The header of a list of declaration moves. -/
def movesHeader : String := "declaration\tfrom\tto"

/-- The rows of the list of moves in `file`: after the header, each line is
`<declaration><TAB><from><TAB><to>`. Gives each row's line number with its fields. -/
def readMoves (file : System.FilePath) : IO (Array (Nat × String × Name × Name)) := do
  let lines ← IO.FS.lines file
  unless lines[0]? == some movesHeader do
    mapError file s!"line 1: expected the header {movesHeader}"
  let mut rows := #[]
  for h : i in [1:lines.size] do
    let line := lines[i]
    let [declaration, source, target] := line.splitOn "\t"
      | mapError file s!"line {i + 1}: expected <declaration><TAB><from><TAB><to>: {line}"
    rows := rows.push (i + 1, declaration, source.toName, target.toName)
  return rows

/-- The name under which `--moves` and `--realised` list a privately realised constant
`_private.<m>.0.<n>`: `_private.«*».0.<n>`, whichever module realised it. -/
def anyModule (n : Name) : Name :=
  (((Name.anonymous.str "_private").str "*").num 0) ++ (privateToUserName? n |>.getD n)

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
`literal`. Each shared subterm is hashed once, found by its address, and the walk is
iterative, so deep terms do not exhaust the stack. -/
unsafe def typeHash (renamed : Std.HashMap Name Name) (literal : Name → Name)
    (builders : Std.HashSet Name) (e : Expr) : UInt64 := Id.run do
  let mut done : Std.HashMap USize UInt64 := {}
  let mut stack : Array (Expr × Bool) := #[(e, false)]
  while h : stack.size > 0 do
    let (e, expanded) := stack[stack.size - 1]
    stack := stack.pop
    let key := ptrAddrUnsafe e
    if done.contains key then continue
    if let some n := nameLiteral? builders e then
      done := done.insert key (mixHash 53 (hash (literal n)))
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
literal name replaced by the name it builds, renamed by `literal`. -/
partial def normaliseExpr (renamed : Std.HashMap Name Name) (literal : Name → Name)
    (builders : Std.HashSet Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (renamed.get? n).map (.const · us)
    | .proj s i x => (renamed.get? s).map (.proj · i (normaliseExpr renamed literal builders x))
    | e@(.app ..) => (nameLiteral? builders e).map (literalName ∘ literal)
    | _ => none

/-- The value hash of `e`: Lean's own `Expr.hash`, after `normaliseExpr`. -/
def valueHash (renamed : Std.HashMap Name Name) (literal : Name → Name)
    (builders : Std.HashSet Name) (e : Expr) : UInt64 :=
  (normaliseExpr renamed literal builders e).hash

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

/-- A constant's parent, the constant it comes from, if any, and its origin: how the parent
was found (see the module docstring). -/
structure Parent where
  parent : Option Name
  origin : String
  deriving Inhabited

/-- Whether the position `a` comes before `b`. -/
def precedes (a b : Position) : Bool :=
  a.line < b.line || (a.line == b.line && a.column < b.column)

/-- Whether `n`, without its private prefix, is internal: one of its components starts with
`_`, as in an auxiliary definition. -/
def internal (n : Name) : Bool :=
  (privateToUserName? n |>.getD n).isInternal

/-- The nearest proper prefix of `c`'s name that `ok` accepts. For a private name
`_private.<m>.0.<n>`, each prefix `p` of `n` is tried as `_private.<m>.0.<p>` and then as
`p`. -/
def prefixParent? (ok : Name → Bool) (c : Name) : Option Name := Id.run do
  let (pre, user) := match privatePrefix? c, privateToUserName? c with
    | some pre, some user => (some pre, user)
    | _, _ => (none, c)
  let mut p := user.getPrefix
  while !p.isAnonymous do
    if let some pre := pre then
      if ok (pre ++ p) then return some (pre ++ p)
    if ok p then return some p
    p := p.getPrefix
  return none

/-- The parent and origin of each of the project's constants, given with the modules that
declare them. -/
def parents (env : Environment) (project : Array (Name × Array Name)) :
    Std.HashMap Name Parent := Id.run do
  let declares : Std.HashMap Name (Array Name) :=
    project.foldl (init := {}) fun m (c, ms) => m.insert c ms
  let position : Std.HashMap Name Nat :=
    env.header.moduleNames.foldl (init := {}) fun m n => m.insert n m.size
  -- The constants with a declaration range, with their module's position. A realised
  -- constant has none, and would not be compared with the module's other ranges if it had.
  let mut ranged : Array (Nat × Name × DeclarationRange) := #[]
  for (c, ms) in project do
    if isReservedName env c then continue
    if let some r := declRangeExt.find? env c then
      ranged := ranged.push (position.getD ms[0]! 0, c, r.range)
  -- The outermost range around each one. Sorted by module, then by start, the longer range
  -- first, then the constant that is not internal, then by name, each range either lies in
  -- the last outermost one of its module or is outermost itself.
  let sorted := ranged.qsort fun (ma, a, ra) (mb, b, rb) =>
    if ma != mb then ma < mb
    else if precedes ra.pos rb.pos then true
    else if precedes rb.pos ra.pos then false
    else if precedes rb.endPos ra.endPos then true
    else if precedes ra.endPos rb.endPos then false
    else if internal a != internal b then !internal a
    else a.toString < b.toString
  let mut outer : Std.HashMap Name Name := {}
  let mut current : Option (Nat × Name × DeclarationRange) := none
  for (m, c, r) in sorted do
    if let some (tm, t, tr) := current then
      if tm == m && !precedes r.pos tr.pos && !precedes tr.endPos r.endPos then
        outer := outer.insert c t
        continue
    current := some (m, c, r)
    outer := outer.insert c c
  let mut result : Std.HashMap Name Parent := {}
  for (c, ms) in project do
    let inModule (p : Name) : Bool := (declares[p]?.map (·.contains ms[0]!)).getD false
    let entry : Parent :=
      if isReservedName env c then ⟨prefixParent? env.contains c, "realised"⟩
      else match env.find? c with
        | some (.ctorInfo v) => ⟨some v.induct, "constructor"⟩
        | _ => match env.getProjectionFnInfo? c >>= (env.find? ·.ctorName) with
          | some (.ctorInfo v) => ⟨some v.induct, "projection"⟩
          | _ => match outer[c]? with
            | some t => if t == c then ⟨none, "declaration"⟩ else ⟨some t, "range"⟩
            | none => match prefixParent? inModule c with
              | some p => ⟨some p, "prefix"⟩
              | none => ⟨none, "orphan"⟩
    result := result.insert c entry
  -- A constant generated while realising another is realised too: its chain of parents
  -- by prefix reaches a realised constant.
  let mut realisedToo := #[]
  for (c, _) in project do
    let some { parent := some p, origin := "prefix" } := result[c]? | continue
    let mut q := p
    for _ in [0:256] do
      match result[q]? with
      | some { origin := "realised", .. } =>
        realisedToo := realisedToo.push c
        break
      | some { parent := some q', origin := "prefix" } => q := q'
      | _ => break
  for c in realisedToo do
    result := result.insert c { result[c]! with origin := "realised" }
  return result

/-- The owner of `c`: the end of its chain of parents among the project's constants, or the
constant outside the project that the chain reaches; none if the chain is too long. -/
def owner? (parents : Std.HashMap Name Parent) (c : Name) : Option Name := Id.run do
  let mut x := c
  for _ in [0:256] do
    match parents[x]? with
    | some { parent := some p, .. } => x := p
    | _ => return some x
  return none

/-- The moves that the list in `file` gives, for the project's constants `project`, with
their parents `parents`, and the project's modules `modules`. Each row must name a
declaration of its own (origin `declaration`) of the module it leaves, by its name as the
inventory prints it, or a private one also without its prefix `_private.<from>.0.`; and no
declaration may be listed twice. -/
def resolveMoves (file : System.FilePath) (rows : Array (Nat × String × Name × Name))
    (project : Array (Name × Array Name)) (parents : Std.HashMap Name Parent)
    (modules : Array Name) : IO (Array Move) := do
  let declares : Std.HashMap Name (Array Name) :=
    project.foldl (init := {}) fun m (c, ms) => m.insert c ms
  let byPrinted : Std.HashMap String Name :=
    project.foldl (init := {}) fun m (c, _) => m.insert c.toString c
  let mut listed : Std.HashMap Name Nat := {}
  let mut moves := #[]
  for (line, declaration, source, target) in rows do
    let fail {α : Type} (message : String) : IO α := mapError file s!"line {line}: {message}"
    if source == target then fail s!"{declaration} moves from {source} to itself"
    let found := [declaration, s!"_private.{source}.0.{declaration}"].filterMap fun s =>
      byPrinted[s]?.filter fun c => (declares[c]?.map (·.contains source)).getD false
    let c ← match found with
      | [c] => pure c
      | [] => fail s!"{declaration} is not a constant of {source}"
      | _ => fail s!"{declaration} names two constants of {source}: {found}"
    match parents[c]? with
    | some { origin := "declaration", .. } => pure ()
    | some { parent := some p, origin } =>
      fail s!"{c} is not a declaration of its own: its origin is {origin}, from {p}, and it \
        moves with the declaration that owns it"
    | _ => fail s!"{c} is not a declaration of its own: it has no declaration range, and no \
        parent"
    if let some other := listed[c]? then fail s!"{c} is listed twice, on lines {other} and {line}"
    listed := listed.insert c line
    if let some m := confusableWith? source modules then
      fail s!"{source} and {m} are written alike in auxiliary names ({mangle source}, \
        {mangle m}), so the names of what moves cannot be renamed without ambiguity"
    let map : ModuleMap :=
      { modules := ({} : Std.HashMap Name Name).insert source target,
        patterns := #[(s!"_aux_{mangle source}___", s!"_aux_{mangle target}___"),
                      (s!"_private_{mangle source}_0_", s!"_private_{mangle target}_0_")] }
    moves := moves.push { line, declaration := c, source, target, map }
  return moves

/-- Whether `c`'s name, without its private prefix, ends like an auxiliary that Lean reuses
within a module: `some true` for an auxiliary theorem, `_proof_<n>` or `_simp_<n>`, which Lean
reuses for any proof of its statement, and `some false` for a matcher, `match_<n>`, or a sparse
case split, `_sparseCasesOn_<n>`, which it reuses for an identical one. Further `_<n>` suffixes
may follow. -/
def sharedKind? (c : Name) : Option Bool :=
  match privateToUserName? c |>.getD c with
  | .str _ s =>
    let numbers (ps : List String) : Bool := !ps.isEmpty && ps.all fun p => !p.isEmpty && p.all Char.isDigit
    match s.splitOn "_" with
    | "" :: "proof" :: ns | "" :: "simp" :: ns => if numbers ns then some true else none
    | "match" :: ns | "" :: "sparseCasesOn" :: ns => if numbers ns then some false else none
    | _ => none
  | _ => none

/-- The project's shared auxiliaries: each auxiliary theorem or matcher that `sharedKind?`
recognises, if it is a theorem or a definition as its name says and Lean generated it, and each
constant realised from one, through realised constants. Lean gives the auxiliaries it generates
no declaration range: a declaration written under such a name has one (origin `declaration` or
`range`), and is not shared, nor is a structure's projection. -/
def sharedAuxiliaries (env : Environment) (project : Array (Name × Array Name))
    (parents : Std.HashMap Name Parent) : Std.HashSet Name := Id.run do
  let generated (c : Name) : Bool :=
    match parents[c]?.map (·.origin) with
    | some "declaration" | some "range" | some "constructor" | some "projection" => false
    | _ => true
  let direct (c : Name) : Bool :=
    match sharedKind? c, env.find? c with
    | some true, some (.thmInfo _) | some false, some (.defnInfo _) => generated c
    | _, _ => false
  let mut shared : Std.HashSet Name := {}
  for (c, _) in project do
    let mut r := c
    for _ in [0:256] do
      if direct r then
        shared := shared.insert c
        break
      match parents[r]? with
      | some { parent := some p, origin := "realised" } => r := p
      | _ => break
  return shared

/-- The content key of each constant of `shared`: a hash of its universe parameters and its type,
and for a definition its value too, each as the value hash takes it (`Expr.hash`, without binder
names), with the constants in `renamed` renamed and each shared constant that it uses replaced by
`_shared.<its key>`. The keys are computed after those of the shared constants they use. Returns
`renamed` with each shared constant mapped to `_shared.<its key>`, for the hashes, and the
keys. -/
def contentKeys (env : Environment) (shared : Std.HashSet Name)
    (renamed : Std.HashMap Name Name) (literal : Name → Name) (builders : Std.HashSet Name) :
    Std.HashMap Name Name × Std.HashMap Name UInt64 := Id.run do
  let mut keyed := renamed
  let mut keys : Std.HashMap Name UInt64 := {}
  let mut visiting : Std.HashSet Name := {}
  for root in shared do
    let mut stack : Array (Name × Bool) := #[(root, false)]
    while h : stack.size > 0 do
      let (c, expanded) := stack[stack.size - 1]
      stack := stack.pop
      if keys.contains c then continue
      let some ci := env.find? c | continue
      if expanded then
        let hashOf (e : Expr) : UInt64 := (normaliseExpr keyed literal builders e).hash
        let content := match ci with
          | .thmInfo _ => hashOf ci.type
          | _ => mixHash (hashOf ci.type) ((value? ci).map hashOf |>.getD 0)
        let k := mixHash (hash ci.levelParams) content
        keys := keys.insert c k
        keyed := keyed.insert c (Name.mkStr `_shared (hex k))
      else if !visiting.contains c then
        -- On the stack below the shared constants it uses: each is keyed first, unless it is
        -- being keyed already, which only a cycle could make it.
        visiting := visiting.insert c
        stack := stack.push (c, true)
        let uses := ci.type.getUsedConstants ++ ((value? ci).map (·.getUsedConstants) |>.getD #[])
        for d in uses do
          if shared.contains d && !keys.contains d && !visiting.contains d then
            stack := stack.push (d, false)
  return (keyed, keys)

/-- With no argument, print the inventory; with `--map FILE`, print it as if the modules
had been renamed by the map in FILE; with `--moves FILE`, as if the declarations had been
moved as the list of moves in FILE says; with `--realised`, with the realised constants
named as `--moves` names them; with `--modules`, print the modules it covers, one per line,
for `lake build`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let modules ← projectModules
  let mut mapFile : Option System.FilePath := none
  let mut movesFile : Option System.FilePath := none
  let mut realised := false
  match args with
  | [] => pure ()
  | ["--map", file] => mapFile := some file
  | ["--moves", file] =>
    movesFile := some file
    realised := true
  | ["--realised"] => realised := true
  | ["--modules"] =>
    for m in modules do
      IO.println m
    return 0
  | _ =>
    IO.eprintln "usage: lake env lean --run DeclarationInventory.lean \
      [--map FILE | --moves FILE | --realised | --modules]"
    return 2
  let μ ← match mapFile with
    | some file => readModuleMap file modules
    | none => pure {}
  let rows ← match movesFile with
    | some file => readMoves file
    | none => pure #[]
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules (modules.map ({ module := · })) {} (loadExts := true)
  let loaded ← IO.monoMsNow
  let builders := nameBuilders
  let project := projectConstants env
  let parents := parents env project
  let moves ← match movesFile with
    | some file => resolveMoves file rows project parents modules
    | none => pure #[]
  -- The move that carries each constant: the one that lists the constant's owner.
  let byDeclaration : Std.HashMap Name Move :=
    moves.foldl (init := {}) fun m mv => m.insert mv.declaration mv
  let mut carried : Std.HashMap Name Move := {}
  for (c, ms) in project do
    if byDeclaration.isEmpty then break
    let some o := owner? parents c
      | throw <| IO.userError s!"{c}: its chain of parents does not end"
    let some mv := byDeclaration[o]? | continue
    if (parents[c]?.map (·.origin)) != some "realised" && ms != #[mv.source] then
      throw <| IO.userError s!"{c} moves with {o}, from {mv.source}, but is declared in {ms}"
    carried := carried.insert c mv
  -- A privately realised constant, whose realised parent is public, and the constants
  -- generated while realising it, are named without their module.
  let anonymised (c : Name) : Bool := Id.run do
    if !realised || !isPrivateName c then return false
    let mut r := c
    for _ in [0:256] do
      match parents[r]? with
      | some { parent := some p, origin := "realised" } =>
        if (parents[p]?.map (·.origin)) == some "realised" then r := p
        else return !isPrivateName p
      | _ => return false
    return false
  let renamed : Std.HashMap Name Name := project.foldl (init := {}) fun renamed (c, _) =>
    let c' := if anonymised c then anyModule c else match carried[c]? with
      | some mv => mv.map.rename c
      | none => μ.rename c
    if c' == c then renamed else renamed.insert c c'
  let literal : Name → Name := if realised then (fun n => renamed.getD n n) else μ.rename
  -- The rows, by name: the realisations of an anonymised constant share one.
  let mut groups : Std.HashMap Name (Array Nat) := {}
  for h : i in [0:project.size] do
    let c := project[i].1
    let c' := renamed.getD c c
    let group := groups.getD c' #[]
    if let some j := group[0]? then
      unless anonymised c && anonymised project[j]!.1 do
        throw <| IO.userError s!"{project[j]!.1} and {c} would both be named {c'}: the names \
          are not one to one"
    groups := groups.insert c' (group.push i)
  let order := (groups.toArray.map fun (c', is) => (c'.toString, is)).qsort (·.1 < ·.1)
  let mut axioms : AxiomState := {}
  for (_, is) in order do
    for i in is do
      axioms := axioms.visit env project[i]!.1
  let axiomsDone ← IO.monoMsNow
  let mut infos := #[]
  for (c, _) in project do
    let some ci := env.find? c | throw <| IO.userError s!"{c} is not in the environment"
    infos := infos.push ci
  -- In a declaration move, a use of a shared auxiliary is hashed by its content, and its own
  -- type column is its content key.
  let shared := if realised then sharedAuxiliaries env project parents else {}
  let (keyed, keys) := contentKeys env shared renamed literal builders
  let sharedDone ← IO.monoMsNow
  let mut types := #[]
  for ci in infos do
    types := types.push <| match keys[ci.name]? with
      | some k => s!"shared:{hex k}"
      | none => hex (mixHash (hash ci.levelParams) (typeHash keyed literal builders ci.type))
  let typesDone ← IO.monoMsNow
  let mut values := #[]
  for ci in infos do
    values := values.push ((value? ci).map (valueHash keyed literal builders))
  let valuesDone ← IO.monoMsNow
  let simps := simpExtension.getState env
  -- Each constant's modules, as the map or its move maps them, and its other columns.
  let columns (i : Nat) : Array Name × String :=
    let (c, ms) := project[i]!
    let ms := ms.map fun m => match carried[c]? with
      | some mv => mv.map.module m
      | none => μ.module m
    let value := match values[i]! with
      | some v => hex v
      | none => "-"
    let axs := axioms.names (axioms.axiomsOf.getD c 0)
    let axs := if axs.isEmpty then "-" else ",".intercalate axs.toList
    let entry := parents[c]?.getD ⟨none, "orphan"⟩
    let parent := match entry.parent with
      | some p => (renamed.getD p p).toString
      | none => "-"
    (ms, s!"{kind infos[i]!}\t{types[i]!}\t{value}\t{axs}\t{reducibility env infos[i]!}\t\
      {attributes env simps c}\t{parent}\t{entry.origin}")
  let out ← IO.getStdout
  let mut declaring : Std.HashSet Name := {}
  let mut shared := 0
  let mut merged := 0
  for (name, is) in order do
    let (first, rest) := columns is[0]!
    let mut joined := first
    for i in is[1:] do
      let (ms, rest') := columns i
      if rest' != rest then
        throw <| IO.userError s!"{project[is[0]!]!.1} and {project[i]!.1}, both listed as \
          {name}, differ: {rest} and {rest'}"
      joined := joined ++ ms.filter (!joined.contains ·)
    if is.size > 1 then merged := merged + 1
    let ms := joined.qsort (·.toString < ·.toString)
    declaring := ms.foldl (·.insert ·) declaring
    if ms.size > 1 then shared := shared + 1
    out.putStrLn s!"{name}\t{",".intercalate (ms.toList.map toString)}\t{rest}"
  let finish ← IO.monoMsNow
  IO.eprintln s!"Inventory: {project.size} constants in {declaring.size} modules; {shared} \
    declared by several modules, {μ.modules.size} modules mapped and {renamed.size} names \
    renamed by the map. Moves: {moves.size}, carrying {carried.size} constants; {merged} rows \
    of realised constants merged; {keys.size} shared auxiliaries hashed by content. Import \
    {loaded - start} ms, axioms {axiomsDone - loaded} ms ({axioms.index.size} constants \
    reached), shared auxiliaries {sharedDone - axiomsDone} ms, types {typesDone - sharedDone} ms, \
    values {valuesDone - typesDone} ms, output {finish - valuesDone} ms, total \
    {finish - start} ms."
  return 0
