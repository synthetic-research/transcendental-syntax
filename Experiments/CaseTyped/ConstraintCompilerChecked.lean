import Experiments.CaseTyped.ConstraintCompiler

/-!
# R_c⁺: the checked entry point of the finite local constraint compiler, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the statement-first specification of the checked
entry point of H8-15a's compiler (`CaseTyped.ConstraintCompiler`), which the review of #530 asks for
before anything consumes the compiler (review 6164795280, item 3): a well-scoped system as a
structure, a decidable validation, and a checked compiler that returns the compiled family on a
valid input and an explicit error otherwise. It is specified as the compiler was: every result and
every fixture is a `def … : Prop`, stated here before any proof, and since **proved**, each by its
`_holds` theorem: the statements in `CaseTyped.ConstraintCompilerCheckedProofs`, and the fixtures
in `CaseTyped.ConstraintCompilerCalibration`. Nothing is proved in this module, and no existing
statement changes.

**Why it is needed.** `RecordShape.compile` does not validate scopes. A constraint that reads a
coordinate the shape lacks compiles to no cylinder, whatever its relation, so the compiled family
admits values that do not satisfy the system (`Fixtures.fixtureIllScoped`): the unchecked compiler
fails open. Exact admission and the classification take `LocalConstraint.WellScoped` as a
hypothesis; here that hypothesis is carried by the input, or decided.

**Two things are kept apart,** as in `CaseTyped.ConstraintCompiler`.
- *What is supplied*, by this module: well-scoped systems, the validation, the scope error and the
  checked compiler. They are functions on finite lists and a structure with a proof, supplied rows
  of the ledger.
- *What the pole gives*: the classification of the members of the guarded behaviour, which is
  #520's, read at the compiled family by #530. `constraintCompiler_checked_classification` states
  it of the family that the checked compiler returns; nothing about `P_sh` is stated again.

**What it defines.**
- *A well-scoped system* (`WellScopedSystem`): a shape, its constraints, and the proof that each
  constraint is `LocalConstraint.WellScoped`. Its sort, compiled family, guards, satisfying values
  and admitted values are those of #530, read on the structure (`WellScopedSystem.sort`,
  `WellScopedSystem.compile`, `WellScopedSystem.guards`, `WellScopedSystem.Satisfies`,
  `WellScopedSystem.Admitted`). `WellScopedSystem.compile` is the entry point that takes a
  well-scoped system: it cannot be given an ill-scoped input. The well-scoped systems are also
  the objects of the restricted category of `CaseTyped.ConstraintCompilerCategory`.
- *The validation* (`RecordShape.validate`): a `Bool`, true when every slot of every constraint
  reads a coordinate of the shape. It reads the scopes only, never the allowed relations.
- *The scope error* (`RecordShape.ScopeError`, `RecordShape.scopeErrorFrom`,
  `RecordShape.firstScopeError`): the place in the list of the first constraint that is not
  well-scoped, and the first coordinate that it reads outside the shape.
- *The checked compiler* (`RecordShape.compileChecked`): `Except.ok` of `RecordShape.compile`'s
  family when there is no scope error, and `Except.error` of the first scope error otherwise.

**What it states.** Each is a `Prop`; none is proved here. All five are proved, each by its
`_holds` theorem, in `CaseTyped.ConstraintCompilerCheckedProofs`.
1. `constraintCompiler_validate_iff`: the validation is true iff every constraint is well-scoped.
2. `constraintCompiler_checked_success`: the checked compiler succeeds iff the input is valid, and
   then returns exactly `RecordShape.compile`'s family; it succeeds iff the constraints are
   well-scoped; and on a well-scoped system it returns the system's compiled family.
3. `constraintCompiler_checked_failure`: it fails iff the input is not valid, and then its error
   names a constraint of the list with a coordinate that it reads outside the shape, no earlier
   constraint being ill-scoped. So it rejects only ill-scoped input.
4. `constraintCompiler_checked_admitted`: on success, exact admission with no side hypothesis left
   to the caller: a closed value is admitted by the returned family iff it satisfies the system,
   and the value of a record satisfies the system iff the record has an allowed value at every
   coordinate and every constraint holds of it; and the admitted values of a well-scoped system
   are its satisfying values.
5. `constraintCompiler_checked_classification`: on success, the classification of #530
   (`constraintCompiler_classification`) holds of the returned family.

**The fixtures,** in `Fixtures`, each a `Prop`, proved in
`CaseTyped.ConstraintCompilerCalibration`:
- `fixtureCheckedAccepts`: on one field with two allowed values, the checked compiler accepts an
  empty allowed relation, a duplicated allowed row, a row too short, a row too long and an
  out-of-range entry, with the family that each compiles to, *as lists*. The last four compile to
  the family of the relation without the irregular row.
- `fixtureCheckedRejects`: the input of `fixtureIllScoped` is rejected, with its error, while the
  unchecked primitive compiles it; and an ill-scoped constraint after a well-scoped one is found at
  its place.

**Source contract.**
- The review of #530 (review 6164795280), item 3: "malformed scope fails open.
  fixtureIllScoped_holds (305) proves that a constraint on a missing coordinate with empty allowed
  relation compiles to no extra cylinder and leaves two admitted values, though no record satisfies
  it. This is a real hazard for downstream callers, not a false theorem in this PR. Keep the
  explicit WellScoped hypothesis and negative fixture. Before exposing a compiler to H8-15b law
  generation or any application, make the safe entry point take a well-scoped system (e.g.
  subtype/structure with proof), or return an explicit validation error; do not silently accept a
  missing field and do not conflate an empty allowed relation with malformed scope. Ideally add
  decidable validation and an iff for success. … A checked wrapper should not impose Nodup or
  reject harmless duplicate/out-of-range allowed rows unless desired as a separate input policy;
  the general admission theorem already handles them."
- H8-15 (#58 record 7342327667), §a, l. 7: "A finite constraint is scope J⊆I (distinct coordinate
  identities) and allowed relation R_J⊆∏_{i∈J} A_i", whose `J ⊆ I` is `LocalConstraint.WellScoped`;
  l. 9, the admitted values; l. 11, the classification. The correction (7343109274) stands as
  `CaseTyped.ConstraintCompiler` records it: H8-15a–c are hand arguments, and none of H8-15d's
  counts is stated or used here.
- `CaseTyped.ConstraintCompiler` (#530): `RecordShape.compile`, `LocalConstraint.WellScoped`,
  `constraintCompiler_admitted_iff`, `constraintCompiler_classification` and
  `Fixtures.fixtureIllScoped`.

**What is not claimed.**
- Any proof in this module: the statements are proved in
  `CaseTyped.ConstraintCompilerCheckedProofs`, and the fixtures in
  `CaseTyped.ConstraintCompilerCalibration`.
- Any policy on the allowed relations: the validation and the checked compiler read the scopes
  only. They impose no `Nodup`, and reject no duplicated row, no row of the wrong length and no
  out-of-range entry; such rows are listed in vain, and exact admission already handles them.
- That an empty allowed relation is an error: it is a valid input, whose family admits nothing
  (`constraintCompiler_emptyRelation`). Malformed scope and an empty relation are different things.
- Anything of H8-15b: no law family, no count and no selector compilation; nothing consumes the
  compiler here.
- A change of `RecordShape.compile`, which stays the unchecked primitive, or of any statement of
  `CaseTyped.ConstraintCompiler`.
- Anything about dependent or higher types, internal type formation, or univalence. A well-scoped
  system is supplied data: two finite lists with a proof about them.

**Choices made here,** where the review leaves something open.
- *Both forms that the review names are given*: the structure with its proof
  (`WellScopedSystem`), and the explicit validation error (`RecordShape.compileChecked`).
  `constraintCompiler_checked_success` links them.
- *The failure is an `Except.error` with a witness*, not a bare `none`: the place of the first
  ill-scoped constraint and a coordinate it reads outside the shape. Only what the statement says
  of the error is claimed: it is a witness, and no earlier constraint is ill-scoped.
- *The validation is a `Bool`* by two `List.all`, with its iff as a statement; no `Decidable`
  instance is declared.
- *The checked compiler returns the family*, the list of cylinders, as `RecordShape.compile` does,
  not the guards and not a structure: a caller that wants the proof takes a `WellScopedSystem`.
- *A system's admitted values* are the values that its compiled guards admit
  (`WellScopedSystem.Admitted`, #520's `GuardAdmitted`), not its satisfying values: that the two
  agree is exact admission, a statement.

**Choice.** No declaration of this module uses `Classical.choice`: the definitions are
computations on lists, and the statements are `Prop`s whose terms use at most `propext` and
`Quot.sound`.

**Ledger** (plan §4). Scope: base. Supplied here: well-scoped systems and the scope error
(L.encoding), the system's sort (S0.sorts), its compiled family, guards, satisfying and admitted
values (S0.pres), the validation and the scope errors (L.encoding), and the checked compiler
(S0.pres). Generated here, each stated here and proved in
`CaseTyped.ConstraintCompilerCheckedProofs` (lean proved), none a target row: the five statements
(G1.rel, given S0.* and L.encoding). Calibration: the two fixtures (G1.rel, given S0.* and
L.encoding), proved in `CaseTyped.ConstraintCompilerCalibration`.

**Imports.** `CaseTyped.ConstraintCompiler`, for the shapes, the constraints, `RecordShape.compile`,
`RecordShape.guards`, `RecordShape.Satisfies`, `LocalConstraint.WellScoped` and the fixtures' data;
through it `CaseTyped.NegativeGuards` (`Cylinder`, `GuardAdmitted`, `guardedBehaviour`). Nothing of
the arrow category: this module does not import `CaseTyped.ArrowCategory`. No proof module and no
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Well-scoped systems -/

/-- **A well-scoped system** (supplied; ledger L.encoding; #58 record 7342327667, H8-15a, l. 7:
"A finite constraint is scope J⊆I (distinct coordinate identities) and allowed relation
R_J⊆∏_{i∈J} A_i"; the review of #530, item 3: "make the safe entry point take a well-scoped system
(e.g. subtype/structure with proof)"): a shape, its constraints, and the proof that every slot of
every constraint reads a coordinate of the shape. The allowed relations are any lists: a system may
list a row twice, a row of the wrong length or an entry that is no allowed value. It is supplied
data, not a type of R_c⁺. -/
structure WellScopedSystem where
  /-- The shape: the fields and their bracketing. -/
  shape : RecordShape
  /-- The constraints, in order. -/
  constraints : List LocalConstraint
  /-- Every constraint reads coordinates of the shape only. -/
  wellScoped : ∀ c ∈ constraints, c.WellScoped shape

namespace WellScopedSystem

/-- **The sort of a well-scoped system** (supplied; ledger S0.sorts): its shape's, an inhabited
generated sort, whatever the constraints. -/
def sort (A : WellScopedSystem) : CaseSort genSignature.Base := A.shape.sort

/-- **The compiled family of a well-scoped system** (supplied; ledger S0.pres; the review of #530,
item 3, "the safe entry point"): `RecordShape.compile` at its shape and constraints. This entry
point takes the proof with its input, so it has no ill-scoped input to accept. -/
def compile (A : WellScopedSystem) : List Cylinder := A.shape.compile A.constraints

/-- **The compiled guards of a well-scoped system** (supplied; ledger S0.pres):
`RecordShape.guards` at its shape and constraints. -/
def guards (A : WellScopedSystem) : GuardFamily genSignature := A.shape.guards A.constraints

/-- **A value satisfies a well-scoped system** (supplied; ledger S0.pres; H8-15a, l. 9):
`RecordShape.Satisfies` at its shape and constraints. -/
def Satisfies (A : WellScopedSystem) (v : Term signature) : Prop :=
  A.shape.Satisfies A.constraints v

/-- **An admitted value of a well-scoped system** (supplied; ledger S0.pres; H8-15a, l. 9): a
closed value of its sort that no compiled guard covers, #520's `GuardAdmitted` at the compiled
guards. Exact admission identifies the admitted values with the satisfying ones
(`constraintCompiler_checked_admitted`). -/
def Admitted (A : WellScopedSystem) (v : Term signature) : Prop :=
  GuardAdmitted A.sort A.guards v

end WellScopedSystem

/-! ## The validation, and the checked compiler -/

namespace RecordShape

/-- **The validation of a system** (supplied; ledger L.encoding; the review of #530, item 3:
"Ideally add decidable validation and an iff for success"): `true` when every slot of every
constraint reads a coordinate of the shape (`constraintCompiler_validate_iff`). It reads the scopes
only: the allowed relations are not inspected. -/
def validate (S : RecordShape) (cs : List LocalConstraint) : Bool :=
  cs.all fun c => c.scope.all fun i => decide (i < S.arity)

/-- **A scope error** (supplied; ledger L.encoding; the review of #530, item 3: "return an
explicit validation error; do not silently accept a missing field"): why the checked compiler
rejects an input. -/
structure ScopeError where
  /-- The place, in the list, of a constraint that is not well-scoped: the first. -/
  constraint : Nat
  /-- A coordinate that this constraint reads and the shape does not have. -/
  coordinate : Nat

/-- **The first scope error, the constraints numbered from `n`** (supplied; ledger L.encoding):
the first constraint with a slot that reads no coordinate of the shape, with the first such
coordinate; none when every constraint is well-scoped. -/
def scopeErrorFrom (S : RecordShape) : List LocalConstraint → Nat → Option ScopeError
  | [], _ => none
  | c :: cs, n =>
      match c.scope.find? fun i => decide (S.arity ≤ i) with
      | some i => some ⟨n, i⟩
      | none => scopeErrorFrom S cs (n + 1)

/-- **The first scope error of a system** (supplied; ledger L.encoding): the constraints numbered
from `0`. -/
def firstScopeError (S : RecordShape) (cs : List LocalConstraint) : Option ScopeError :=
  S.scopeErrorFrom cs 0

/-- **The checked compiler** (supplied; ledger S0.pres; the review of #530, item 3: "make the safe
entry point take a well-scoped system …, or return an explicit validation error; do not silently
accept a missing field and do not conflate an empty allowed relation with malformed scope"):
`RecordShape.compile`'s family when no constraint has a scope error, and the first scope error
otherwise. It never returns a family for an ill-scoped input, and it rejects nothing else
(`constraintCompiler_checked_success`, `constraintCompiler_checked_failure`). -/
def compileChecked (S : RecordShape) (cs : List LocalConstraint) :
    Except ScopeError (List Cylinder) :=
  match S.firstScopeError cs with
  | some e => .error e
  | none => .ok (S.compile cs)

end RecordShape

/-! ## The statements -/

/-- **1. The validation decides well-scopedness** (generated, proved in
`CaseTyped.ConstraintCompilerCheckedProofs`: `constraintCompiler_validate_iff_holds`; ledger G1.rel,
given S0.* and L.encoding; the review of #530, item 3, "decidable validation and an iff"): the
validation of a shape and a list of constraints is `true` iff every constraint is well-scoped. So
well-scopedness of a system is decided by a computation on its scopes. -/
def constraintCompiler_validate_iff : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint),
    S.validate cs = true ↔ ∀ c ∈ cs, c.WellScoped S

/-- **2. The checked compiler succeeds iff the input is valid** (generated, proved in
`CaseTyped.ConstraintCompilerCheckedProofs`: `constraintCompiler_checked_success_holds`; ledger
G1.rel, given S0.* and L.encoding; the review of #530, item 3, "an iff for success"): for every
shape and every list of constraints,
- the checked compiler returns a family `F` iff the validation is `true` and `F` is exactly
  `RecordShape.compile`'s family;
- it succeeds iff every constraint is well-scoped;
- and on the shape and constraints of a well-scoped system it returns the system's compiled
  family, `WellScopedSystem.compile`.

So a success is a well-scoped system's compiled family, and nothing else. -/
def constraintCompiler_checked_success : Prop :=
  (∀ (S : RecordShape) (cs : List LocalConstraint),
    (∀ F : List Cylinder, S.compileChecked cs = .ok F ↔
      S.validate cs = true ∧ F = S.compile cs) ∧
    ((∃ F : List Cylinder, S.compileChecked cs = .ok F) ↔ ∀ c ∈ cs, c.WellScoped S)) ∧
  ∀ A : WellScopedSystem, A.shape.compileChecked A.constraints = .ok A.compile

/-- **3. The checked compiler rejects only ill-scoped input, with a witness** (generated, proved in
`CaseTyped.ConstraintCompilerCheckedProofs`: `constraintCompiler_checked_failure_holds`; ledger
G1.rel, given S0.* and L.encoding; the review of #530, item 3: "return an explicit validation
error; do not silently accept a missing field and do not conflate an empty allowed relation with
malformed scope"): for every shape and every list of constraints,
- the checked compiler returns an error iff the validation is `false`;
- and an error names a constraint of the list, by its place, and a coordinate in that constraint's
  scope that the shape does not have, every constraint before it being well-scoped.

The allowed relations do not enter: an empty relation, a duplicated row, a row of the wrong length
and an out-of-range entry are accepted (`Fixtures.fixtureCheckedAccepts`). -/
def constraintCompiler_checked_failure : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint),
    ((∃ e : RecordShape.ScopeError, S.compileChecked cs = .error e) ↔ S.validate cs = false) ∧
    ∀ e : RecordShape.ScopeError, S.compileChecked cs = .error e →
      (∃ c, cs[e.constraint]? = some c ∧ e.coordinate ∈ c.scope ∧ S.arity ≤ e.coordinate) ∧
      ∀ n, n < e.constraint → ∀ c, cs[n]? = some c → c.WellScoped S

/-- **4. On success, exact admission** (generated, proved in
`CaseTyped.ConstraintCompilerCheckedProofs`: `constraintCompiler_checked_admitted_holds`; ledger
G1.rel, given S0.* and L.encoding; #58 record 7342327667, H8-15a, l. 9: "for typed t, B(point t) iff
all closed instances satisfy every constraint and contain no reserve"; the review of #530, item 3):
when the checked compiler returns a family `F`,
- a closed value is admitted by `F`'s guards iff it satisfies the system;
- and the value of a record satisfies the system iff the record has an allowed value at every
  coordinate and every constraint holds of it;

with no side hypothesis left to the caller: this is `constraintCompiler_admitted_iff`, its
hypothesis discharged by the success. And the admitted values of a well-scoped system are its
satisfying values. About the supplied family and instance sets only; the pole enters with
`constraintCompiler_checked_classification`. -/
def constraintCompiler_checked_admitted : Prop :=
  (∀ (S : RecordShape) (cs : List LocalConstraint) (F : List Cylinder),
    S.compileChecked cs = .ok F →
      (∀ v, GuardAdmitted S.sort (F.map Cylinder.guard) v ↔ S.Satisfies cs v) ∧
      ∀ a : Nat → Nat, S.Satisfies cs (S.value a) ↔
        (∀ i, i < S.arity → a i < S.size i) ∧ ∀ c ∈ cs, c.Holds a) ∧
  ∀ (A : WellScopedSystem) (v : Term signature), A.Admitted v ↔ A.Satisfies v

/-- **5. On success, the classification of #530** (generated, proved in
`CaseTyped.ConstraintCompilerCheckedProofs`: `constraintCompiler_checked_classification_holds`;
ledger G1.rel, given S0.* and L.encoding; #58 record 7342327667, H8-15a, ll. 9 and 11; the review of
#530, item 4): when the checked compiler returns a family `F`, at every site,
- the closed point `[−o(v)]` of every satisfying value is a member of the behaviour guarded by
  `F`'s guards;
- every member, raw ones included, is `≃_c` to the closed point of a satisfying value;
- the closed points of two satisfying values are `≃_c` iff the values are equal;
- the behaviour is the biorthogonal of the closed points of the satisfying values;
- and it has a member iff the system is satisfiable.

These are the five clauses of `constraintCompiler_classification`, of the returned family, with no
hypothesis on the constraints left to the caller. *What the pole gives is #520's*, read by #530 at
the compiled family; nothing about the pole is added here. -/
def constraintCompiler_checked_classification : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint) (F : List Cylinder),
    S.compileChecked cs = .ok F → ∀ o : StableSite,
      (∀ v, S.Satisfies cs v →
        guardedBehaviour S.sort o (F.map Cylinder.guard) (point o v)) ∧
      (∀ Φ, guardedBehaviour S.sort o (F.map Cylinder.guard) Φ →
        ∃ v, S.Satisfies cs v ∧ EquivC (Location.single o S.sort) Φ (point o v)) ∧
      (∀ v v', S.Satisfies cs v → S.Satisfies cs v' →
        (EquivC (Location.single o S.sort) (point o v) (point o v') ↔ v = v')) ∧
      (∀ Φ, guardedBehaviour S.sort o (F.map Cylinder.guard) Φ ↔
        membersOf (Location.single o S.sort) (testsOf (Location.single o S.sort)
          (pointsOf o fun (_ : SortCtx genSignature) v => S.Satisfies cs v)) Φ) ∧
      ((∃ Φ, guardedBehaviour S.sort o (F.map Cylinder.guard) Φ) ↔ ∃ v, S.Satisfies cs v)

/-! ## The fixtures -/

namespace Fixtures

/-- **The checked compiler accepts every relation on a well-scoped scope** (calibration, proved in
`CaseTyped.ConstraintCompilerCalibration`: `Fixtures.fixtureCheckedAccepts_holds`; ledger G1.rel,
given S0.* and L.encoding; the review of #530, item 3: "do not conflate an empty allowed relation
with malformed scope … A checked wrapper should not impose Nodup or reject harmless
duplicate/out-of-range allowed rows"): on the one field `D`, whose allowed values are `0` and `1`,
the checked compiler succeeds on a constraint on the coordinate `0` whose relation
- lists nothing: the family is `[(j), (0), (1)]`, which admits nothing;
- lists `0`: the family is `[(j), (1)]`;
- lists `0` twice, a duplicated row: `[(j), (1)]`;
- lists `0` and the empty row, a row too short: `[(j), (1)]`;
- lists `0` and `(0, 0)`, a row too long: `[(j), (1)]`;
- lists `0` and `2`, an entry that is no allowed value: `[(j), (1)]`;

each *as lists*. And `[(j), (1)]` admits exactly the value `0`. So an irregular row is listed in
vain: the family is that of the relation without it. -/
def fixtureCheckedAccepts : Prop :=
  c2FibreRecord.compileChecked [⟨[0], []⟩] =
    .ok [c2FibreReserve, .fixed c2Field c2Zero, .fixed c2Field c2One] ∧
  c2FibreRecord.compileChecked [zeroOnly] = .ok [c2FibreReserve, .fixed c2Field c2One] ∧
  c2FibreRecord.compileChecked [⟨[0], [[0], [0]]⟩] =
    .ok [c2FibreReserve, .fixed c2Field c2One] ∧
  c2FibreRecord.compileChecked [⟨[0], [[0], []]⟩] =
    .ok [c2FibreReserve, .fixed c2Field c2One] ∧
  c2FibreRecord.compileChecked [⟨[0], [[0], [0, 0]]⟩] =
    .ok [c2FibreReserve, .fixed c2Field c2One] ∧
  c2FibreRecord.compileChecked [⟨[0], [[0], [2]]⟩] =
    .ok [c2FibreReserve, .fixed c2Field c2One] ∧
  ∀ v, GuardAdmitted c2Field
    ([c2FibreReserve, Cylinder.fixed c2Field c2One].map Cylinder.guard) v ↔ v = c2Zero

/-- **The checked compiler rejects `fixtureIllScoped`'s input** (calibration, proved in
`CaseTyped.ConstraintCompilerCalibration`: `Fixtures.fixtureCheckedRejects_holds`; ledger G1.rel,
given S0.* and L.encoding; the review of #530, item 3: "malformed scope fails open … do not
silently accept a missing field"): on the one field `D`, the constraint whose scope reads the
coordinate `1`, which the shape does not have,
- does not pass the validation;
- is rejected by the checked compiler, with the error that names the constraint at the place `0`
  and the coordinate `1`;
- while the unchecked primitive compiles it to the reserve cylinder alone, *as lists*, as
  `fixtureIllScoped` records.

And an ill-scoped constraint that follows a well-scoped one is found at its place: the error names
the place `1` and the coordinate `3`. -/
def fixtureCheckedRejects : Prop :=
  c2FibreRecord.validate [⟨[1], []⟩] = false ∧
  c2FibreRecord.compileChecked [⟨[1], []⟩] = .error ⟨0, 1⟩ ∧
  c2FibreRecord.compile [⟨[1], []⟩] = [c2FibreReserve] ∧
  c2FibreRecord.compileChecked [zeroOnly, ⟨[0, 3], [[0, 0]]⟩] = .error ⟨1, 3⟩

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
