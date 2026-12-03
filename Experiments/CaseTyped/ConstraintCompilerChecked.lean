import Experiments.CaseTyped.ConstraintCompiler
import Experiments.CaseTyped.ConstraintCompilerProofs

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
in `CaseTyped.ConstraintCompilerCalibration`. No statement is proved in this module, and no existing
statement changes.

**Since the review of #535** (review 6166690965, items 1 and 5), two more ways into the well-scoped
systems are specified here, statement first: *the checked constructor*, from a shape and a list of
constraints to a well-scoped system or the checked compiler's scope error, and *the validated
pullback* of a well-scoped system along a map of records. Their four statements, 6 to 9 below, and
their fixture were stated here before any proof, and are since **proved**:
`CaseTyped.ConstraintCompilerCheckedProofs` and `CaseTyped.ConstraintCompilerCalibration`. Of
proofs, this module now holds what these two definitions need, and no other: each returns a
structure with a proof field, read off the validation for the one and off #530's
`LocalConstraint.pull_wellScoped` for the other.

**Why it is needed.** `RecordShape.compile` does not validate scopes. A constraint that reads a
coordinate the shape lacks compiles to no cylinder, whatever its relation, so the compiled family
admits values that do not satisfy the system (`Fixtures.fixtureIllScoped`): the unchecked compiler
fails open. Exact admission and the classification take `LocalConstraint.WellScoped` as a
hypothesis; here that hypothesis is carried by the input, or decided.

**Two things are kept apart,** as in `CaseTyped.ConstraintCompiler`.
- *What is supplied*, by this module: well-scoped systems, the validation, the scope error, the
  checked compiler, the checked constructor and the validated pullback. They are functions on
  finite lists and a structure with a proof, supplied rows of the ledger.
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
- *The checked constructor* (`RecordShape.systemChecked`; the review of #535, item 1): the first
  scope error when there is one, as the checked compiler; and otherwise `Except.ok` of the
  well-scoped system with exactly this shape and these constraints, its proof read off the
  validation. It reads the scopes only.
- *The validated pullback* (`WellScopedSystem.pullback`; the review of #535, item 5): for a
  well-scoped system `B` and a map of records `ρ` from a shape `S` to `B`'s shape
  (`RecordShape.ReadsFrom`), the well-scoped system on `S` whose constraints are `B`'s pulled back
  along `ρ` (`LocalConstraint.pull`); well-scoped by #530's `LocalConstraint.pull_wellScoped`.

**What it states.** Each is a `Prop`; none is proved here. All nine are proved, each by its
`_holds` theorem, in `CaseTyped.ConstraintCompilerCheckedProofs`: the five of the review of #530,
and the four of the review of #535, 6 to 9.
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
6. `constraintCompiler_checkedSystem`: the checked constructor returns a system iff the validation
   is `true`; the system has the input's shape and constraints, literally; its errors are the
   checked compiler's; on success the checked compiler returns the system's compiled family; and
   on a well-scoped system's own shape and constraints it returns that system.
7. `constraintCompiler_pullback`: the validated pullback is a system on the map's source shape,
   with the pulled-back constraints, and it admits exactly the preimage: *the same admitted
   values, along the map*, as `constraintCompiler_substitution` says of shapes and lists.
8. `constraintCompiler_pullback_comp`: pulling back along two maps is pulling back along their
   composite (`composeSources`), *an equality of well-scoped systems*, as
   `constraintCompiler_substitution_comp` is an equality of constraints.
9. `constraintCompiler_pullback_identity`: along the identity map of records the pullback has the
   same compiled family, as lists, and *the same admitted values*; it is the system when every
   row has its scope's length; and the identity is a strict unit on pulled-back systems. That the
   pullback along the identity is the system is not claimed, and is false.

**The fixtures,** in `Fixtures`, each a `Prop`, proved in
`CaseTyped.ConstraintCompilerCalibration`:
- `fixtureCheckedAccepts`: on one field with two allowed values, the checked compiler accepts an
  empty allowed relation, a duplicated allowed row, a row too short, a row too long and an
  out-of-range entry, with the family that each compiles to, *as lists*. The last four compile to
  the family of the relation without the irregular row.
- `fixtureCheckedRejects`: the input of `fixtureIllScoped` is rejected, with its error, while the
  unchecked primitive compiles it; and an ill-scoped constraint after a well-scoped one is found at
  its place.
- `fixtureCheckedSystem` (the review of #535, items 1 and 5): the checked constructor returns a
  system on each of `fixtureCheckedAccepts`' six relations, and `fixtureCheckedRejects`' two
  errors on its two inputs; and the system that it returns on a relation with a row too long is
  changed by the pullback along the identity map of records, which drops that row, though its
  compiled family is the same.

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
- The review of #535 (review 6166690965), item 1: "A future ergonomic addition is a checked
  constructor returning WellScopedSystem (or a dependent validated compilation result), so callers
  with raw input need not perform a second proof/validation step to enter the restricted category.
  Do not impose extra row-validity policy on this API"; and "Accept validation of scopes only;
  malformed-length rows are semantically impossible, duplicates harmless, and out-of-range rows
  irrelevant on allowed records."
- The review of #535, item 5: "For a strictly unital pullback action on constraints, use
  well-length normalized data or semantic equivalence rather than silently claiming identity on raw
  malformed lists. A validated pullback returning WellScopedSystem is a useful next interface; #530
  already provides the necessary well-scopedness and admission theorems"; and "distinguish
  syntactic maps from their action on allowed records".
- H8-15 (#58 record 7342327667), §c, l. 31: "pulls back … by coordinate reindexing … This proves
  exact preimage at the level of closed codes and hence rigid behaviours, not equality of raw guard
  lists, and gives strict composition of restrictions on record values."
- #530's and #535's theorems that the pullback's statements read on systems:
  `constraintCompiler_substitution`, `constraintCompiler_substitution_comp`,
  `constraintCompiler_recordMaps_identity` and `constraintCompiler_recordMaps_comp`, with
  `LocalConstraint.pull_wellScoped`, which the pullback's definition uses.

**What is not claimed.**
- Any proof of a statement in this module: the statements are proved in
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
- That the pullback along the identity map of records is the system: it is not, as an equality of
  lists of constraints, when a relation lists a row of a length other than its scope's
  (`Fixtures.fixtureCheckedSystem`). What `constraintCompiler_pullback_identity` states of every
  system is the same compiled family and the same admitted values.
- A structure, or a category, of typed record maps; a function from the admitted values of a
  pullback to those of the system; or a checked pullback that decides `RecordShape.ReadsFrom` and
  returns an error: the pullback takes the map's hypothesis as an argument.
- An equality of compiled families under a pullback along a map other than the identity: the two
  families stand at different sorts (H8-15c, l. 31: "not equality of raw guard lists").
- Anything about arrows, or about the restricted category: a pullback is a system, and no arrow
  between the two systems is defined here.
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
- *The checked constructor branches as the checked compiler does*, on the first scope error, so
  that its error is that one by definition; and with none it reads the proof off the validation,
  by two `List.all`. That the validation is then `true` is a theorem of
  `CaseTyped.ConstraintCompilerCheckedProofs`, which a definition of this module cannot use. So the
  definition has a last case, which does not occur and returns an error, never a system;
  `constraintCompiler_checkedSystem` states what the constructor returns, with no reference to
  that case.
- *The validated pullback takes the map's hypothesis as an argument*, `B.shape.ReadsFrom S ρ`, in
  `RecordShape.ReadsFrom`'s orientation: the system is on the map's target, and its pullback on
  the map's source. No validation is run, and none is needed.
- *The identity is stated at three levels*: the same compiled family and admitted values, for every
  system; the system itself, for rows of the scopes' lengths; and a strict unit on pulled-back
  systems, whose rows have those lengths.
- *The composite map's hypothesis is asserted, not asked*: `constraintCompiler_pullback_comp`
  states that the composite is a map of records, by an existential over the proof, as
  `constraintCompiler_restricted_composition` does for the composite's preservation.

**Choice.** No declaration of this module uses `Classical.choice`: the definitions are
computations on lists, and the statements are `Prop`s whose terms use at most `propext` and
`Quot.sound`.

**Ledger** (plan §4). Scope: base. Supplied here: well-scoped systems and the scope error
(L.encoding), the system's sort (S0.sorts), its compiled family, guards, satisfying and admitted
values (S0.pres), the validation and the scope errors (L.encoding), the checked compiler
(S0.pres), and the checked constructor and the validated pullback (L.encoding). Generated here,
each stated here and proved in `CaseTyped.ConstraintCompilerCheckedProofs` (lean proved), none a
target row: the five statements of the review of #530 and the four of the review of #535 (G1.rel,
given S0.* and L.encoding). Calibration: the three fixtures (G1.rel, given S0.* and L.encoding),
proved in `CaseTyped.ConstraintCompilerCalibration`.

**Imports.** `CaseTyped.ConstraintCompiler`, for the shapes, the constraints, `RecordShape.compile`,
`RecordShape.guards`, `RecordShape.Satisfies`, `LocalConstraint.WellScoped` and the fixtures' data;
through it `CaseTyped.NegativeGuards` (`Cylinder`, `GuardAdmitted`, `guardedBehaviour`).
`CaseTyped.ConstraintCompilerProofs`, since the review of #535, for one lemma,
`LocalConstraint.pull_wellScoped`: the validated pullback is a well-scoped system by a theorem of
#530, which its definition needs. Nothing of the arrow category: this module does not import
`CaseTyped.ArrowCategory`. No calibration module, and not this module's own proofs.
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

/-! ## The checked constructor, and the validated pullback (the review of #535, items 1 and 5)

Two ways into the well-scoped systems that leave no proof to the caller: from a shape and a list
of constraints, by the validation; and from a well-scoped system, along a map of records. Both are
supplied: functions on finite lists, with a proof about the scopes. -/

namespace RecordShape

/-- **The checked constructor** (supplied; ledger L.encoding; the review of #535, review
6166690965, item 1: "A future ergonomic addition is a checked constructor returning
WellScopedSystem (or a dependent validated compilation result), so callers with raw input need
not perform a second proof/validation step to enter the restricted category. Do not impose extra
row-validity policy on this API"): from a shape and a list of constraints,
- the first scope error, when there is one: the error that `RecordShape.compileChecked` returns;
- and otherwise the well-scoped system with exactly this shape and these constraints, its proof
  read off the validation.

*It validates scopes only*, as the checked compiler does: the allowed relations are not read, so a
duplicated row, a row of the wrong length and an out-of-range entry are accepted.

The last case, no scope error and a validation that is not `true`, does not occur: the two
computations agree (`constraintCompiler_validate_iff`, `constraintCompiler_checked_success`). The
definition cannot use those theorems, which are proved from this module's definitions, so it has a
value there too: an error, at the place after the last constraint, never a system.
`constraintCompiler_checkedSystem` states that it succeeds iff the validation is `true`, and that
its errors are the checked compiler's. -/
def systemChecked (S : RecordShape) (cs : List LocalConstraint) :
    Except ScopeError WellScopedSystem :=
  match S.firstScopeError cs with
  | some e => .error e
  | none =>
      if h : S.validate cs = true then
        .ok ⟨S, cs, fun c hc i hi =>
          of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h c hc) i hi)⟩
      else .error ⟨cs.length, S.arity⟩

end RecordShape

/-- **The validated pullback of a well-scoped system along a map of records** (supplied; ledger
L.encoding; the review of #535, item 5: "A validated pullback returning WellScopedSystem is a
useful next interface; #530 already provides the necessary well-scopedness and admission
theorems"; #58 record 7342327667, H8-15c, l. 31: "pulls back … by coordinate reindexing"): for a
well-scoped system `B`, a shape `S` and a map of records `ρ` from `S` to `B`'s shape, the
well-scoped system on `S` whose constraints are `B`'s, each pulled back along `ρ`
(`LocalConstraint.pull`), in order. They are well-scoped on `S` by #530's
`LocalConstraint.pull_wellScoped`, so no validation is run and no proof is left to the caller.

*The orientation* is `RecordShape.ReadsFrom`'s: `B.shape.ReadsFrom S ρ` says that each coordinate
of `B`'s shape reads a coordinate of `S` with at most as many allowed values, or holds an allowed
constant. Records go forward, from `S` to `B`'s shape, read through `ρ` (`readThrough`); systems
come back, from `B` to a system on `S`. Its admitted values are the preimage of `B`'s
(`constraintCompiler_pullback`). -/
def WellScopedSystem.pullback (B : WellScopedSystem) (S : RecordShape) (ρ : Nat → FieldSource)
    (hρ : B.shape.ReadsFrom S ρ) : WellScopedSystem where
  shape := S
  constraints := B.constraints.map (LocalConstraint.pull ρ)
  wellScoped := fun _ hc =>
    let ⟨d, hd, hdc⟩ := List.mem_map.mp hc
    hdc ▸ LocalConstraint.pull_wellScoped hρ (B.wellScoped d hd)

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

/-! ## The statements: the checked constructor, and the validated pullback -/

/-- **6. The checked constructor** (generated, proved in
`CaseTyped.ConstraintCompilerCheckedProofs`: `constraintCompiler_checkedSystem_holds`; ledger
G1.rel, given S0.* and L.encoding; the review of #535, item 1: "a checked constructor returning
WellScopedSystem … Do not impose extra row-validity policy on this API"): for every shape and every
list of constraints,
- the checked constructor returns a system iff the validation is `true`;
- a system that it returns has this shape and these constraints, *literally*: an equality of
  shapes and an equality of lists of constraints, rows included;
- it returns an error iff the checked compiler returns that error: its errors are
  `RecordShape.compileChecked`'s, the first scope error;
- and when it returns a system, the checked compiler returns that system's compiled family, *as
  lists*;

and on the shape and constraints of a well-scoped system it returns that system. So every
well-scoped system is one that it returns, whatever its allowed relations list: it validates
scopes only, and what it accepts is what the checked compiler accepts
(`Fixtures.fixtureCheckedAccepts`, `Fixtures.fixtureCheckedSystem`). About supplied lists only: no
value, no test and no pole. -/
def constraintCompiler_checkedSystem : Prop :=
  (∀ (S : RecordShape) (cs : List LocalConstraint),
    ((∃ A : WellScopedSystem, S.systemChecked cs = .ok A) ↔ S.validate cs = true) ∧
    (∀ A : WellScopedSystem, S.systemChecked cs = .ok A → A.shape = S ∧ A.constraints = cs) ∧
    (∀ e : RecordShape.ScopeError,
      S.systemChecked cs = .error e ↔ S.compileChecked cs = .error e) ∧
    ∀ A : WellScopedSystem, S.systemChecked cs = .ok A → S.compileChecked cs = .ok A.compile) ∧
  ∀ A : WellScopedSystem, A.shape.systemChecked A.constraints = .ok A

/-- **7. The validated pullback admits exactly the preimage** (generated, proved in
`CaseTyped.ConstraintCompilerCheckedProofs`: `constraintCompiler_pullback_holds`; ledger G1.rel,
given S0.* and L.encoding; the review of #535, item 5; #58 record 7342327667, H8-15c, l. 31: "This
proves exact preimage at the level of closed codes"): for a well-scoped system `B` and a map of
records `ρ` from a shape `S` to `B`'s shape,
- the pullback is a system on `S`, and its constraints are `B`'s pulled back along `ρ`, in order:
  *an equality of shapes and an equality of lists of constraints*, by definition;
- *the same admitted values, along `ρ`*: the value of a record of `S` is admitted by the pullback
  iff the record has an allowed value at every coordinate and the value of the record read
  through `ρ` is admitted by `B`;
- and so the admitted values of the pullback are exactly the values of the records, with allowed
  values, whose image through `ρ` is admitted by `B`.

This is `constraintCompiler_substitution`, read on well-scoped systems: its two hypotheses are the
map's and the system's own, and nothing is left to the caller. *The equality level* is the admitted
values. The two compiled families stand at different sorts, and are not compared; and the
pullback's family is not the list of `B`'s cylinders pulled back, since aliasing discards the
tuples that disagree where `ρ` identifies two coordinates. No value of the one system is sent to a
value of the other by a function here: the map of records is kept apart from its action on the
admitted values. -/
def constraintCompiler_pullback : Prop :=
  ∀ (B : WellScopedSystem) (S : RecordShape) (ρ : Nat → FieldSource)
    (hρ : B.shape.ReadsFrom S ρ),
    (B.pullback S ρ hρ).shape = S ∧
    (B.pullback S ρ hρ).constraints = B.constraints.map (LocalConstraint.pull ρ) ∧
    (∀ a : Nat → Nat, (B.pullback S ρ hρ).Admitted (S.value a) ↔
      (∀ i, i < S.arity → a i < S.size i) ∧ B.Admitted (B.shape.value (readThrough ρ a))) ∧
    ∀ v : Term signature, (B.pullback S ρ hρ).Admitted v ↔
      ∃ a : Nat → Nat, v = S.value a ∧ (∀ i, i < S.arity → a i < S.size i) ∧
        B.Admitted (B.shape.value (readThrough ρ a))

/-- **8. The validated pullback respects the composition of maps** (generated, proved in
`CaseTyped.ConstraintCompilerCheckedProofs`: `constraintCompiler_pullback_comp_holds`; ledger
G1.rel, given S0.* and L.encoding; the review of #535, item 5; H8-15c, l. 31: "gives strict
composition of restrictions on record values"): for a well-scoped system `C`, a map of records `ρ`
from `T` to `C`'s shape and a map of records `ρ'` from `S` to `T`, their composite
`composeSources ρ ρ'` is a map of records from `S` to `C`'s shape, and pulling `C` back along `ρ`
and then along `ρ'` is pulling it back along the composite: *an equality of well-scoped systems*,
that is, the same shape and the same list of constraints, scope by scope and row by row.

This is `constraintCompiler_substitution_comp`, an equality of constraints, read on well-scoped
systems, with `RecordShape.ReadsFrom.comp` for the composite map. It is strict: pulling back in
two steps loses and reorders no row that the one pull-back along the composite keeps. Either can
drop rows, those that an aliasing makes inconsistent and those of the wrong length: that every
row of `C` survives is not claimed. -/
def constraintCompiler_pullback_comp : Prop :=
  ∀ (C : WellScopedSystem) (T S : RecordShape) (ρ ρ' : Nat → FieldSource)
    (hρ : C.shape.ReadsFrom T ρ) (hρ' : T.ReadsFrom S ρ'),
    ∃ h : C.shape.ReadsFrom S (composeSources ρ ρ'),
      (C.pullback T ρ hρ).pullback S ρ' hρ' = C.pullback S (composeSources ρ ρ') h

/-- **9. The validated pullback along the identity map** (generated, proved in
`CaseTyped.ConstraintCompilerCheckedProofs`: `constraintCompiler_pullback_identity_holds`; ledger
G1.rel, given S0.* and L.encoding; the review of #535, item 5: "For a strictly unital pullback
action on constraints, use well-length normalized data or semantic equivalence rather than silently
claiming identity on raw malformed lists"): for a well-scoped system `B`, pulled back along the
identity map of records `FieldSource.coord` to its own shape,
- the pullback has *the same compiled family, as lists*, and so *the same admitted values*: this
  holds of every system, whatever its rows;
- when every row of every relation has its scope's length, the pullback is the system: *an
  equality of well-scoped systems*;
- and the identity is a strict unit on pulled-back systems: pulling a pullback back along the
  identity, or pulling the identity's pullback back along a map, is the pullback along the map,
  *equalities of well-scoped systems*.

*It is not claimed that the pullback along the identity is the system.* That is false as an
equality of lists of constraints: `LocalConstraint.pull` drops the rows of a length other than the
scope's (`LocalConstraint.pull_identity`), so a system with such a row is changed
(`Fixtures.fixtureCheckedSystem`; `Fixtures.fixtureRowLengths` for one constraint). What holds of
every system is the first clause, the same admitted values; the equality needs the rows' lengths,
which pulled-back constraints have. -/
def constraintCompiler_pullback_identity : Prop :=
  ∀ (B : WellScopedSystem) (h : B.shape.ReadsFrom B.shape FieldSource.coord),
    (B.pullback B.shape FieldSource.coord h).compile = B.compile ∧
    (∀ v : Term signature, (B.pullback B.shape FieldSource.coord h).Admitted v ↔ B.Admitted v) ∧
    ((∀ c ∈ B.constraints, ∀ t ∈ c.allowed, t.length = c.scope.length) →
      B.pullback B.shape FieldSource.coord h = B) ∧
    ∀ (S : RecordShape) (ρ : Nat → FieldSource) (hρ : B.shape.ReadsFrom S ρ)
        (h' : S.ReadsFrom S FieldSource.coord),
      (B.pullback S ρ hρ).pullback S FieldSource.coord h' = B.pullback S ρ hρ ∧
      (B.pullback B.shape FieldSource.coord h).pullback S ρ hρ = B.pullback S ρ hρ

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

/-- **The checked constructor on one field, and the identity pullback of a system with a row too
long** (calibration, proved in `CaseTyped.ConstraintCompilerCalibration`:
`Fixtures.fixtureCheckedSystem_holds`; ledger G1.rel, given S0.* and L.encoding; the review of
#535, item 1: "Do not impose extra row-validity policy on this API"; item 5: "rather than silently
claiming identity on raw malformed lists"): on the one field `D`,
- the checked constructor returns a system, with this shape and these constraints, for each of the
  six relations of `fixtureCheckedAccepts`: an empty relation, the row `0`, a duplicated row, a
  row too short, a row too long and an out-of-range entry;
- it rejects `fixtureIllScoped`'s input, and an ill-scoped constraint after a well-scoped one,
  with the errors of `fixtureCheckedRejects`: *equalities of errors*, under `Except.error`;
- and for the system that it returns on the relation with a row too long, `0` and `(0, 0)`, the
  pullback along the identity map of records has the one constraint `x = 0`, *an equality of
  lists of constraints*; so it is not that system, though it has the same compiled family, *as
  lists*.

So `constraintCompiler_pullback_identity` cannot be an equality of systems. -/
def fixtureCheckedSystem : Prop :=
  (∀ cs ∈ [[(⟨[0], []⟩ : LocalConstraint)], [zeroOnly], [⟨[0], [[0], [0]]⟩], [⟨[0], [[0], []]⟩],
      [⟨[0], [[0], [0, 0]]⟩], [⟨[0], [[0], [2]]⟩]],
    ∃ A : WellScopedSystem, c2FibreRecord.systemChecked cs = .ok A ∧
      A.shape = c2FibreRecord ∧ A.constraints = cs) ∧
  c2FibreRecord.systemChecked [⟨[1], []⟩] = .error ⟨0, 1⟩ ∧
  c2FibreRecord.systemChecked [zeroOnly, ⟨[0, 3], [[0, 0]]⟩] = .error ⟨1, 3⟩ ∧
  ∀ A : WellScopedSystem, c2FibreRecord.systemChecked [⟨[0], [[0], [0, 0]]⟩] = .ok A →
    ∀ h : A.shape.ReadsFrom A.shape FieldSource.coord,
      (A.pullback A.shape FieldSource.coord h).constraints = [zeroOnly] ∧
      A.pullback A.shape FieldSource.coord h ≠ A ∧
      (A.pullback A.shape FieldSource.coord h).compile = A.compile

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
