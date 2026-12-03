import Experiments.CaseTyped.ConstraintCompilerCategoryProofs
import Experiments.CaseTyped.ConstraintCompilerCheckedProofs
import Experiments.CaseTyped.ConstraintCompilerProofs

/-!
# R_c⁺: the restricted category of well-scoped systems, calibrated at two objects (H8-15c, H8-14d)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of the restricted category of
well-scoped systems (`CaseTyped.ConstraintCompilerCategory`, proved in
`CaseTyped.ConstraintCompilerCategoryProofs`): one fixture, at two systems on one field. It stood
in `CaseTyped.ConstraintCompilerCalibration`, which imported the arrow category for it alone; the
review of #535 gives it a module of its own (review 6166690965, item 8). The fixture, its proof and
its two systems keep their names and their statements, and their rows of the ledger change module
only. No module imports this one, and no Gate 0 definition, base target, existing statement or
checker changes.

**What it proves.**
- *The restricted category at two objects* (`Fixtures.fixtureRestrictedArrows_holds`; the review
  of #530, item 10): on the one field `D`, the system `x = 0` (`Fixtures.zeroSystem`) and a system
  whose one constraint lists nothing (`Fixtures.emptyRelationSystem`).
  - The first admits exactly the value `0`, and the second admits nothing, while its sort has a
    closed value.
  - Two different classes of case-defined arrows `D → D`, the identity class and a class whose
    function is constant at `0`, both keep the admitted values of `x = 0` and are identified on
    them: the restricted equality is strictly coarser than that of the ambient classes.
  - The hom-type from the system that admits nothing to `x = 0` has exactly one element, and the
    one from `x = 0` to the system that admits nothing is empty.
- *The admitted values of `x = 0`* (`Fixtures.zeroSystem_admitted_iff`), a lemma of the fixture:
  exactly the value `0`.

**Source contract.** The #58 records, by comment id, with the lines of the comment body, as in
`CaseTyped.ConstraintCompilerCategory`.
- H8-14 (7341973333), §d, l. 38: "restricted equality is new and generally coarser than ambient
  EquivC".
- H8-15 (7342327667), §c, l. 31: "Empty source allowed, nonempty-to-empty no preserving map. This
  is an external restricted category construction using existing comparison, not a native empty
  CaseArrow".
- The review of #530 (review 6164795280), item 10: "Empty admitted source has unique class;
  nonempty-to-empty no preserving map."
- The review of #535 (review 6166690965), item 4: "Concrete fixture identifies id with constant
  zero on the singleton admitted source while proving they differ at another ambient value. This
  shows the quotient is strictly coarser than ambient equality. No internal zero type, native
  empty arrow or category of raw guarded members is implied"; and item 8: "Yes, separate the
  restricted category fixture from the compiler calibration: a narrow
  ConstraintCompilerCategoryCalibration importing the checked/semantic results it needs, with
  shared fixture DATA in a lower fixture-data owner if necessary; do not make production theory
  import a calibration."

**What is not claimed.** Anything beyond the one fixture, at two supplied systems on one field.
It claims no initial object among the members of a sequent, no internal empty type and no type
formation: the sort of the system that admits nothing is `D`, which has three values, and its
ambient hom-types are inhabited. No native empty arrow, no arrow defined on the admitted values
alone, no compilation of guards to arrows, nothing of H8-15b, and nothing about the table
category. `HMGU` is not used: the fixture composes nothing.

**Choices made here.**
- *The shared fixture data is the specification's*: `c2FibreRecord` and `zeroOnly` are
  `CaseTyped.ConstraintCompiler`'s, which both calibrations import through the proofs. So no
  module of fixture data is added.
- *The admitted values are read off the general theorems*, not off the other calibration, which no
  calibration may import. The fixture's proof read them off `Fixtures.fixtureCheckedAccepts_holds`
  and `Fixtures.fixtureEmptyRelation_holds`; it now reads those of `x = 0` off exact admission on a
  well-scoped system (`WellScopedSystem.admitted_iff`), in `Fixtures.zeroSystem_admitted_iff`, and
  those of the empty relation off `constraintCompiler_emptyRelation`. These two lines are the only
  change to the proof. That `x = 0` admits exactly `0` is thus proved here and, inside
  `Fixtures.fixtureCheckedAccepts_holds`, in `CaseTyped.ConstraintCompilerCalibration`.
- *Well-scopedness is read off the validation*, by `constraintCompiler_validate_iff` and a
  computation, as before.

**Choice.** `Classical.choice` is used by `Fixtures.fixtureRestrictedArrows` and
`Fixtures.fixtureRestrictedArrows_holds`, through #498's `CaseHom`, and the proof uses it through
`constraintCompiler_emptyRelation` as well. `Fixtures.zeroSystem`, `Fixtures.emptyRelationSystem`
and `Fixtures.zeroSystem_admitted_iff` use at most `propext` and `Quot.sound`.

**Ledger** (plan §4). Scope: base. Calibration: the fixture and its proof (G1.comp, given S0.* and
L.encoding; proved) and its two systems (L.encoding; lean target, as the other fixtures' data),
whose rows are those they had in `CaseTyped.ConstraintCompilerCalibration`; and one lemma on the
first system (G1.rel; proved). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ConstraintCompilerCategoryProofs`, for
`WellScopedSystem.restrictedHom_unique_of_empty`, `constraintCompiler_restricted_emptyTarget_holds`
and `WellScopedSystem.keepsAdmitted_id`; through it `CaseTyped.ConstraintCompilerCategory`, for
the restricted category's definitions, and `CaseTyped.ArrowCategory` (`CaseHom.toFun_surjective`,
`CaseHom.toFun_id`). `CaseTyped.ConstraintCompilerCheckedProofs`, for
`constraintCompiler_validate_iff_holds`, `WellScopedSystem.admitted_iff` and
`WellScopedSystem.exists_isValue`. `CaseTyped.ConstraintCompilerProofs`, for
`constraintCompiler_emptyRelation_holds`; through it `CaseTyped.ConstraintCompiler`, for the
fixtures' data, and `CaseTyped.NegativeGuardProofs`, for #520's lemmas on the values of `D`
(`Fixtures.isValue_c2Zero`, `Fixtures.isValue_c2One`, `Fixtures.c2Zero_ne_c2One`). No calibration
module is imported, and no module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace Fixtures

/-! ## The restricted category at two one-field systems (the review of #530, item 10) -/

/-- **The system `x = 0` on one field, as an object** (calibration; ledger L.encoding): the shape
`D` with the constraint `x = 0`, well-scoped by the validation. It admits the one value `0`, of
the three values of `D`. -/
def zeroSystem : WellScopedSystem :=
  ⟨c2FibreRecord, [zeroOnly], (constraintCompiler_validate_iff_holds _ _).mp rfl⟩

/-- **A system with an empty relation, as an object** (calibration; ledger L.encoding): the shape
`D` with the constraint on the coordinate `0` that lists nothing, well-scoped by the validation.
It admits no value, and its sort is `D`, which has three. -/
def emptyRelationSystem : WellScopedSystem :=
  ⟨c2FibreRecord, [⟨[0], []⟩], (constraintCompiler_validate_iff_holds _ _).mp rfl⟩

/-- **The system `x = 0` admits exactly the value `0`** (calibration; ledger G1.rel): its admitted
values are its satisfying values (`WellScopedSystem.admitted_iff`), and a record of the one field
satisfies `x = 0` iff its coordinate is `0`. *The same admitted values* as the one-element list
`[0]`; no list of cylinders is compared. No axiom of choice. -/
theorem zeroSystem_admitted_iff (v : Term signature) : zeroSystem.Admitted v ↔ v = c2Zero := by
  refine (zeroSystem.admitted_iff v).trans ⟨?_, ?_⟩
  · rintro ⟨a, rfl, -, hholds⟩
    have h0 : [a 0] ∈ [[0]] := hholds zeroOnly (List.mem_singleton.mpr rfl)
    have ha0 : a 0 = 0 := (List.cons.inj (List.mem_singleton.mp h0)).1
    show combLeaf 2 (a 0) = c2Zero
    rw [ha0]
    rfl
  · rintro rfl
    refine ⟨fun _ => 0, rfl, fun i hi => ?_, fun c hc => ?_⟩
    · rw [Nat.lt_one_iff.mp hi]
      exact Nat.zero_lt_two
    · rw [List.mem_singleton.mp hc]
      exact List.mem_singleton.mpr rfl

/-- **The restricted category at two objects** (calibration; ledger G1.comp, given S0.* and
L.encoding; #58 record 7341973333, H8-14d, l. 38: "restricted equality is new and generally
coarser than ambient EquivC"; record 7342327667, H8-15c, l. 31: "Empty source allowed,
nonempty-to-empty no preserving map"; the review of #530, item 10): on the one field `D`,
- the system `x = 0` admits exactly the value `0`, and the system with an empty relation admits
  nothing, while its sort has a closed value;
- *the equality is strictly coarser than that of the ambient classes*: two different classes of
  case-defined arrows `D → D` both keep the admitted values of `x = 0` and are identified on
  them;
- the hom-type from the system that admits nothing to `x = 0` has exactly one element;
- and the hom-type from `x = 0` to the system that admits nothing is empty.

The last two instantiate `constraintCompiler_restricted_emptySource` and
`constraintCompiler_restricted_emptyTarget`, whose hypotheses are thus satisfiable. They are about
two supplied systems and restricted classes of ambient arrows `D → D`: nothing here is an initial
object among the members of a sequent, an internal empty type or type formation. No `HMGU`. -/
def fixtureRestrictedArrows : Prop :=
  (∀ v, zeroSystem.Admitted v ↔ v = c2Zero) ∧
  (∀ v, ¬ emptyRelationSystem.Admitted v) ∧
  (∃ v, IsValue genSignature emptyRelationSystem.sort v) ∧
  (∃ f g : CaseHom zeroSystem.sort zeroSystem.sort,
    f ≠ g ∧ zeroSystem.KeepsAdmitted zeroSystem f ∧ zeroSystem.KeepsAdmitted zeroSystem g ∧
      zeroSystem.SameOnAdmitted f g) ∧
  (∃ p : emptyRelationSystem.RestrictedHom zeroSystem,
    ∀ q : emptyRelationSystem.RestrictedHom zeroSystem, q = p) ∧
  (zeroSystem.RestrictedHom emptyRelationSystem → False)

/-- **The restricted category at two objects, proved** (calibration; ledger G1.comp, given S0.*
and L.encoding): `fixtureRestrictedArrows`. The admitted values are read off the general theorems:
those of `x = 0` are `zeroSystem_admitted_iff`, and the system with an empty relation admits
nothing by `constraintCompiler_emptyRelation`. The two classes are the identity class and a class
whose function is constant at `0`, which exists by #498's `CaseHom.toFun_surjective`: they differ
at the value `1`, and agree at `0`. The two hom-types are
`WellScopedSystem.restrictedHom_unique_of_empty` and `constraintCompiler_restricted_emptyTarget`.
It uses `Classical.choice`, through #498's `CaseHom`.

Moved here from `CaseTyped.ConstraintCompilerCalibration` (the review of #535, item 8), its name
and its statement unchanged. Its proof is unchanged but for its first two lines: it read the
admitted values off that module's `fixtureCheckedAccepts_holds` and `fixtureEmptyRelation_holds`,
and no calibration imports another. -/
theorem fixtureRestrictedArrows_holds : fixtureRestrictedArrows := by
  have hadm : ∀ v, zeroSystem.Admitted v ↔ v = c2Zero := zeroSystem_admitted_iff
  have hempty : ∀ v, ¬ emptyRelationSystem.Admitted v :=
    (constraintCompiler_emptyRelation_holds c2FibreRecord [⟨[0], []⟩] ⟨[0], []⟩
      emptyRelationSystem.wellScoped (List.mem_singleton.mpr rfl) rfl).2.1
  refine ⟨hadm, hempty, emptyRelationSystem.exists_isValue, ?_,
    WellScopedSystem.restrictedHom_unique_of_empty hempty,
    (constraintCompiler_restricted_emptyTarget_holds zeroSystem emptyRelationSystem
      ⟨c2Zero, (hadm _).mpr rfl⟩ hempty).2.2⟩
  obtain ⟨g, hg⟩ := CaseHom.toFun_surjective (A := zeroSystem.sort) (B := zeroSystem.sort)
    fun _ => ⟨c2Zero, isValue_c2Zero⟩
  refine ⟨CaseHom.id zeroSystem.sort, g, fun h => ?_, zeroSystem.keepsAdmitted_id,
    fun x _ => ?_, fun x hx => ?_⟩
  · have h' := congrFun (congrArg CaseHom.toFun h) ⟨c2One, isValue_c2One⟩
    rw [CaseHom.toFun_id, hg] at h'
    exact c2Zero_ne_c2One (congrArg Subtype.val h').symm
  · rw [hg]
    exact (hadm _).mpr rfl
  · rw [CaseHom.toFun_id, hg]
    exact Subtype.ext ((hadm _).mp hx)

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
