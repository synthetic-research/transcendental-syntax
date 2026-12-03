import Experiments.CaseTyped.CentralFixtureProofs
import Experiments.CaseTyped.CentralTableCalibration
import Experiments.CaseTyped.SelectorCalibration

/-!
# R_c⁺: the central laws' fixtures that the reviews of #543 and #544 ask for, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the fixtures that the specification
`CaseTyped.CentralFixtures` states, each by its `_holds` theorem, and states and proves one of its
own, `CentralFixtures.fixtureTorsionCount`, on #544's calibration's tables `torsion m`, which the
specification cannot import. No module imports it, and no Gate 0 definition, base target, existing
statement or checker changes.

**Imports.** `CaseTyped.CentralFixtureProofs`, for the statements and the count of `2x = 0` in
`Z/m`; `CaseTyped.CentralTableCalibration`, #544's calibration, for `torsion`, the example's
solved form at every modulus and its 27 admitted values; and `CaseTyped.SelectorCalibration`,
#543's calibration, for `Selectors.admitted_values_of_parametrisation` and the lemmas on fixture
1 with the lookup's fields. Through them, #540's calibration, for the two fixtures' solved forms.
No module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralFixtures

open CentralLaws CentralTables Selectors CentralRestriction

/-- **(d) `torsion m` admits exactly `gcd(2, m)` values, for every `m > 0`** (calibration; ledger
G1.rel, given S0.* and L.encoding; proved here: `CentralFixtures.fixtureTorsionCount_holds`; the
review of #544, review 6172458328, item 5: "The torsion fixture satisfies both validation
predicates and its laws reduce to 2z=0 over any modulus; the general positive-modulus count
gcd(2,m) is a useful short follow-up"), stated here, since `CentralTables.torsion` is #544's
calibration's: for every positive modulus `m`, the compiled family of `torsion m` admits exactly
`gcd(2, m)` closed values, listed without repetition. *An equality of counts of admitted values*;
no pole. #544 proved `2` at `m = 4` (`CentralTables.fixtureNonUnit`). [hand: they are the
elements of order dividing 2 in the group `Z/m`] -/
def fixtureTorsionCount : Prop :=
  ∀ m : Nat, 0 < m → ∃ L : List (Term signature), L.Nodup ∧ L.length = Nat.gcd 2 m ∧
    ∀ v, GuardAdmitted (torsion m).shape.sort
      ((torsion m).shape.guards (torsion m).constraints) v ↔ v ∈ L

/-! ## 1 (a). The sign of the naturality law's two `c` (the review of #544, item 6)

The kernel's evaluation of the counts at `translation 3` holds a few gigabytes; the declarations
of this module are elaborated one after the other, so that no two such evaluations run at once. -/

set_option Elab.async false

/-- **(a) The translation tables are well-formed and satisfy the strict laws, proved**
(calibration; ledger G1.rel, given L.encoding): `fixtureTranslationValid`. The kernel evaluates
#544's two tests at `m = 3`; #544's (V1) reads them (`validate_iff`, `validateStrict_iff`); and
the tests do not read the modulus (`validate_modulus`, `validateStrict_modulus`). No axiom of
choice. -/
theorem fixtureTranslationValid_holds : fixtureTranslationValid := fun m => by
  have h : validate (translation 3) = true ∧ validateStrict (translation 3) = true := by
    decide +kernel
  have hv : validate (translation m) = true := (validate_modulus (translation 3) m).trans h.1
  have hs : validateStrict (translation m) = true :=
    (validateStrict_modulus (translation 3) m).trans h.2
  exact ⟨(validate_iff _).mp hv, (validateStrict_iff _).mp hs⟩

/-- **(a) The translation tables, counted, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding): `fixtureTranslationCounts`, computed by the kernel. So the 54 coordinates, the 729
instances by family, the 348 whose form is not zero, 24, 24, 36, 36, 24, 24 and 180, and the
largest scope 7 are [Lean]: new numbers, with no reference. No axiom of choice. -/
theorem fixtureTranslationCounts_holds : fixtureTranslationCounts := by
  unfold fixtureTranslationCounts
  decide +kernel

/-- **(a) The sign of the naturality law's two `c`, proved** (calibration; ledger G1.rel, given
S0.* and L.encoding; the review of #544, item 6; H8-15b, l. 20): `fixtureTranslationSign`,
computed by the kernel. At the eighteen rows the generator reads the hand lists and the instances
have the hand forms, which were derived before any evaluation and agreed at the first comparison;
at the six rows whose two `c` are two coordinates, the normal form keeps their difference with
its sign. *Nothing is found against #540's reading of the note.* No axiom of choice. -/
theorem fixtureTranslationSign_holds : fixtureTranslationSign := by
  unfold fixtureTranslationSign
  decide +kernel

end CentralFixtures

end TranscendentalSyntax.MLL.CaseTyped
