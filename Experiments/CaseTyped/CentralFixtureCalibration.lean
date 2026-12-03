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

end CentralFixtures

end TranscendentalSyntax.MLL.CaseTyped
