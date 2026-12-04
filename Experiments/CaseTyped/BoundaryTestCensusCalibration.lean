import Experiments.CaseTyped.BoundaryTestCensusProofs
import Experiments.CaseTyped.PointBiorthogonals

/-!
# R_c⁺: the test with both boundary polarities at `T = 1` and `T = 2`, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the two fixtures of
`CaseTyped.BoundaryTestCensus`, at one concrete typing each, as the brief of this step asks ("at
`T = 1`, `v = ⋆` first"), and checks that the selections that the census asks for exist. Nothing
imports it. **Both fixtures are proved as stated.** Every declaration is in the namespace
`BoundaryTestCensus`.

**What it proves.**
- *At `T = 1`, `v = ⋆`* (`fixtureUnitBoundary_holds`): `⋆` is `1`'s only closed value
  (`eq_unitTerm_of_isValue_one`), so `[+o(⋆)]` is a co-point of `1` and the review's candidate
  `P_⋆ = [−i(inl ⋆)] ⊎ ([+o(⋆)] ⊎ ∅)` is a test of `⊢ 2^⊥, 1`; the census and the observations
  hold at `⋆`; and at `selectStable`, no interface that sees only the arrow's function meets
  B1.5's contract over the sequent's tests of `⊢ 2^⊥, 1`. The constant at `⋆` is #498's arrow
  `2 → 1` and the split lies in its class (#557's `fixtureUnitCensus`): the regime's own tests
  tell apart two representatives of the one arrow `2 → 1`, not two arrows of the extensional
  category, whose terminal object `1` stays terminal up to `≃_c`.
- *At `T = 2`* (`fixtureTwoBoundary_holds`): `2` has the two closed values `inl ⋆` and `inr ⋆`,
  so neither `[+o(inl ⋆)]` nor `[+o(inr ⋆)]` is a co-point of it, and neither `P_{inl ⋆}` nor
  `P_{inr ⋆}` is a test of `⊢ 2^⊥, 2`; `P_ε` is one, and the census at `P_ε` holds at `inl ⋆`.
- *The selections exist* (`matchesBoth_selectStable`, `matchesBoth_all`): `selectStable`, the site
  colours with either polarity (ES2022's `D` on site rays, R_c⁺'s B21), and the selection of all
  colours, ES2022's default, select both boundary sites' colours in both polarities, so the
  census's hypothesis is not vacuous.

**Source contract.** The fixtures are `CaseTyped.BoundaryTestCensus`', from the brief of this step
and the review of #557 (review 6177802951), items 3 and 4. The facts used:
`boundaryTestCensus_holds`, `boundaryObservations_holds`, `coPoints_consumer_iff`,
`boundaryTestAdmissible_holds`, `testKinds_holds` and `boundaryTestContractFails_holds`
(`CaseTyped.BoundaryTestCensusProofs`); `eq_unitTerm_of_isValue_one`
(`CaseTyped.PointBiorthogonals`, l. 658); `inlTerm_ne_inrTerm` (`CaseTyped.Exactness`); and
`selectStable` (`TranscendentalSyntax.ProofStructureStableLocations`, l. 371).

**What is not claimed.** Anything at another typing beyond the general statements; that the
terminal object is refuted: the fixture distinguishes representatives, up to the regime's
operational observation, not arrows of the category up to `≃_c`. No general theorem.

**Choices made here.** *The contract's fixture is at `selectStable`*, the regime's selection; the
general statement is at every selection of both boundary sites' colours.

**Choice.** `fixtureUnitBoundary_holds` and `fixtureTwoBoundary_holds` use `Classical.choice`,
through the census, the co-point criterion and #498's `CaseHom.toFun`; `matchesBoth_selectStable`
and `matchesBoth_all` do not.

**Ledger** (plan §4). Scope: base. Calibration, proved: `fixtureUnitBoundary_holds` and
`fixtureTwoBoundary_holds` (G1.eqc, given S0.* and L.hMGU), `matchesBoth_selectStable` and
`matchesBoth_all` (G1.eqc, given S0.*).

**Imports.** `CaseTyped.BoundaryTestCensusProofs`, for the general proofs; through it
`CaseTyped.BoundaryTestCensus`. `CaseTyped.PointBiorthogonals`, for `eq_unitTerm_of_isValue_one`.
Nothing imports this module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace BoundaryTestCensus

open ConstantSplitCensus

/-- **The site colours match both boundary sites** (calibration; ledger G1.eqc, given S0.*):
`selectStable`, ES2022's `D` on site rays and R_c⁺'s B21, selects the colours of the input site
`(0, [])` and of the output site `(1, [])` in both polarities. No choice. -/
theorem matchesBoth_selectStable : MatchesBoth selectStable :=
  ⟨⟨⟨rootSite 0, rfl⟩, ⟨rootSite 0, rfl⟩⟩, ⟨rootSite 1, rfl⟩, ⟨rootSite 1, rfl⟩⟩

/-- **The selection of all colours matches both boundary sites** (calibration; ledger G1.eqc, given
S0.*): ES2022's default selection. No choice. -/
theorem matchesBoth_all : MatchesBoth fun _ _ => True :=
  ⟨⟨trivial, trivial⟩, trivial, trivial⟩

/-- **The fixture at `T = 1`, `v = ⋆`, proved** (calibration; ledger G1.eqc, given S0.* and L.hMGU;
the statement `fixtureUnitBoundary`): `⋆` is `1`'s only closed value (`eq_unitTerm_of_isValue_one`),
so the co-point criterion (`coPoints_consumer_iff`) and the admissibility
(`boundaryTestAdmissible_holds`) hold at `⋆`; the census, the observations and the contract are the
general statements' instances at `IsValue genSignature 1 ⋆`, the contract's at `selectStable`. -/
theorem fixtureUnitBoundary_holds : fixtureUnitBoundary := by
  have hone : ∀ w, IsValue genSignature .one w → w = unitTerm :=
    fun _ hw => eq_unitTerm_of_isValue_one hw
  exact ⟨(coPoints_consumer_iff .unit).mpr hone,
    (boundaryTestAdmissible_holds .one unitTerm .unit).mpr hone,
    (boundaryTestCensus_holds .one unitTerm .unit).1,
    (boundaryObservations_holds .one unitTerm .unit).1,
    (boundaryTestContractFails_holds .one unitTerm .unit hone selectStable
      matchesBoth_selectStable).2⟩

/-- **The fixture at `T = 2`, proved** (calibration; ledger G1.eqc, given S0.* and L.hMGU; the
statement `fixtureTwoBoundary`): `inl ⋆` and `inr ⋆` are two closed values of `2`, so the co-point
criterion (`coPoints_consumer_iff`) and the admissibility (`boundaryTestAdmissible_holds`) fail at
either; `P_ε` is a test at every type (`testKinds_holds`), and the census at `P_ε` is the general
statement's instance at `inl ⋆`. -/
theorem fixtureTwoBoundary_holds : fixtureTwoBoundary := by
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  exact ⟨fun h => inlTerm_ne_inrTerm ((coPoints_consumer_iff hl).mp h _ hr).symm,
    fun h => inlTerm_ne_inrTerm
      ((boundaryTestAdmissible_holds Fixtures.two _ hl).mp h _ hr).symm,
    fun h => inlTerm_ne_inrTerm ((boundaryTestAdmissible_holds Fixtures.two _ hr).mp h _ hl),
    (testKinds_holds Fixtures.two).2.1,
    (boundaryTestCensus_holds Fixtures.two (inlTerm unitTerm) hl).2⟩

end BoundaryTestCensus

end TranscendentalSyntax.MLL.CaseTyped
