import Experiments.CaseTyped.ConstantSplitCensusProofs

/-!
# R_c⁺: the census of the constant and its split at `T = 1`, `v = ⋆`, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the fixture of
`CaseTyped.ConstantSplitCensus`, the census at one concrete typing, `T = 1` and `v = ⋆`, as the
brief of this step asks ("at one concrete typing first (`T = 1`, `v = ⋆`)"), and checks that the
selections the census at the closed input point asks for exist. Nothing imports it. **The fixture is
proved as stated.** Every declaration is in the namespace `ConstantSplitCensus`.

**What it proves.**
- *The fixture* (`fixtureUnitCensus_holds`): at `⋆`, the constant `x ↦ ⋆ : 2 → 1` is #498's arrow
  `2 → 1`, `toUnitArrow`, by definition; its split, `[+i(inl ⋆), −o(⋆)] + [+i(inr ⋆), −o(⋆)]`, is
  a case-defined arrow `2 → 1` (#546's `constantSplitApart`, clause 1) whose class is the one class
  `2 → 1` (#498's `CaseHom.eq_toUnit`); and the census and `⊥1` hold at `⋆`, instances of the
  statements proved in `CaseTyped.ConstantSplitCensusProofs`. So B1.5's `⊥1` tells apart two
  representatives of the arrow to the terminal object of the generated types up to `≃_c`.
- *The selections exist* (`matchesInput_selectStable`, `matchesInput_all`): `selectStable`, the
  site colours with either polarity (ES2022's `D` on site rays, R_c⁺'s B21), and the selection of
  all colours, ES2022's default, select the input site's colour in both polarities.

**Source contract.** The fixture is `CaseTyped.ConstantSplitCensus`', from the brief of this step
and the review of #554 (review 6176184052), item 4. The facts used: `emptyTestCensus_holds`,
`inputPointCensus_holds` and `orthogonalOneCensus_holds` (`CaseTyped.ConstantSplitCensusProofs`);
#546's `CoproductEta.constantSplitApart_holds` (`CaseTyped.CoproductEtaProofs`, l. 889); #498's
`CaseHom.eq_toUnit` (`CaseTyped.TerminalObject`, l. 421); and `selectStable`
(`TranscendentalSyntax.ProofStructureStableLocations`, l. 371).

**What is not claimed.** Anything at another typing beyond the general statements; a terminal
object refuted: `1` is terminal for the case-defined arrows up to `≃_c` (#550), and the fixture
shows that `⊥1`, a separate, operational observation, distinguishes two representatives of its
one arrow from `2`, not that the arrow is not unique up to `≃_c`.

**Choices made here.** *The fixture's selection is every selection*, as the statements are; the two
named selections are checked to meet the point's hypothesis, so that it is not vacuous.

**Choice.** `fixtureUnitCensus_holds` uses `Classical.choice`, through the census and #546's
separation; `matchesInput_selectStable` and `matchesInput_all` do not.

**Ledger** (plan §4). Scope: base. Calibration, proved: `fixtureUnitCensus_holds` (G1.eqc, given
S0.* and L.hMGU), `matchesInput_selectStable` and `matchesInput_all` (G1.eqc, given S0.*).

**Imports.** `CaseTyped.ConstantSplitCensusProofs`, for the census's proofs; through it
`CaseTyped.ConstantSplitCensus` and `CaseTyped.CoproductEtaProofs`. Nothing imports this module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ConstantSplitCensus

/-- **The site colours match the input point** (calibration; ledger G1.eqc, given S0.*):
`selectStable`, ES2022's `D` on site rays and R_c⁺'s B21, selects the colour of the input site
`(0, [])` in both polarities. No choice. -/
theorem matchesInput_selectStable : MatchesInput selectStable :=
  ⟨⟨rootSite 0, rfl⟩, ⟨rootSite 0, rfl⟩⟩

/-- **The selection of all colours matches the input point** (calibration; ledger G1.eqc, given
S0.*): ES2022's default selection. No choice. -/
theorem matchesInput_all : MatchesInput fun _ _ => True :=
  ⟨trivial, trivial⟩

/-- **The fixture at `T = 1`, `v = ⋆`, proved** (calibration; ledger G1.eqc, given S0.* and
L.hMGU; the statement `fixtureUnitCensus`): the constant at `⋆` is `toUnitArrow` by definition;
the split at `⋆` is case-defined at `arrowTyping 2 1` (`constantSplitApart_holds`, clause 1), so its
class is the one class `2 → 1` (`CaseHom.eq_toUnit`); and the census and `⊥1` at `⋆` are the
general statements' instances at `IsValue genSignature 1 ⋆`. -/
theorem fixtureUnitCensus_holds : fixtureUnitCensus := by
  obtain ⟨⟨-, hs, -⟩, -, -⟩ := CoproductEta.constantSplitApart_holds
    (arrowTyping Fixtures.two .one) 0 1 .one unitTerm rfl rfl .unit
  exact ⟨rfl, ⟨hs, CaseHom.eq_toUnit _⟩, emptyTestCensus_holds .one unitTerm .unit,
    inputPointCensus_holds .one unitTerm .unit, orthogonalOneCensus_holds .one unitTerm .unit⟩

end ConstantSplitCensus

end TranscendentalSyntax.MLL.CaseTyped
