import Experiments.CaseTyped.Naturals.DirectWitnesses
import Experiments.CaseTyped.Naturals.PMCutsProofs
import Experiments.CaseTyped.DirectWitnessesProofs

/-!
# R_c⁺ with N: direct witnesses of actual cuts with no `HMGU`, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the targets of
`CaseTyped.Naturals.DirectWitnesses`, each as `Naturals.DirectWitnesses.X_holds`.

**What it proves.**
- *Item 1, the direct arrow's cuts* (`Naturals.DirectWitnesses.directCuts_holds`): the guards of
  #559's inverse, `pair(x, inj_c y)`, and of the direct arrow, `inj_c(pair(x, y))`, are linear
  (`Naturals.DirectWitnesses.linearGuards_undistArrow`,
  `Naturals.DirectWitnesses.linearGuards_distArrow`), so #558's `FacingLinear` holds both ways round
  (`PMCuts.facingLinear_of_linearGuards`), whatever the first factor; the two cuts have actual
  executions with no `HMGU` (#558's `PMCuts.linearCutExecutions_holds`, clause 3;
  `Naturals.DirectWitnesses.exists_directCuts`), every one of them `≃_c` to the identity star
  (`DirectWitnesses.directInverseLaws_holds`); and the canonical class `dist` is the direct
  arrow's (`DirectWitnesses.dist_eq_directDist`), at every proof of the statements it reads.

**Source contract.** `CaseTyped.Naturals.DirectWitnesses`', whose statements these are the proofs
of: the review of #559 (6178183346), item 6, and the files and lines it cites. #558's proofs
(`CaseTyped.Naturals.PMCutsProofs`): `facingLinear_of_linearGuards` (l. 549),
`linearCutExecutions_holds` (l. 629), as they stand.

**What is not claimed.** What the specification does not claim: not the owner's
`arrowQuotientExecutionsAt` with no `HMGU`, no general first-order unifier, no execution of #559's
canonical construction with no `HMGU`, no category beyond the owner's, and nothing about dependent
or higher types, identity types or univalence; no closure of C3 or B1.5.

**Choices made here.**
- *Linearity is checked on the payloads' variable lists*: `varOccurrences` of each guard is `[0, 1]`,
  computed by `rfl` at each side.

**Choice.** No `Classical.choice` in `Naturals.DirectWitnesses.linearGuards_undistArrow` and
`Naturals.DirectWitnesses.linearGuards_distArrow`. The others mention executions
(`CompositeExecution`), and #536's constructor chooses a diagram for each index and, of the
principal solutions proved to exist, one for each diagram: existence, not a runnable normalisation
algorithm.

**Ledger** (plan §4). Scope: naturals. Generated here: `Naturals.DirectWitnesses.directCuts_holds`
(G1.comp, given S0.*, S1.syntax and S1.wire); `Naturals.DirectWitnesses.exists_directCuts`
(G1.comp, given S0.* and S1.wire). Support, proved: `Naturals.DirectWitnesses.linearGuards_undistArrow`
and `Naturals.DirectWitnesses.linearGuards_distArrow` (S0.exec). Supplied here: nothing.

**Imports.** `CaseTyped.Naturals.DirectWitnesses`, for the statements; `CaseTyped.Naturals.PMCutsProofs`,
for #558's cuts; `CaseTyped.DirectWitnessesProofs`, for the direct arrow's lemmas, and through it
#559's. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace DirectWitnesses

/-! ## Item 1: the direct arrow's actual cuts against the inverse -/

/-- **#559's inverse has linear guards** (support; ledger S0.exec): each guard
`pair(x, inj_c y)` has the variable list `[0, 1]`. No choice. -/
theorem linearGuards_undistArrow : PMCuts.LinearGuards ArrowQuotientDistributive.undistArrow := by
  intro j q u h
  obtain ⟨c, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := ArrowQuotientDistributive.rayRef_undistArrow h
  · rw [(LocalisedStellar.siteRay_inj he).2.2]
    show (varOccurrences _).Nodup
    rw [show varOccurrences (pairTerm X (injTerm c (.var 1)) : Term signature) = [0, 1] by
      cases c <;> rfl]
    decide
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **The direct arrow has linear guards** (support; ledger S0.exec): each guard `inj_c(pair(x, y))`
has the variable list `[0, 1]`. No choice. -/
theorem linearGuards_distArrow : PMCuts.LinearGuards CaseTyped.DirectWitnesses.distArrow := by
  intro j q u h
  obtain ⟨c, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := CaseTyped.DirectWitnesses.rayRef_distArrow h
  · rw [(LocalisedStellar.siteRay_inj he).2.2]
    show (varOccurrences _).Nodup
    rw [show varOccurrences (injTerm c (pairTerm X (.var 1)) : Term signature) = [0, 1] by
      cases c <;> rfl]
    decide
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **The direct arrow's two cuts against the inverse have actual executions, with no `HMGU`, over a
signature with a closed value of each sort** (generated; ledger G1.comp, given S0.* and S1.wire; the
review of #559, 6178183346, item 6): both are representatives at every three sorts
(`DirectWitnesses.caseArrow_distArrow`, #559's `caseArrow_undistArrow`), and the second factor has
linear guards either way round (`Naturals.DirectWitnesses.linearGuards_undistArrow`,
`Naturals.DirectWitnesses.linearGuards_distArrow`), so #558's `PMCuts.linearCutExecutions_holds`,
clause 3, gives a `CompositeExecution 1` of each. Existence of actual executions. -/
theorem exists_directCuts {S : SortSignature} {d : CaseSort S.Base → Term signature}
    (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) :
    (∃ E, CompositeExecution 1 CaseTyped.DirectWitnesses.distArrow
        ArrowQuotientDistributive.undistArrow E) ∧
      ∃ E, CompositeExecution 1 ArrowQuotientDistributive.undistArrow
        CaseTyped.DirectWitnesses.distArrow E :=
  ⟨PMCuts.linearCutExecutions_holds.2.2 S _ _ _
      ⟨_, CaseTyped.DirectWitnesses.caseArrow_distArrow hd A B C⟩
      ⟨_, ArrowQuotientDistributive.caseArrow_undistArrow hd A B C⟩ linearGuards_undistArrow,
    PMCuts.linearCutExecutions_holds.2.2 S _ _ _
      ⟨_, ArrowQuotientDistributive.caseArrow_undistArrow hd A B C⟩
      ⟨_, CaseTyped.DirectWitnesses.caseArrow_distArrow hd A B C⟩ linearGuards_distArrow⟩

/-- **`Naturals.DirectWitnesses.directCuts`, proved** (generated; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; the review of #559, 6178183346, item 6):
1. `FacingLinear` both ways round, the second factor's guards being linear
   (`PMCuts.facingLinear_of_linearGuards`);
2. the two cuts' executions (`Naturals.DirectWitnesses.exists_directCuts`), each `≃_c` to the
   identity star (`DirectWitnesses.directInverseLaws_holds`);
3. the direct arrow as the representative of `dist` (`DirectWitnesses.dist_eq_directDist`), with
   both.
No `HMGU`. Not the canonical construction's own execution with no `HMGU`. -/
theorem directCuts_holds : directCuts := by
  refine ⟨PMCuts.facingLinear_of_linearGuards linearGuards_undistArrow,
    PMCuts.facingLinear_of_linearGuards linearGuards_distArrow, fun S O K d hd A B C => ?_,
    fun S O K d hd hj hk hkc hπ hpc hpk hex hA hc A B C => ?_⟩
  · obtain ⟨⟨E₁, hE₁⟩, E₂, hE₂⟩ := exists_directCuts hd A B C
    exact ⟨⟨E₁, hE₁,
        (CaseTyped.DirectWitnesses.directInverseLaws_holds S O K d hd A B C E₁).1 hE₁⟩,
      E₂, hE₂, (CaseTyped.DirectWitnesses.directInverseLaws_holds S O K d hd A B C E₂).2 hE₂⟩
  · exact ⟨⟨_, CaseTyped.DirectWitnesses.caseArrow_distArrow hd A B C⟩,
      (CaseTyped.DirectWitnesses.dist_eq_directDist O K hd
        (CaseTyped.DirectWitnesses.distArrow_at hd) hj hk hkc hπ hpc hpk hex hA hc A B C).symm,
      (exists_directCuts hd A B C).1, (exists_directCuts hd A B C).2,
      fun E hE => (CaseTyped.DirectWitnesses.directInverseLaws_holds S O K d hd A B C E).1 hE,
      fun E hE => (CaseTyped.DirectWitnesses.directInverseLaws_holds S O K d hd A B C E).2 hE⟩

end DirectWitnesses

end TranscendentalSyntax.MLL.CaseTyped.Naturals
