import Experiments.CaseTyped.Empty.TrilemmaPassingProofs

/-!
# R_c⁰: the two blank stars meet the three requirements, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, before its proof, the target that the
review of #584 adds to `blankPairMeetsAll` of `CaseTyped.Empty.Targets`: the cut of `[] ⊎ []`
against an R_c-shaped arrow has a selected execution, so that the target's third part, which
quantifies over those executions, is not vacuous. The proofs follow.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Empty

open SourceStellar

/-! ## The statement: the selected composite of `[] ⊎ []` exists -/

/-- **The statement: the cut of `[] ⊎ []` against an R_c-shaped arrow has a selected execution**
(target; ledger G2.trilemma, given S0.*, S1.wire, S2.zero and S2.Ex0; the review of #584: "require
a non-vacuous selected composite. The target's part 3 quantifies over executions only
conditionally"): for every inhabited `B`, every R_c-shaped `h : B → C` and every relocations of a
composite, some `E` is a selected execution of the cut union of `[] ⊎ []` (`blanks 2`) against `h`,
cut at `B` from `(2, [])` to `(3, [])`. So the third part of `blankPairMeetsAll`, which quantifies
over these executions, is not vacuous. `[] ⊎ []` stays outside RA (`blankPairMeetsAll`, part 1):
`E` is a selected execution of the cut, not a composite of M⁰. Not proved here yet. -/
def blankPairSelectedExists : Prop :=
  ∀ B : ZeroSort, inhabited B = true → ∀ (C : ZeroSort) (h : RawConstellation signature),
    RcShaped (arrowQuotientTyping B C) (arrowPlacement 0 1) h →
    ∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
      ∃ E, IsSelectedExecution DualD (cutSites (.negAtom 1) (2, []) (3, []))
        (compositeUnion 1 ρ₀ ρ₁ (blanks 2) h) E

end TranscendentalSyntax.MLL.CaseTyped.Empty
