import Calibration.EtaStructureCorrectnessExamples
import Calibration.StructureRepresentationExamples
import TranscendentalSyntax.NamedSwitchingGraphs

/-!
# MLL correctness transferred on structures built by hand: `right₆` and `etaStructure A`

A calibration of `NamedSwitchingGraphs` (#58, C3), on the syntax alone: no constellation,
behaviour, orthogonality, stable vehicle or basis is used. Correctness is the library's
Danos–Regnier criterion on the switching graphs (`ProofStructure.CorrectMLL`, every switching
graph a tree; `ProofStructure.CorrectMIX`, every one a forest); the derivations are #321's cut-free
calculus, MIX-free ones by #329's `Derivation.MixFree`.

- **#310's `right₆`** (six positions listed by hand), `CorrectMLL` by computation
  (`EtaStructureCorrectnessExamples.right₆_correctMLL`): by `correctMLL_eq`, #315's
  `structureOf Γ₆ rightL` is `CorrectMLL` (`right₆_structure_correctMLL`), with no computation on
  it; `right₆`'s linking is a MIX-free derivation's (`right₆_mixFree_derivation`), and every
  derivation with that linking is MIX-free (`right₆_mixFree`). `right₆`'s `CorrectMIX` agrees with
  the structure's through the names, with no stable vehicle (`right₆_correctMIX_eq_of_names`).
- **Every `etaStructure A`** (#311), `CorrectMLL` for every `A` by #313's
  `EtaStructure.correctMLL`: the structure of its linking is `CorrectMLL`
  (`eta_structure_correctMLL`) and its linking is a MIX-free derivation's (`eta_mixFree_derivation`),
  for every formula `A`.

**Not claimed.** ES2022 Thms 4.25 and 4.26 and Figure 24's translation; that the derivations found
are those a particular sequent proof would give; anything about the located semantics, which
recognises MLL+MIX and not `CorrectMLL`.
-/

namespace TranscendentalSyntax.MLL.NamedSwitchingGraphsExamples

open ProofLikeStructure LocatedStructuralCompletenessExamples ProofLikeCompletenessExamples
  StructureRepresentationExamples

/-- **#315's `structureOf Γ₆ rightL` is `CorrectMLL`**, transferred from `right₆`. -/
theorem right₆_structure_correctMLL : (structureOf Γ₆ rightL).CorrectMLL = true := by
  obtain ⟨hwf, hcut, hty, hΓ⟩ := right₆_eligible
  rw [← right₆_linkingOf, ← ProofStructure.correctMLL_eq hwf hty hcut hΓ]
  exact EtaStructureCorrectnessExamples.right₆_correctMLL

/-- **`right₆`'s linking is a MIX-free derivation's.** -/
theorem right₆_mixFree_derivation : ∃ d : Derivation Γ₆, d.MixFree ∧ LinkEquiv d.linking rightL := by
  obtain ⟨hwf, hcut, hty, hΓ⟩ := right₆_eligible
  rw [← right₆_linkingOf]
  exact (ProofStructure.correctMLL_iff_mixFree_derivable hwf hty hcut hΓ (by simp [Γ₆])).mp
    EtaStructureCorrectnessExamples.right₆_correctMLL

/-- **Every derivation with `right₆`'s linking is MIX-free.** -/
theorem right₆_mixFree (d : Derivation Γ₆) (hdL : LinkEquiv d.linking rightL) : d.MixFree := by
  obtain ⟨hwf, hcut, hty, hΓ⟩ := right₆_eligible
  rw [← right₆_linkingOf] at hdL
  exact ProofStructure.mixFree_of_correctMLL hwf hty hcut hΓ
    EtaStructureCorrectnessExamples.right₆_correctMLL d hdL

/-- **`right₆` is `CorrectMIX` exactly when `structureOf Γ₆ rightL` is**, through the names. -/
theorem right₆_correctMIX_eq_of_names :
    right₆.CorrectMIX = (structureOf Γ₆ rightL).CorrectMIX := by
  obtain ⟨hwf, hcut, hty, hΓ⟩ := right₆_eligible
  rw [← right₆_linkingOf]
  exact ProofStructure.correctMIX_eq_of_names hwf hty hcut hΓ

variable (A : Formula)

/-- **The structure of `etaStructure A`'s linking is `CorrectMLL`**, for every `A`. -/
theorem eta_structure_correctMLL :
    (structureOf [A, A.dual] ((etaStructure A).linkingOf (etaLabel A))).CorrectMLL = true := by
  rw [← ProofStructure.correctMLL_eq EtaStructure.wellFormed EtaStructure.wellTyped rfl
    EtaStructure.conclusions_label]
  exact EtaStructure.correctMLL

/-- **`etaStructure A`'s linking is a MIX-free derivation's**, for every `A`. -/
theorem eta_mixFree_derivation : ∃ d : Derivation [A, A.dual],
    d.MixFree ∧ LinkEquiv d.linking ((etaStructure A).linkingOf (etaLabel A)) :=
  (ProofStructure.correctMLL_iff_mixFree_derivable EtaStructure.wellFormed EtaStructure.wellTyped
    rfl EtaStructure.conclusions_label (List.cons_ne_nil _ _)).mp EtaStructure.correctMLL

end TranscendentalSyntax.MLL.NamedSwitchingGraphsExamples
