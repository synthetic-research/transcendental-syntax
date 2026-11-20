import Calibration.ProofLikeCompletenessExamples
import TranscendentalSyntax.EtaStructureCorrectness
import TranscendentalSyntax.StructureRepresentation

/-!
# The representation on structures built by hand: `right₆` and `etaStructure A`

A calibration of `StructureRepresentation` (#58, C3). Two kinds of structure that are not built by
#315's `structureOf`: #310's `right₆` (ES2022 Example 6.10's correct linking, six positions listed
by hand) and #311's `etaStructure A` (`⊢ A, A^⊥`, positions numbered `A`'s then `A^⊥`'s). Correctness
is the library's `ProofStructure.CorrectMIX`; membership is a reconstruction (#58's evidence label
6), in #292's linear base at the stable sites (counting classes), on the library's ray-injective
execution, which ES2022 Def 2.16 does not ask for, over #310's one-ray basis (`oneRayBasis`).

- **`right₆`'s linking is #315's right linking** (`right₆_linkingOf`, by `decide`): the names of
  its axioms' ends, positive end first, are `rightL`. So `right₆` is `CorrectMIX` exactly when
  `structureOf Γ₆ rightL` is (`right₆_correctMIX_eq`), its linking is a derivation's
  (`right₆_derivation`), and its own stable vehicle lies in `⟦⊢ Γ₆⟧` over `oneRayBasis`, obtained
  from its correctness through the representation (`right₆_mem`), where #310's
  `right₆_mem_oneRayBasis` had it by direct computation.
- **Every `etaStructure A`**, for every formula `A`: its linking is a linking of `⊢ A, A^⊥` joining
  dual atoms, its correctness is its linking structure's (`eta_representation`), its linking is a
  derivation's (`eta_derivation`), and its stable vehicle lies in `⟦⊢ A, A^⊥⟧` over `oneRayBasis`
  through the representation (`eta_mem`), agreeing with #311's `proofNet_mem`.

**Not claimed.** Figure 24's translation, ES2022 Thms 4.25, 4.26 and 6.7 as printed; that the
derivations found are those any particular sequent proof would give.
-/

namespace TranscendentalSyntax.MLL.StructureRepresentationExamples

open SourceStellar ProofLikeStructure LocatedStructuralCompletenessExamples
  ProofLikeCompletenessExamples

theorem right₆_eligible :
    right₆.WellFormed = true ∧ right₆.cuts = [] ∧ right₆.WellTyped label₆ = true ∧
      right₆.conclusions.map label₆ = Γ₆ := by
  decide

/-- **`right₆`'s linking is #315's right linking**, computed from its names. -/
theorem right₆_linkingOf : right₆.linkingOf label₆ = rightL := by decide

theorem right₆_stableVehicle_some : ∃ V, right₆.stableVehicle? = some V :=
  ⟨_, right₆_stableVehicle⟩

/-- **`right₆` is `CorrectMIX` exactly when #315's `structureOf Γ₆ rightL` is.** -/
theorem right₆_correctMIX_eq : right₆.CorrectMIX = (structureOf Γ₆ rightL).CorrectMIX := by
  obtain ⟨hwf, hcut, hty, hΓ⟩ := right₆_eligible
  rw [← right₆_linkingOf]
  exact ProofStructure.correctMIX_eq hwf hty hcut hΓ right₆_stableVehicle

/-- **`right₆`'s linking is a derivation's**, from `right₆`'s correctness (`wrong₆_right₆`). -/
theorem right₆_derivation : ∃ d : Derivation Γ₆, LinkEquiv d.linking rightL := by
  obtain ⟨hwf, hcut, hty, hΓ⟩ := right₆_eligible
  rw [← right₆_linkingOf]
  exact ProofStructure.exists_derivation_of_correctMIX hwf hty hcut hΓ right₆_stableVehicle
    (by simp [Γ₆]) wrong₆_right₆.2.2.2.2.2.2.2

/-- **`right₆`'s own stable vehicle lies in `⟦⊢ Γ₆⟧` over `oneRayBasis`**, from its correctness
through the representation (a reconstruction, linear base, counting classes). -/
theorem right₆_mem : ∃ V, right₆.stableVehicle? = some V ∧ (oneRayBasis.sequent Γ₆).carrier V := by
  obtain ⟨hwf, hcut, hty, hΓ⟩ := right₆_eligible
  exact ⟨_, right₆_stableVehicle, oneRayBasis.stableVehicle_mem_of_correctMIX oneRayBasis_axiom
    hwf hcut hty hΓ right₆_stableVehicle (by simp [Γ₆]) wrong₆_right₆.2.2.2.2.2.2.2⟩

/-! ## Every η-expanded structure -/

variable (A : Formula)

theorem eta_stableVehicle : ∃ V, (etaStructure A).stableVehicle? = some V :=
  ⟨_, ProofStructure.stableVehicle_eq_axiomLinking EtaStructure.wellFormed EtaStructure.wellTyped⟩

/-- **The representation of `etaStructure A`**: its linking is a linking of `⊢ A, A^⊥` joining
dual atoms, and `etaStructure A` is `CorrectMIX` exactly when the structure of its linking is
(both are). -/
theorem eta_representation :
    IsLinking [A, A.dual] ((etaStructure A).linkingOf (etaLabel A)) ∧
      JoinsDual [A, A.dual] ((etaStructure A).linkingOf (etaLabel A)) ∧
      (structureOf [A, A.dual] ((etaStructure A).linkingOf (etaLabel A))).CorrectMIX = true := by
  obtain ⟨V, hV⟩ := eta_stableVehicle A
  refine ⟨ProofStructure.isLinking_linkingOf EtaStructure.wellFormed EtaStructure.wellTyped rfl
      EtaStructure.conclusions_label,
    ProofStructure.joinsDual_linkingOf EtaStructure.wellFormed EtaStructure.wellTyped rfl
      EtaStructure.conclusions_label, ?_⟩
  rw [← ProofStructure.correctMIX_eq EtaStructure.wellFormed EtaStructure.wellTyped rfl
    EtaStructure.conclusions_label hV]
  exact EtaStructure.correctMIX

/-- **The linking of `etaStructure A` is a derivation's**, for every `A`. -/
theorem eta_derivation :
    ∃ d : Derivation [A, A.dual], LinkEquiv d.linking ((etaStructure A).linkingOf (etaLabel A)) :=
  let ⟨_, hV⟩ := eta_stableVehicle A
  ProofStructure.exists_derivation_of_correctMIX EtaStructure.wellFormed EtaStructure.wellTyped rfl
    EtaStructure.conclusions_label hV (List.cons_ne_nil _ _) EtaStructure.correctMIX

/-- **The stable vehicle of `etaStructure A` lies in `⟦⊢ A, A^⊥⟧` over `oneRayBasis`**, through the
representation (a reconstruction, linear base, counting classes), for every `A`. -/
theorem eta_mem :
    ∃ V, (etaStructure A).stableVehicle? = some V ∧ (oneRayBasis.sequent [A, A.dual]).carrier V :=
  let ⟨_, hV⟩ := eta_stableVehicle A
  ⟨_, hV, oneRayBasis.stableVehicle_mem_of_correctMIX oneRayBasis_axiom EtaStructure.wellFormed rfl
    EtaStructure.wellTyped EtaStructure.conclusions_label hV (List.cons_ne_nil _ _)
    EtaStructure.correctMIX⟩

end TranscendentalSyntax.MLL.StructureRepresentationExamples
