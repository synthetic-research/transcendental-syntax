import Probe.FrozenCut
import Probe.FrozenCutRelocation

/-!
# Probe (research only, #58 C3): the strict identity law, modulo plain-site equality

The boundary of the adopted composition of semantic inhabitants (#58, C3): the frozen cut does not
satisfy the strict identity law, and forgetting the sites of plain rays does not help, since it
keeps every star. `frozen_identity_fails` refutes it up to presentation equivalence;
`frozen_identity_fails_sites` refutes it up to `PlainSiteEquivalent` as well. Both in the
configuration of `naive_cut_fails`: `∅` cut with the identity of `Xᵢ^⊥`.

- `exists_star_naive`: the frozen cut there has a star.
- `frozen_identity_fails_sites`: it is not `PlainSiteEquivalent` to `∅`.

`hMGU` is an explicit hypothesis. Scope: the localised stellar model, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutChecks

open SourceStellar LocalisedStellar ProofLikeStructure
open LocalisedStellar.TreeExecution LocalisedStellar.FrozenCutRelocation

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- The frozen cut of `∅` with the identity of `Xᵢ^⊥` has a star. -/
theorem exists_star_naive (L₁ : StableSite → Prop) (i : Nat) :
    ∃ k, ((freeze L₁ (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable)) k).isSome := by
  let w : SignedSite := (true, .address (1, []))
  let x : SignedSite := (false, .address (2, []))
  let z : SignedSite := (false, .address (0, []))
  have hK : oneCutWiring (.negAtom i) 1 2 = ofPairs [(w, x)] :=
    oneCutWiring_negAtom i 1 2 (by decide)
  have hW : oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i))) =
      ofPairs [(siteOpposite x, z)] := by
    rw [oneLinkingVehicle_eq_ofPairs]
    rfl
  rw [hK, hW]
  have e₀ : (compose (emptyConstellation signature) (ofPairs [(w, x)])
      (ofPairs [(siteOpposite x, z)])).PresentationEquiv (ofPairs (twoStar w x z)) :=
    (((RawConstellation.disjointUnion_empty_left _).disjointUnion
      (RawConstellation.PresentationEquiv.refl _))).trans (ofPairsAppend [(w, x)] _).symm
  obtain ⟨a⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) e₀
  obtain ⟨b⟩ := twoStar_execution (w := w) (x := x) (z := z) (by decide) (by decide) hMGU
  have hocc : (ofPairs [(w, z)] 0).isSome := rfl
  let o := (a.trans b).symm.occurrence.forward ⟨0, hocc⟩
  exact ⟨o.val, by rw [freeze, isSome_mapRays]; exact o.property⟩

/-- **The strict identity law fails for the frozen cut up to `PlainSiteEquivalent` too**: forgetting
the sites of plain rays keeps every star, so the frozen cut of `∅` with the identity of `Xᵢ^⊥`
still has one, and `∅` none. -/
theorem frozen_identity_fails_sites (L₁ : StableSite → Prop) (i : Nat) :
    ¬ PlainSiteEquivalent (freeze L₁ (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable)) (emptyConstellation signature) := by
  rintro ⟨⟨e, -⟩⟩
  obtain ⟨k, hk⟩ := exists_star_naive hMGU L₁ i
  have hk' : (((freeze L₁ (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable)).mapRays forgetSite) k).isSome := by
    rw [isSome_mapRays]; exact hk
  have hnone := (e.forward ⟨k, hk'⟩).property
  exact absurd hnone (by simp [emptyConstellation, RawConstellation.mapRays])

end TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutChecks
