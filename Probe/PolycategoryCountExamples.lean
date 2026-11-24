import Probe.PolycategoryMemberCount
import Probe.IdentityMorphismFails
import Probe.AtomIdentities
import Experiments.LocalisedStellar.Examples

/-!
# Probe (research only, #58 C3): checks of the count `m + d = k⊗ + 1` (P9 b)

Four members, with their stars, missed leaves and tensors counted on their own, and the theorem
(`member_count`) on each (`count_examples`):
- `∅ ∈ ⊢ Xᵢ^⊥` (`count_empty`): `0 + 1 = 0 + 1`;
- `[+a(X), −y(Y)]` on `⊢ Xᵢ, Xⱼ ⊗ X_k^⊥` (`count_twoVarStar`), which misses the leaf of `Xⱼ`:
  `1 + 1 = 1 + 1`;
- the star with an inert ray on `⊢ Xᵢ, Xⱼ^⊥` (`count_inertStar`), whose wrong-sign ray sits beside
  a designated one: `1 + 0 = 0 + 1`;
- the fused-wires star on `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥` (`count_fusedStar`): `1 + 0 = 0 + 1`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open ProbeFrozenCut (twoVarStar twoVarStar_rayRef twoVarStar_mem tensorPlacement
  tensorPlacement_sites_iff tensorSign_a tensorSign_y tensor_children_ne tensor_ne_child
  inertStar inertStar_mem closedTwoRay)

open Classical

/-! ## Checks of `m + d = k⊗ + 1`, each side counted on its own -/

section Checks

/-- **The stars of a one-star constellation.** -/
theorem starCount_one {Φ : RawConstellation signature} (h : ∀ k, (Φ k).isSome ↔ k = 0) :
    starCount 1 Φ = 1 := by
  unfold starCount
  rw [keyCount_succ, keyCount_zero, ite_eq_left ((h 0).mpr rfl)]

/-- **`∅ ∈ ⊢ Xᵢ^⊥`**: no star, one leaf missed, no tensor. `0 + 1 = 0 + 1`. -/
theorem count_empty (i : Nat) {N : Nat}
    (hN : ∀ ℓ, placedSites (rootPlacement [.negAtom i] 0) ℓ → ℓ.key < N) :
    starCount 1 (emptyConstellation signature) = 0 ∧
      missingCount N (rootPlacement [.negAtom i] 0) (emptyConstellation signature) = 1 ∧
      placedTensors (rootPlacement [.negAtom i] 0) = 0 := by
  refine ⟨keyCount_eq_zero fun k _ h => by simp [emptyConstellation] at h, ?_, rfl⟩
  unfold missingCount
  refine (siteCount_congr fun ℓ _ => ⟨fun h => h.1, fun h => ⟨h, fun ⟨k, p, t, hk⟩ => ?_⟩⟩).trans
    (siteCount_placedSites (rootPlacement [.negAtom i] 0) (rootPlacement_apart _ 0) hN)
  simp [RawConstellation.rayRef, emptyConstellation] at hk

/-- **`f = [+a(X), −y(Y)]` on `⊢ Xᵢ, Xⱼ ⊗ X_k^⊥`** (`twoVarStar`): one star, the leaf `x` of `Xⱼ`
missed, one tensor. `1 + 1 = 1 + 1`. -/
theorem count_twoVarStar {i j k : Nat} {a b : SequentVertex}
    (h : PlacedApart (tensorPlacement i j k a b)) {N : Nat}
    (hN : ∀ ℓ, placedSites (tensorPlacement i j k a b) ℓ → ℓ.key < N) :
    starCount 1 (twoVarStar a (child b .right)) = 1 ∧
      missingCount N (tensorPlacement i j k a b) (twoVarStar a (child b .right)) = 1 ∧
      placedTensors (tensorPlacement i j k a b) = 1 := by
  refine ⟨starCount_one fun n => ?_, ?_, rfl⟩
  · unfold twoVarStar
    rw [RawConstellation.ofList_isSome_iff]
    simp
  · unfold missingCount
    have hx : placedSites (tensorPlacement i j k a b) (.address (child b .left)) :=
      tensorPlacement_sites_iff.mpr (.inr (.inl rfl))
    rw [← siteCount_single (hN _ hx)]
    refine siteCount_congr fun ℓ _ => ⟨fun ⟨hℓ, hn⟩ => ?_, fun e => ⟨e ▸ hx, ?_⟩⟩
    · rcases tensorPlacement_sites_iff.mp hℓ with rfl | rfl | rfl
      · exact (hn ⟨0, 0, X, by
          rw [tensorSign_a h]; exact twoVarStar_rayRef.mpr ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩).elim
      · rfl
      · exact (hn ⟨0, 1, .var 1, by
          rw [tensorSign_y h]; exact twoVarStar_rayRef.mpr ⟨rfl, .inr ⟨rfl, rfl⟩⟩⟩).elim
    · rintro ⟨n, p, t, hp⟩
      obtain ⟨-, ⟨-, e'⟩ | ⟨-, e'⟩⟩ := twoVarStar_rayRef.mp hp
      · have := (siteRay_inj e').2.1
        subst e
        exact tensor_ne_child h .left (StableSite.address.inj this).symm
      · have := (siteRay_inj e').2.1
        subst e
        exact tensor_children_ne b (StableSite.address.inj this)

/-- **The star with an inert ray on `⊢ Xᵢ, Xⱼ^⊥`** (`inertStar`): its wrong-sign ray sits beside a
designated one at `v`, so no leaf is missed. `1 + 0 = 0 + 1`. -/
theorem count_inertStar {i j : Nat} {u v : SequentVertex}
    (h : PlacedApart [(Formula.atom i, u), (Formula.negAtom j, v)]) (N : Nat) :
    starCount 1 (inertStar u v j) = 1 ∧
      missingCount N [(Formula.atom i, u), (Formula.negAtom j, v)] (inertStar u v j) = 0 ∧
      placedTensors [(Formula.atom i, u), (Formula.negAtom j, v)] = 0 := by
  refine ⟨starCount_one fun n => ?_, ?_, rfl⟩
  · unfold inertStar
    rw [isSome_addRay]
    simp [RawConstellation.ofList]
  · refine siteCount_eq_zero fun ℓ _ ⟨⟨c, hc, hℓ⟩, hn⟩ => hn ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have hs : placedSign [(Formula.atom i, u), (Formula.negAtom j, v)] ℓ = true := by
        rw [placedSign_eq_literalSign h ⟨_, List.mem_cons_self, _, rfl, rfl, hℓ⟩]; rfl
      have hℓ' : ℓ = .address u := hℓ
      subst hℓ'
      exact ⟨0, 0, X, by rw [hs]; exact rayRef_addRay_of_rayRef rfl⟩
    · have hs : placedSign [(Formula.atom i, u), (Formula.negAtom j, v)] ℓ = false := by
        rw [placedSign_eq_literalSign h
          ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl, rfl, hℓ⟩]; rfl
      have hℓ' : ℓ = .address v := hℓ
      subst hℓ'
      exact ⟨0, 1, _, by rw [hs]; exact rayRef_addRay_of_rayRef rfl⟩

/-- **The fused-wires star on `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`**: one star, no leaf missed, no tensor.
`1 + 0 = 0 + 1`. -/
theorem count_fusedStar (i j N : Nat) :
    starCount 1 fusedStar = 1 ∧
      missingCount N (rootPlacement (fusedSequent i j) 0) fusedStar = 0 ∧
      placedTensors (rootPlacement (fusedSequent i j) 0) = 0 :=
  ⟨starCount_one fun n => by
    unfold fusedStar
    rw [RawConstellation.ofList_isSome_iff]
    simp,
    missingCount_eq_zero (rootPlacement_apart _ 0) (fusedStar_isAdmissibleArrow i j) N, rfl⟩

/-- **The theorem on the four examples.** -/
theorem count_examples (i j k : Nat) {a b u v : SequentVertex}
    (h : PlacedApart (tensorPlacement i j k a b))
    (h' : PlacedApart [(Formula.atom i, u), (Formula.negAtom j, v)]) {N₁ N₂ N₃ N₄ : Nat}
    (hN₁ : ∀ ℓ, placedSites (rootPlacement [.negAtom i] 0) ℓ → ℓ.key < N₁)
    (hN₂ : ∀ ℓ, placedSites (tensorPlacement i j k a b) ℓ → ℓ.key < N₂)
    (hN₃ : ∀ ℓ, placedSites [(Formula.atom i, u), (Formula.negAtom j, v)] ℓ → ℓ.key < N₃)
    (hN₄ : ∀ ℓ, placedSites (rootPlacement (fusedSequent i j) 0) ℓ → ℓ.key < N₄) :
    starCount 1 (emptyConstellation signature) +
        missingCount N₁ (rootPlacement [.negAtom i] 0) (emptyConstellation signature) =
      placedTensors (rootPlacement [.negAtom i] 0) + 1 ∧
    starCount 1 (twoVarStar a (child b .right)) +
        missingCount N₂ (tensorPlacement i j k a b) (twoVarStar a (child b .right)) =
      placedTensors (tensorPlacement i j k a b) + 1 ∧
    starCount 1 (inertStar u v j) +
        missingCount N₃ [(Formula.atom i, u), (Formula.negAtom j, v)] (inertStar u v j) =
      placedTensors [(Formula.atom i, u), (Formula.negAtom j, v)] + 1 ∧
    starCount 1 fusedStar + missingCount N₄ (rootPlacement (fusedSequent i j) 0) fusedStar =
      placedTensors (rootPlacement (fusedSequent i j) 0) + 1 := by
  refine ⟨member_count (rootPlacement_apart _ 0) (by simp [rootPlacement])
      (LocalisedStellarExamples.empty_mem_sequent_negAtom i)
      (fun n hn => by simp [emptyConstellation] at hn) hN₁,
    member_count h (by simp) (twoVarStar_mem h) (fun n hn => ?_) hN₂,
    member_count h' (by simp) (inertStar_mem h') (fun n hn => ?_) hN₃,
    member_count (rootPlacement_apart _ 0) (by simp [rootPlacement]) (fusedStar_mem i j)
      fusedStar_supportBelow hN₄⟩
  · have := RawConstellation.ofList_isSome_iff.mp hn
    simpa using this
  · unfold inertStar at hn
    rw [isSome_addRay] at hn
    have := RawConstellation.ofList_isSome_iff.mp hn
    simpa using this

end Checks

end TranscendentalSyntax.MLL.ProbeMultiplicative
