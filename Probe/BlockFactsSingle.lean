import Probe.BlockDecomposition

/-!
# Probe (research only, #58 C3): the block facts of one formula

Stage A3 of the block-decomposition probes (branch `research/c3-v0-formula-associativity`), its
base case. For one formula `C` at `w`, the placement `[(C, w)]` is the formula:

- its sites are the formula's (`placedSites_singleton`), its member sign is the formula's leaf sign
  (`placedSign_singleton`), its members are the members of the formula (`placed_singleton`,
  since `t ⊎ ∅` is `t` up to presentation and `neg (tests C w) = interp C w`), and the closure
  `neg (placedSites [(C, w)]) (placed [(C, w)])` is the tests of the formula
  (`neg_placed_singleton`);
- **the block facts of `[(C, w)]` hold** (`blockFacts_singleton`), and they are #379's results:
  block fact (i) is `member_test_tree`; block fact (ii) is the tests' test side, the sign normal
  form (no negative ray where the leaf sign is `−`), and the star partition in `W(C)^⊥`
  (`tests_starPartition_orth`), which is a test partition of one formula.

So the hypotheses of `block_decomposition` are satisfiable, and hold for every one-formula block.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged.
-/

namespace TranscendentalSyntax.MLL.ProbeBlockDecomposition

open SourceStellar LocalisedStellar
open SitePartition (TestFamily)

section Single

variable (C : Formula) (w : SequentVertex)

/-- **The sites of a one-formula placement are the formula's.** -/
theorem placedSites_singleton : placedSites [(C, w)] = formulaSites C w := by
  rw [placedSites_cons]
  exact funext fun ℓ => propext ⟨fun h => h.elim id (fun ⟨_, h, _⟩ => by cases h), .inl⟩

/-- **The member sign of a one-formula placement is the formula's leaf sign.** -/
theorem placedSign_singleton : placedSign [(C, w)] = leafSign C w :=
  funext fun ℓ => by simp only [placedSign, Bool.and_true]

/-- **The interpretation of a one-formula placement is the formula's.** -/
theorem placed_singleton : placed [(C, w)] = interp C w := by
  have e : neg (formulaSites C w) (tests C w) = interp C w := neg_neg_interp C w
  rw [← e]
  refine funext fun Φ => propext ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨by have := h.1; rwa [placedSites_singleton] at this, fun t ht => ?_⟩
    have hO := h.2 (t.disjointUnion (emptyConstellation signature))
      ⟨t, emptyConstellation signature, ht, rfl, rfl⟩
    rw [placedSites_singleton] at hO
    exact hO.of_equiv ((RawConstellation.disjointUnion_empty_right t).disjointUnion
      (RawConstellation.PresentationEquiv.refl Φ)) fun _ h => h
  · refine ⟨by rw [placedSites_singleton]; exact h.1, ?_⟩
    rintro _ ⟨t, _, ht, rfl, rfl⟩
    rw [placedSites_singleton]
    exact (h.2 t ht).of_equiv ((RawConstellation.disjointUnion_empty_right t).symm.disjointUnion
      (RawConstellation.PresentationEquiv.refl Φ)) fun _ h => h

/-- **The closure of a one-formula placement is the formula's tests.** -/
theorem neg_placed_singleton : neg (placedSites [(C, w)]) (placed [(C, w)]) = tests C w := by
  rw [placedSites_singleton, placed_singleton]
  rfl

/-- **The block facts of one formula**: block fact (i) is #379's `member_test_tree`; block fact (ii)
is the tests' test side, sign normal form and star partition in `W(C)^⊥`. -/
theorem blockFacts_singleton : BlockFacts [(C, w)] := by
  have hσ : HasLeafSigns (leafSign C w) C w := hasLeafSigns_of_agree _ C w fun _ _ => rfl
  refine ⟨fun Ψ u hΨ hu => ?_, fun u hu => ?_⟩
  · rw [neg_placed_singleton] at hu
    rw [placed_singleton] at hΨ
    exact member_test_tree C w hu hΨ
  · rw [neg_placed_singleton] at hu
    have pT : TestSide u (formulaSites C w) (leafSign C w) :=
      ((interface_interp_of_hasLeafSigns C w hσ).test_facts hu).1
    have eσ := placedSign_singleton C w
    refine ⟨?_, fun {ℓ k p q} hs hq => ?_, fun {N} hN => ?_⟩
    · rw [placedSites_singleton, eσ]
      exact pT
    · rw [eσ] at hs
      have hℓ : formulaSites C w ℓ := (hu.1.2.rayRef_siteRay hq).2
      have hneg : isNegativeLeaf C w ℓ = true := by
        cases e : isNegativeLeaf C w ℓ
        · simp [leafSign, e] at hs
        · rfl
      exact ((signNormalForm_and_dual C).1 w).2 ℓ hℓ hneg u hu _ _ _ hq
    · rw [placedSites_singleton] at hN
      have ep : (fun ℓ => !placedSign [(C, w)] ℓ) = fun ℓ => !leafSign C w ℓ := by rw [eσ]
      have hP := tests_starPartition_orth hσ hN hu
      refine ⟨starPartition u (fun ℓ => !leafSign C w ℓ), SitePartition.empty,
        isPart_starPartition ⟨pT.uniq⟩, fun ℓ h => pT.loc.mem_of_starPartition h, ?_, rfl, ?_⟩
      · exact hP
      · rw [ep, SitePartition.union_empty]

end Single

/-! ## Two formulas -/

section Pair

/-- **Two formulas at apart addresses**: their placement is the local par of their
interpretations, under `hMGU` alone. It is the block decomposition of two one-formula blocks, whose
block facts hold (`blockFacts_singleton`), and a consistency check of it: at the roots the model has
this without `hMGU` (`LocalisedStellar.sequent_two`, since the closure of a formula's tests is the
tests), and at other apart addresses the same direct argument would apply. -/
theorem placed_pair (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {C₁ C₂ : Formula} {w₁ w₂ : SequentVertex} (h : PlacedApart [(C₁, w₁), (C₂, w₂)]) :
    placed [(C₁, w₁), (C₂, w₂)] =
      par (formulaSites C₁ w₁) (formulaSites C₂ w₂) (interp C₁ w₁) (interp C₂ w₂) := by
  have e := block_decomposition hMGU (Θ₁ := [(C₁, w₁)]) (Θ₂ := [(C₂, w₂)]) h (List.cons_ne_nil _ _)
    (List.cons_ne_nil _ _) (blockFacts_singleton C₁ w₁) (blockFacts_singleton C₂ w₂)
  rw [placedSites_singleton, placedSites_singleton, placed_singleton, placed_singleton] at e
  exact e

end Pair

end TranscendentalSyntax.MLL.ProbeBlockDecomposition
