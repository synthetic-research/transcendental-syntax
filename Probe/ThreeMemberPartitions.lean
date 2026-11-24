import Probe.CutAcyclic

/-!
# Probe (research only, #58 C3): partition composition for three members

Support for the three-member tree (stage T3, branch `research/c3-v0-formula-associativity`).
The partition half of FC1, one level up.

- **The composition** (`forest_cut_gen`): FC1's `forest_cut` for any left object `(Q, Y)` at the
  sites of `A`, not only `Ψ`'s star partition with a context's test: if `G(Q, Y)` is a forest and
  `G(comp(Q, Y, L_A) ∪ P(tΓ), P(Φ))` is, then `G(Q ∪ P(tΓ), P(Φ) ∪ Y)` is.
- **The right object through `B`** (`compose_right_object`). The right object at `A` is `Ψ` with the
  test of its context `Δ'`, cut at `B` with `Ω` and the test of `Ω`'s context `Δ`:
  `Q = P(Ψ) ∪ P(tΔ)` against `Y = P(Ω) ∪ P(tΔ')`. If for every witness `W` of `A` the test
  partition `W ∪ comp(P(Ω), P(tΔ), L_B) ∪ P(tΔ')` of `⊢ A^⊥, B, Δ'` is orthogonal to `Ψ`'s
  partition, then `G(Q, Y)` is a forest and `comp(Q, Y, L_A)` is orthogonal to the witnesses of `A`
  (`Ω`'s own part is a forest with the test of `Δ`, and no block of it misses `L_B`). By lemma 3
  (`tree_of_compose` with `P(tΔ)` contracted through `Ω`, then `tree_compose` at `A`).

Nothing here is about constellations. Scope: the library's `SitePartition`, unchanged.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar
open SitePartition (Part IsPart Tree Forest Orth Dom DomApart Setting NoEmpty comp forest_compose
  forest_symm forest_union_apart noEmpty_union_apart comp_union_apart comp_congr tree_compose
  tree_of_compose isPart_comp isPart_union union_left_comm)

section General

variable {N : Nat} {LA LΓ RQ : StableSite → Prop} {Q Y PΦ PtΓ : Part}

/-- **The composition of a cut's partitions, for any left object.** -/
theorem forest_cut_gen (hAΓ : Apart LA LΓ) (hRΓ : Apart RQ LΓ) (qQ : IsPart Q) (qY : IsPart Y)
    (qΦ : IsPart PΦ) (qΓ : IsPart PtΓ) (dQ : ∀ ℓ, Q ℓ ℓ → LA ℓ ∨ RQ ℓ)
    (dY : ∀ ℓ, Y ℓ ℓ → ¬ LA ℓ ∧ ¬ LΓ ℓ) (dΦ : ∀ ℓ, PΦ ℓ ℓ → LA ℓ ∨ LΓ ℓ) (dΓ : ∀ ℓ, PtΓ ℓ ℓ → LΓ ℓ)
    (hN : ∀ ℓ, Dom (SitePartition.union Q PtΓ) Y ℓ → ℓ.key < N) (hfQ : Forest N Q Y)
    (hfΦ : Forest N (SitePartition.union (comp Q Y LA) PtΓ) PΦ) :
    Forest N (SitePartition.union Q PtΓ) (SitePartition.union PΦ Y) := by
  have hQΓ : ∀ ℓ, Q ℓ ℓ → ¬ LΓ ℓ := fun ℓ h h' => (dQ ℓ h).elim (fun h => hAΓ ℓ h h')
    (fun h => hRΓ ℓ h h')
  have h₁₂ : DomApart Q PtΓ := fun ℓ h h' => hQΓ ℓ h (dΓ ℓ h')
  have h₂Y : DomApart PtΓ Y := fun ℓ h h' => (dY ℓ h').2 (dΓ ℓ h)
  have S : Setting (fun ℓ => LA ℓ ∨ LΓ ℓ) (SitePartition.union Q PtΓ) PΦ Y :=
    ⟨isPart_union qQ qΓ h₁₂, qΦ, qY, dΦ, fun ℓ h h' => h'.elim (dY ℓ h).1 (dY ℓ h).2⟩
  have hcomp : comp (SitePartition.union Q PtΓ) Y (fun ℓ => LA ℓ ∨ LΓ ℓ) =
      SitePartition.union (comp Q Y LA) PtΓ := by
    rw [comp_union_apart qQ qΓ qY h₁₂ h₂Y fun ℓ h => .inr (dΓ ℓ h),
      comp_congr (K' := LA) fun ℓ h => ⟨fun h' => h'.elim id fun h' => (hQΓ ℓ h h').elim,
        .inl⟩]
  exact (forest_compose S hN).mpr ⟨forest_union_apart qΓ h₁₂ h₂Y hfQ,
    by rw [hcomp]; exact hfΦ⟩

end General

section Right

variable {N : Nat} {LA LB LΔ LΔ' : StableSite → Prop} {WA : Part → Prop}
  {PΨ PΩ PtΔ PtΔ' : Part}

/-- **The right object at `A` through `B`.** With `Ψ`'s partition on `L_A ∪ L_B ∪ L_Δ'`, `Ω`'s on
`L_B ∪ L_Δ`, and the tests of `Δ` and of `Δ'`: if `Ω`'s partition against the test of `Δ` is a
forest with no component missing `L_B`, and for every witness `W` of `A` the test partition
`W ∪ comp(P(Ω), P(tΔ), L_B) ∪ P(tΔ')` is orthogonal to `Ψ`'s, then `P(Ψ) ∪ P(tΔ)` against
`P(Ω) ∪ P(tΔ')` is a forest, and their composition at `L_A` is orthogonal to every witness of
`A`. -/
theorem compose_right_object (hAB : Apart LA LB) (hAΔ : Apart LA LΔ) (hAΔ' : Apart LA LΔ')
    (hBΔ : Apart LB LΔ) (hBΔ' : Apart LB LΔ') (hΔΔ' : Apart LΔ LΔ')
    (hWA : ∀ W, WA W → IsPart W ∧ (∀ ℓ, W ℓ ℓ → LA ℓ) ∧ ∃ x, W x x) (hne : ∃ W, WA W)
    (qΨ : IsPart PΨ) (qΩ : IsPart PΩ) (qΔ : IsPart PtΔ) (qΔ' : IsPart PtΔ')
    (dΨ : ∀ ℓ, PΨ ℓ ℓ → LA ℓ ∨ LB ℓ ∨ LΔ' ℓ) (dΩ : ∀ ℓ, PΩ ℓ ℓ → LB ℓ ∨ LΔ ℓ)
    (dΔ : ∀ ℓ, PtΔ ℓ ℓ → LΔ ℓ) (dΔ' : ∀ ℓ, PtΔ' ℓ ℓ → LΔ' ℓ)
    (hN : ∀ ℓ, LA ℓ ∨ LB ℓ ∨ LΔ ℓ ∨ LΔ' ℓ → ℓ.key < N) (hfΩ : Forest N PΩ PtΔ)
    (hNE : NoEmpty PΩ PtΔ LB)
    (hTree : ∀ W, WA W → Tree N (SitePartition.union W
      (SitePartition.union (comp PΩ PtΔ LB) PtΔ')) PΨ) :
    Forest N (SitePartition.union PΨ PtΔ) (SitePartition.union PΩ PtΔ') ∧
      Orth N WA (comp (SitePartition.union PΨ PtΔ) (SitePartition.union PΩ PtΔ') LA) := by
  have hΩ' : ∀ ℓ, PΩ ℓ ℓ → ¬ (LA ℓ ∨ LΔ' ℓ) := fun ℓ h h' => (dΩ ℓ h).elim
    (fun h => h'.elim (fun h' => hAB ℓ h' h) (fun h' => hBΔ' ℓ h h'))
    (fun h => h'.elim (fun h' => hAΔ ℓ h' h) (fun h' => hΔΔ' ℓ h h'))
  have hΨΔ : ∀ ℓ, PΨ ℓ ℓ → ¬ LΔ ℓ := fun ℓ h h' => (dΨ ℓ h).elim (fun h => hAΔ ℓ h h')
    (fun h => h.elim (fun h => hBΔ ℓ h h') (fun h => hΔΔ' ℓ h' h))
  have hΩΔ' : ∀ ℓ, PΩ ℓ ℓ → ¬ LΔ' ℓ := fun ℓ h h' => hΩ' ℓ h (.inr h')
  have qΩΔ' : IsPart (SitePartition.union PΩ PtΔ') := isPart_union qΩ qΔ' fun ℓ h h' =>
    hΩΔ' ℓ h (dΔ' ℓ h')
  have qΨΔ : IsPart (SitePartition.union PΨ PtΔ) := isPart_union qΨ qΔ fun ℓ h h' =>
    hΨΔ ℓ h (dΔ ℓ h')
  -- the tree of `P(Ψ) ∪ P(tΔ)` against `W ∪ (P(Ω) ∪ P(tΔ'))`, for every witness `W`
  have key : ∀ W, WA W → Tree N (SitePartition.union PΨ PtΔ)
      (SitePartition.union W (SitePartition.union PΩ PtΔ')) := fun W hW => by
    obtain ⟨qW, dW, -⟩ := hWA W hW
    have hWd : ∀ ℓ, W ℓ ℓ → ¬ LΔ ℓ ∧ ¬ LB ℓ ∧ ¬ LΔ' ℓ := fun ℓ h =>
      ⟨fun h' => hAΔ ℓ (dW ℓ h) h', fun h' => hAB ℓ (dW ℓ h) h', fun h' => hAΔ' ℓ (dW ℓ h) h'⟩
    have qWΔ' : IsPart (SitePartition.union W PtΔ') := isPart_union qW qΔ' fun ℓ h h' =>
      (hWd ℓ h).2.2 (dΔ' ℓ h')
    have hWΩ : DomApart W (SitePartition.union PΩ PtΔ') := fun ℓ h h' => h'.elim
      (fun h' => (hΩ' ℓ h' (.inl (dW ℓ h))).elim) (fun h' => (hWd ℓ h).2.2 (dΔ' ℓ h'))
    have hΩWΔ' : DomApart PΩ (SitePartition.union W PtΔ') := fun ℓ h h' => h'.elim
      (fun h' => hΩ' ℓ h (.inl (dW ℓ h'))) (fun h' => hΩΔ' ℓ h (dΔ' ℓ h'))
    have hWΔ'Δ : DomApart (SitePartition.union W PtΔ') PtΔ := fun ℓ h h' => h.elim
      (fun h => (hWd ℓ h).1 (dΔ ℓ h')) (fun h => hΔΔ' ℓ (dΔ ℓ h') (dΔ' ℓ h))
    have eR : SitePartition.union W (SitePartition.union PΩ PtΔ') =
        SitePartition.union PΩ (SitePartition.union W PtΔ') := union_left_comm W PΩ PtΔ'
    have S₁ : Setting (fun ℓ => LA ℓ ∨ LB ℓ ∨ LΔ' ℓ)
        (SitePartition.union W (SitePartition.union PΩ PtΔ')) PΨ PtΔ := by
      refine ⟨isPart_union qW qΩΔ' hWΩ, qΨ, qΔ, dΨ, fun ℓ h h' => ?_⟩
      have h₀ := dΔ ℓ h
      exact h'.elim (fun h' => hAΔ ℓ h' h₀) fun h' => h'.elim (fun h' => hBΔ ℓ h' h₀)
        (fun h' => hΔΔ' ℓ h₀ h')
    have hN₁ : ∀ ℓ, Dom (SitePartition.union W (SitePartition.union PΩ PtΔ')) PtΔ ℓ →
        ℓ.key < N := fun ℓ h => by
      rcases h with (h | h | h) | h
      · exact hN ℓ (.inl (dW ℓ h))
      · exact hN ℓ ((dΩ ℓ h).elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h))))
      · exact hN ℓ (.inr (.inr (.inr (dΔ' ℓ h))))
      · exact hN ℓ (.inr (.inr (.inl (dΔ ℓ h))))
    have hf₁ : Forest N (SitePartition.union W (SitePartition.union PΩ PtΔ')) PtΔ := by
      rw [eR]
      exact forest_union_apart qWΔ' hΩWΔ' hWΔ'Δ hfΩ
    have hne₁ : NoEmpty (SitePartition.union W (SitePartition.union PΩ PtΔ')) PtΔ
        (fun ℓ => LA ℓ ∨ LB ℓ ∨ LΔ' ℓ) := by
      rw [eR]
      exact noEmpty_union_apart (hNE.mono fun ℓ h => .inr (.inl h)) fun ℓ h =>
        h.elim (fun h => .inl (dW ℓ h)) (fun h => .inr (.inr (dΔ' ℓ h)))
    have hcomp : comp (SitePartition.union W (SitePartition.union PΩ PtΔ')) PtΔ
        (fun ℓ => LA ℓ ∨ LB ℓ ∨ LΔ' ℓ) =
          SitePartition.union W (SitePartition.union (comp PΩ PtΔ LB) PtΔ') := by
      rw [eR, comp_union_apart qΩ qWΔ' qΔ hΩWΔ' hWΔ'Δ fun ℓ h =>
          h.elim (fun h => .inl (dW ℓ h)) (fun h => .inr (.inr (dΔ' ℓ h))),
        comp_congr (K' := LB) fun ℓ h => ⟨fun h' => ?_, fun h' => .inr (.inl h')⟩]
      · exact union_left_comm (comp PΩ PtΔ LB) W PtΔ'
      · exact h'.elim (fun h' => (hΩ' ℓ h (.inl h')).elim) fun h' => h'.elim id fun h' =>
          (hΩΔ' ℓ h h').elim
    have ht : Tree N (comp (SitePartition.union W (SitePartition.union PΩ PtΔ')) PtΔ
        (fun ℓ => LA ℓ ∨ LB ℓ ∨ LΔ' ℓ)) PΨ := by
      rw [hcomp]
      exact hTree W hW
    exact (tree_of_compose S₁ hN₁ hf₁ hne₁ ht).symm
  -- the composed partition is orthogonal to the witnesses of `A`, and the forest is restricted
  have hcut : ∀ W, WA W → Forest N (SitePartition.union PΨ PtΔ) (SitePartition.union PΩ PtΔ') ∧
      Tree N (comp (SitePartition.union PΨ PtΔ) (SitePartition.union PΩ PtΔ') LA) W :=
    fun W hW => by
    obtain ⟨qW, dW, x, hx⟩ := hWA W hW
    have hd : ∀ ℓ, Dom (SitePartition.union PΨ PtΔ) (SitePartition.union PΩ PtΔ') ℓ →
        ℓ.key < N := fun ℓ h => by
      rcases h with (h | h) | (h | h)
      · exact hN ℓ ((dΨ ℓ h).elim .inl fun h => h.elim (fun h => .inr (.inl h))
          (fun h => .inr (.inr (.inr h))))
      · exact hN ℓ (.inr (.inr (.inl (dΔ ℓ h))))
      · exact hN ℓ ((dΩ ℓ h).elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h))))
      · exact hN ℓ (.inr (.inr (.inr (dΔ' ℓ h))))
    have S₂ : Setting LA (SitePartition.union PΨ PtΔ) W (SitePartition.union PΩ PtΔ') := by
      refine ⟨qΨΔ, qW, qΩΔ', dW, fun ℓ h h' => ?_⟩
      exact h.elim (fun h => hΩ' ℓ h (.inl h')) (fun h => hAΔ' ℓ h' (dΔ' ℓ h))
    obtain ⟨hf, -, ht⟩ := tree_compose S₂ hd (key W hW) ⟨x, .inl hx⟩
    exact ⟨hf, ht⟩
  obtain ⟨W₀, h₀⟩ := hne
  exact ⟨(hcut W₀ h₀).1, fun W hW => (hcut W hW).2.symm⟩

end Right

end TranscendentalSyntax.MLL.ProbeFrozenCut
