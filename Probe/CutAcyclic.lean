import Probe.BlockTrees
import Probe.ConnectivityLift

/-!
# Probe (research only, #58 C3): the cut union is acyclic

Stage FC1 of the frozen-cut probes (branch `research/c3-v0-formula-associativity`). For a formula
`A` at `w`, a member `Φ` of `⊢ A, Γ` (`placed ((A, w) :: Γ)`) and a member `Ψ` of `⊢ A^⊥, Δ`
(`placed ((A.dual, w) :: Δ)`), and tests `tΓ` of `Γ` and `tΔ` of `Δ`, the union
`(Φ ⊎ tΔ) ⊎ (Ψ ⊎ tΓ)` is acyclic (`cut_dependencyAcyclic`). The four pieces are the cut of `Φ` and
`Ψ` at the sites `L_A` of `A` (`A` and `A^⊥` have one address), with a placed test of `Γ ++ Δ`,
regrouped; the sides of the cut are `Φ ⊎ tΔ` and `Ψ ⊎ tΓ`. No `hMGU` is used, and no residual.

**A partition-level argument.** All links of the union join the two sides, between designated rays
at one site (`designated_links`), since an inert ray of one side meets no inert ray of the other
(the step `hw` inside `cut_dependencyAcyclic`): at `L_A` by the sign normal form of the two members,
at `L_Γ` and `L_Δ` by that of a member and a test. So the acyclicity follows from a forest of the
two sides' star partitions (`WeakSiteMatched.dependencyAcyclic`, for the one sign map of
`cut_dependencyAcyclic`):

- **The composition** (`forest_cut`): `G(P(Ψ) ∪ P(tΓ), P(Φ) ∪ P(tΔ))` is a forest if `G(P(Ψ),
  P(tΔ))` is, and `G(comp(P(Ψ), P(tΔ), L_A) ∪ P(tΓ), P(Φ))` is. By the library's `forest_compose`,
  contracting the tests of `Δ` (`comp_union_apart`, `forest_union_apart`).
- **The first is a subforest of a tree** (`cut_tree_left`): for each witness partition `W` of `A`,
  a test `u` of `A^⊥` has `W` as its star partition (`exists_dual_test_realising`, from the model's
  generic members), so `u ⊎ tΔ` is a test of `⊢ A^⊥, Δ` whose star partition is `W ∪ P(tΔ)`, and
  `Ψ`'s partition is orthogonal to it by the placement partition theorem (A1) and stage 7.
- **The composed partition is a test partition of `A`** (`cut_comp_orth`): lemma 3 (`tree_compose`,
  with `W` contracted out) makes `comp(P(Ψ), P(tΔ), L_A)` orthogonal to every witness partition of
  `A`, and `G(P(Ψ), P(tΔ))` a forest.
- **The second is a tree on `Φ`'s side** (`cut_forest_right`): the union of the composed partition
  with `P(tΓ)` is a test partition of `⊢ A, Γ`, orthogonal to `Φ`'s by the same theorem; a forest of
  an empty pair is a forest (`placed_partition_forest`), so no nonemptiness is asked.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; `A`, `Γ` and `Δ`
of any number of formulas, `Γ` and `Δ` possibly empty.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open SitePartition (Part IsPart Tree Forest Orth Wit Dom TestFamily DomApart Setting comp
  forest_compose forest_symm forest_union_apart forest_of_subsingleton comp_union_apart comp_congr
  tree_compose isPart_comp isPart_union wit_basic wit_nonempty)
open ProbeFormulaAssociativity (placed_starPartition_orth placed_memberSign_unique
  placedTests_no_negativeRay placed_no_negativeRay_of_placedSign WeakSiteMatched designated_links
  placed_testSide)
open ProbeBlockDecomposition (placed_partition_tree placedSites_append_apart)

/-! ## The partition composition of a cut -/

section Composition

variable {N : Nat} {LA LΓ LΔ : StableSite → Prop} {PΦ PΨ PtΓ PtΔ : Part}

/-- **The composition of a cut's partitions**: if `P(Ψ)` against `P(tΔ)` is a forest, and
`comp(P(Ψ), P(tΔ), L_A) ∪ P(tΓ)` against `P(Φ)` is, then `P(Ψ) ∪ P(tΓ)` against `P(Φ) ∪ P(tΔ)` is.
The sites `L_A`, `L_Γ` and `L_Δ` are apart, `P(Φ)` lies on `L_A ∪ L_Γ`, `P(Ψ)` on `L_A ∪ L_Δ`. -/
theorem forest_cut (hAΓ : Apart LA LΓ) (hAΔ : Apart LA LΔ) (hΓΔ : Apart LΓ LΔ)
    (qΦ : IsPart PΦ) (qΨ : IsPart PΨ) (qΓ : IsPart PtΓ) (qΔ : IsPart PtΔ)
    (dΦ : ∀ ℓ, PΦ ℓ ℓ → LA ℓ ∨ LΓ ℓ) (dΨ : ∀ ℓ, PΨ ℓ ℓ → LA ℓ ∨ LΔ ℓ) (dΓ : ∀ ℓ, PtΓ ℓ ℓ → LΓ ℓ)
    (dΔ : ∀ ℓ, PtΔ ℓ ℓ → LΔ ℓ) (hN : ∀ ℓ, LA ℓ ∨ LΓ ℓ ∨ LΔ ℓ → ℓ.key < N)
    (hfΨ : Forest N PΨ PtΔ)
    (hfΦ : Forest N (SitePartition.union (comp PΨ PtΔ LA) PtΓ) PΦ) :
    Forest N (SitePartition.union PΨ PtΓ) (SitePartition.union PΦ PtΔ) := by
  have h₁₂ : DomApart PΨ PtΓ := fun ℓ h h' => (dΨ ℓ h).elim (fun h => hAΓ ℓ h (dΓ ℓ h'))
    (fun h => hΓΔ ℓ (dΓ ℓ h') h)
  have h₂Y : DomApart PtΓ PtΔ := fun ℓ h h' => hΓΔ ℓ (dΓ ℓ h) (dΔ ℓ h')
  have hNs : ∀ ℓ, Dom (SitePartition.union PΨ PtΓ) PtΔ ℓ → ℓ.key < N := fun ℓ h => by
    rcases h with (h | h) | h
    · exact hN ℓ ((dΨ ℓ h).elim .inl fun h => .inr (.inr h))
    · exact hN ℓ (.inr (.inl (dΓ ℓ h)))
    · exact hN ℓ (.inr (.inr (dΔ ℓ h)))
  have S : Setting (fun ℓ => LA ℓ ∨ LΓ ℓ) (SitePartition.union PΨ PtΓ) PΦ PtΔ :=
    ⟨isPart_union qΨ qΓ h₁₂, qΦ, qΔ, dΦ, fun ℓ h h' => h'.elim (fun h' => hAΔ ℓ h' (dΔ ℓ h))
      (fun h' => hΓΔ ℓ h' (dΔ ℓ h))⟩
  have hf : Forest N (SitePartition.union PΨ PtΓ) PtΔ := forest_union_apart qΓ h₁₂ h₂Y hfΨ
  have hcomp : comp (SitePartition.union PΨ PtΓ) PtΔ (fun ℓ => LA ℓ ∨ LΓ ℓ) =
      SitePartition.union (comp PΨ PtΔ LA) PtΓ := by
    rw [comp_union_apart qΨ qΓ qΔ h₁₂ h₂Y fun ℓ h => .inr (dΓ ℓ h),
      comp_congr (K' := LA) fun ℓ h => ⟨fun h' => h'.elim id fun h' => ((dΨ ℓ h).elim
        (fun h => hAΓ ℓ h h') fun h => hΓΔ ℓ h' h).elim, .inl⟩]
  exact (forest_compose S hNs).mpr ⟨hf, by rw [hcomp]; exact hfΦ⟩

end Composition

/-! ## A placement's partition theorem as a forest -/

section Forest

/-- **The placement partition theorem, without nonemptiness, as a forest**: a test partition of an
apart placement and a partition of its sites orthogonal to the family of dual witness partitions are
a forest (when both are empty there is nothing to link). -/
theorem placed_partition_forest {N : Nat} {Θ : Placement} (hΘ : PlacedApart Θ)
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {P Q : Part} (hP : TestFamily N Θ P) (hQ : IsPart Q)
    (hQd : ∀ ℓ, Q ℓ ℓ → placedSites Θ ℓ)
    (hQo : Orth N (ProbeFormulaAssociativity.DualWitFamily Θ) Q) : Forest N P Q := by
  by_cases h : ∃ ℓ, Dom P Q ℓ
  · exact (placed_partition_tree hΘ hN hP hQ hQd hQo h).forest
  · exact forest_of_subsingleton fun ℓ _ hp _ _ _ => (h ⟨ℓ, .inl hp⟩).elim

end Forest

/-! ## Realising a witness partition of `A` as a test of the dual -/

section Realise

variable {A : Formula} {w : SequentVertex}

/-- **Every witness partition of `A` is the star partition of a test of `A^⊥`**, for the dual's
leaf signs: a member of `A` (`exists_formulaWitness_starPartition`) is a test of `A^⊥`
(`tests_dual`). -/
theorem exists_dual_test_realising {W : Part} (hW : Wit A w W) :
    ∃ u, tests A.dual w u ∧ starPartition u (fun ℓ => !leafSign A.dual w ℓ) = W := by
  have hσ : HasLeafSigns (leafSign A w) A w := hasLeafSigns_of_agree _ A w fun _ _ => rfl
  obtain ⟨G, hG, e⟩ := exists_formulaWitness_starPartition A w hσ hW
  have m : interp A w G := ((interface_interp_of_hasLeafSigns A w hσ).generic hG).1
  refine ⟨G, by rw [tests_dual]; exact m, ?_⟩
  rw [← e]
  exact starPartition_congr (interp_sub A w G m).2 (fun ℓ hℓ => by
    rw [leafSign_dual A w hℓ, Bool.not_not])

end Realise

/-! ## The trees and compositions of a cut -/

section Trees

variable {A : Formula} {w : SequentVertex} {Γ Δ : Placement}

/-- **`Ψ` against a witness of `A` and a test of `Δ`**: for each witness partition `W` of `A`, the
partition of a member `Ψ` of `⊢ A^⊥, Δ` is orthogonal to the union of `W` with the test partition of
`tΔ`. The union is the star partition of a test of `⊢ A^⊥, Δ` (`exists_dual_test_realising`). -/
theorem cut_tree_left (hapΨ : PlacedApart ((A.dual, w) :: Δ)) {N : Nat}
    (hN : ∀ ℓ, placedSites ((A.dual, w) :: Δ) ℓ → ℓ.key < N) {Ψ tΔ : RawConstellation signature}
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) (htΔ : placedTests Δ tΔ) {W : Part} (hW : Wit A w W) :
    Tree N (starPartition Ψ (placedSign ((A.dual, w) :: Δ)))
      (SitePartition.union W (starPartition tΔ fun ℓ => !placedSign Δ ℓ)) := by
  obtain ⟨u, hu, eu⟩ := exists_dual_test_realising hW
  have hT : placedTests ((A.dual, w) :: Δ) (u.disjointUnion tΔ) := ⟨u, tΔ, hu, htΔ, rfl⟩
  obtain ⟨-, -, fT, -⟩ := placedTests_facts _ hapΨ hN hT
  have eT : starPartition (u.disjointUnion tΔ) (fun ℓ => !placedSign ((A.dual, w) :: Δ) ℓ) =
      SitePartition.union W (starPartition tΔ fun ℓ => !placedSign Δ ℓ) := by
    rw [starPartition_disjointUnion]
    congr 1
    · rw [← eu]
      exact starPartition_congr (hu.1.2) fun ℓ hℓ => by
        rw [placedSign_eq_leafSign hapΨ (c := (A.dual, w)) List.mem_cons_self hℓ]
    · exact starPartition_congr (placedTests_located Δ htΔ) fun ℓ hℓ => by
        rw [placedSign_cons_of_placedSites hapΨ hℓ]
  rw [eT] at fT
  obtain ⟨x, hx⟩ := SitePartition.formulaSites_nonempty A w
  have hdom : ∃ ℓ, Dom (SitePartition.union W (starPartition tΔ fun ℓ => !placedSign Δ ℓ))
      (starPartition Ψ (placedSign ((A.dual, w) :: Δ))) ℓ :=
    ⟨x, .inl (.inl ((wit_basic hW).2.2 x hx))⟩
  have t := placed_partition_tree hapΨ hN fT
    (isPart_starPartition ⟨fun h₁ h₂ => placed_memberSign_unique hapΨ hΨ h₁ h₂⟩)
    (fun ℓ h' => hΨ.1.2.mem_of_starPartition h')
    (placed_starPartition_orth hapΨ (List.cons_ne_nil _ _) hN hΨ) hdom
  exact t.symm

/-- **The composed partition of a cut is a test partition of `A`, and the restricted forest.** For a
member `Ψ` of `⊢ A^⊥, Δ` and a test `tΔ` of `Δ`, the star partition of `Ψ` and that of `tΔ` form a
forest, and their composition at the sites of `A` is orthogonal to every witness partition of
`A`. -/
theorem cut_comp_orth (hapΨ : PlacedApart ((A.dual, w) :: Δ)) {N : Nat}
    (hN : ∀ ℓ, placedSites ((A.dual, w) :: Δ) ℓ → ℓ.key < N) {Ψ tΔ : RawConstellation signature}
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) (htΔ : placedTests Δ tΔ) :
    Forest N (starPartition Ψ (placedSign ((A.dual, w) :: Δ)))
        (starPartition tΔ fun ℓ => !placedSign Δ ℓ) ∧
      Orth N (Wit A w) (comp (starPartition Ψ (placedSign ((A.dual, w) :: Δ)))
        (starPartition tΔ fun ℓ => !placedSign Δ ℓ) (formulaSites A w)) := by
  have hAΔ : Apart (formulaSites A w) (placedSites Δ) := by
    have := formulaSites_apart_placed (C := A.dual) (w := w) hapΨ.head
    rwa [formulaSites_dual] at this
  have pΔ : TestSide tΔ (placedSites Δ) (placedSign Δ) :=
    (placedTests_facts Δ hapΨ.tail (fun ℓ h => hN ℓ (placedSites_mono
      (fun _ hc => List.mem_cons_of_mem _ hc) ℓ h)) htΔ).1
  have hS : ∀ {W : Part}, Wit A w W → Setting (formulaSites A w)
      (starPartition Ψ (placedSign ((A.dual, w) :: Δ))) W
      (starPartition tΔ fun ℓ => !placedSign Δ ℓ) := fun hW =>
    ⟨isPart_starPartition ⟨fun h₁ h₂ => placed_memberSign_unique hapΨ hΨ h₁ h₂⟩,
      (wit_basic hW).1, isPart_starPartition ⟨pΔ.uniq⟩, (wit_basic hW).2.1,
      fun ℓ h h' => hAΔ ℓ h' (pΔ.loc.mem_of_starPartition h)⟩
  have hNs : ∀ ℓ, Dom (starPartition Ψ (placedSign ((A.dual, w) :: Δ)))
      (starPartition tΔ fun ℓ => !placedSign Δ ℓ) ℓ → ℓ.key < N := fun ℓ h => h.elim
    (fun h => hN ℓ (hΨ.1.2.mem_of_starPartition h)) fun h => hN ℓ (placedSites_mono
      (fun _ hc => List.mem_cons_of_mem _ hc) ℓ (pΔ.loc.mem_of_starPartition h))
  have hcomp : ∀ {W : Part}, Wit A w W → Forest N (starPartition Ψ (placedSign ((A.dual, w) :: Δ)))
      (starPartition tΔ fun ℓ => !placedSign Δ ℓ) ∧
      Tree N (comp (starPartition Ψ (placedSign ((A.dual, w) :: Δ)))
        (starPartition tΔ fun ℓ => !placedSign Δ ℓ) (formulaSites A w)) W := fun {W} hW => by
    obtain ⟨x, hx⟩ := SitePartition.formulaSites_nonempty A w
    obtain ⟨hf, -, ht⟩ := tree_compose (hS hW) hNs (cut_tree_left hapΨ hN hΨ htΔ hW)
      ⟨x, .inl ((wit_basic hW).2.2 x hx)⟩
    exact ⟨hf, ht⟩
  obtain ⟨W₀, h₀⟩ := wit_nonempty A w
  exact ⟨(hcomp h₀).1, fun W hW => (hcomp hW).2.symm⟩

/-- **The second forest, on `Φ`'s side**: for a member `Φ` of `⊢ A, Γ` and a test `tΓ` of `Γ`, with
`Q` a partition on the sites of `A` orthogonal to the witness partitions of `A`, the partition
`Q ∪ P(tΓ)` against `P(Φ)` is a forest. `Q ∪ P(tΓ)` is a test partition of `⊢ A, Γ`. -/
theorem cut_forest_right (hapΦ : PlacedApart ((A, w) :: Γ)) {N : Nat}
    (hN : ∀ ℓ, placedSites ((A, w) :: Γ) ℓ → ℓ.key < N) {Φ tΓ : RawConstellation signature}
    (hΦ : placed ((A, w) :: Γ) Φ) (htΓ : placedTests Γ tΓ) {Q : Part} (hQ : IsPart Q)
    (hQd : ∀ ℓ, Q ℓ ℓ → formulaSites A w ℓ) (hQo : Orth N (Wit A w) Q) :
    Forest N (SitePartition.union Q (starPartition tΓ fun ℓ => !placedSign Γ ℓ))
      (starPartition Φ (placedSign ((A, w) :: Γ))) := by
  have fΓ : TestFamily N Γ (starPartition tΓ fun ℓ => !placedSign Γ ℓ) :=
    (placedTests_facts Γ hapΦ.tail (fun ℓ h => hN ℓ (placedSites_mono
      (fun _ hc => List.mem_cons_of_mem _ hc) ℓ h)) htΓ).2.2.1
  exact placed_partition_forest hapΦ hN ⟨Q, _, hQ, hQd, hQo, fΓ, rfl⟩
    (isPart_starPartition ⟨fun h₁ h₂ => placed_memberSign_unique hapΦ hΦ h₁ h₂⟩)
    (fun ℓ h' => hΦ.1.2.mem_of_starPartition h')
    (placed_starPartition_orth hapΦ (List.cons_ne_nil _ _) hN hΦ)

end Trees

/-! ## The acyclicity of the cut union -/

section Acyclic

variable {A : Formula} {w : SequentVertex} {Γ Δ : Placement}

/-- **FC1, the cut union is acyclic**: for a member `Φ` of `⊢ A, Γ` and a member `Ψ` of
`⊢ A^⊥, Δ` (one address for `A` and `A^⊥`), and tests `tΓ` of `Γ` and `tΔ` of `Δ`, the union
`(Φ ⊎ tΔ) ⊎ (Ψ ⊎ tΓ)` is acyclic. `Γ` and `Δ` may be empty. -/
theorem cut_dependencyAcyclic (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hap : PlacedApart (Γ ++ Δ))
    {Φ Ψ tΓ tΔ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) (htΓ : placedTests Γ tΓ) (htΔ : placedTests Δ tΔ) :
    DependencyAcyclic ((Φ.disjointUnion tΔ).disjointUnion (Ψ.disjointUnion tΓ)) selectStable := by
  classical
  have hsitesΨ : formulaSites A.dual w = formulaSites A w := formulaSites_dual A w
  have hAΓ : Apart (formulaSites A w) (placedSites Γ) := formulaSites_apart_placed hapΦ.head
  have hAΔ : Apart (formulaSites A w) (placedSites Δ) := by
    have := formulaSites_apart_placed (C := A.dual) (w := w) hapΨ.head
    rwa [formulaSites_dual] at this
  have hΓΔ : Apart (placedSites Γ) (placedSites Δ) := placedSites_append_apart hap
  -- one key bound
  obtain ⟨N, hN₀⟩ := SitePartition.placed_keys_bounded ((A, w) :: (Γ ++ Δ))
  have hN : ∀ ℓ, formulaSites A w ℓ ∨ placedSites Γ ℓ ∨ placedSites Δ ℓ → ℓ.key < N := by
    intro ℓ h
    refine hN₀ ℓ ?_
    rw [placedSites_cons, placedSites_append]
    exact h.elim .inl fun h => .inr (h.elim .inl .inr)
  have hN₁ : ∀ ℓ, placedSites ((A, w) :: Γ) ℓ → ℓ.key < N := fun ℓ h => hN ℓ (by
    rw [placedSites_cons] at h; exact h.elim .inl fun h => .inr (.inl h))
  have hN₂ : ∀ ℓ, placedSites ((A.dual, w) :: Δ) ℓ → ℓ.key < N := fun ℓ h => hN ℓ (by
    rw [placedSites_cons, formulaSites_dual] at h; exact h.elim .inl fun h => .inr (.inr h))
  -- the sign map of the two sides
  let σ : StableSite → Bool := fun ℓ =>
    if placedSites Γ ℓ then placedSign Γ ℓ else !placedSign ((A.dual, w) :: Δ) ℓ
  have hσ : ∀ ℓ, σ ℓ = if placedSites Γ ℓ then placedSign Γ ℓ else
    !placedSign ((A.dual, w) :: Δ) ℓ := fun _ => rfl
  have σA : ∀ ℓ, formulaSites A w ℓ → σ ℓ = leafSign A w ℓ := fun ℓ hℓ => by
    rw [hσ, ite_eq_right fun h => hAΓ ℓ hℓ h,
      placedSign_eq_leafSign hapΨ (c := (A.dual, w)) List.mem_cons_self
        (by rw [hsitesΨ]; exact hℓ), leafSign_dual A w hℓ, Bool.not_not]
  have σΓ : ∀ ℓ, placedSites Γ ℓ → σ ℓ = placedSign Γ ℓ := fun ℓ hℓ => by
    rw [hσ, ite_eq_left hℓ]
  have σΔ : ∀ ℓ, placedSites Δ ℓ → σ ℓ = !placedSign Δ ℓ := fun ℓ hℓ => by
    rw [hσ, ite_eq_right fun h => hΓΔ ℓ h hℓ, placedSign_cons_of_placedSites hapΨ hℓ]
  -- the sign of `Φ`'s placement, and of `Ψ`'s, on their sites
  have σΦ : ∀ ℓ, placedSites ((A, w) :: Γ) ℓ → placedSign ((A, w) :: Γ) ℓ = σ ℓ := fun ℓ hℓ => by
    rw [placedSites_cons] at hℓ
    rcases hℓ with hℓ | hℓ
    · rw [σA ℓ hℓ, placedSign_eq_leafSign hapΦ (c := (A, w)) List.mem_cons_self hℓ]
    · rw [σΓ ℓ hℓ, placedSign_cons_of_placedSites hapΦ hℓ]
  have σΨ : ∀ ℓ, placedSites ((A.dual, w) :: Δ) ℓ → σ ℓ = !placedSign ((A.dual, w) :: Δ) ℓ :=
    fun ℓ hℓ => by
      rw [placedSites_cons, formulaSites_dual] at hℓ
      rcases hℓ with hℓ | hℓ
      · rw [σA ℓ hℓ, placedSign_eq_leafSign hapΨ (c := (A.dual, w)) List.mem_cons_self
          (by rw [hsitesΨ]; exact hℓ), leafSign_dual A w hℓ, Bool.not_not]
      · rw [σΔ ℓ hℓ, placedSign_cons_of_placedSites hapΨ hℓ]
  -- the two test sides
  obtain ⟨-, -, fΓ, -⟩ := placedTests_facts Γ hapΦ.tail (fun ℓ h => hN₁ ℓ (placedSites_mono
    (fun _ hc => List.mem_cons_of_mem _ hc) ℓ h)) htΓ
  obtain ⟨pΔ₀, -, fΔ, -⟩ := placedTests_facts Δ hapΨ.tail (fun ℓ h => hN₂ ℓ (placedSites_mono
    (fun _ hc => List.mem_cons_of_mem _ hc) ℓ h)) htΔ
  have pΓ₀ : TestSide tΓ (placedSites Γ) (placedSign Γ) :=
    (placedTests_facts Γ hapΦ.tail (fun ℓ h => hN₁ ℓ (placedSites_mono
      (fun _ hc => List.mem_cons_of_mem _ hc) ℓ h)) htΓ).1
  have pΦ : TestSide Φ (placedSites ((A, w) :: Γ)) (fun ℓ => !σ ℓ) :=
    (placed_testSide hapΦ hΦ).congr fun ℓ hℓ => by
      show (!σ ℓ) = !placedSign ((A, w) :: Γ) ℓ
      rw [σΦ ℓ hℓ]
  have pΔ : TestSide tΔ (placedSites Δ) (fun ℓ => !σ ℓ) :=
    pΔ₀.congr fun ℓ hℓ => by
      show (!σ ℓ) = placedSign Δ ℓ
      rw [σΔ ℓ hℓ, Bool.not_not]
  have pΨ : TestSide Ψ (placedSites ((A.dual, w) :: Δ)) σ :=
    (placed_testSide hapΨ hΨ).congr fun ℓ hℓ => by
      show σ ℓ = !placedSign ((A.dual, w) :: Δ) ℓ
      exact σΨ ℓ hℓ
  have pΓ : TestSide tΓ (placedSites Γ) σ := pΓ₀.congr fun ℓ hℓ => σΓ ℓ hℓ
  -- the two sides are test sides on all the sites
  have hdisA : ∀ ℓ, placedSites ((A, w) :: Γ) ℓ → placedSites Δ ℓ → False := fun ℓ h h' => by
    rw [placedSites_cons] at h
    exact h.elim (fun h => hAΔ ℓ h h') (fun h => hΓΔ ℓ h h')
  have hdisB : ∀ ℓ, placedSites ((A.dual, w) :: Δ) ℓ → placedSites Γ ℓ → False := fun ℓ h h' => by
    rw [placedSites_cons, formulaSites_dual] at h
    exact h.elim (fun h => hAΓ ℓ h h') (fun h => hΓΔ ℓ h' h)
  have pA : TestSide (Φ.disjointUnion tΔ)
      (fun ℓ => formulaSites A w ℓ ∨ placedSites Γ ℓ ∨ placedSites Δ ℓ) (fun ℓ => !σ ℓ) :=
    TestSide.union pΦ pΔ hdisA fun ℓ h => by
      rcases h with h | h
      · rw [placedSites_cons] at h
        exact h.elim .inl fun h => .inr (.inl h)
      · exact .inr (.inr h)
  have pB : TestSide (Ψ.disjointUnion tΓ)
      (fun ℓ => formulaSites A w ℓ ∨ placedSites Γ ℓ ∨ placedSites Δ ℓ) σ :=
    TestSide.union pΨ pΓ hdisB fun ℓ h => by
      rcases h with h | h
      · rw [placedSites_cons, formulaSites_dual] at h
        exact h.elim .inl fun h => .inr (.inr h)
      · exact .inr (.inl h)
  -- an inert ray of one side meets no inert ray of the other
  have hw : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t s : Term signature},
      (Ψ.disjointUnion tΓ).rayRef k p = some (siteRay (σ ℓ) ℓ t) →
        (Φ.disjointUnion tΔ).rayRef k' p' = some (siteRay (!σ ℓ) ℓ s) → False := by
    intro ℓ k p k' p' t s hB hA
    rw [RawConstellation.rayRef_disjointUnion] at hB hA
    split at hB <;> split at hA
    · -- `Ψ` and `Φ`: at the sites of `A`
      have h₁ := (hΨ.1.2.rayRef_siteRay hB).2
      have h₂ := (hΦ.1.2.rayRef_siteRay hA).2
      rw [placedSites_cons, formulaSites_dual] at h₁
      rw [placedSites_cons] at h₂
      have hAw : formulaSites A w ℓ := h₂.elim id fun h₂ => h₁.elim id fun h₁ =>
        (hΓΔ ℓ h₂ h₁).elim
      have e₁ : placedSign ((A, w) :: Γ) ℓ = leafSign A w ℓ :=
        placedSign_eq_leafSign hapΦ (c := (A, w)) List.mem_cons_self hAw
      have e₂ : placedSign ((A.dual, w) :: Δ) ℓ = !leafSign A w ℓ := by
        rw [placedSign_eq_leafSign hapΨ (c := (A.dual, w)) List.mem_cons_self
          (by rw [hsitesΨ]; exact hAw), leafSign_dual A w hAw]
      rw [σA ℓ hAw] at hB hA
      cases hp : leafSign A w ℓ with
      | false =>
        rw [hp] at hB hA e₂
        exact placed_no_negativeRay_of_placedSign hapΨ hΨ (e₂.trans rfl) hB
      | true =>
        rw [hp] at hA e₁
        exact placed_no_negativeRay_of_placedSign hapΦ hΦ e₁ hA
    · -- `Ψ` and `tΔ`: at the sites of `Δ`
      have h₁ := (hΨ.1.2.rayRef_siteRay hB).2
      have h₂ : placedSites Δ ℓ := ((placedTests_located Δ htΔ).rayRef_siteRay hA).2
      have e₁ : placedSign ((A.dual, w) :: Δ) ℓ = placedSign Δ ℓ :=
        placedSign_cons_of_placedSites hapΨ h₂
      rw [σΔ ℓ h₂] at hB hA
      cases hr : placedSign Δ ℓ with
      | false =>
        rw [hr] at hA
        exact placedTests_no_negativeRay Δ hapΨ.tail htΔ hr hA
      | true =>
        rw [hr] at hB
        exact placed_no_negativeRay_of_placedSign hapΨ hΨ (e₁.trans hr) hB
    · -- `tΓ` and `Φ`: at the sites of `Γ`
      have h₁ : placedSites Γ ℓ := ((placedTests_located Γ htΓ).rayRef_siteRay hB).2
      have e₁ : placedSign ((A, w) :: Γ) ℓ = placedSign Γ ℓ :=
        placedSign_cons_of_placedSites hapΦ h₁
      rw [σΓ ℓ h₁] at hB hA
      cases hq : placedSign Γ ℓ with
      | false =>
        rw [hq] at hB
        exact placedTests_no_negativeRay Γ hapΦ.tail htΓ hq hB
      | true =>
        rw [hq] at hA
        exact placed_no_negativeRay_of_placedSign hapΦ hΦ (e₁.trans hq) hA
    · -- `tΓ` and `tΔ`: no shared site
      exact hΓΔ ℓ ((placedTests_located Γ htΓ).rayRef_siteRay hB).2
        ((placedTests_located Δ htΔ).rayRef_siteRay hA).2
  -- the weakly site-matched union and its forest
  have H : WeakSiteMatched (Φ.disjointUnion tΔ) (Ψ.disjointUnion tΓ) σ (fun ℓ => !σ ℓ) N :=
    { uniqueA := ⟨fun h h' => pA.uniq (by rw [Bool.not_not]; exact h)
        (by rw [Bool.not_not]; exact h')⟩
      uniqueB := ⟨pB.uniq⟩
      links := fun hl => designated_links pA pB hw hl
      keyA := fun ⟨_, _, h⟩ => hN _ (pA.loc.rayRef_siteRay h).2
      keyB := fun ⟨_, _, h⟩ => hN _ (pB.loc.rayRef_siteRay h).2 }
  have ePΦ : starPartition (Φ.disjointUnion tΔ) σ =
      SitePartition.union (starPartition Φ (placedSign ((A, w) :: Γ)))
        (starPartition tΔ fun ℓ => !placedSign Δ ℓ) := by
    rw [starPartition_disjointUnion, starPartition_congr hΦ.1.2 (s := σ)
        (s' := placedSign ((A, w) :: Γ)) (fun ℓ hℓ => (σΦ ℓ hℓ).symm),
      starPartition_congr (placedTests_located Δ htΔ) (s := σ) (s' := fun ℓ => !placedSign Δ ℓ)
        (fun ℓ hℓ => σΔ ℓ hℓ)]
  have ePΨ : starPartition (Ψ.disjointUnion tΓ) (fun ℓ => !σ ℓ) =
      SitePartition.union (starPartition Ψ (placedSign ((A.dual, w) :: Δ)))
        (starPartition tΓ fun ℓ => !placedSign Γ ℓ) := by
    rw [starPartition_disjointUnion, starPartition_congr hΨ.1.2 (s := fun ℓ => !σ ℓ)
        (s' := placedSign ((A.dual, w) :: Δ)) (fun ℓ hℓ => by rw [σΨ ℓ hℓ, Bool.not_not]),
      starPartition_congr (placedTests_located Γ htΓ) (s := fun ℓ => !σ ℓ)
        (s' := fun ℓ => !placedSign Γ ℓ) (fun ℓ hℓ => by rw [σΓ ℓ hℓ])]
  have hc := cut_comp_orth hapΨ hN₂ hΨ htΔ
  have qΦ : IsPart (starPartition Φ (placedSign ((A, w) :: Γ))) :=
    isPart_starPartition ⟨fun h₁ h₂ => placed_memberSign_unique hapΦ hΦ h₁ h₂⟩
  have qΨ : IsPart (starPartition Ψ (placedSign ((A.dual, w) :: Δ))) :=
    isPart_starPartition ⟨fun h₁ h₂ => placed_memberSign_unique hapΨ hΨ h₁ h₂⟩
  have hf := forest_cut hAΓ hAΔ hΓΔ qΦ qΨ (isPart_starPartition ⟨pΓ₀.uniq⟩)
    (isPart_starPartition ⟨pΔ₀.uniq⟩)
    (fun ℓ h => by have := hΦ.1.2.mem_of_starPartition h; rw [placedSites_cons] at this; exact this)
    (fun ℓ h => by
      have := hΨ.1.2.mem_of_starPartition h
      rw [placedSites_cons, formulaSites_dual] at this
      exact this)
    (fun ℓ h => (placedTests_located Γ htΓ).mem_of_starPartition h)
    (fun ℓ h => (placedTests_located Δ htΔ).mem_of_starPartition h) hN hc.1
    (cut_forest_right hapΦ hN₁ hΦ htΓ (isPart_comp qΨ (isPart_starPartition ⟨pΔ₀.uniq⟩))
      (fun ℓ h => h.1) hc.2)
  have := H.dependencyAcyclic (by rw [ePΦ, ePΨ]; exact forest_symm hf)
  exact this

end Acyclic

end TranscendentalSyntax.MLL.ProbeFrozenCut
