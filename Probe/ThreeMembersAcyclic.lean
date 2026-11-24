import Probe.PlacedPerm
import Probe.SignedSides
import Probe.ThreeMemberPartitions
import Probe.BlockTrees

/-!
# Probe (research only, #58 C3): the three-member union is acyclic

Stage T3 of the block-decomposition probes (branch `research/c3-v0-formula-associativity`), its
acyclicity. For a member `Φ` of `⊢ A, Γ`, a member `Ψ` of `⊢ A^⊥, B, Δ'`, a member `Ω` of
`⊢ B^⊥, Δ`, and tests `tΓ`, `tΔ'`, `tΔ` of the contexts, the union of the two members with the cut
at `A`, the cut at `B` and the tests is acyclic (`three_members_acyclic`), in the grouping by sides
`(Φ ⊎ (Ω ⊎ tΔ')) ⊎ ((Ψ ⊎ tΔ) ⊎ tΓ)`.

All links join the two sides (`signed_acyclic`, the two-sided lemma of `Probe.SignedSides`). The
forest of the sides' star partitions is FC1's composition one level up: the right object at `A` is
composed through `B` (`compose_right_object`, with the test partitions of `Ψ`'s placement obtained
from the witnesses of `A`, from the composed partition at `B` (a test partition of `B`), and from
the test of `Δ'`), and then `forest_cut_gen` at `A` with `Φ`'s side.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged. No `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open SitePartition (Part IsPart Tree Forest Orth Wit Dom NoEmpty TestFamily Setting comp
  tree_compose isPart_comp isPart_union wit_basic wit_nonempty forest_symm)
open ProbeFormulaAssociativity (placed_starPartition_orth placed_memberSign_unique)
open ProbeBlockDecomposition (placed_partition_tree placedSites_append_apart)
open LocalisedStellar.BlockFacts (placedSign_append_left placedSign_append_right)

/-! ## The apartness of a three-member configuration -/

section Interface

variable {A B : Formula} {w v : SequentVertex} {Γ Δ' Δ : Placement}

/-- **The apart interfaces of a configuration of two cuts**: `A` at `w`, `B` at `v`, and the
contexts `Γ`, `Δ'`, `Δ` all apart; the sub-placements of the members and of the cuts are apart, and
the site sets are. -/
structure CutInterface (A B : Formula) (w v : SequentVertex) (Γ Δ' Δ : Placement) : Prop where
  hΦ : PlacedApart ((A, w) :: Γ)
  hΨ : PlacedApart ((A.dual, w) :: (B, v) :: Δ')
  hΨB : PlacedApart ((B, v) :: (A.dual, w) :: Δ')
  hΩ : PlacedApart ((B.dual, v) :: Δ)
  hA : PlacedApart ((A.dual, w) :: (Δ' ++ Δ))
  hΓΔ : PlacedApart (Γ ++ (Δ' ++ Δ))
  hmix : PlacedApart (((A, w) :: Γ) ++ ((B.dual, v) :: Δ))
  hΔ'Δ : PlacedApart (Δ' ++ Δ)
  ab : Apart (formulaSites A w) (formulaSites B v)
  aΓ : Apart (formulaSites A w) (placedSites Γ)
  aΔ' : Apart (formulaSites A w) (placedSites Δ')
  aΔ : Apart (formulaSites A w) (placedSites Δ)
  bΓ : Apart (formulaSites B v) (placedSites Γ)
  bΔ' : Apart (formulaSites B v) (placedSites Δ')
  bΔ : Apart (formulaSites B v) (placedSites Δ)
  ΓΔ' : Apart (placedSites Γ) (placedSites Δ')
  ΓΔ : Apart (placedSites Γ) (placedSites Δ)
  Δ'Δ : Apart (placedSites Δ') (placedSites Δ)

/-- **The sites of two apart sub-placements are apart.** -/
theorem apart_of_snd_sublist {Θ Θ₁ Θ₂ : Placement} (h : PlacedApart Θ)
    (s : (Θ₁.map Prod.snd ++ Θ₂.map Prod.snd).Sublist (Θ.map Prod.snd)) :
    Apart (placedSites Θ₁) (placedSites Θ₂) :=
  placedSites_append_apart (placedApart_of_snd_sublist (Θ := Θ) (Θ' := Θ₁ ++ Θ₂)
    (by rw [List.map_append]; exact s) h)

theorem cutInterface (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ)))) :
    CutInterface A B w v Γ Δ' Δ := by
  have sA : placedSites [(A, w)] = formulaSites A w := BlockFacts.placedSites_singleton A w
  have sB : placedSites [(B, v)] = formulaSites B v := BlockFacts.placedSites_singleton B v
  have fΦ : PlacedApart ((A, w) :: Γ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons_cons w (.cons v (List.sublist_append_left _ _))) hap
  have fΨ : PlacedApart ((A.dual, w) :: (B, v) :: Δ') := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons_cons w (.cons_cons v ((List.sublist_append_left _ _).trans
      (List.sublist_append_right _ _)))) hap
  have fΩ : PlacedApart ((B.dual, v) :: Δ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons w (.cons_cons v ((List.sublist_append_right _ _).trans
      (List.sublist_append_right _ _)))) hap
  have fA : PlacedApart ((A.dual, w) :: (Δ' ++ Δ)) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons_cons w (.cons v (List.sublist_append_right _ _))) hap
  have fΓΔ : PlacedApart (Γ ++ (Δ' ++ Δ)) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons w (.cons v (List.Sublist.refl _))) hap
  have fmix₀ : PlacedApart ((A, w) :: (B.dual, v) :: (Γ ++ Δ)) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons_cons w (.cons_cons v ((List.Sublist.refl _).append
      (List.sublist_append_right _ _)))) hap
  have fmix : PlacedApart (((A, w) :: Γ) ++ ((B.dual, v) :: Δ)) :=
    placedApart_perm (((List.perm_middle (l₁ := Γ) (a := (B.dual, v)) (l₂ := Δ)).symm).cons (A, w))
      fmix₀
  have e : ∀ {Θ₁ Θ₂ : Placement}, (Θ₁.map Prod.snd ++ Θ₂.map Prod.snd).Sublist
      (((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))).map Prod.snd) →
        Apart (placedSites Θ₁) (placedSites Θ₂) := fun s => apart_of_snd_sublist hap s
  have ab : Apart (placedSites [(A, w)]) (placedSites [(B, v)]) := e (by
    simp only [List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append]
    exact .cons_cons w (.cons_cons v (List.nil_sublist _)))
  have aΓ : Apart (placedSites [(A, w)]) (placedSites Γ) := e (by
    simp only [List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append]
    exact .cons_cons w (.cons v (List.sublist_append_left _ _)))
  have aΔ' : Apart (placedSites [(A, w)]) (placedSites Δ') := e (by
    simp only [List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append]
    exact .cons_cons w (.cons v ((List.sublist_append_left _ _).trans
      (List.sublist_append_right _ _))))
  have aΔ : Apart (placedSites [(A, w)]) (placedSites Δ) := e (by
    simp only [List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append]
    exact .cons_cons w (.cons v ((List.sublist_append_right _ _).trans
      (List.sublist_append_right _ _))))
  have bΓ : Apart (placedSites [(B, v)]) (placedSites Γ) := e (by
    simp only [List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append]
    exact .cons w (.cons_cons v (List.sublist_append_left _ _)))
  have bΔ' : Apart (placedSites [(B, v)]) (placedSites Δ') := e (by
    simp only [List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append]
    exact .cons w (.cons_cons v ((List.sublist_append_left _ _).trans
      (List.sublist_append_right _ _))))
  have bΔ : Apart (placedSites [(B, v)]) (placedSites Δ) := e (by
    simp only [List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append]
    exact .cons w (.cons_cons v ((List.sublist_append_right _ _).trans
      (List.sublist_append_right _ _))))
  have fΓΔ' : PlacedApart (Γ ++ Δ') := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons w (.cons v ((List.Sublist.refl _).append
      (List.sublist_append_left _ _)))) hap
  have fΓΔ'' : PlacedApart (Γ ++ Δ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons w (.cons v ((List.Sublist.refl _).append
      (List.sublist_append_right _ _)))) hap
  have fΔ'Δ : PlacedApart (Δ' ++ Δ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons w (.cons v (List.sublist_append_right _ _))) hap
  exact {
    hΦ := fΦ, hΨ := fΨ, hΩ := fΩ, hA := fA, hΓΔ := fΓΔ, hmix := fmix, hΔ'Δ := fΔ'Δ
    hΨB := placedApart_perm (List.Perm.swap _ _ _) fΨ
    ab := fun ℓ h h' => by rw [sA, sB] at ab; exact ab ℓ h h'
    aΓ := fun ℓ h h' => by rw [sA] at aΓ; exact aΓ ℓ h h'
    aΔ' := fun ℓ h h' => by rw [sA] at aΔ'; exact aΔ' ℓ h h'
    aΔ := fun ℓ h h' => by rw [sA] at aΔ; exact aΔ ℓ h h'
    bΓ := fun ℓ h h' => by rw [sB] at bΓ; exact bΓ ℓ h h'
    bΔ' := fun ℓ h h' => by rw [sB] at bΔ'; exact bΔ' ℓ h h'
    bΔ := fun ℓ h h' => by rw [sB] at bΔ; exact bΔ ℓ h h'
    ΓΔ' := placedSites_append_apart fΓΔ'
    ΓΔ := placedSites_append_apart fΓΔ''
    Δ'Δ := placedSites_append_apart fΔ'Δ }

end Interface

/-! ## The composed partition of one cut, in full -/

section Composed

variable {A : Formula} {w : SequentVertex} {Δ : Placement}

/-- **The whole of FC1's composition lemma for the right member of a cut** (`cut_comp_orth`, with
the contraction's `NoEmpty` part): for a member `Ψ` of `⊢ A^⊥, Δ` and a test `tΔ` of `Δ`, the star
partitions form a forest with no component missing the sites of `A`, and the composed partition at
`A` is orthogonal to the witness partitions of `A`. -/
theorem cut_comp_full (hapΨ : PlacedApart ((A.dual, w) :: Δ)) {N : Nat}
    (hN : ∀ ℓ, placedSites ((A.dual, w) :: Δ) ℓ → ℓ.key < N) {Ψ tΔ : RawConstellation signature}
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) (htΔ : placedTests Δ tΔ) :
    Forest N (starPartition Ψ (placedSign ((A.dual, w) :: Δ)))
        (starPartition tΔ fun ℓ => !placedSign Δ ℓ) ∧
      NoEmpty (starPartition Ψ (placedSign ((A.dual, w) :: Δ)))
        (starPartition tΔ fun ℓ => !placedSign Δ ℓ) (formulaSites A w) ∧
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
      NoEmpty (starPartition Ψ (placedSign ((A.dual, w) :: Δ)))
        (starPartition tΔ fun ℓ => !placedSign Δ ℓ) (formulaSites A w) ∧
      Tree N (comp (starPartition Ψ (placedSign ((A.dual, w) :: Δ)))
        (starPartition tΔ fun ℓ => !placedSign Δ ℓ) (formulaSites A w)) W := fun {W} hW => by
    obtain ⟨x, hx⟩ := SitePartition.formulaSites_nonempty A w
    exact tree_compose (hS hW) hNs (cut_tree_left hapΨ hN hΨ htΔ hW)
      ⟨x, .inl ((wit_basic hW).2.2 x hx)⟩
  obtain ⟨W₀, h₀⟩ := wit_nonempty A w
  exact ⟨(hcomp h₀).1, (hcomp h₀).2.1, fun W hW => (hcomp hW).2.2.symm⟩

/-- **A witness partition of `A` is orthogonal to those of `A^⊥`** (it is the star partition of a
test of `A^⊥`). -/
theorem wit_orth_dual {W : Part} (hW : Wit A w W) {N : Nat}
    (hN : ∀ ℓ, formulaSites A w ℓ → ℓ.key < N) : Orth N (Wit A.dual w) W := by
  obtain ⟨u, hu, e⟩ := exists_dual_test_realising hW
  have hN' : ∀ ℓ, formulaSites A.dual w ℓ → ℓ.key < N := fun ℓ h =>
    hN ℓ (by rwa [formulaSites_dual] at h)
  have hσ : HasLeafSigns (leafSign A.dual w) A.dual w :=
    hasLeafSigns_of_agree _ A.dual w fun _ _ => rfl
  rw [← e]
  exact tests_starPartition_orth hσ hN' hu

end Composed

/-! ## The forest of the three-member configuration -/

section Forest

variable {A B : Formula} {w v : SequentVertex} {Γ Δ' Δ : Placement}

/-- **The forest of the sides of the three-member configuration**: the star partitions of
`Ψ` and of the tests of `Δ` and of `Γ`, against those of `Φ`, `Ω` and the test of `Δ'`. -/
theorem three_members_forest (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Φ Ψ Ω tΓ tΔ' tΔ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω)
    (htΓ : placedTests Γ tΓ) (htΔ' : placedTests Δ' tΔ') (htΔ : placedTests Δ tΔ) {N : Nat}
    (hN : ∀ ℓ, formulaSites A w ℓ ∨ formulaSites B v ℓ ∨ placedSites Γ ℓ ∨ placedSites Δ' ℓ ∨
      placedSites Δ ℓ → ℓ.key < N) :
    Forest N
      (SitePartition.union (SitePartition.union (starPartition Ψ (placedSign
        ((A.dual, w) :: (B, v) :: Δ'))) (starPartition tΔ fun ℓ => !placedSign Δ ℓ))
        (starPartition tΓ fun ℓ => !placedSign Γ ℓ))
      (SitePartition.union (starPartition Φ (placedSign ((A, w) :: Γ)))
        (SitePartition.union (starPartition Ω (placedSign ((B.dual, v) :: Δ)))
          (starPartition tΔ' fun ℓ => !placedSign Δ' ℓ))) := by
  have I := cutInterface hap
  -- sites of the members' and the tests' partitions
  have nA : ∀ ℓ, formulaSites A w ℓ → ℓ.key < N := fun ℓ h => hN ℓ (.inl h)
  have nB : ∀ ℓ, formulaSites B v ℓ → ℓ.key < N := fun ℓ h => hN ℓ (.inr (.inl h))
  have nΓ : ∀ ℓ, placedSites Γ ℓ → ℓ.key < N := fun ℓ h => hN ℓ (.inr (.inr (.inl h)))
  have nΔ' : ∀ ℓ, placedSites Δ' ℓ → ℓ.key < N := fun ℓ h => hN ℓ (.inr (.inr (.inr (.inl h))))
  have nΔ : ∀ ℓ, placedSites Δ ℓ → ℓ.key < N := fun ℓ h => hN ℓ (.inr (.inr (.inr (.inr h))))
  have hNΦ : ∀ ℓ, placedSites ((A, w) :: Γ) ℓ → ℓ.key < N := fun ℓ h => by
    rw [placedSites_cons] at h
    exact h.elim (nA ℓ) (nΓ ℓ)
  have hNΨ : ∀ ℓ, placedSites ((A.dual, w) :: (B, v) :: Δ') ℓ → ℓ.key < N := fun ℓ h => by
    rw [placedSites_cons, placedSites_cons, formulaSites_dual] at h
    exact h.elim (nA ℓ) fun h => h.elim (nB ℓ) (nΔ' ℓ)
  have hNΩ : ∀ ℓ, placedSites ((B.dual, v) :: Δ) ℓ → ℓ.key < N := fun ℓ h => by
    rw [placedSites_cons, formulaSites_dual] at h
    exact h.elim (nB ℓ) (nΔ ℓ)
  have hapΔ' : PlacedApart Δ' := I.hΨ.tail.tail
  have hapΔ : PlacedApart Δ := I.hΩ.tail
  have hapΓ : PlacedApart Γ := I.hΦ.tail
  have pΔ : TestSide tΔ (placedSites Δ) (placedSign Δ) := (placedTests_facts Δ hapΔ nΔ htΔ).1
  have pΔ' : TestSide tΔ' (placedSites Δ') (placedSign Δ') :=
    (placedTests_facts Δ' hapΔ' nΔ' htΔ').1
  have pΓ : TestSide tΓ (placedSites Γ) (placedSign Γ) := (placedTests_facts Γ hapΓ nΓ htΓ).1
  have fΔ' : TestFamily N Δ' (starPartition tΔ' fun ℓ => !placedSign Δ' ℓ) :=
    (placedTests_facts Δ' hapΔ' nΔ' htΔ').2.2.1
  -- the partitions
  let PΦ := starPartition Φ (placedSign ((A, w) :: Γ))
  let PΨ := starPartition Ψ (placedSign ((A.dual, w) :: (B, v) :: Δ'))
  let PΩ := starPartition Ω (placedSign ((B.dual, v) :: Δ))
  let PtΔ := starPartition tΔ fun ℓ => !placedSign Δ ℓ
  let PtΔ' := starPartition tΔ' fun ℓ => !placedSign Δ' ℓ
  let PtΓ := starPartition tΓ fun ℓ => !placedSign Γ ℓ
  have qΦ : IsPart PΦ := isPart_starPartition ⟨fun h₁ h₂ => placed_memberSign_unique I.hΦ hΦ h₁ h₂⟩
  have qΨ : IsPart PΨ := isPart_starPartition ⟨fun h₁ h₂ => placed_memberSign_unique I.hΨ hΨ h₁ h₂⟩
  have qΩ : IsPart PΩ := isPart_starPartition ⟨fun h₁ h₂ => placed_memberSign_unique I.hΩ hΩ h₁ h₂⟩
  have qΔ : IsPart PtΔ := isPart_starPartition ⟨pΔ.uniq⟩
  have qΔ' : IsPart PtΔ' := isPart_starPartition ⟨pΔ'.uniq⟩
  have qΓ : IsPart PtΓ := isPart_starPartition ⟨pΓ.uniq⟩
  have dΦ : ∀ ℓ, PΦ ℓ ℓ → formulaSites A w ℓ ∨ placedSites Γ ℓ := fun ℓ h => by
    have := hΦ.1.2.mem_of_starPartition h
    rwa [placedSites_cons] at this
  have dΨ : ∀ ℓ, PΨ ℓ ℓ → formulaSites A w ℓ ∨ formulaSites B v ℓ ∨ placedSites Δ' ℓ :=
    fun ℓ h => by
      have := hΨ.1.2.mem_of_starPartition h
      rw [placedSites_cons, placedSites_cons, formulaSites_dual] at this
      exact this
  have dΩ : ∀ ℓ, PΩ ℓ ℓ → formulaSites B v ℓ ∨ placedSites Δ ℓ := fun ℓ h => by
    have := hΩ.1.2.mem_of_starPartition h
    rw [placedSites_cons, formulaSites_dual] at this
    exact this
  have dΔ : ∀ ℓ, PtΔ ℓ ℓ → placedSites Δ ℓ := fun ℓ h =>
    (placedTests_located Δ htΔ).mem_of_starPartition h
  have dΔ' : ∀ ℓ, PtΔ' ℓ ℓ → placedSites Δ' ℓ := fun ℓ h =>
    (placedTests_located Δ' htΔ').mem_of_starPartition h
  have dΓ : ∀ ℓ, PtΓ ℓ ℓ → placedSites Γ ℓ := fun ℓ h =>
    (placedTests_located Γ htΓ).mem_of_starPartition h
  have aΔ'Δ : Apart (placedSites Δ) (placedSites Δ') := fun ℓ h h' => I.Δ'Δ ℓ h' h
  -- the composed partition at `B`, for `Ω`'s context
  obtain ⟨fΩ, neΩ, oΩ⟩ := cut_comp_full I.hΩ hNΩ hΩ htΔ
  -- the test partitions of `Ψ`'s placement, for every witness of `A`
  have hTree : ∀ W, Wit A w W → Tree N (SitePartition.union W (SitePartition.union
      (comp PΩ PtΔ (formulaSites B v)) PtΔ')) PΨ := fun W hW => by
    obtain ⟨qW, dW, cW⟩ := wit_basic hW
    obtain ⟨x, hx⟩ := SitePartition.formulaSites_nonempty A w
    have hP : TestFamily N ((A.dual, w) :: (B, v) :: Δ') (SitePartition.union W
        (SitePartition.union (comp PΩ PtΔ (formulaSites B v)) PtΔ')) :=
      ⟨W, _, qW, fun ℓ h => by rw [formulaSites_dual]; exact dW ℓ h, wit_orth_dual hW nA,
        ⟨comp PΩ PtΔ (formulaSites B v), PtΔ', isPart_comp qΩ qΔ, fun ℓ h => h.1, oΩ, fΔ', rfl⟩,
        rfl⟩
    exact placed_partition_tree I.hΨ hNΨ hP qΨ (fun ℓ h => hΨ.1.2.mem_of_starPartition h)
      (placed_starPartition_orth I.hΨ (List.cons_ne_nil _ _) hNΨ hΨ)
      ⟨x, .inl (.inl (cW x hx))⟩
  -- the right object at `A`, through `B`
  have right := compose_right_object I.ab I.aΔ I.aΔ' I.bΔ I.bΔ' aΔ'Δ
    (WA := Wit A w) (fun W hW => ⟨(wit_basic hW).1, (wit_basic hW).2.1,
      let ⟨x, hx⟩ := SitePartition.formulaSites_nonempty A w
      ⟨x, (wit_basic hW).2.2 x hx⟩⟩) (wit_nonempty A w) qΨ qΩ qΔ qΔ' dΨ dΩ dΔ dΔ'
    (fun ℓ h => by
      rcases h with h | h | h | h
      · exact nA ℓ h
      · exact nB ℓ h
      · exact nΔ ℓ h
      · exact nΔ' ℓ h) fΩ neΩ hTree
  -- `Φ`'s side
  have qΨΔ : IsPart (SitePartition.union PΨ PtΔ) := isPart_union qΨ qΔ fun ℓ h h' =>
    (dΨ ℓ h).elim (fun h => I.aΔ ℓ h (dΔ ℓ h')) (fun h => h.elim (fun h => I.bΔ ℓ h (dΔ ℓ h'))
      (fun h => I.Δ'Δ ℓ h (dΔ ℓ h')))
  have qΩΔ' : IsPart (SitePartition.union PΩ PtΔ') := isPart_union qΩ qΔ' fun ℓ h h' =>
    (dΩ ℓ h).elim (fun h => I.bΔ' ℓ h (dΔ' ℓ h')) (fun h => I.Δ'Δ ℓ (dΔ' ℓ h') h)
  have φside := cut_forest_right I.hΦ hNΦ hΦ htΓ (isPart_comp qΨΔ qΩΔ') (fun ℓ h => h.1) right.2
  -- the whole
  refine forest_cut_gen (RQ := fun ℓ => formulaSites B v ℓ ∨ placedSites Δ' ℓ ∨ placedSites Δ ℓ)
    I.aΓ (fun ℓ h h' => ?_) qΨΔ qΩΔ' qΦ qΓ (fun ℓ h => ?_) (fun ℓ h => ⟨fun h' => ?_, fun h' => ?_⟩)
    dΦ dΓ (fun ℓ h => ?_) right.1 φside
  · exact h.elim (fun h => I.bΓ ℓ h h') (fun h => h.elim (fun h => I.ΓΔ' ℓ h' h)
      (fun h => I.ΓΔ ℓ h' h))
  · exact h.elim (fun h => (dΨ ℓ h).elim .inl (fun h => h.elim (fun h => .inr (.inl h))
      (fun h => .inr (.inr (.inl h))))) (fun h => .inr (.inr (.inr (dΔ ℓ h))))
  · exact h.elim (fun h => (dΩ ℓ h).elim (fun h => I.ab ℓ h' h) (fun h => I.aΔ ℓ h' h))
      (fun h => I.aΔ' ℓ h' (dΔ' ℓ h))
  · exact h.elim (fun h => (dΩ ℓ h).elim (fun h => I.bΓ ℓ h h') (fun h => I.ΓΔ ℓ h' h))
      (fun h => I.ΓΔ' ℓ h' (dΔ' ℓ h))
  · rcases h with ((h | h) | h) | (h | h)
    · exact (dΨ ℓ h).elim (nA ℓ) fun h => h.elim (nB ℓ) (nΔ' ℓ)
    · exact nΔ ℓ (dΔ ℓ h)
    · exact nΓ ℓ (dΓ ℓ h)
    · exact (dΩ ℓ h).elim (nB ℓ) (nΔ ℓ)
    · exact nΔ' ℓ (dΔ' ℓ h)

end Forest

/-! ## The acyclicity of the three-member configuration -/

section Acyclic

variable {A B : Formula} {w v : SequentVertex} {Γ Δ' Δ : Placement}

/-- **T3, acyclicity**: for a member `Φ` of `⊢ A, Γ`, a member `Ψ` of `⊢ A^⊥, B, Δ'` and a member
`Ω` of `⊢ B^⊥, Δ`, with all addresses apart, and tests `tΓ`, `tΔ'`, `tΔ` of the contexts, the union
of the sides `(Φ ⊎ (Ω ⊎ tΔ')) ⊎ ((Ψ ⊎ tΔ) ⊎ tΓ)` is acyclic. -/
theorem three_members_acyclic (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Φ Ψ Ω tΓ tΔ' tΔ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω)
    (htΓ : placedTests Γ tΓ) (htΔ' : placedTests Δ' tΔ') (htΔ : placedTests Δ tΔ) :
    DependencyAcyclic ((Φ.disjointUnion (Ω.disjointUnion tΔ')).disjointUnion
      ((Ψ.disjointUnion tΔ).disjointUnion tΓ)) selectStable := by
  classical
  have I := cutInterface hap
  obtain ⟨N, hN₀⟩ := SitePartition.placed_keys_bounded ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ)))
  have hN : ∀ ℓ, formulaSites A w ℓ ∨ formulaSites B v ℓ ∨ placedSites Γ ℓ ∨ placedSites Δ' ℓ ∨
      placedSites Δ ℓ → ℓ.key < N := fun ℓ h => hN₀ ℓ (by
    rw [placedSites_cons, placedSites_cons, placedSites_append, placedSites_append]
    rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h))))
  have hapΔ' : PlacedApart Δ' := I.hΨ.tail.tail
  have hapΔ : PlacedApart Δ := I.hΩ.tail
  have hapΓ : PlacedApart Γ := I.hΦ.tail
  -- the sites of the members, in their parts
  have eΦ : placedSites ((A, w) :: Γ) = fun ℓ => formulaSites A w ℓ ∨ placedSites Γ ℓ :=
    placedSites_cons A w Γ
  have eΩ : placedSites ((B.dual, v) :: Δ) = fun ℓ => formulaSites B v ℓ ∨ placedSites Δ ℓ := by
    rw [placedSites_cons, formulaSites_dual]
  have eΨ : placedSites ((A.dual, w) :: (B, v) :: Δ') =
      fun ℓ => formulaSites A w ℓ ∨ formulaSites B v ℓ ∨ placedSites Δ' ℓ := by
    rw [placedSites_cons, placedSites_cons, formulaSites_dual]
  -- a common sign map
  let dmix : StableSite → Bool := placedSign (((A, w) :: Γ) ++ ((B.dual, v) :: Δ))
  let d : StableSite → Bool := fun ℓ => if placedSites Δ' ℓ then !placedSign Δ' ℓ else dmix ℓ
  have hd : ∀ ℓ, d ℓ = if placedSites Δ' ℓ then !placedSign Δ' ℓ else dmix ℓ := fun _ => rfl
  have dΔ' : ∀ ℓ, placedSites Δ' ℓ → d ℓ = !placedSign Δ' ℓ := fun ℓ h => by
    rw [hd, ite_eq_left h]
  have dmixOf : ∀ ℓ, ¬ placedSites Δ' ℓ → d ℓ = dmix ℓ := fun ℓ h => by rw [hd, ite_eq_right h]
  have hdΦ : ∀ ℓ, placedSites ((A, w) :: Γ) ℓ → d ℓ = placedSign ((A, w) :: Γ) ℓ := fun ℓ hℓ => by
    have hℓ' := hℓ
    rw [eΦ] at hℓ'
    rw [dmixOf ℓ fun h => hℓ'.elim (fun h' => I.aΔ' ℓ h' h) (fun h' => I.ΓΔ' ℓ h' h)]
    exact placedSign_append_left I.hmix hℓ
  have hdΩ : ∀ ℓ, placedSites ((B.dual, v) :: Δ) ℓ →
      d ℓ = placedSign ((B.dual, v) :: Δ) ℓ := fun ℓ hℓ => by
    have hℓ' := hℓ
    rw [eΩ] at hℓ'
    rw [dmixOf ℓ fun h => hℓ'.elim (fun h' => I.bΔ' ℓ h' h) (fun h' => I.Δ'Δ ℓ h h')]
    exact placedSign_append_right I.hmix hℓ
  have hdΨ : ∀ ℓ, placedSites ((A.dual, w) :: (B, v) :: Δ') ℓ →
      d ℓ = !placedSign ((A.dual, w) :: (B, v) :: Δ') ℓ := fun ℓ hℓ => by
    have hℓ' := hℓ
    rw [eΨ] at hℓ'
    rcases hℓ' with h | h | h
    · have hs : placedSites ((A, w) :: Γ) ℓ := by rw [eΦ]; exact .inl h
      rw [hdΦ ℓ hs, placedSign_eq_leafSign I.hΦ (c := (A, w)) List.mem_cons_self h,
        placedSign_eq_leafSign I.hΨ (c := (A.dual, w)) List.mem_cons_self
          (by rw [formulaSites_dual]; exact h), leafSign_dual A w h, Bool.not_not]
    · have hs : placedSites ((B.dual, v) :: Δ) ℓ := by rw [eΩ]; exact .inl h
      rw [hdΩ ℓ hs, placedSign_eq_leafSign I.hΩ (c := (B.dual, v)) List.mem_cons_self
          (by rw [formulaSites_dual]; exact h), leafSign_dual B v h,
        placedSign_eq_leafSign I.hΨ (c := (B, v)) (List.mem_cons_of_mem _ List.mem_cons_self) h]
    · have hb : placedSites ((B, v) :: Δ') ℓ := by
        rw [placedSites_cons]; exact .inr h
      rw [dΔ' ℓ h, placedSign_cons_of_placedSites I.hΨ hb,
        placedSign_cons_of_placedSites I.hΨ.tail h]
  -- the sides
  have sΦ : SignedSide Φ (placedSites ((A, w) :: Γ)) d :=
    (signedSide_member I.hΦ hΦ).congr fun ℓ hℓ => hdΦ ℓ hℓ
  have sΩ : SignedSide Ω (placedSites ((B.dual, v) :: Δ)) d :=
    (signedSide_member I.hΩ hΩ).congr fun ℓ hℓ => hdΩ ℓ hℓ
  have sΔ' : SignedSide tΔ' (placedSites Δ') d :=
    (signedSide_test hapΔ' htΔ').congr fun ℓ hℓ => dΔ' ℓ hℓ
  have sΨ : SignedSide Ψ (placedSites ((A.dual, w) :: (B, v) :: Δ')) (fun ℓ => !d ℓ) :=
    (signedSide_member I.hΨ hΨ).congr fun ℓ hℓ => by
      show (!d ℓ) = placedSign ((A.dual, w) :: (B, v) :: Δ') ℓ
      rw [hdΨ ℓ hℓ, Bool.not_not]
  have sΔ : SignedSide tΔ (placedSites Δ) (fun ℓ => !d ℓ) :=
    (signedSide_test hapΔ htΔ).congr fun ℓ hℓ => by
      show (!d ℓ) = !placedSign Δ ℓ
      have hs : placedSites ((B.dual, v) :: Δ) ℓ := by rw [eΩ]; exact .inr hℓ
      rw [hdΩ ℓ hs, placedSign_cons_of_placedSites I.hΩ hℓ]
  have sΓ : SignedSide tΓ (placedSites Γ) (fun ℓ => !d ℓ) :=
    (signedSide_test hapΓ htΓ).congr fun ℓ hℓ => by
      show (!d ℓ) = !placedSign Γ ℓ
      have hs : placedSites ((A, w) :: Γ) ℓ := by rw [eΦ]; exact .inr hℓ
      rw [hdΦ ℓ hs, placedSign_cons_of_placedSites I.hΦ hℓ]
  -- the two sides, as unions
  have sΩΔ' : SignedSide (Ω.disjointUnion tΔ')
      (fun ℓ => formulaSites B v ℓ ∨ placedSites Δ ℓ ∨ placedSites Δ' ℓ) d :=
    sΩ.union sΔ' (fun ℓ h h' => by
      rw [eΩ] at h
      exact h.elim (fun h => I.bΔ' ℓ h h') (fun h => I.Δ'Δ ℓ h' h)) (fun ℓ h => by
      rcases h with h | h
      · rw [eΩ] at h
        exact h.elim .inl (fun h => .inr (.inl h))
      · exact .inr (.inr h))
  have sA : SignedSide (Φ.disjointUnion (Ω.disjointUnion tΔ'))
      (fun ℓ => formulaSites A w ℓ ∨ formulaSites B v ℓ ∨ placedSites Γ ℓ ∨ placedSites Δ' ℓ ∨
        placedSites Δ ℓ) d :=
    sΦ.union sΩΔ' (fun ℓ h h' => by
      rw [eΦ] at h
      rcases h with h | h <;> rcases h' with h' | h' | h'
      · exact I.ab ℓ h h'
      · exact I.aΔ ℓ h h'
      · exact I.aΔ' ℓ h h'
      · exact I.bΓ ℓ h' h
      · exact I.ΓΔ ℓ h h'
      · exact I.ΓΔ' ℓ h h') (fun ℓ h => by
      rcases h with h | h
      · rw [eΦ] at h
        exact h.elim .inl fun h => .inr (.inr (.inl h))
      · exact h.elim (fun h => .inr (.inl h)) fun h => h.elim
          (fun h => .inr (.inr (.inr (.inr h)))) (fun h => .inr (.inr (.inr (.inl h)))))
  have sΨΔ : SignedSide (Ψ.disjointUnion tΔ)
      (fun ℓ => formulaSites A w ℓ ∨ formulaSites B v ℓ ∨ placedSites Δ' ℓ ∨ placedSites Δ ℓ)
      (fun ℓ => !d ℓ) :=
    sΨ.union sΔ (fun ℓ h h' => by
      rw [eΨ] at h
      exact h.elim (fun h => I.aΔ ℓ h h') fun h => h.elim (fun h => I.bΔ ℓ h h')
        (fun h => I.Δ'Δ ℓ h h')) (fun ℓ h => by
      rcases h with h | h
      · rw [eΨ] at h
        exact h.elim .inl fun h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h)))
  have sB : SignedSide ((Ψ.disjointUnion tΔ).disjointUnion tΓ)
      (fun ℓ => formulaSites A w ℓ ∨ formulaSites B v ℓ ∨ placedSites Γ ℓ ∨ placedSites Δ' ℓ ∨
        placedSites Δ ℓ) (fun ℓ => !d ℓ) :=
    sΨΔ.union sΓ (fun ℓ h h' => by
      rcases h with h | h | h | h
      · exact I.aΓ ℓ h h'
      · exact I.bΓ ℓ h h'
      · exact I.ΓΔ' ℓ h' h
      · exact I.ΓΔ ℓ h' h) (fun ℓ h => by
      rcases h with h | h
      · rcases h with h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inr (.inl h)))
  -- the star partitions of the sides
  have eA : starPartition (Φ.disjointUnion (Ω.disjointUnion tΔ')) d =
      SitePartition.union (starPartition Φ (placedSign ((A, w) :: Γ)))
        (SitePartition.union (starPartition Ω (placedSign ((B.dual, v) :: Δ)))
          (starPartition tΔ' fun ℓ => !placedSign Δ' ℓ)) := by
    rw [starPartition_disjointUnion, starPartition_disjointUnion,
      starPartition_congr hΦ.1.2 (s := d) (s' := placedSign ((A, w) :: Γ)) hdΦ,
      starPartition_congr hΩ.1.2 (s := d) (s' := placedSign ((B.dual, v) :: Δ)) hdΩ,
      starPartition_congr (placedTests_located Δ' htΔ') (s := d)
        (s' := fun ℓ => !placedSign Δ' ℓ) (fun ℓ hℓ => dΔ' ℓ hℓ)]
  have eB : starPartition ((Ψ.disjointUnion tΔ).disjointUnion tΓ) (fun ℓ => !d ℓ) =
      SitePartition.union (SitePartition.union
        (starPartition Ψ (placedSign ((A.dual, w) :: (B, v) :: Δ')))
        (starPartition tΔ fun ℓ => !placedSign Δ ℓ))
        (starPartition tΓ fun ℓ => !placedSign Γ ℓ) := by
    rw [starPartition_disjointUnion, starPartition_disjointUnion,
      starPartition_congr hΨ.1.2 (s := fun ℓ => !d ℓ)
        (s' := placedSign ((A.dual, w) :: (B, v) :: Δ'))
        (fun ℓ hℓ => by rw [hdΨ ℓ hℓ, Bool.not_not]),
      starPartition_congr (placedTests_located Δ htΔ) (s := fun ℓ => !d ℓ)
        (s' := fun ℓ => !placedSign Δ ℓ) (fun ℓ hℓ => by
          have hs : placedSites ((B.dual, v) :: Δ) ℓ := by rw [eΩ]; exact .inr hℓ
          show (!d ℓ) = !placedSign Δ ℓ
          rw [hdΩ ℓ hs, placedSign_cons_of_placedSites I.hΩ hℓ]),
      starPartition_congr (placedTests_located Γ htΓ) (s := fun ℓ => !d ℓ)
        (s' := fun ℓ => !placedSign Γ ℓ) (fun ℓ hℓ => by
          have hs : placedSites ((A, w) :: Γ) ℓ := by rw [eΦ]; exact .inr hℓ
          show (!d ℓ) = !placedSign Γ ℓ
          rw [hdΦ ℓ hs, placedSign_cons_of_placedSites I.hΦ hℓ])]
  have hf := forest_symm (three_members_forest hap hΦ hΨ hΩ htΓ htΔ' htΔ hN)
  refine signed_acyclic sA sB hN ?_
  rw [eA, eB]
  exact hf

end Acyclic

end TranscendentalSyntax.MLL.ProbeFrozenCut
