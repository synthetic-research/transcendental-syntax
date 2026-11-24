import Probe.ArrowNormalisation
import Probe.RetractionKernel

/-!
# Probe (research only, #58 C3): normalisation, the connectives, and the kernel (F)

For `N` of `Probe/ArrowNormalisation.lean`: the cut of an arrow with the canonical identity at an
entry, relocated back (`normAt`), at a list of entries (`normList`), or at all (`norm`). The laws
hold for all arrows, with no admissibility.

**Connectives** (vi).
- *Unions.* `N` at an entry of one part of a union is the union with `N` of that part, **up to
  presentation** (`normAt_union_left`, `normAt_union_right`, and for lists of entries
  `normList_union_left`, `normList_union_right`): a part with no ray at the interface stays as it is
  (`wiredCut_bystander`).
- *The tensor.* At the entry `(C ⊗ D, w)` of the union of an arrow over `(C, w.l), Γ` and one over
  `(D, w.r), Δ`, `N` is the union of `N` at `C` and `N` at `D` (`normAt_tensor`), by the cut of
  unions (`wiredCut_union`). So `N (f ⊎ g)` is `N f ⊎ N g` (`norm_tensor`).
- *The par.* At the entry `(C ⅋ D, w)`, `N` is `N` at `(C, w.l)` and then at `(D, w.r)`
  (`normAt_par`), by the reduction of the cut of a tensor with a par (`wiredCut_tensor`). So `N` of
  an arrow over `(C ⅋ D, w), Γ` is `N` of it as an arrow over `(C, w.l), (D, w.r), Γ` (`norm_par`).

The laws of the tensor and of the par are **up to `PlainSiteEquivalent`**: the two sides use
different addresses.

**The kernel** (vii). A *context* for an entry `(C, w)` of an arrow is an arrow over `(C^⊥, v), Λ`,
for any address `v` and any placement `Λ` (`EntryContext`). Contexts for a list `cs` of entries of
an arrow over `cs, Γ` are one for each, all the addresses, of the arrow and of the contexts, being
apart (`IsContexts`). In the contexts, the arrow is cut with each, at its entry, one after the other
(`cutWith`). Then:
- in contexts, `N` at their entries does nothing (`cutWith_normList`), by (v);
- `N f` and `N f'`, at a list of entries, are the same exactly when `f` and `f'` are the same in all
  contexts for these entries (`normList_same_iff_contexts`); at one entry
  (`normAt_same_iff_contexts`), and at all (`norm_same_iff_contexts`). In the converse the contexts
  are the canonical identities, at addresses all distinct (`identityContexts`,
  `cutWith_identityContexts`);
- so `N f` is the same as `f` in all contexts (`cutWith_norm`), and it is the only admissible arrow
  that is, up to the equality (`same_norm_of_contexts`).

The same is **`PlainSiteEquivalent`** throughout. No completeness is claimed for other contexts or
other observations.

**The retraction of morphisms is the case of two entries.** Up to `PlainSiteEquivalent`, the
canonical composite of a morphism is `N` of it, relocated to the outer ends of the identities
(`canonicalComposite_same_norm`), and the retraction at the roots is `N` (`rootRetract_same_norm`).
So the laws of `Probe/CanonicalRetraction.lean` and of `Probe/RetractionKernel.lean` (K1) come out
as the ones above for two entries, up to `PlainSiteEquivalent`, and so does the law of
`Probe/MultiplicativeRetraction.lean` for the tensor of two morphisms, with `norm_par` at the input
and `norm_tensor` at the output. Those modules have, besides, the statements up to presentation at
chosen addresses, and K1 with contexts of two entries only; they are not proved again here.

`hMGU` is an argument of the composites. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeNormalisation

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires)
open LocalisedStellar.FrozenCutCoherence (frozenCut frozenContraction_equivalent
  frozenContraction_disjointUnion_right)
open LocalisedStellar.TreeExecution (noSelectedRay_of_apart siteColours)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves mapRays_equiv rename_ray
  apart_comm apart_of_index)
open LocalisedStellar.BlockFacts (swapReloc swapReloc_movesBelow freshIndex)
open ProbeFrozenCut ProbeMultiplicative

/-- Permutations of explicit lists, by counting. -/
local macro "perm_count" : tactic =>
  `(tactic| (rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append,
    List.count_nil, List.cons_append, List.nil_append]; omega))

/-! ## `N` at an entry, with the addresses chosen -/

section Addresses

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {n : Nat} {C : Formula} {w x y : SequentVertex} {Γ : Placement}
  {f : RawConstellation signature} {ρ : SiteRelocation}

/-- The relocation that does nothing. -/
theorem moves_id (Θ : Placement) :
    Moves (SiteRelocation.reindex (fun n => n) fun h => h) Θ Θ :=
  Moves.of_fixed fun _ _ _ => rfl

/-- **`N` at an entry, through any addresses and any relocation back.** -/
theorem cutIdentity_back (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f)
    (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ))
    (hρ : Moves ρ ((C, y) :: Γ) ((C, w) :: Γ)) :
    PlainSiteEquivalent (ρ.relocate (wiredCut hMGU C w x f (etaWires C.dual x y)))
      (normAt hMGU n C w f) := by
  obtain ⟨τ, hτ⟩ := exists_moves (Θ := (C, w) :: Γ) (Θ' := (C, y) :: Γ) rfl hf.apart hap.tail.tail
  have e := (cutIdentity_same hMGU hn hf hap (moves_id _) hτ).relocate ρ
  rw [hf.relocate_self (moves_id _),
    (normAt_isArrow hMGU hn hf).relocate_relocate hτ hρ (moves_id _),
    (normAt_isArrow hMGU hn hf).relocate_self (moves_id _)] at e
  exact e

end Addresses

/-! ## `N` and unions (vi) -/

section Union

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {n : Nat} {C D : Formula} {u w x y : SequentVertex} {Γ Δ : Placement}
  {f g h : RawConstellation signature} {L S : StableSite → Prop}

/-- **A frozen cut with a bystander**: a union whose second part has no ray at the interface is cut
as its first part is, beside the second, up to presentation. -/
theorem frozenCut_bystander (hS : MLL.Apart L S) (hg : Located S g) :
    (frozenCut hMGU L (f.disjointUnion g) h).PresentationEquivalent
      ((frozenCut hMGU L f h).disjointUnion g) := by
  obtain ⟨a⟩ := frozenContraction_equivalent hMGU (L := L)
    ⟨(RawConstellation.disjointUnion_assoc f g h).trans
      (((RawConstellation.PresentationEquiv.refl f).disjointUnion
        (RawConstellation.disjointUnion_comm g h)).trans
        (RawConstellation.disjointUnion_assoc f h g).symm)⟩
  obtain ⟨b⟩ := frozenContraction_disjointUnion_right hMGU (X := f.disjointUnion h) (Y := g)
    (L := L) (noSelectedRay_of_apart hS hg)
  exact ⟨a.trans b⟩

/-- **A wired cut with a bystander.** -/
theorem wiredCut_bystander (hu : MLL.Apart (formulaSites C u) S)
    (hx : MLL.Apart (formulaSites C x) S) (hg : Located S g) :
    (wiredCut hMGU C u x (f.disjointUnion g) h).PresentationEquivalent
      ((wiredCut hMGU C u x f h).disjointUnion g) := by
  obtain ⟨a⟩ := frozenCut_congr hMGU (L := formulaSites C x) (Ψ := h)
    (frozenCut_bystander hMGU (f := f) (h := wiring C u x) hu hg)
    ⟨RawConstellation.PresentationEquiv.refl _⟩
  obtain ⟨b⟩ := frozenCut_bystander hMGU (L := formulaSites C x)
    (f := frozenCut hMGU (formulaSites C u) f (wiring C u x)) (h := h) hx hg
  exact ⟨a.trans b⟩

/-- **(vi) `N` at an entry of the first part of a union**, up to presentation. -/
theorem normAt_union_left (hap : PlacedApart ((C, u) :: (Γ ++ Δ)))
    (hn : IndexLt n ((C, u) :: (Γ ++ Δ))) (hg : placed Δ g) :
    (normAt hMGU n C u (f.disjointUnion g)).PresentationEquivalent
      ((normAt hMGU n C u f).disjointUnion g) := by
  have hu : MLL.Apart (formulaSites C u) (placedSites Δ) := fun ℓ h₁ ⟨c, hc, h₂⟩ =>
    hap.head c (List.mem_append_right _ hc) ℓ (formulaSites_below _ _ h₁)
      (formulaSites_below _ _ h₂)
  have hx : MLL.Apart (formulaSites C (n, [])) (placedSites Δ) := fun ℓ h₁ ⟨c, hc, h₂⟩ =>
    apart_of_index (by
      have := hn c (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
      show n ≠ c.2.1
      omega) ℓ (formulaSites_below _ _ h₁) (formulaSites_below _ _ h₂)
  obtain ⟨e⟩ := wiredCut_bystander hMGU (f := f)
    (h := etaWires C.dual (n, []) (n + 1, [])) hu hx hg.1.2
  have e' := mapRays_equiv (g := (swapReloc ((n + 1, []) : SequentVertex) u).ray)
    (fun π t => rename_ray π.forward t) e
  have hfix : (swapReloc ((n + 1, []) : SequentVertex) u).relocate g = g :=
    FrozenCutRelocation.relocate_fixed hg.1.2 (Moves.of_fixed fun c hc =>
      back_keeps (hn c (List.mem_cons_of_mem _ (List.mem_append_right _ hc)))
        (apart_comm (hap.head c (List.mem_append_right _ hc)))).map_fixed
  have e'' : (normAt hMGU n C u (f.disjointUnion g)).PresentationEquiv
      ((swapReloc ((n + 1, []) : SequentVertex) u).relocate
        ((wiredCut hMGU C u (n, []) f (etaWires C.dual (n, []) (n + 1, []))).disjointUnion g)) :=
    e'
  rw [SiteRelocation.relocate_disjointUnion, hfix] at e''
  exact ⟨e''⟩

/-- **(vi) `N` at an entry of the second part**, up to presentation. -/
theorem normAt_union_right (hap : PlacedApart ((C, u) :: (Γ ++ Δ)))
    (hn : IndexLt n ((C, u) :: (Γ ++ Δ))) (hf : placed Γ f) :
    (normAt hMGU n C u (f.disjointUnion g)).PresentationEquivalent
      (f.disjointUnion (normAt hMGU n C u g)) := by
  have p : ((C, u) :: (Γ ++ Δ)).Perm ((C, u) :: (Δ ++ Γ)) := List.perm_append_comm.cons _
  obtain ⟨a⟩ := normAt_congr_equivalent hMGU (n := n) (C := C) (w := u)
    ⟨RawConstellation.disjointUnion_comm f g⟩
  obtain ⟨b⟩ := normAt_union_left hMGU (f := g) (placedApart_perm p hap) (hn.perm p) hf
  exact ⟨(a.trans b).trans (RawConstellation.disjointUnion_comm _ _)⟩

end Union

/-! ## `N` at a tensor and at a par (vi) -/

section Connectives

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {n : Nat} {E C D : Formula} {w x y : SequentVertex} {Γ Δ : Placement}
  {f g : RawConstellation signature}

/-- **The children of three addresses**, and two contexts, on the two sides. -/
theorem three_children_apart
    (hap : PlacedApart ((E, w) :: (E, x) :: (E, y) :: (Γ ++ Δ))) :
    MLL.Apart
      (placedSites ((C, child w .left) :: (C, child x .left) :: (C, child y .left) :: Γ))
      (placedSites ((D, child w .right) :: (D, child x .right) :: (D, child y .right) :: Δ)) := by
  have hwx : MLL.Apart (Below w) (Below x) := hap.head (E, x) (by simp)
  have hwy : MLL.Apart (Below w) (Below y) := hap.head (E, y) (by simp)
  have hxy : MLL.Apart (Below x) (Below y) := hap.tail.head (E, y) (by simp)
  have hw : ∀ c ∈ Γ ++ Δ, MLL.Apart (Below w) (Below c.2) := fun c hc =>
    hap.head c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
  have hx : ∀ c ∈ Γ ++ Δ, MLL.Apart (Below x) (Below c.2) := fun c hc =>
    hap.tail.head c (List.mem_cons_of_mem _ hc)
  have hy : ∀ c ∈ Γ ++ Δ, MLL.Apart (Below y) (Below c.2) := fun c hc =>
    hap.tail.tail.head c hc
  have hΓΔ : PlacedApart (Γ ++ Δ) := hap.tail.tail.tail
  rintro ℓ ⟨c, hc, h₁⟩ ⟨d, hd, h₂⟩
  have b₁ := formulaSites_below _ _ h₁
  have b₂ := formulaSites_below _ _ h₂
  -- an address of the first side is a left child or is in `Γ`, one of the second a right child or
  -- in `Δ`
  have hc' : (∃ a : SequentVertex, (a = w ∨ a = x ∨ a = y) ∧ c.2 = child a .left) ∨ c ∈ Γ := by
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · exact .inl ⟨w, .inl rfl, rfl⟩
    · exact .inl ⟨x, .inr (.inl rfl), rfl⟩
    · exact .inl ⟨y, .inr (.inr rfl), rfl⟩
    · exact .inr hc
  have hd' : (∃ a : SequentVertex, (a = w ∨ a = x ∨ a = y) ∧ d.2 = child a .right) ∨ d ∈ Δ := by
    simp only [List.mem_cons] at hd
    rcases hd with rfl | rfl | rfl | hd
    · exact .inl ⟨w, .inl rfl, rfl⟩
    · exact .inl ⟨x, .inr (.inl rfl), rfl⟩
    · exact .inl ⟨y, .inr (.inr rfl), rfl⟩
    · exact .inr hd
  rcases hc' with ⟨a, ha, ea⟩ | hc' <;> rcases hd' with ⟨b, hb, eb⟩ | hd'
  · rw [ea] at b₁
    rw [eb] at b₂
    have key : ∀ {s t : SequentVertex}, MLL.Apart (Below s) (Below t) →
        Below (child s .left) ℓ → Below (child t .right) ℓ → False := fun h h₁ h₂ =>
      h ℓ (below_of_child h₁) (below_of_child h₂)
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact apart_children _ ℓ b₁ b₂
    · exact key hwx b₁ b₂
    · exact key hwy b₁ b₂
    · exact key (apart_comm hwx) b₁ b₂
    · exact apart_children _ ℓ b₁ b₂
    · exact key hxy b₁ b₂
    · exact key (apart_comm hwy) b₁ b₂
    · exact key (apart_comm hxy) b₁ b₂
    · exact apart_children _ ℓ b₁ b₂
  · rw [ea] at b₁
    have b₁' := below_of_child b₁
    have hd'' : d ∈ Γ ++ Δ := List.mem_append_right _ hd'
    rcases ha with rfl | rfl | rfl
    · exact hw d hd'' ℓ b₁' b₂
    · exact hx d hd'' ℓ b₁' b₂
    · exact hy d hd'' ℓ b₁' b₂
  · rw [eb] at b₂
    have b₂' := below_of_child b₂
    have hc'' : c ∈ Γ ++ Δ := List.mem_append_left _ hc'
    rcases hb with rfl | rfl | rfl
    · exact hw c hc'' ℓ b₂' b₁
    · exact hx c hc'' ℓ b₂' b₁
    · exact hy c hc'' ℓ b₂' b₁
  · exact (List.pairwise_append.mp hΓΔ).2.2 c hc' d hd' ℓ b₁ b₂

/-- **The children on one side of the three addresses of `N`.** -/
theorem placedApart_branch_three (b : Branch)
    (hap : PlacedApart ((E, w) :: (E, x) :: (E, y) :: Γ)) :
    PlacedApart ((C, child w b) :: (C, child x b) :: (C, child y b) :: Γ) := by
  have hwx : MLL.Apart (Below w) (Below x) := hap.head (E, x) (by simp)
  have hwy : MLL.Apart (Below w) (Below y) := hap.head (E, y) (by simp)
  have hxy : MLL.Apart (Below x) (Below y) := hap.tail.head (E, y) (by simp)
  have key : ∀ {a : SequentVertex}, (∀ c ∈ Γ, MLL.Apart (Below a) (Below c.2)) →
      ∀ c ∈ Γ, MLL.Apart (Below (child a b)) (Below c.2) := fun h c hc ℓ h₁ h₂ =>
    h c hc ℓ (below_of_child h₁) h₂
  refine List.pairwise_cons.mpr ⟨fun c hc => ?_, List.pairwise_cons.mpr ⟨fun c hc => ?_,
    List.pairwise_cons.mpr ⟨fun c hc => ?_, hap.tail.tail.tail⟩⟩⟩
  · simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact apart_children_four hwx b b
    · exact apart_children_four hwy b b
    · exact key (fun c hc => hap.head c (by simp [hc])) c hc
  · simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact apart_children_four hxy b b
    · exact key (fun c hc => hap.tail.head c (by simp [hc])) c hc
  · exact key (fun c hc => hap.tail.tail.head c hc) c hc

/-- **(vi) `N` at a tensor entry of a union**: for an arrow `f` over `(C, w.l), Γ` and an arrow `g`
over `(D, w.r), Δ`, `N` of the union at the entry `(C ⊗ D, w)` is the union of `N f` at `C` and
`N g` at `D`, up to the sites of plain rays. -/
theorem normAt_tensor (hap : PlacedApart ((.tensor C D, w) :: (Γ ++ Δ)))
    (hn : IndexLt n ((.tensor C D, w) :: (Γ ++ Δ)))
    (hf : IsArrow ((C, child w .left) :: Γ) f) (hg : IsArrow ((D, child w .right) :: Δ) g) :
    PlainSiteEquivalent (normAt hMGU n (.tensor C D) w (f.disjointUnion g))
      ((normAt hMGU n C (child w .left) f).disjointUnion
        (normAt hMGU n D (child w .right) g)) := by
  have hap₃ : PlacedApart ((.tensor C D, w) :: (.tensor C D, (n, [])) ::
      (.tensor C D, (n + 1, [])) :: (Γ ++ Δ)) := placedApart_normAt hn hap
  have hS := three_children_apart (C := C) (D := D) hap₃
  have hwx : MLL.Apart (Below w) (Below ((n, []) : SequentVertex)) :=
    hap₃.head (.tensor C D, (n, [])) List.mem_cons_self
  have hΓ : PlacedApart ((.tensor C D, w) :: (.tensor C D, (n, [])) ::
      (.tensor C D, (n + 1, [])) :: Γ) := hap₃.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _
        (List.sublist_append_left _ _))))
  have hΔ : PlacedApart ((.tensor C D, w) :: (.tensor C D, (n, [])) ::
      (.tensor C D, (n + 1, [])) :: Δ) := hap₃.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _
        (List.sublist_append_right _ _))))
  have hC := placedApart_branch_three (C := C) .left hΓ
  have hD := placedApart_branch_three (C := D) .right hΔ
  -- the canonical identity is the union of the two under the children
  have hηC : IsArrow [(C.dual, child (n, []) .left), (C, child (n + 1, []) .left)]
      (etaWires C.dual (child (n, []) .left) (child (n + 1, []) .left)) :=
    (etaWires_isAdmissibleArrow C (hC.tail.head _ List.mem_cons_self)).arrow
  have hηD : IsArrow [(D.dual, child (n, []) .right), (D, child (n + 1, []) .right)]
      (etaWires D.dual (child (n, []) .right) (child (n + 1, []) .right)) :=
    (etaWires_isAdmissibleArrow D (hD.tail.head _ List.mem_cons_self)).arrow
  obtain ⟨e₁⟩ := wiredCut_congr_equivalent hMGU (B := .tensor C D) (b := w) (b' := (n, []))
    (f := f.disjointUnion g) (f' := f.disjointUnion g) ⟨RawConstellation.PresentationEquiv.refl _⟩
    (tensorWires_equivalent C D (n, []) (n + 1, []))
  obtain ⟨e₂⟩ := wiredCut_union hMGU (C := C) (D := D) (u := w) (v := (n, []))
    (f := f) (f' := g) hwx hS
    (fun ℓ h => ⟨(C, child w .left), by simp, h⟩)
    (fun ℓ h => ⟨(C, child (n, []) .left), by simp, h⟩)
    (fun ℓ h => ⟨(D, child w .right), by simp, h⟩)
    (fun ℓ h => ⟨(D, child (n, []) .right), by simp, h⟩)
    (hf.mem.1.2.mono fun ℓ ⟨c, hc, h⟩ => ⟨c, by
      simp only [List.mem_cons] at hc ⊢
      rcases hc with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h)), h⟩)
    (hηC.mem.1.2.mono fun ℓ ⟨c, hc, h⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [formulaSites_dual] at h
        exact ⟨(C, child (n, []) .left), by simp, h⟩
      · exact ⟨(C, child (n + 1, []) .left), by simp, h⟩)
    (hg.mem.1.2.mono fun ℓ ⟨c, hc, h⟩ => ⟨c, by
      simp only [List.mem_cons] at hc ⊢
      rcases hc with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h)), h⟩)
    (hηD.mem.1.2.mono fun ℓ ⟨c, hc, h⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [formulaSites_dual] at h
        exact ⟨(D, child (n, []) .right), by simp, h⟩
      · exact ⟨(D, child (n + 1, []) .right), by simp, h⟩)
  have e₃ := (PlainSiteEquivalent.of_equivalent ⟨e₁.trans e₂⟩).relocate
    (swapReloc ((n + 1, []) : SequentVertex) w)
  rw [SiteRelocation.relocate_disjointUnion] at e₃
  -- each side, relocated back
  have hb := (moves_back hap₃).2
  have kΓ : Moves (swapReloc ((n + 1, []) : SequentVertex) w) Γ Γ := (moves_back hΓ).1
  have kΔ : Moves (swapReloc ((n + 1, []) : SequentVertex) w) Δ Δ := (moves_back hΔ).1
  have hnC : IndexLt n ((C, child w .left) :: Γ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hn (.tensor C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  have hnD : IndexLt n ((D, child w .right) :: Δ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hn (.tensor C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  have e₄ := cutIdentity_back hMGU hnC hf hC (.cons C (hb.child .left) kΓ)
  have e₅ := cutIdentity_back hMGU hnD hg hD (.cons D (hb.child .right) kΔ)
  exact e₃.trans (e₄.disjointUnion e₅)

/-- **The children of three addresses**, in their places. -/
theorem placedApart_six (hap : PlacedApart ((E, w) :: (E, x) :: (E, y) :: Γ)) :
    PlacedApart ((C, child w .left) :: (D, child w .right) :: (C, child x .left) ::
      (D, child x .right) :: (C, child y .left) :: (D, child y .right) :: Γ) := by
  have h₁ : PlacedApart ((C, child w .left) :: (D, child w .right) :: (E, x) :: (E, y) :: Γ) :=
    placedApart_children hap
  have h₂ : PlacedApart ((E, x) :: (C, child w .left) :: (D, child w .right) :: (E, y) :: Γ) :=
    placedApart_perm (by perm_count) h₁
  have h₃ : PlacedApart ((C, child x .left) :: (D, child x .right) :: (C, child w .left) ::
      (D, child w .right) :: (E, y) :: Γ) := placedApart_children h₂
  have h₄ : PlacedApart ((E, y) :: (C, child x .left) :: (D, child x .right) ::
      (C, child w .left) :: (D, child w .right) :: Γ) := placedApart_perm (by perm_count) h₃
  have h₅ : PlacedApart ((C, child y .left) :: (D, child y .right) :: (C, child x .left) ::
      (D, child x .right) :: (C, child w .left) :: (D, child w .right) :: Γ) :=
    placedApart_children h₄
  exact placedApart_perm (by perm_count) h₅

/-- **(vi) `N` at a par entry** is `N` at its two premises, one after the other, up to the sites of
plain rays: an arrow over `(C ⅋ D, w), Γ` is one over `(C, w.l), (D, w.r), Γ` (M0). By the reduction
of the cut of a tensor with a par (`wiredCut_tensor`): the canonical identity of `C ⅋ D` is the
union of those of `C` and `D`. -/
theorem normAt_par (hn : IndexLt n ((.par C D, w) :: Γ)) (hf : IsArrow ((.par C D, w) :: Γ) f) :
    PlainSiteEquivalent (normAt hMGU n (.par C D) w f)
      (normAt hMGU n D (child w .right) (normAt hMGU n C (child w .left) f)) := by
  have hap₃ : PlacedApart ((.par C D, w) :: (.par C D, (n, [])) ::
      (.par C D, (n + 1, [])) :: Γ) := placedApart_normAt hn hf.apart
  have h₆ := placedApart_six (C := C) (D := D) hap₃
  have hf' : IsArrow ((C, child w .left) :: (D, child w .right) :: Γ) f := by
    refine ⟨placedApart_children hf.apart, ?_⟩
    rw [placed_par_cons hMGU hf.apart]
    exact hf.mem
  have hnx : MLL.Apart (Below ((n, []) : SequentVertex)) (Below ((n + 1, []) : SequentVertex)) :=
    hap₃.tail.head (.par C D, (n + 1, [])) List.mem_cons_self
  have hη := (etaWires_isAdmissibleArrow (.par C D) hnx).arrow
  have hηC := (etaWires_isAdmissibleArrow C (apart_children_four hnx .left .left)).arrow
  have hηD := (etaWires_isAdmissibleArrow D (apart_children_four hnx .right .right)).arrow
  -- the cut with the identity, as two cuts
  obtain ⟨e₁⟩ := comp_comm hMGU (identity_placedApart hap₃) hf hη
  obtain ⟨e₂⟩ := wiredCut_congr_equivalent hMGU (B := .tensor C.dual D.dual)
    (b := ((n, []) : SequentVertex)) (b' := w)
    (f := etaWires (.tensor C.dual D.dual) (n, []) (n + 1, []))
    (show (etaWires (.tensor C.dual D.dual) (n, []) (n + 1, [])).PresentationEquivalent _ from
      tensorWires_equivalent C D (n, []) (n + 1, []))
    ⟨RawConstellation.PresentationEquiv.refl f⟩
  have hapT : PlacedApart ((.tensor C.dual D.dual, ((n, []) : SequentVertex)) ::
      (.tensor C.dual D.dual, w) :: ([(C, child (n + 1, []) .left)] ++
        (Γ ++ [(D, child (n + 1, []) .right)]))) := by
    have k₁ : PlacedApart ((.par C D, ((n + 1, []) : SequentVertex)) :: (.par C D, (n, [])) ::
        (.par C D, w) :: Γ) := placedApart_perm (by perm_count) hap₃
    have k₂ : PlacedApart ((C, child (n + 1, []) .left) :: (D, child (n + 1, []) .right) ::
        (.par C D, ((n, []) : SequentVertex)) :: (.par C D, w) :: Γ) := placedApart_children k₁
    have k₃ : PlacedApart ((.par C D, ((n, []) : SequentVertex)) :: (.par C D, w) ::
        ([(C, child (n + 1, []) .left)] ++ (Γ ++ [(D, child (n + 1, []) .right)]))) :=
      placedApart_perm (by perm_count) k₂
    exact placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _) k₃
  have hh : placed (((Formula.tensor C.dual D.dual).dual, w) :: Γ) f := by
    show placed ((.par C.dual.dual D.dual.dual, w) :: Γ) f
    rw [Formula.dual_dual, Formula.dual_dual]
    exact hf.mem
  obtain ⟨e₃⟩ := (wiredCut_tensor hMGU hapT hηC.mem hηD.mem hh).1
  have hapC : PlacedApart ((C, child w .left) :: (C, child (n, []) .left) ::
      (C, child (n + 1, []) .left) :: (D, child w .right) :: Γ) :=
    (placedApart_perm (by perm_count) h₆ : PlacedApart ((C, child w .left) ::
      (C, child (n, []) .left) :: (C, child (n + 1, []) .left) :: (D, child w .right) ::
      (Γ ++ [(D, child (n, []) .right), (D, child (n + 1, []) .right)]))).sublist
      (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.sublist_append_left _ _)))))
  have e₄ := comp_comm hMGU (identity_placedApart hapC) hf' hηC
  have hY := cutIdentity_isArrow hMGU hapC hf'
  have hY' : IsArrow ((D, child w .right) :: (Γ ++ [(C, child (n + 1, []) .left)]))
      (wiredCut hMGU C (child w .left) (child (n, []) .left) f
        (etaWires C.dual (child (n, []) .left) (child (n + 1, []) .left))) := hY
  have hapD : PlacedApart ((D, child w .right) :: (D, child (n, []) .right) ::
      (D, child (n + 1, []) .right) :: (Γ ++ [(C, child (n + 1, []) .left)])) :=
    (placedApart_perm (by perm_count) h₆ : PlacedApart ((D, child w .right) ::
      (D, child (n, []) .right) :: (D, child (n + 1, []) .right) ::
      ((Γ ++ [(C, child (n + 1, []) .left)]) ++
        [(C, child w .left), (C, child (n, []) .left)]))).sublist
      (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.sublist_append_left _ _))))
  obtain ⟨e₅⟩ := comp_comm hMGU (identity_placedApart hapD) hY' hηD
  obtain ⟨e₄'⟩ := wiredCut_congr_equivalent hMGU (B := D.dual) (b := child (n, []) .right)
    (b' := child w .right) (f := etaWires D.dual (child (n, []) .right)
      (child (n + 1, []) .right)) ⟨RawConstellation.PresentationEquiv.refl _⟩ e₄
  have e₆ := PlainSiteEquivalent.of_equivalent
    ⟨(((e₁.trans e₂).trans e₃).trans e₄'.symm).trans e₅.symm⟩
  -- the two cuts are `N` at `C` and then at `D`, relocated
  have hnC : IndexLt n ((C, child w .left) :: (D, child w .right) :: Γ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact hn (.par C D, w) List.mem_cons_self
    · exact hn (.par C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  have hnD : IndexLt n ((D, child w .right) :: (C, child w .left) :: Γ) :=
    hnC.perm (List.Perm.swap _ _ _)
  obtain ⟨τC, hτC⟩ := exists_moves (Θ := (C, child w .left) :: (D, child w .right) :: Γ)
    (Θ' := (C, child (n + 1, []) .left) :: (D, child w .right) :: Γ) rfl hf'.apart
    hapC.tail.tail
  have e₇ := cutIdentity_same hMGU hnC hf' hapC (moves_id _) hτC
  rw [hf'.relocate_self (moves_id _)] at e₇
  have e₈ := comp_congr hMGU (B := D) (b := child w .right) (b' := child (n, []) .right) e₇
    (PlainSiteEquivalent.refl (etaWires D.dual (child (n, []) .right) (child (n + 1, []) .right)))
  have hN : IsArrow ((D, child w .right) :: (C, child w .left) :: Γ)
      (normAt hMGU n C (child w .left) f) :=
    (normAt_isArrow hMGU hnC hf').perm (List.Perm.swap _ _ _)
  have hσ : Moves τC ((D, child w .right) :: (C, child w .left) :: Γ)
      ((D, child w .right) :: (C, child (n + 1, []) .left) :: Γ) := by
    cases hτC with
    | cons _ h₁ t =>
      cases t with
      | cons _ h₂ t => exact .cons D h₂ (.cons C h₁ t)
  have hapD' : PlacedApart ((D, child w .right) :: (D, child (n, []) .right) ::
      (D, child (n + 1, []) .right) :: (C, child (n + 1, []) .left) :: Γ) :=
    placedApart_perm (by perm_count) hapD
  obtain ⟨τ, hτ⟩ := exists_moves (Θ := (D, child w .right) :: (C, child w .left) :: Γ)
    (Θ' := (D, child (n + 1, []) .right) :: (C, child (n + 1, []) .left) :: Γ) rfl hN.apart
    hapD'.tail.tail
  have e₉ := cutIdentity_same hMGU hnD hN hapD' hσ hτ
  have e₁₀ := (e₆.trans (e₈.trans e₉)).relocate (swapReloc ((n + 1, []) : SequentVertex) w)
  have hb := (moves_back hap₃).2
  have hback : Moves (swapReloc ((n + 1, []) : SequentVertex) w)
      ((D, child (n + 1, []) .right) :: (C, child (n + 1, []) .left) :: Γ)
      ((D, child w .right) :: (C, child w .left) :: Γ) :=
    .cons D (hb.child .right) (.cons C (hb.child .left) (moves_back hap₃).1)
  have hZ := normAt_isArrow hMGU hnD hN
  rw [hZ.relocate_relocate hτ hback (moves_id _), hZ.relocate_self (moves_id _)] at e₁₀
  exact e₁₀

/-- **(vi) `N` at a list of entries of the first part of a union**, up to presentation. -/
theorem normList_union_left (hg : placed Δ g) : ∀ (cs : Placement)
    {f : RawConstellation signature}, PlacedApart (cs ++ Δ) → IndexLt n (cs ++ Δ) →
      (normList hMGU n cs (f.disjointUnion g)).PresentationEquivalent
        ((normList hMGU n cs f).disjointUnion g)
  | [], _, _, _ => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | c :: cs, f, hap, hn => by
      obtain ⟨e₁⟩ := normList_congr_equivalent hMGU (n := n) cs
        (normAt_union_left hMGU (f := f) hap hn hg)
      obtain ⟨e₂⟩ := normList_union_left hg cs (f := normAt hMGU n c.1 c.2 f) hap.tail
        (hn.mono fun d hd => List.mem_cons_of_mem _ hd)
      exact ⟨e₁.trans e₂⟩

/-- **(vi) `N` at a list of entries of the second part**, up to presentation. -/
theorem normList_union_right (hf : placed Γ f) : ∀ (cs : Placement)
    {g : RawConstellation signature}, PlacedApart (cs ++ Γ) → IndexLt n (cs ++ Γ) →
      (normList hMGU n cs (f.disjointUnion g)).PresentationEquivalent
        (f.disjointUnion (normList hMGU n cs g))
  | [], _, _, _ => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | c :: cs, g, hap, hn => by
      have p : (c :: (cs ++ Γ)).Perm (c :: (Γ ++ cs)) := List.perm_append_comm.cons _
      obtain ⟨e₁⟩ := normList_congr_equivalent hMGU (n := n) cs
        (normAt_union_right hMGU (g := g) (placedApart_perm p hap) (hn.perm p) hf)
      obtain ⟨e₂⟩ := normList_union_right hf cs (g := normAt hMGU n c.1 c.2 g) hap.tail
        (hn.mono fun d hd => List.mem_cons_of_mem _ hd)
      exact ⟨e₁.trans e₂⟩

/-- **(vi) `N` respects the tensor**, up to the sites of plain rays: for an arrow `f` over
`(C, w.l), Γ` and an arrow `g` over `(D, w.r), Δ`, `N` of their union, an arrow over
`(C ⊗ D, w), Γ, Δ`, is the union of `N f` and `N g`. -/
theorem norm_tensor (hap : PlacedApart ((.tensor C D, w) :: (Γ ++ Δ)))
    (hf : IsArrow ((C, child w .left) :: Γ) f) (hg : IsArrow ((D, child w .right) :: Δ) g) :
    PlainSiteEquivalent (norm hMGU ((.tensor C D, w) :: (Γ ++ Δ)) (f.disjointUnion g))
      ((norm hMGU ((C, child w .left) :: Γ) f).disjointUnion
        (norm hMGU ((D, child w .right) :: Δ) g)) := by
  have hn : IndexLt (freshIndex ((.tensor C D, w) :: (Γ ++ Δ)))
      ((.tensor C D, w) :: (Γ ++ Δ)) := indexLt_freshIndex _
  -- one level for the three arrows
  show PlainSiteEquivalent (normList hMGU (freshIndex ((.tensor C D, w) :: (Γ ++ Δ))) (Γ ++ Δ)
    (normAt hMGU (freshIndex ((.tensor C D, w) :: (Γ ++ Δ))) (.tensor C D) w
      (f.disjointUnion g))) _
  generalize freshIndex ((.tensor C D, w) :: (Γ ++ Δ)) = n at hn ⊢
  rw [normList_append]
  have e₁ : PlainSiteEquivalent
      (normList hMGU n Δ (normList hMGU n Γ (normAt hMGU n (.tensor C D) w (f.disjointUnion g))))
      (normList hMGU n Δ (normList hMGU n Γ ((normAt hMGU n C (child w .left) f).disjointUnion
        (normAt hMGU n D (child w .right) g)))) :=
    normList_congr hMGU Δ (normList_congr hMGU Γ (normAt_tensor hMGU hap hn hf hg))
  have hnC : IndexLt n ((C, child w .left) :: Γ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hn (.tensor C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  have hnD : IndexLt n ((D, child w .right) :: Δ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hn (.tensor C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  -- the two parts, and the entries that are not the tensor's
  have hch : PlacedApart ((C, child w .left) :: (D, child w .right) :: (Γ ++ Δ)) :=
    placedApart_children hap
  have hfN := normAt_isArrow hMGU hnC hf
  have hgN := normAt_isArrow hMGU hnD hg
  have hap₁ : PlacedApart (Γ ++ ((D, child w .right) :: Δ)) :=
    placedApart_perm (List.perm_middle (l₁ := Γ)).symm hch.tail
  have hn₁ : IndexLt n (Γ ++ ((D, child w .right) :: Δ)) := by
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact hn c (by simp [hc])
    · exact hn (.tensor C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  have e₂ := PlainSiteEquivalent.of_equivalent (normList_union_left hMGU hgN.mem Γ
    (f := normAt hMGU n C (child w .left) f) hap₁ hn₁)
  have hΓ : IsArrow ((C, child w .left) :: Γ) (normList hMGU n ((C, child w .left) :: Γ) f) := by
    have h := normList_isArrow hMGU ((C, child w .left) :: Γ) (indexLt_append_nil hnC)
      (isArrow_append_nil hf)
    rwa [List.append_nil] at h
  have hap₂ : PlacedApart (Δ ++ ((C, child w .left) :: Γ)) :=
    (placedApart_perm (by perm_count) hch : PlacedApart ((Δ ++ ((C, child w .left) :: Γ)) ++
      [(D, child w .right)])).sublist (List.sublist_append_left _ _)
  have hn₂ : IndexLt n (Δ ++ ((C, child w .left) :: Γ)) := by
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact hn c (by simp [hc])
    · exact hn (.tensor C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  have e₃ := PlainSiteEquivalent.of_equivalent (normList_union_right hMGU hΓ.mem Δ
    (g := normAt hMGU n D (child w .right) g) hap₂ hn₂)
  have e₄ : PlainSiteEquivalent (normList hMGU n Δ (normList hMGU n Γ
      ((normAt hMGU n C (child w .left) f).disjointUnion (normAt hMGU n D (child w .right) g))))
      (normList hMGU n Δ ((normList hMGU n ((C, child w .left) :: Γ) f).disjointUnion
        (normAt hMGU n D (child w .right) g))) := normList_congr hMGU Δ e₂
  have e₅ := (normList_same_norm hMGU hnC hf).disjointUnion (normList_same_norm hMGU hnD hg)
  exact e₁.trans (e₄.trans (e₃.trans e₅))

/-- **(vi) `N` respects the par**, up to the sites of plain rays: `N` of an arrow over
`(C ⅋ D, w), Γ` is `N` of it as an arrow over `(C, w.l), (D, w.r), Γ`. -/
theorem norm_par (hf : IsArrow ((.par C D, w) :: Γ) f) :
    PlainSiteEquivalent (norm hMGU ((.par C D, w) :: Γ) f)
      (norm hMGU ((C, child w .left) :: (D, child w .right) :: Γ) f) := by
  have hn : IndexLt (freshIndex ((.par C D, w) :: Γ)) ((.par C D, w) :: Γ) := indexLt_freshIndex _
  have e₁ : PlainSiteEquivalent (norm hMGU ((.par C D, w) :: Γ) f)
      (normList hMGU (freshIndex ((.par C D, w) :: Γ))
        ((C, child w .left) :: (D, child w .right) :: Γ) f) :=
    normList_congr hMGU Γ (normAt_par hMGU hn hf)
  have hf' : IsArrow ((C, child w .left) :: (D, child w .right) :: Γ) f := by
    refine ⟨placedApart_children hf.apart, ?_⟩
    rw [placed_par_cons hMGU hf.apart]
    exact hf.mem
  refine e₁.trans (normList_same_norm hMGU (fun c hc => ?_) hf')
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | hc
  · exact hn (.par C D, w) List.mem_cons_self
  · exact hn (.par C D, w) List.mem_cons_self
  · exact hn c (by simp [hc])

end Connectives

/-! ## The kernel (vii) -/

section Kernel

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A context for an entry** `(C, w)`: an arrow over `(C^⊥, v), Λ`, given by its address `v`, the
rest `Λ` of its placement, and the constellation. -/
structure EntryContext where
  address : SequentVertex
  rest : Placement
  arrow : RawConstellation signature

/-- **The placements of a list of contexts**, one for each entry of a list. -/
def contextPlacement : Placement → List EntryContext → Placement
  | (C, _) :: cs, k :: ks => ((C.dual, k.address) :: k.rest) ++ contextPlacement cs ks
  | _, _ => []

/-- **The contexts are arrows**, one for each entry of the list. -/
def ContextArrows : Placement → List EntryContext → Prop
  | [], [] => True
  | (C, _) :: cs, k :: ks => IsArrow ((C.dual, k.address) :: k.rest) k.arrow ∧ ContextArrows cs ks
  | _, _ => False

/-- **Contexts for the entries `cs` of an arrow over `cs, Γ`**: one for each entry, an arrow with
the dual of the entry's formula among its own, all the addresses of the arrow and of the contexts
being apart. -/
structure IsContexts (cs Γ : Placement) (ks : List EntryContext) : Prop where
  apart : PlacedApart ((cs ++ Γ) ++ contextPlacement cs ks)
  arrows : ContextArrows cs ks

/-- **An arrow in the contexts**: it is cut with each, at its entry, one after the other. -/
noncomputable def cutWith : Placement → List EntryContext → RawConstellation signature →
    RawConstellation signature
  | (C, w) :: cs, k :: ks, f => cutWith cs ks (wiredCut hMGU C w k.address f k.arrow)
  | _, _, f => f

variable {n m : Nat} {Γ Θ : Placement} {f f' : RawConstellation signature}

theorem cutWith_congr : ∀ (cs : Placement) (ks : List EntryContext)
    {f f' : RawConstellation signature}, PlainSiteEquivalent f f' →
      PlainSiteEquivalent (cutWith hMGU cs ks f) (cutWith hMGU cs ks f')
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | (_, _) :: cs, _ :: ks, _, _, h =>
      cutWith_congr cs ks (comp_congr hMGU h (PlainSiteEquivalent.refl _))

/-- **In contexts, `N` at their entries does nothing**, up to the sites of plain rays. By (v): `N`
at the entry of the first cut does nothing inside it, and `N` at the others goes inside. -/
theorem cutWith_normList : ∀ (cs : Placement) (ks : List EntryContext) {Γ : Placement}
    {f : RawConstellation signature}, IndexLt n ((cs ++ Γ) ++ contextPlacement cs ks) →
      IsArrow (cs ++ Γ) f → IsContexts cs Γ ks →
        PlainSiteEquivalent (cutWith hMGU cs ks (normList hMGU n cs f)) (cutWith hMGU cs ks f)
  | [], _, _, _, _, _, _ => PlainSiteEquivalent.refl _
  | _ :: _, [], _, _, _, _, hk => hk.arrows.elim
  | (C, w) :: cs, k :: ks, Γ, f, hn, hf, hk => by
      obtain ⟨hg, harr⟩ := hk.arrows
      -- the placement of the first cut
      have p : (((C, w) :: cs ++ Γ) ++ contextPlacement ((C, w) :: cs) (k :: ks)).Perm
          ((C, w) :: (C.dual, k.address) :: ((cs ++ Γ) ++ k.rest) ++ contextPlacement cs ks) := by
        show (((C, w) :: cs ++ Γ) ++ (((C.dual, k.address) :: k.rest) ++
          contextPlacement cs ks)).Perm _
        perm_count
      have hap₀ := placedApart_perm p hk.apart
      have hn₀ := hn.perm p
      have hap₁ : PlacedApart ((C, w) :: (C, k.address) :: ((cs ++ Γ) ++ k.rest)) :=
        placedApart_of_snd_sublist (by
          simp only [List.map_cons]
          exact List.Sublist.refl _)
          (hap₀.sublist (List.sublist_append_left _ _))
      have hn₁ : IndexLt n ((C, w) :: (C, k.address) :: ((cs ++ Γ) ++ k.rest)) := by
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · exact hn₀ _ (by simp)
        · exact hn₀ (C.dual, k.address) (by simp)
        · refine hn₀ c ?_
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hc ⊢
          exact .inr (.inr (.inl hc))
      have hnf : IndexLt n ((C, w) :: (cs ++ Γ)) := hn₁.mono fun c hc => by
        simp only [List.mem_cons, List.mem_append] at hc ⊢
        rcases hc with h | h
        · exact .inl h
        · exact .inr (.inr (.inl h))
      -- `N` at the other entries goes inside the first cut, and `N` at its entry does nothing
      have e₁ := normList_wiredCut_left hMGU hg cs hap₁ hn₁ (normAt_isArrow hMGU hnf hf)
      have e₂ := normList_congr hMGU (n := n) cs (wiredCut_normAt_left hMGU hap₁ hn₁ hf hg)
      have e₃ := cutWith_congr hMGU cs ks (e₁.symm.trans e₂)
      -- the other cuts
      have hfg : IsArrow (cs ++ (Γ ++ k.rest)) (wiredCut hMGU C w k.address f k.arrow) := by
        rw [← List.append_assoc]
        exact hf.comp hMGU hap₁ hg
      have hap₂ : PlacedApart ((cs ++ (Γ ++ k.rest)) ++ contextPlacement cs ks) := by
        rw [← List.append_assoc]
        exact hap₀.sublist (.cons _ (.cons _ (List.Sublist.refl _)))
      have hn₂ : IndexLt n ((cs ++ (Γ ++ k.rest)) ++ contextPlacement cs ks) := by
        rw [← List.append_assoc]
        exact hn₀.mono fun c hc => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
      exact e₃.trans (cutWith_normList cs ks hn₂ hfg ⟨hap₂, harr⟩)

/-- **A placement moved onto itself is kept**, entry by entry. -/
theorem movesBelow_of_moves_self {σ : SiteRelocation} {Θ Θ' : Placement} (h : Moves σ Θ Θ') :
    Θ = Θ' → ∀ c ∈ Θ, σ.MovesBelow c.2 c.2 := by
  induction h with
  | nil => exact fun _ c hc => absurd hc List.not_mem_nil
  | cons D hw _ ih =>
      intro e c hc
      injection e with e₁ e₂
      injection e₁ with _ ew
      subst ew
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hw
      · exact ih e₂ c hc

/-! ### The canonical identities as contexts -/

/-- **The canonical identities as contexts**: for each entry, that of its formula, at two root
addresses, all of them distinct. -/
noncomputable def identityContexts : Nat → Placement → List EntryContext
  | _, [] => []
  | m, (C, _) :: cs => ⟨(m, []), [(C, (m + 1, []))], etaWires C.dual (m, []) (m + 1, [])⟩ ::
      identityContexts (m + 2) cs

/-- The other ends of the identities. -/
def identityEnds : Nat → Placement → Placement
  | _, [] => []
  | m, (C, _) :: cs => (C, (m + 1, [])) :: identityEnds (m + 2) cs

theorem identityEnds_map_fst : ∀ (m : Nat) (cs : Placement),
    (identityEnds m cs).map Prod.fst = cs.map Prod.fst
  | _, [] => rfl
  | m, (C, _) :: cs => by
      show C :: (identityEnds (m + 2) cs).map Prod.fst = C :: cs.map Prod.fst
      rw [identityEnds_map_fst (m + 2) cs]

theorem identityEnds_le : ∀ (m : Nat) (cs : Placement), ∀ c ∈ identityEnds m cs, m < c.2.1
  | _, [], c, hc => absurd hc List.not_mem_nil
  | m, (C, w) :: cs, c, hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · show m < m + 1
        omega
      · have := identityEnds_le (m + 2) cs c hc
        omega

theorem contextPlacement_identity_le : ∀ (m : Nat) (cs : Placement),
    ∀ c ∈ contextPlacement cs (identityContexts m cs), m ≤ c.2.1
  | _, [], c, hc => absurd hc List.not_mem_nil
  | m, (C, w) :: cs, c, hc => by
      have hc' : c ∈ ((C.dual, ((m, []) : SequentVertex)) :: [(C, (m + 1, []))]) ++
          contextPlacement cs (identityContexts (m + 2) cs) := hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with (rfl | rfl) | hc'
      · exact Nat.le_refl _
      · show m ≤ m + 1
        omega
      · have := contextPlacement_identity_le (m + 2) cs c hc'
        omega

/-- **The canonical identities are contexts.** -/
theorem identityContexts_isContexts : ∀ (cs : Placement) (m : Nat) {Γ : Placement},
    IndexLt m (cs ++ Γ) → PlacedApart (cs ++ Γ) → IsContexts cs Γ (identityContexts m cs) := by
  have harr : ∀ (cs : Placement) (m : Nat), ContextArrows cs (identityContexts m cs) := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
        intro m
        obtain ⟨C, w⟩ := c
        exact ⟨(etaWires_isAdmissibleArrow C (apart_of_index (by show m ≠ m + 1; omega))).arrow,
          ih (m + 2)⟩
  have hap : ∀ (cs : Placement) (m : Nat),
      PlacedApart (contextPlacement cs (identityContexts m cs)) := by
    intro cs
    induction cs with
    | nil => exact fun _ => List.Pairwise.nil
    | cons c cs ih =>
        intro m
        obtain ⟨C, w⟩ := c
        show PlacedApart (((C.dual, ((m, []) : SequentVertex)) :: [(C, (m + 1, []))]) ++
          contextPlacement cs (identityContexts (m + 2) cs))
        refine List.pairwise_cons.mpr ⟨fun d hd => ?_, List.pairwise_cons.mpr ⟨fun d hd => ?_,
          ih (m + 2)⟩⟩
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact apart_of_index (by show m ≠ m + 1; omega)
          · exact apart_of_index (by
              have := contextPlacement_identity_le (m + 2) cs d hd
              show m ≠ d.2.1
              omega)
        · exact apart_of_index (by
            have := contextPlacement_identity_le (m + 2) cs d hd
            show m + 1 ≠ d.2.1
            omega)
  intro cs m Γ hm hΓ
  refine ⟨List.pairwise_append.mpr ⟨hΓ, hap cs m, fun c hc d hd => ?_⟩, harr cs m⟩
  exact apart_of_index (by
    have h₁ := hm c hc
    have h₂ := contextPlacement_identity_le m cs d hd
    show c.2.1 ≠ d.2.1
    omega)

/-- **An arrow admissible at the entries, in the canonical identities, is the arrow with the entries
relocated to their ends**, up to the sites of plain rays. By the unit law, one entry after the
other. -/
theorem cutWith_identityContexts : ∀ (cs : Placement) (m : Nat) {Γ : Placement}
    {f : RawConstellation signature} {τ : SiteRelocation}, IndexLt m (cs ++ Γ) →
      IsArrow (cs ++ Γ) f → (∀ c ∈ cs, AdmissibleAt c.1 c.2 f) →
        Moves τ (cs ++ Γ) (identityEnds m cs ++ Γ) →
          PlainSiteEquivalent (cutWith hMGU cs (identityContexts m cs) f) (τ.relocate f)
  | [], _, _, f, τ, _, hf, _, hτ => by
      rw [hf.relocate_self hτ]
      exact PlainSiteEquivalent.refl _
  | (C, w) :: cs, m, Γ, f, τ, hm, hf, ha, hτ => by
      have hap := placedApart_normAt hm hf.apart
      -- the first cut, by the unit law
      obtain ⟨σ, hσ⟩ := exists_moves (Θ := (C, w) :: (cs ++ Γ))
        (Θ' := (C, (m + 1, [])) :: (cs ++ Γ)) rfl hf.apart hap.tail.tail
      have e₁ := PlainSiteEquivalent.of_equivalent
        (comp_identity hMGU hap hf (ha (C, w) List.mem_cons_self) hσ)
      have e₂ := cutWith_congr hMGU cs (identityContexts (m + 2) cs) e₁
      -- the relocated arrow
      have p : (cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ).Perm
          ((C, (m + 1, [])) :: (cs ++ Γ)) := List.perm_middle
      have hσf : IsArrow (cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ) (σ.relocate f) :=
        (hf.relocate hσ).perm p.symm
      have hm' : IndexLt (m + 2) (cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ) := by
        intro c hc
        rcases List.mem_cons.mp (p.mem_iff.mp hc) with rfl | hc
        · show m + 1 < m + 2
          omega
        · have := hm c (List.mem_cons_of_mem _ hc)
          omega
      have hσ' : Moves σ (cs ++ Γ) (cs ++ Γ) := by
        cases hσ with
        | cons _ _ t => exact t
      have ha' : ∀ c ∈ cs, AdmissibleAt c.1 c.2 (σ.relocate f) := fun c hc => by
        exact (admissibleAt_relocate hf.mem.1.2 (movesBelow_of_moves_self hσ' rfl c
          (List.mem_append_left _ hc))).mpr (ha c (List.mem_cons_of_mem _ hc))
      -- the other cuts
      have q : (identityEnds (m + 2) cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ).Perm
          ((C, (m + 1, [])) :: (identityEnds (m + 2) cs ++ Γ)) := List.perm_middle
      have hends :
          PlacedApart (identityEnds (m + 2) cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ) :=
        placedApart_perm q.symm (hτ.placedApart hf.apart)
      obtain ⟨τ', hτ'⟩ := exists_moves (Θ := cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ)
        (Θ' := identityEnds (m + 2) cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ)
        (by simp only [List.map_append, List.map_cons, identityEnds_map_fst]) hσf.apart hends
      have e₃ := cutWith_identityContexts cs (m + 2) hm' hσf ha' hτ'
      -- the composite of the two relocations
      have hτ'' : Moves τ' ((C, (m + 1, [])) :: (cs ++ Γ))
          ((C, (m + 1, [])) :: (identityEnds (m + 2) cs ++ Γ)) := by
        obtain ⟨t₁, t₂⟩ := moves_append_inv hτ' (identityEnds_map_fst (m + 2) cs).symm
        cases t₂ with
        | cons _ hw t => exact .cons C hw (t₁.append t)
      rw [hf.relocate_relocate hσ hτ'' hτ] at e₃
      exact e₂.trans e₃

/-! ### The kernel -/

/-- **(vii) The kernel of `N` at a list of entries.** For arrows `f` and `f'` over `cs, Γ`: `N f`
and `N f'`, at the entries `cs`, are the same exactly when `f` and `f'` are the same in all contexts
for these entries. -/
theorem normList_same_iff_contexts (cs : Placement) (hn : IndexLt n (cs ++ Γ))
    (hf : IsArrow (cs ++ Γ) f) (hf' : IsArrow (cs ++ Γ) f') :
    PlainSiteEquivalent (normList hMGU n cs f) (normList hMGU n cs f') ↔
      ∀ ks, IsContexts cs Γ ks →
        PlainSiteEquivalent (cutWith hMGU cs ks f) (cutWith hMGU cs ks f') := by
  constructor
  · intro e ks hk
    -- a level above the contexts
    have hm := indexLt_freshIndex ((cs ++ Γ) ++ contextPlacement cs ks)
    generalize freshIndex ((cs ++ Γ) ++ contextPlacement cs ks) = m at hm
    have hm' : IndexLt m (cs ++ Γ) := hm.mono fun c hc => List.mem_append_left _ hc
    have e' : PlainSiteEquivalent (normList hMGU m cs f) (normList hMGU m cs f') :=
      ((normList_level hMGU cs hn hm' hf).trans e).trans (normList_level hMGU cs hm' hn hf')
    exact (cutWith_normList hMGU cs ks hm hf hk).symm.trans
      ((cutWith_congr hMGU cs ks e').trans (cutWith_normList hMGU cs ks hm hf' hk))
  · intro h
    -- the canonical identities
    have hk := identityContexts_isContexts cs n hn hf.apart
    have hm := indexLt_freshIndex ((cs ++ Γ) ++ contextPlacement cs (identityContexts n cs))
    generalize freshIndex ((cs ++ Γ) ++ contextPlacement cs (identityContexts n cs)) = m at hm
    have hm' : IndexLt m (cs ++ Γ) := hm.mono fun c hc => List.mem_append_left _ hc
    have hN := normList_isArrow hMGU cs hm' hf
    have hN' := normList_isArrow hMGU cs hm' hf'
    have hends : PlacedApart (identityEnds n cs ++ Γ) := by
      have hap : PlacedApart (identityEnds n cs) := by
        have key : ∀ (cs : Placement) (k : Nat), PlacedApart (identityEnds k cs) := by
          intro cs
          induction cs with
          | nil => exact fun _ => List.Pairwise.nil
          | cons c cs ih =>
              intro k
              obtain ⟨C, w⟩ := c
              refine List.pairwise_cons.mpr ⟨fun d hd => ?_, ih (k + 2)⟩
              exact apart_of_index (by
                have := identityEnds_le (k + 2) cs d hd
                show k + 1 ≠ d.2.1
                omega)
        exact key cs n
      refine List.pairwise_append.mpr ⟨hap, (List.pairwise_append.mp hf.apart).2.1,
        fun c hc d hd => ?_⟩
      exact apart_of_index (by
        have h₁ := identityEnds_le n cs c hc
        have h₂ := hn d (List.mem_append_right _ hd)
        show c.2.1 ≠ d.2.1
        omega)
    obtain ⟨τ, hτ⟩ := exists_moves (Θ := cs ++ Γ) (Θ' := identityEnds n cs ++ Γ)
      (by simp only [List.map_append, identityEnds_map_fst]) hf.apart hends
    have e₁ := cutWith_identityContexts hMGU cs n hn hN (admissibleAt_normList hMGU cs hm' hf) hτ
    have e₂ := cutWith_identityContexts hMGU cs n hn hN' (admissibleAt_normList hMGU cs hm' hf') hτ
    have e₃ := cutWith_normList hMGU cs (identityContexts n cs) hm hf hk
    have e₄ := cutWith_normList hMGU cs (identityContexts n cs) hm hf' hk
    have e₅ : PlainSiteEquivalent (τ.relocate (normList hMGU m cs f))
        (τ.relocate (normList hMGU m cs f')) :=
      e₁.symm.trans (e₃.trans ((h _ hk).trans (e₄.symm.trans e₂)))
    -- relocated back
    obtain ⟨σ, hσ⟩ := exists_moves (Θ := identityEnds n cs ++ Γ) (Θ' := cs ++ Γ)
      (by simp only [List.map_append, identityEnds_map_fst]) hends hf.apart
    have e₆ := e₅.relocate σ
    rw [hN.relocate_relocate hτ hσ (moves_id _), hN'.relocate_relocate hτ hσ (moves_id _),
      hN.relocate_self (moves_id _), hN'.relocate_self (moves_id _)] at e₆
    exact ((normList_level hMGU cs hm' hn hf).trans e₆).trans (normList_level hMGU cs hn hm' hf')

/-- **(vii) The kernel of `N`.** For arrows `f` and `f'` over `Θ`: `N f` and `N f'` are the same
exactly when `f` and `f'` are the same in all contexts that cut an arrow at each entry. -/
theorem norm_same_iff_contexts (hf : IsArrow Θ f) (hf' : IsArrow Θ f') :
    PlainSiteEquivalent (norm hMGU Θ f) (norm hMGU Θ f') ↔
      ∀ ks, IsContexts Θ [] ks →
        PlainSiteEquivalent (cutWith hMGU Θ ks f) (cutWith hMGU Θ ks f') :=
  normList_same_iff_contexts hMGU Θ (indexLt_append_nil (indexLt_freshIndex Θ))
    (isArrow_append_nil hf) (isArrow_append_nil hf')

/-- **(vii) The kernel of `N` at an entry**: `N f` and `N f'` at `(C, w)` are the same exactly when
the composites of `f` and of `f'` along `C` with any arrow are. -/
theorem normAt_same_iff_contexts {C : Formula} {w : SequentVertex}
    (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f)
    (hf' : IsArrow ((C, w) :: Γ) f') :
    PlainSiteEquivalent (normAt hMGU n C w f) (normAt hMGU n C w f') ↔
      ∀ (v : SequentVertex) (Λ : Placement) (g : RawConstellation signature),
        PlacedApart (((C, w) :: Γ) ++ ((C.dual, v) :: Λ)) → IsArrow ((C.dual, v) :: Λ) g →
          PlainSiteEquivalent (wiredCut hMGU C w v f g) (wiredCut hMGU C w v f' g) := by
  have key := normList_same_iff_contexts hMGU [(C, w)] hn hf hf'
  constructor
  · intro e v Λ g hap hg
    refine key.mp e [⟨v, Λ, g⟩] ⟨?_, hg, trivial⟩
    show PlacedApart (((C, w) :: Γ) ++ (((C.dual, v) :: Λ) ++ []))
    rw [List.append_nil]
    exact hap
  · intro h
    refine key.mpr fun ks hk => ?_
    match ks, hk with
    | [], hk => exact hk.arrows.elim
    | [k], hk =>
        refine h k.address k.rest k.arrow ?_ hk.arrows.1
        have hap : PlacedApart (((C, w) :: Γ) ++ (((C.dual, k.address) :: k.rest) ++ [])) :=
          hk.apart
        rwa [List.append_nil] at hap
    | _ :: _ :: _, hk => exact hk.arrows.2.elim

/-- **`N f` is the same as `f` in all contexts.** -/
theorem cutWith_norm (hf : IsArrow Θ f) {ks : List EntryContext} (hk : IsContexts Θ [] ks) :
    PlainSiteEquivalent (cutWith hMGU Θ ks (norm hMGU Θ f)) (cutWith hMGU Θ ks f) :=
  (norm_same_iff_contexts hMGU (norm_isArrow hMGU hf) hf).mp
    (PlainSiteEquivalent.of_equivalent (norm_idem hMGU hf)) ks hk

/-- **And it is the only admissible arrow that is**, up to the equality of arrows. -/
theorem same_norm_of_contexts {g : RawConstellation signature} (hf : IsArrow Θ f)
    (hg : IsAdmissibleArrow Θ g)
    (h : ∀ ks, IsContexts Θ [] ks →
      PlainSiteEquivalent (cutWith hMGU Θ ks g) (cutWith hMGU Θ ks f)) :
    PlainSiteEquivalent g (norm hMGU Θ f) :=
  (PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU hg)).symm.trans
    ((norm_same_iff_contexts hMGU hg.arrow hf).mpr h)

end Kernel

/-! ## The retraction of morphisms is the case of two entries -/

section Morphisms

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {a a₀ a₁ b b' c : SequentVertex} {f : RawConstellation signature}
  {ρ : SiteRelocation}

/-- **The composite of a morphism with the canonical identity of its input** is `N` of it at that
entry, relocated, up to the sites of plain rays. -/
theorem identity_comp_same_normAt {n : Nat} {σ τ : SiteRelocation} {a' : SequentVertex}
    {Γ Γ' : Placement} (hn : IndexLt n ((A.dual, a) :: Γ)) (hf : IsArrow ((A.dual, a) :: Γ) f)
    (hap : PlacedApart ((A, a₁) :: (A, a') :: ([(A.dual, a₀)] ++ Γ')))
    (hσ : Moves σ ((A.dual, a) :: Γ) ((A.dual, a') :: Γ'))
    (hτ : Moves τ ((A.dual, a) :: Γ) ((A.dual, a₀) :: Γ')) :
    PlainSiteEquivalent (wiredCut hMGU A a₁ a' (etaWires A.dual a₀ a₁) (σ.relocate f))
      (τ.relocate (normAt hMGU n A.dual a f)) := by
  have haa : MLL.Apart (Below a₀) (Below a₁) :=
    apart_comm (hap.head (A.dual, a₀) (List.mem_cons_of_mem _ List.mem_cons_self))
  have hη : IsArrow ((A, a₁) :: [(A.dual, a₀)]) (etaWires A.dual a₀ a₁) :=
    (etaWires_isAdmissibleArrow A haa).arrow.perm (List.Perm.swap _ _ _)
  have hap' : PlacedApart ((A.dual, a') :: (A.dual, a₁) :: (A.dual, a₀) :: Γ') :=
    placedApart_of_snd_perm hap (List.Perm.swap _ _ _)
  refine (PlainSiteEquivalent.of_equivalent (comp_comm hMGU hap hη (hf.relocate hσ))).trans ?_
  rw [etaWires_dual A a₀ a₁]
  exact cutIdentity_same hMGU hn hf hap' hσ hτ

/-- **The canonical composite of a morphism is `N` of it**, as an arrow over its two entries,
relocated to the outer ends of the identities, up to the sites of plain rays. -/
theorem canonicalComposite_same_norm
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hf : IsMorphism A B a b f) (hρ : Moves ρ [(A.dual, a), (B, b)] [(A.dual, a₀), (B, c)]) :
    PlainSiteEquivalent (canonicalComposite hMGU A B a₀ a₁ a b b' c f)
      (ρ.relocate (norm hMGU [(A.dual, a), (B, b)] f)) := by
  have hf' : IsArrow ((A.dual, a) :: [(B, b)]) f := isMorphism_iff_isArrow.mp hf
  have hn : IndexLt (freshIndex [(A.dual, a), (B, b)]) ((A.dual, a) :: [(B, b)]) :=
    indexLt_freshIndex _
  show PlainSiteEquivalent _ (ρ.relocate (normAt hMGU (freshIndex [(A.dual, a), (B, b)]) B b
    (normAt hMGU (freshIndex [(A.dual, a), (B, b)]) A.dual a f)))
  generalize freshIndex [(A.dual, a), (B, b)] = n at hn ⊢
  have hZ : IsArrow ((B, b) :: [(A.dual, a)]) (normAt hMGU n A.dual a f) :=
    (normAt_isArrow hMGU hn hf').perm (List.Perm.swap _ _ _)
  -- the identity of `A`
  have hap₁ : PlacedApart ((A, a₁) :: (A, a) :: ([(A.dual, a₀)] ++ [(B, b)])) :=
    placedApart_of_snd_perm (hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
      (List.nil_sublist _))))) : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)])
      ((List.Perm.swap a₁ a₀ [a, b]).trans ((List.Perm.swap a a₀ [b]).cons a₁))
  obtain ⟨τ, hτ⟩ := exists_moves (Θ := [(A.dual, a), (B, b)]) (Θ' := [(A.dual, a₀), (B, b)])
    rfl hf'.apart (hap.sublist (.cons_cons _ (.cons _ (.cons _ (.cons_cons _
      (List.nil_sublist _))))))
  have e₁ := identity_comp_same_normAt hMGU hn hf' hap₁ (moves_id _) hτ
  rw [hf'.relocate_self (moves_id _)] at e₁
  -- the identity of `B`
  have hap₂ : PlacedApart ((B, b) :: (B, b') :: (B, c) :: [(A.dual, a₀)]) :=
    placedApart_of_snd_perm (hap.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _)))) :
      PlacedApart [(A.dual, a₀), (B, b), (B.dual, b'), (B, c)])
      (List.perm_append_comm (l₁ := [a₀]) (l₂ := [b, b', c]))
  have hσ : Moves τ ((B, b) :: [(A.dual, a)]) ((B, b) :: [(A.dual, a₀)]) := by
    obtain ⟨h₁, h₂⟩ := movesBelow_of_moves_pair hτ
    exact .cons B h₂ (.cons A.dual h₁ .nil)
  have hρ' : Moves ρ ((B, b) :: [(A.dual, a)]) ((B, c) :: [(A.dual, a₀)]) := by
    obtain ⟨h₁, h₂⟩ := movesBelow_of_moves_pair hρ
    exact .cons B h₂ (.cons A.dual h₁ .nil)
  have e₂ := cutIdentity_same hMGU (hn.perm (List.Perm.swap _ _ _)) hZ hap₂ hσ hρ'
  exact (comp_congr hMGU e₁ (PlainSiteEquivalent.refl _)).trans e₂

/-- **The retraction at the roots is `N`**, as an arrow over the two entries at the roots `0` and
`1`, up to the sites of plain rays. -/
theorem rootRetract_same_norm (hf : IsMorphism A B (0, []) (1, []) f) :
    PlainSiteEquivalent (rootRetract hMGU A B f)
      (norm hMGU [(A.dual, (0, [])), (B, (1, []))] f) := by
  have hf' : IsArrow ((A.dual, (0, [])) :: [(B, (1, []))]) f := isMorphism_iff_isArrow.mp hf
  have hn : IndexLt (freshIndex [(A.dual, ((0, []) : SequentVertex)), (B, (1, []))])
      ((A.dual, (0, [])) :: [(B, (1, []))]) := indexLt_freshIndex _
  show PlainSiteEquivalent _
    (normAt hMGU (freshIndex [(A.dual, ((0, []) : SequentVertex)), (B, (1, []))]) B (1, [])
      (normAt hMGU (freshIndex [(A.dual, ((0, []) : SequentVertex)), (B, (1, []))]) A.dual
        (0, []) f))
  generalize freshIndex [(A.dual, ((0, []) : SequentVertex)), (B, (1, []))] = n at hn ⊢
  have hN := normAt_isArrow hMGU hn hf'
  have hZ : IsArrow ((B, (1, [])) :: [(A.dual, (0, []))]) (normAt hMGU n A.dual (0, []) f) :=
    hN.perm (List.Perm.swap _ _ _)
  -- the identity of `A`
  have hap₁ : PlacedApart ((A, ((2, []) : SequentVertex)) :: (A, (3, [])) ::
      ([(A.dual, (0, []))] ++ [(B, (1, []))])) :=
    placedApart_roots [(A, 2), (A, 3), (A.dual, 0), (B, 1)]
      (by show ([2, 3, 0, 1] : List Nat).Nodup; decide)
  have e₁ := identity_comp_same_normAt hMGU hn hf' hap₁ (rootIn_moves A.dual B) (moves_id _)
  rw [hN.relocate_self (moves_id _),
    ← relocate_identity (rootOut_moves A.dual A)] at e₁
  -- the identity of `B`
  have hap₂ : PlacedApart ((B, ((2, []) : SequentVertex)) :: (B, (3, [])) :: (B, (1, [])) ::
      [(A.dual, (0, []))]) :=
    placedApart_roots [(B, 2), (B, 3), (B, 1), (A.dual, 0)]
      (by show ([2, 3, 1, 0] : List Nat).Nodup; decide)
  have hσ : Moves rootOut ((B, (1, [])) :: [(A.dual, (0, []))])
      ((B, (2, [])) :: [(A.dual, (0, []))]) := by
    obtain ⟨h₁, h₂⟩ := movesBelow_of_moves_pair (rootOut_moves A.dual B)
    exact .cons B h₂ (.cons A.dual h₁ .nil)
  have e₂ := cutIdentity_same hMGU (hn.perm (List.Perm.swap _ _ _)) hZ hap₂ hσ (moves_id _)
  rw [(normAt_isArrow hMGU (hn.perm (List.Perm.swap _ _ _)) hZ).relocate_self (moves_id _),
    ← relocate_identity (rootIn_moves B.dual B)] at e₂
  exact (rootComp_congr hMGU e₁ (PlainSiteEquivalent.refl _)).trans e₂

end Morphisms

end TranscendentalSyntax.MLL.ProbeNormalisation
