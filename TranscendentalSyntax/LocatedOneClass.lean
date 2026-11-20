import TranscendentalSyntax.LinearAssociativity
import TranscendentalSyntax.LocatedSwitchingConnectivity

/-!
# One-class contraction of foreign links in the linear base

# One-class contraction of foreign links in the linear base

The gate that #58's C3 MLL-laws study (§7) sets for a relative one-class orthogonality: a located
analogue of ES2022 Lemma 5.2 (invariance of orthogonality under execution) for `⊥¹`, counting
classes, on the library's ray-injective execution, which ES2022 Def 2.16 does not ask for, at the
stable sites (`stableLocations`, `selectStable`), in #292's linear base (`linearBase`). It is a
reconstruction (#58's evidence label 6), not Lemma 5.2 as printed: there `⊥¹` is
`|Ex(Φ₁ ⊎ Φ₂)| = 1` among all constellations, with no universe, and the proof goes through
Lemma 3.17; here execution is replaced by contracting one link at a time, and the setting is the
linear universe `𝒰_L`.

**The relation** (`OneAt`). `OneAt L X Y` says that `X ⊎ Y` lies in `𝒰_L` and has exactly one
correct saturated class. It is symmetric (`oneAt_symm`), does not see presentations
(`presentationInvariant_oneAt`), and depends on the union only (`unionInvariant_oneAt`). It is a
relation and not a pole: `∅` is not related to `∅` (`not_oneAt_empty`), so no universe is its pole
(#334), and `RelativeConnectives`' pole-based results do not apply to it. In their place,
`PreBehaviour.orthogonalIn_pretensor_biorthogonalIn_of_nonempty` and
`PreBehaviour.tensorIn_assoc_of_nonempty` (`RelativeConnectives`) ask for nonempty operands and
sub-union closure. The located semantics `⟦⊢ Γ⟧` is unchanged by this module and stays an MLL+MIX
semantics (#334).

**Merging keeps one class** (`MergeSetup.singleClass_iff`). Take #301's merge of two stars of `Ψ`
along a link whose two rays are each other's only partners (`MergeSetup`). For a located `Ψ` with
bounded support and at most one partner for each ray, `Ψ` has exactly one class exactly when the
merged constellation has. Classes are components on both sides (#337's
`RawConstellation.AtMostOnePartner.singleClass_iff`), acyclicity passes both ways (#301's
`MergeSetup.dependencyAcyclic_merge`, `MergeSetup.dependencyAcyclic_of_merge`), and so does
reaching between stars, the open-walk analogue of #301's closed walks: a link of `Ψ` is a link of
the merged constellation or the merged link itself (`MergeSetup.linked_up`), a link of the merged
constellation comes from one of `Ψ` (`MergeSetup.linked_down`), and the two merged stars reach each
other through the merged link (`MergeSetup.linkReach_of_image_eq`, `MergeSetup.linkReach_up`,
`MergeSetup.linkReach_down`).

**Against every member of `𝒰_M`.** For a test `τ` at `L` and a link of `τ` at a site outside
`M ⊆ L`, the merge is a merge of `Φ ⊎ τ` for every `Φ` located at `M`
(`MergeSetup.disjointUnion`), as `Φ` has no ray at that site. So
`SingleClass(Φ ⊎ τ) ↔ SingleClass(Φ ⊎ merge τ)` when `Φ ⊎ τ` lies in the linear base
(`MergeSetup.singleClass_disjointUnion_iff`), and `OneAt L Φ τ ↔ OneAt L Φ (merge τ)`
(`MergeSetup.oneAt_iff`). Erasing the rays outside `M` that have no partner keeps one class too:
the stars and the links do not change (`singleClass_iff_of_linked`,
`disjointUnion_eraseForeign_links`, `oneAt_eraseForeign_iff`).

**Corollaries.** By induction on the occurrences, as in `LinearAssociativity`:
- **foreign sites are eliminable for `O¹`** (`sitesEliminable_oneAt`): for `M ⊆ L`, every member
  `τ` of `𝒰_L` has a member `σ` of `𝒰_M`, with a star exactly when `τ` has one, such that
  `OneAt L Φ τ ↔ OneAt M Φ σ` for every member `Φ` of `𝒰_M`. On the left the relation is taken at
  `L`, since `Φ ⊎ τ` has rays outside `M`;
- **closures extend for `O¹`** (`biorthogonalIn_extend_oneAt`): the `O¹_M`-closure in `𝒰_M` of a
  pre-behaviour of `𝒰_M` lies in its `O¹_L`-closure in `𝒰_L`, the one-class companion of
  `biorthogonalIn_extend_linear`.

**What is not claimed.**
- Not ES2022 Lemma 5.2, Def 6.13 or Thm 6.14 as printed: those use `⊥¹` among all constellations,
  and Def 6.13 sets `⟪⊢ Γ⟫¹ = Tests(⊢ Γ)^{⊥¹}` with no universe.
- Not the reading on sets of entries, and not thesis Def 37.28 (partitions whose connexion graph
  is a tree containing all roots): here no roots are asked.
- The "only partners" hypothesis cannot be dropped: `LocatedOneClassExamples` (`Calibration`) has a
  test with a third ray at the foreign site, outside the linear base, whose merge is a one-class
  member of it.
- No associativity of a one-class tensor at located sites: the indexed connectives with `O¹` in
  place of `O_L` are not defined here, and the generic `PreBehaviour.tensorIn_assoc_of_nonempty` is
  for one universe. Nor soundness, cut, units or the polarity flip for `O¹`, nor any equality
  between a one-class interpretation of `⊢ Γ` and #337's `StrictOne`.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Merging keeps one class -/

section MergeClasses

variable {e : Term σ} {Ψ : RawConstellation σ} {i₁ i₂ p q : Nat} {s₁ s₂ : RawStar σ}
  {S : Bool → Nat → Prop} {v₁ v₂ : Term σ}

namespace MergeSetup

variable (H : MergeSetup S e Ψ i₁ i₂ p q s₁ s₂ v₁ v₂)
include H

/-- **The stars of the merged constellation** are those of `Ψ` other than the removed one. -/
theorem isSome_merge_iff (j : Nat) :
    ((Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) j).isSome ↔
      j ≠ i₂ ∧ (Ψ j).isSome := by
  unfold RawConstellation.replaceTwo
  by_cases h₂ : j = i₂
  · simp [h₂]
  · by_cases h₁ : j = i₁
    · subst h₁
      simp [h₂, H.first]
    · simp [h₂, h₁]

/-- **A star of `Ψ` goes to a star of the merged constellation**: the removed star to the merged
one, the others to themselves. -/
theorem isSome_merge_image {j : Nat} (hj : (Ψ j).isSome) :
    ((Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q))
      (if j = i₂ then i₁ else j)).isSome := by
  refine (H.isSome_merge_iff _).mpr ?_
  by_cases h : j = i₂
  · simp only [h, ↓reduceIte]
    exact ⟨H.ne, by rw [H.first]; rfl⟩
  · simp only [h, ↓reduceIte]
    exact ⟨h, hj⟩

/-- **A link of `Ψ` is a link of the merged constellation**, between the images of its stars,
unless it is the merged link, whose two stars go to one. -/
theorem linked_up {j k : Nat} (h : Ψ.Linked S j k) :
    (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).Linked S
        (if j = i₂ then i₁ else j) (if k = i₂ then i₁ else k) ∨
      (if j = i₂ then i₁ else j) = (if k = i₂ then i₁ else k) := by
  obtain ⟨r, s, hd⟩ := h
  obtain ⟨d, hd₁, hd₂⟩ := DependencyDart.exists_of_linked (S := S) (a := (j, r.index.val))
    (b := (k, s.index.val)) r.rayRef_eq s.rayRef_eq hd
  have hj : d.tail = j := congrArg Prod.fst hd₁
  have hk : d.head = k := congrArg Prod.fst hd₂
  by_cases hl : IsLink (i₁ := i₁) (i₂ := i₂) (p := p) (q := q) d
  · obtain ⟨h₁, h₂, -⟩ := H.link_ends hl
    exact .inr (by rw [← hj, ← hk, h₁, h₂])
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := H.avoids hl
    obtain ⟨d', e₁, e₂⟩ := H.exists_up d a₁ a₂ a₃ a₄
    obtain ⟨v, w, hv, hw, hvw⟩ := d'.linkedRefs
    have hl' := RawConstellation.linked_of_rayRef hv hw hvw
    rw [e₁, e₂, mergeUp_fst, mergeUp_fst] at hl'
    have ht : d.tailRef.1 = j := hj
    have hh : d.headRef.1 = k := hk
    rw [ht, hh] at hl'
    exact .inl hl'

omit H in
/-- The image of the star of a reference of the merged constellation, taken back to `Ψ` and
forward again. -/
private theorem image_mergeDown {j t : Nat} (hj : j ≠ i₂) :
    (if (mergeDown s₁.1 i₁ i₂ (j, t)).1 = i₂ then i₁ else (mergeDown s₁.1 i₁ i₂ (j, t)).1) = j := by
  unfold mergeDown
  by_cases h₁ : j = i₁
  · subst h₁
    by_cases ht : t < s₁.1 <;> simp [ht]
  · simp [h₁, hj]

/-- **A link of the merged constellation comes from a link of `Ψ`**, between stars that go to
its two stars. -/
theorem linked_down {j k : Nat}
    (h : (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).Linked S j k) :
    ∃ j₀ k₀, (if j₀ = i₂ then i₁ else j₀) = j ∧ (if k₀ = i₂ then i₁ else k₀) = k ∧
      Ψ.Linked S j₀ k₀ := by
  obtain ⟨r, s, hd⟩ := h
  have hr := r.rayRef_eq
  have hs := s.rayRef_eq
  have hj : j ≠ i₂ := fun e' => by
    subst e'
    rw [rayRef_merge_removed] at hr
    cases hr
  have hk : k ≠ i₂ := fun e' => by
    subst e'
    rw [rayRef_merge_removed] at hs
    cases hs
  have hr' := H.rayRef_down (a := (j, r.index.val)) hr (H.ne_erased hd.1)
  have hs' := H.rayRef_down (a := (k, s.index.val)) hs (H.ne_erased hd.2.1)
  exact ⟨_, _, image_mergeDown hj, image_mergeDown hk, RawConstellation.linked_of_rayRef hr' hs' hd⟩

/-- **Two stars of `Ψ` with one image reach each other in `Ψ`**: they are equal, or the two stars
of the merged link. -/
theorem linkReach_of_image_eq {j k : Nat}
    (h : (if j = i₂ then i₁ else j) = (if k = i₂ then i₁ else k)) : Ψ.LinkReach S j k := by
  have hl : Ψ.Linked S i₁ i₂ := RawConstellation.linked_of_rayRef (a := (i₁, p)) (b := (i₂, q))
    H.left H.right H.dual
  by_cases hj : j = i₂ <;> by_cases hk : k = i₂ <;> simp only [hj, hk, ↓reduceIte] at h
  · subst hj hk
    exact .refl
  · subst hj
    subst h
    exact (RawConstellation.LinkReach.single hl).symm
  · subst hk
    subst h
    exact .single hl
  · subst h
    exact .refl

/-- **Reaching goes forward**: stars that reach each other in `Ψ` have images that reach each other
in the merged constellation. -/
theorem linkReach_up {j k : Nat} (h : Ψ.LinkReach S j k) :
    (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).LinkReach S
      (if j = i₂ then i₁ else j) (if k = i₂ then i₁ else k) := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih =>
      rcases H.linked_up hl with hl' | he
      · exact ih.tail hl'
      · rw [← he]
        exact ih

/-- **Reaching goes back**: stars that reach each other in the merged constellation come from stars
that reach each other in `Ψ`, whichever stars of `Ψ` go to them. -/
theorem linkReach_down {j k : Nat}
    (h : (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).LinkReach S j k) :
    ∀ j₀ k₀, (if j₀ = i₂ then i₁ else j₀) = j → (if k₀ = i₂ then i₁ else k₀) = k →
      Ψ.LinkReach S j₀ k₀ := by
  induction h with
  | refl => exact fun j₀ k₀ h₁ h₂ => H.linkReach_of_image_eq (h₁.trans h₂.symm)
  | tail _ hl ih =>
      intro j₀ k₀ h₁ h₂
      obtain ⟨a, b, e₁, e₂, hl'⟩ := H.linked_down hl
      exact ((ih j₀ a h₁ e₁).tail hl').trans (H.linkReach_of_image_eq (e₂.trans h₂.symm))

/-- **Merging keeps exactly one class**, for a located `Ψ` with bounded support and at most one
partner for each ray: the classes are the components on both sides
(`RawConstellation.AtMostOnePartner.singleClass_iff`), acyclicity passes both ways
(`MergeSetup.dependencyAcyclic_merge`, `MergeSetup.dependencyAcyclic_of_merge`), and reaching
passes both ways, the merged link joining the two merged stars. -/
theorem singleClass_iff {Loc : Type} {Λ : Locations σ Loc} {L : Loc → Prop}
    (hl : Λ.LocatedAt L S Ψ) {N : Nat} (hN : Ψ.SupportBelow N) (hone : Ψ.AtMostOnePartner S) :
    Ψ.SingleClass S ↔ (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).SingleClass S := by
  have hlink : Ψ.RenamingLinked S := Locations.LocatedAt.renamingLinked hl
  have hlink' : (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).RenamingLinked S :=
    Locations.LocatedAt.renamingLinked (H.locatedAt hl)
  have hN' := H.supportBelow hN
  have hone' : (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).AtMostOnePartner S :=
    H.atMostOnePartner_merge hone
  constructor
  · intro h
    have hac := hone.dependencyAcyclic_of_singleClass hN hlink h
    obtain ⟨-, hr⟩ := (hone.singleClass_iff hN hlink hac).mp h
    refine (hone'.singleClass_iff hN' hlink' (H.dependencyAcyclic_merge hac)).mpr
      ⟨⟨⟨i₁, (H.isSome_merge_iff i₁).mpr ⟨H.ne, by rw [H.first]; rfl⟩⟩⟩, fun o o' => ?_⟩
    obtain ⟨ho₂, ho⟩ := (H.isSome_merge_iff o.val).mp o.property
    obtain ⟨ho₂', ho'⟩ := (H.isSome_merge_iff o'.val).mp o'.property
    have := H.linkReach_up (hr ⟨o.val, ho⟩ ⟨o'.val, ho'⟩)
    simpa only [ho₂, ho₂', ↓reduceIte] using this
  · intro h
    have hac' := hone'.dependencyAcyclic_of_singleClass hN' hlink' h
    obtain ⟨-, hr⟩ := (hone'.singleClass_iff hN' hlink' hac').mp h
    refine (hone.singleClass_iff hN hlink (H.dependencyAcyclic_of_merge hac')).mpr
      ⟨⟨⟨i₁, by rw [H.first]; rfl⟩⟩, fun o o' => ?_⟩
    exact H.linkReach_down (hr ⟨_, H.isSome_merge_image o.property⟩
      ⟨_, H.isSome_merge_image o'.property⟩) o.val o'.val rfl rfl

end MergeSetup

end MergeClasses

/-! ## Erasing unlinked rays keeps one class -/

section EraseClasses

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- One direction of `singleClass_iff_of_linked`. -/
private theorem singleClass_of_linked {Loc : Type} {Λ : Locations σ Loc} {L L' : Loc → Prop}
    (hl : Λ.LocatedAt L S R) (hl' : Λ.LocatedAt L' S R') {N : Nat} (hN : R.SupportBelow N)
    (hone : R.AtMostOnePartner S) (hocc : ∀ i, (R i).isSome = (R' i).isSome)
    (hlink : ∀ a b, R.LinkedRefs S a b ↔ R'.LinkedRefs S a b) (h : R.SingleClass S) :
    R'.SingleClass S := by
  have hN' : R'.SupportBelow N := fun i hi => hN i (by rw [hocc]; exact hi)
  have hone' : R'.AtMostOnePartner S := by
    rw [RawConstellation.atMostOnePartner_iff_linked] at hone ⊢
    exact fun a b c h₁ h₂ => hone a b c ((hlink a b).mpr h₁) ((hlink a c).mpr h₂)
  have hac := hone.dependencyAcyclic_of_singleClass hN (Locations.LocatedAt.renamingLinked hl) h
  have hac' : DependencyAcyclic R' S :=
    DependencyAcyclic.of_sameRefs (fun a b v w ha hb hd => (hlink a b).mpr ⟨v, w, ha, hb, hd⟩) hac
  obtain ⟨⟨o⟩, hr⟩ := (hone.singleClass_iff hN (Locations.LocatedAt.renamingLinked hl) hac).mp h
  refine (hone'.singleClass_iff hN' (Locations.LocatedAt.renamingLinked hl') hac').mpr
    ⟨⟨⟨o.val, by rw [← hocc]; exact o.property⟩⟩, fun o₁ o₂ => ?_⟩
  exact (hr ⟨o₁.val, by rw [hocc]; exact o₁.property⟩
    ⟨o₂.val, by rw [hocc]; exact o₂.property⟩).of_linkedRefs
      fun a b v w ha hb hd => (hlink a b).mp ⟨v, w, ha, hb, hd⟩

/-- **Exactly one class is a property of the links**, for located constellations with the same
occurrences and the same linked references, at most one partner and bounded support: the classes
are the components on both sides. It is the one-class companion of
`linearConstellations_iff_of_linked`, and it covers erasing rays with no partner
(`linkedRefs_iff_of_erase`). -/
theorem singleClass_iff_of_linked {Loc : Type} {Λ : Locations σ Loc} {L L' : Loc → Prop}
    (hl : Λ.LocatedAt L S R) (hl' : Λ.LocatedAt L' S R') {N : Nat} (hN : R.SupportBelow N)
    (hone : R.AtMostOnePartner S) (hocc : ∀ i, (R i).isSome = (R' i).isSome)
    (hlink : ∀ a b, R.LinkedRefs S a b ↔ R'.LinkedRefs S a b) :
    R.SingleClass S ↔ R'.SingleClass S := by
  have hN' : R'.SupportBelow N := fun i hi => hN i (by rw [hocc]; exact hi)
  have hone' : R'.AtMostOnePartner S := by
    rw [RawConstellation.atMostOnePartner_iff_linked] at hone ⊢
    exact fun a b c h₁ h₂ => hone a b c ((hlink a b).mpr h₁) ((hlink a c).mpr h₂)
  exact ⟨singleClass_of_linked hl hl' hN hone hocc hlink,
    singleClass_of_linked hl' hl hN' hone' (fun i => (hocc i).symm) fun a b => (hlink a b).symm⟩

end EraseClasses

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## The relative one-class relation -/

section OneAt

/-- **`O¹_L`, the relative one-class relation at `L`**: `X ⊎ Y` lies in the linear universe `𝒰_L`
and has exactly one correct saturated class (counting classes). A relation, not a pole: `∅` is not
related to `∅` (`not_oneAt_empty`). -/
def OneAt (L : StableSite → Prop) (X Y : RawConstellation signature) : Prop :=
  stableLocations.LinearAt selectStable L (X.disjointUnion Y) ∧
    (X.disjointUnion Y).SingleClass selectStable

variable {M L : StableSite → Prop}

/-- **`𝒰_L` does not see presentations.** -/
theorem linearAt_of_presentationEquiv {X Y : RawConstellation signature} (e : X.PresentationEquiv Y)
    (h : stableLocations.LinearAt selectStable L X) : stableLocations.LinearAt selectStable L Y :=
  ⟨((baseUniverse_linearConstellations selectStable).congr e).mp h.1,
    Locations.LocatedAt.of_presentationEquiv e h.2⟩

/-- **`O¹_L` is symmetric.** -/
theorem oneAt_symm {X Y : RawConstellation signature} (h : OneAt L X Y) : OneAt L Y X :=
  ⟨linearAt_of_presentationEquiv (RawConstellation.disjointUnion_comm X Y) h.1,
    RawConstellation.SingleClass.of_presentationEquiv (RawConstellation.disjointUnion_comm X Y) h.2⟩

/-- **`O¹_L` does not see presentations.** -/
theorem presentationInvariant_oneAt (L : StableSite → Prop) : PresentationInvariant (OneAt L) :=
  fun e Ψ =>
    ⟨fun h => ⟨linearAt_of_presentationEquiv
          (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)) h.1,
        RawConstellation.SingleClass.of_presentationEquiv
          (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)) h.2⟩,
      fun h => ⟨linearAt_of_presentationEquiv
          (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)).symm h.1,
        RawConstellation.SingleClass.of_presentationEquiv
          (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)).symm h.2⟩⟩

/-- **`O¹_L` depends on the union only.** -/
theorem unionInvariant_oneAt (L : StableSite → Prop) : UnionInvariant (OneAt L) := fun X Y Z =>
  ⟨fun h => ⟨linearAt_of_presentationEquiv (RawConstellation.disjointUnion_assoc X Y Z) h.1,
      RawConstellation.SingleClass.of_presentationEquiv
        (RawConstellation.disjointUnion_assoc X Y Z) h.2⟩,
    fun h => ⟨linearAt_of_presentationEquiv (RawConstellation.disjointUnion_assoc X Y Z).symm h.1,
      RawConstellation.SingleClass.of_presentationEquiv
        (RawConstellation.disjointUnion_assoc X Y Z).symm h.2⟩⟩

/-- **`∅` is not `O¹_L`-related to `∅`**: `∅ ⊎ ∅` has no class (`not_class_empty`). So `O¹_L` has
no empty test, and no universe is its pole (#334). -/
theorem not_oneAt_empty (L : StableSite → Prop) :
    ¬ OneAt L (emptyConstellation signature) (emptyConstellation signature) := fun h => by
  obtain ⟨d, -⟩ := RawConstellation.SingleClass.of_presentationEquiv
    (RawConstellation.disjointUnion_empty_right _) h.2
  exact not_class_empty _ d

end OneAt

/-! ## Contracting one foreign link -/

section ForeignMerge

variable {M L : StableSite → Prop} {Φ τ : RawConstellation signature} {e : Term signature}
  {i₁ i₂ p q : Nat} {s₁ s₂ : RawStar signature} {v w : Term signature} {ℓ : StableSite}

/-- **A merge of a test along a link at a site outside `M` is a merge of its union with any
constellation located at `M`**, which has no ray at that site: the two linked rays stay each
other's only partners. -/
theorem _root_.TranscendentalSyntax.SourceStellar.MergeSetup.disjointUnion
    (H : MergeSetup selectStable e τ i₁ i₂ p q s₁ s₂ v w)
    (hτ : stableLocations.LocatedAt L selectStable τ)
    (hΦ : stableLocations.LocatedAt M selectStable Φ) (hℓ : ¬ M ℓ)
    (hat : stableLocations.At ℓ v) :
    MergeSetup selectStable e (Φ.disjointUnion τ) (2 * i₁ + 1) (2 * i₂ + 1) p q s₁ s₂ v w := by
  have hwℓ : stableLocations.At ℓ w := at_of_dual (b := (i₂, q)) hτ hat H.right H.dual
  have only : ∀ {x : Term signature} {c₀ : Nat × Nat}, stableLocations.At ℓ x →
      (∀ (c : Nat × Nat) (y' : Term signature), τ.rayRef c.1 c.2 = some y' →
        Dual selectStable x y' → c = c₀) →
      ∀ (c : Nat × Nat) (y' : Term signature), (Φ.disjointUnion τ).rayRef c.1 c.2 = some y' →
        Dual selectStable x y' → c = (2 * c₀.1 + 1, c₀.2) := by
    intro x c₀ hx honly c y' hc hd'
    obtain ⟨k, t⟩ := c
    obtain ⟨c₁, c₂⟩ := c₀
    rw [RawConstellation.rayRef_disjointUnion] at hc
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte] at hc
      exact absurd hd' (not_dual_of_foreign (b := (k / 2, t)) hΦ hℓ hx hc)
    · simp only [hk, ↓reduceIte] at hc
      have e' := honly (k / 2, t) y' hc hd'
      simp only [Prod.mk.injEq] at e' ⊢
      omega
  have hne := H.ne
  exact ⟨by rw [RawConstellation.disjointUnion_odd]; exact H.first,
    by rw [RawConstellation.disjointUnion_odd]; exact H.second, by omega,
    by rw [rayRef_union_odd]; exact H.left, by rw [rayRef_union_odd]; exact H.right, H.dual,
    H.erased, only hat H.only_left, only hwℓ H.only_right⟩

/-- **`MergeSetup.singleClass_iff` against every constellation at `M`**: merging two stars of a
test `τ` at `L` along a link at a site outside `M`, whose two rays are each other's only partners in
`τ`, keeps exactly one class of `Φ ⊎ τ` for every `Φ` located at `M ⊆ L`, when `Φ ⊎ τ` lies in the
linear base (as `OneAt` asks). -/
theorem _root_.TranscendentalSyntax.SourceStellar.MergeSetup.singleClass_disjointUnion_iff
    (hML : ∀ ℓ, M ℓ → L ℓ)
    (H : MergeSetup selectStable e τ i₁ i₂ p q s₁ s₂ v w)
    (hτ : stableLocations.LocatedAt L selectStable τ)
    (hΦ : stableLocations.LocatedAt M selectStable Φ) (hℓ : ¬ M ℓ)
    (hat : stableLocations.At ℓ v) (hlin : linearBase (Φ.disjointUnion τ)) :
    (Φ.disjointUnion τ).SingleClass selectStable ↔
      (Φ.disjointUnion (τ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q))).SingleClass
        selectStable := by
  obtain ⟨N, hN⟩ := hlin.1
  rw [← RawConstellation.disjointUnion_replaceTwo]
  exact (H.disjointUnion hτ hΦ hℓ hat).singleClass_iff
    (Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono hML hΦ) hτ) hN hlin.2.1

/-- **Merging a foreign link keeps `O¹_L` against every constellation at `M`**: membership of the
linear base is kept (`MergeSetup.linearConstellations_iff`), and so is exactly one class. -/
theorem _root_.TranscendentalSyntax.SourceStellar.MergeSetup.oneAt_iff (hML : ∀ ℓ, M ℓ → L ℓ)
    (H : MergeSetup selectStable e τ i₁ i₂ p q s₁ s₂ v w)
    (hτ : stableLocations.LocatedAt L selectStable τ)
    (hΦ : stableLocations.LocatedAt M selectStable Φ) (hℓ : ¬ M ℓ)
    (hat : stableLocations.At ℓ v) :
    OneAt L Φ τ ↔ OneAt L Φ (τ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) := by
  have hl : stableLocations.LocatedAt L selectStable (Φ.disjointUnion τ) :=
    Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono hML hΦ) hτ
  have hl' : stableLocations.LocatedAt L selectStable
      (Φ.disjointUnion (τ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q))) :=
    Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono hML hΦ) (H.locatedAt hτ)
  have hlin := (H.disjointUnion hτ hΦ hℓ hat).linearConstellations_iff hl
  rw [RawConstellation.disjointUnion_replaceTwo] at hlin
  constructor
  · rintro ⟨⟨h₁, -⟩, h₂⟩
    exact ⟨⟨hlin.mp h₁, hl'⟩, (H.singleClass_disjointUnion_iff hML hτ hΦ hℓ hat h₁).mp h₂⟩
  · rintro ⟨⟨h₁, -⟩, h₂⟩
    have h₁' := hlin.mpr h₁
    exact ⟨⟨h₁', hl⟩, (H.singleClass_disjointUnion_iff hML hτ hΦ hℓ hat h₁').mpr h₂⟩

end ForeignMerge

/-! ## Erasing the foreign rays -/

section ForeignErase

variable {M L : StableSite → Prop} {Φ τ : RawConstellation signature}

/-- **Erasing the rays outside `M` locates a test at `M`.** -/
theorem locatedAt_eraseForeign (hτ : stableLocations.LocatedAt L selectStable τ) :
    stableLocations.LocatedAt M selectStable (τ.mapRays (eraseForeign M)) := by
  intro i r hr
  have h := r.rayRef_eq
  rw [RawConstellation.rayRef_mapRays] at h
  cases hv : τ.rayRef i r.index.val with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    have ev : eraseForeign M v = r.value := Option.some.inj h
    rcases eraseForeign_cases (M := M) v with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
    · rw [← ev, h₁] at hr ⊢
      obtain ⟨r₀, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hv
      obtain ⟨ℓ, -, hat⟩ := hτ r₀ hr
      exact ⟨ℓ, Classical.byContradiction fun hM => h₂ ⟨hr, ℓ, hM, hat⟩, hat⟩
    · rw [← ev, h₁] at hr
      exact absurd hr (not_selected_var 0)

/-- **With no link at a site outside `M`, erasing the rays there keeps the stars and the links of
the union with any constellation located at `M`.** -/
theorem disjointUnion_eraseForeign_links (hΦ : stableLocations.LocatedAt M selectStable Φ)
    (hF : ¬ ∃ (a b : Nat × Nat) (v w : Term signature) (ℓ : StableSite),
      τ.rayRef a.1 a.2 = some v ∧ τ.rayRef b.1 b.2 = some w ∧ Dual selectStable v w ∧
      ¬ M ℓ ∧ stableLocations.At ℓ v) :
    (∀ k, ((Φ.disjointUnion τ) k).isSome =
      ((Φ.disjointUnion (τ.mapRays (eraseForeign M))) k).isSome) ∧
    ∀ a b, (Φ.disjointUnion τ).LinkedRefs selectStable a b ↔
      (Φ.disjointUnion (τ.mapRays (eraseForeign M))).LinkedRefs selectStable a b := by
  refine ⟨fun k => ?_,
    linkedRefs_iff_of_erase (f := eraseForeign M) (fun a => ?_) (fun a v hv => ?_)⟩
  · by_cases hk : k % 2 = 0
    · simp [RawConstellation.disjointUnion, hk]
    · simp [RawConstellation.disjointUnion, hk, RawConstellation.mapRays]
  · obtain ⟨k, t⟩ := a
    rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      cases hw : Φ.rayRef (k / 2) t with
      | none => rfl
      | some w =>
        simp only [Option.map_some]
        rw [eraseForeign_of_located (b := (k / 2, t)) hΦ hw]
    · simp only [hk, ↓reduceIte]
      exact RawConstellation.rayRef_mapRays _ _ _ _
  · obtain ⟨k, t⟩ := a
    rw [RawConstellation.rayRef_disjointUnion] at hv
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte] at hv
      exact .inl (eraseForeign_of_located (b := (k / 2, t)) hΦ hv)
    · simp only [hk, ↓reduceIte] at hv
      rcases eraseForeign_cases (M := M) v with h | ⟨h₁, -, ℓ, hℓ, hat⟩
      · exact .inl h.1
      · refine .inr ⟨by rw [h₁]; exact not_selected_var 0, fun b w hw hd => ?_⟩
        obtain ⟨k', t'⟩ := b
        rw [RawConstellation.rayRef_disjointUnion] at hw
        by_cases hk' : k' % 2 = 0
        · simp only [hk', ↓reduceIte] at hw
          exact not_dual_of_foreign (b := (k' / 2, t')) hΦ hℓ hat hw hd
        · simp only [hk', ↓reduceIte] at hw
          exact hF ⟨(k / 2, t), (k' / 2, t'), v, w, ℓ, hv, hw, hd, hℓ, hat⟩

/-- **Erasing partnerless foreign rays keeps `O¹`**: with no link of `τ` at a site outside `M`, the
test `τ` at `L` and its erasure at `M` are `O¹`-related to the same constellations of `𝒰_M`, as
the union keeps its stars and links (`linearConstellations_iff_of_linked`,
`SourceStellar.singleClass_iff_of_linked`). -/
theorem oneAt_eraseForeign_iff (hML : ∀ ℓ, M ℓ → L ℓ)
    (hτ : stableLocations.LocatedAt L selectStable τ)
    (hΦ : stableLocations.LocatedAt M selectStable Φ)
    (hF : ¬ ∃ (a b : Nat × Nat) (v w : Term signature) (ℓ : StableSite),
      τ.rayRef a.1 a.2 = some v ∧ τ.rayRef b.1 b.2 = some w ∧ Dual selectStable v w ∧
      ¬ M ℓ ∧ stableLocations.At ℓ v) :
    OneAt L Φ τ ↔ OneAt M Φ (τ.mapRays (eraseForeign M)) := by
  obtain ⟨hocc, hlink⟩ := disjointUnion_eraseForeign_links hΦ hF
  have hl₁ : stableLocations.LocatedAt L selectStable (Φ.disjointUnion τ) :=
    Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono hML hΦ) hτ
  have hl₂ : stableLocations.LocatedAt M selectStable
      (Φ.disjointUnion (τ.mapRays (eraseForeign M))) :=
    Locations.LocatedAt.disjointUnion hΦ (locatedAt_eraseForeign hτ)
  have hlin := linearConstellations_iff_of_linked hl₁ hl₂ hocc hlink
  constructor
  · rintro ⟨⟨h₁, -⟩, h₂⟩
    obtain ⟨N, hN⟩ := h₁.1
    exact ⟨⟨hlin.mp h₁, hl₂⟩, (singleClass_iff_of_linked hl₁ hl₂ hN h₁.2.1 hocc hlink).mp h₂⟩
  · rintro ⟨⟨h₁, -⟩, h₂⟩
    have h₁' := hlin.mpr h₁
    obtain ⟨N, hN⟩ := h₁'.1
    exact ⟨⟨h₁', hl₁⟩, (singleClass_iff_of_linked hl₁ hl₂ hN h₁'.2.1 hocc hlink).mpr h₂⟩

end ForeignErase

/-! ## Eliminating foreign sites for `O¹` -/

section OneElimination

variable {M L : StableSite → Prop}

/-- The conclusion of the one-class elimination, for a test `τ` at `L`: a test at `M`, with a star
exactly when `τ` has one, that every member of `𝒰_M` meets under `O¹_M` as it meets `τ` under
`O¹_L`. -/
def EliminatesToOne (M L : StableSite → Prop) (τ : RawConstellation signature) : Prop :=
  ∃ σ', stableLocations.UniverseAt selectStable linearBase M σ' ∧
    ((∃ i, (τ i).isSome) ↔ ∃ i, (σ' i).isSome) ∧
    ∀ Φ, stableLocations.UniverseAt selectStable linearBase M Φ →
      (OneAt L Φ τ ↔ OneAt M Φ σ')

/-- **One step**, as in `LinearAssociativity`'s elimination: merge a link at a site outside `M`,
or, when there is none, erase the rays at those sites. -/
private theorem eliminateOne_step (hML : ∀ ℓ, M ℓ → L ℓ) (τ : RawConstellation signature)
    (N : Nat) (hN : τ.SupportBelow N)
    (hτ : stableLocations.UniverseAt selectStable linearBase L τ)
    (ih : ∀ τ', τ'.SupportBelow N → τ'.occCount N < τ.occCount N →
      stableLocations.UniverseAt selectStable linearBase L τ' → EliminatesToOne M L τ') :
    EliminatesToOne M L τ := by
  have hl : stableLocations.LocatedAt L selectStable τ := hτ.2
  have hone := (RawConstellation.atMostOnePartner_iff_refs (R := τ) (S := selectStable)).mp
    hτ.1.2.1
  by_cases hF : ∃ (a b : Nat × Nat) (v w : Term signature) (ℓ : StableSite),
      τ.rayRef a.1 a.2 = some v ∧ τ.rayRef b.1 b.2 = some w ∧ Dual selectStable v w ∧
      ¬ M ℓ ∧ stableLocations.At ℓ v
  · obtain ⟨⟨i₁, p⟩, ⟨i₂, q⟩, v, w, ℓ, hv, hw, hd, hℓ, hat⟩ := hF
    have onlyL : ∀ (c : Nat × Nat) (w' : Term signature), τ.rayRef c.1 c.2 = some w' →
        Dual selectStable v w' → c = (i₂, q) :=
      fun c w' hc hd' => (hone (i₁, p) (i₂, q) c v w w' hv hw hc hd hd').symm
    have onlyR : ∀ (c : Nat × Nat) (v' : Term signature), τ.rayRef c.1 c.2 = some v' →
        Dual selectStable w v' → c = (i₁, p) :=
      fun c v' hc hd' => (hone (i₂, q) (i₁, p) c w v v' hw hv hc hd.symm hd').symm
    have hne : i₁ ≠ i₂ := by
      intro e
      subst e
      obtain ⟨d, hd₁, hd₂⟩ := DependencyDart.exists_of_linked (S := selectStable) hv hw hd
      exact Locations.LinearAt.dependencyAcyclic hτ d d (.single d)
        (show d.headRef.1 = d.tailRef.1 by rw [hd₁, hd₂])
    obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hv)
    obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hw)
    have H : MergeSetup selectStable (.var 0) τ i₁ i₂ p q s₁ s₂ v w :=
      ⟨hs₁, hs₂, hne, hv, hw, hd, not_selected_var 0, onlyL, onlyR⟩
    have hτ' : stableLocations.UniverseAt selectStable linearBase L
        (τ.replaceTwo i₁ i₂ (RawStar.mergeErasing (.var 0) s₁ p s₂ q)) :=
      ⟨(H.linearConstellations_iff hl).mp hτ.1, H.locatedAt hl⟩
    obtain ⟨σ', hσ', hocc, hiff⟩ := ih _ (H.supportBelow hN)
      (RawConstellation.occCount_replaceTwo_lt hN (by rw [hs₁]; rfl) (by rw [hs₂]; rfl)) hτ'
    refine ⟨σ', hσ', Iff.trans ⟨fun _ => ⟨i₁, (H.isSome_merge_iff i₁).mpr
      ⟨hne, by rw [hs₁]; rfl⟩⟩, fun _ => ⟨i₁, by rw [hs₁]; rfl⟩⟩ hocc, fun Φ hΦ => ?_⟩
    exact (H.oneAt_iff hML hl hΦ.2 hℓ hat).trans (hiff Φ hΦ)
  · -- no link at a site outside `M`: erase the rays there
    have hfτ : ∀ (a : Nat × Nat) (v : Term signature), τ.rayRef a.1 a.2 = some v →
        eraseForeign M v = v ∨ (¬ HasSelectedColour selectStable (eraseForeign M v) ∧
          ∀ (b : Nat × Nat) (w : Term signature), τ.rayRef b.1 b.2 = some w →
            ¬ Dual selectStable v w) := by
      intro a v hv
      rcases eraseForeign_cases (M := M) v with h | ⟨h₁, -, ℓ, hℓ, hat⟩
      · exact .inl h.1
      · refine .inr ⟨by rw [h₁]; exact not_selected_var 0, fun b w hw hd => ?_⟩
        exact hF ⟨a, b, v, w, ℓ, hv, hw, hd, hℓ, hat⟩
    have hray : ∀ a : Nat × Nat, (τ.mapRays (eraseForeign M)).rayRef a.1 a.2 =
        (τ.rayRef a.1 a.2).map (eraseForeign M) := fun a =>
      RawConstellation.rayRef_mapRays _ _ _ _
    have hocc : ∀ i, (τ i).isSome = ((τ.mapRays (eraseForeign M)) i).isSome := fun i => by
      simp [RawConstellation.mapRays]
    have hlocM : stableLocations.LocatedAt M selectStable (τ.mapRays (eraseForeign M)) :=
      locatedAt_eraseForeign hl
    have hσ : linearBase (τ.mapRays (eraseForeign M)) :=
      (linearConstellations_iff_of_linked hl hlocM hocc (linkedRefs_iff_of_erase hray hfτ)).mp hτ.1
    refine ⟨τ.mapRays (eraseForeign M), ⟨hσ, hlocM⟩,
      ⟨fun ⟨i, hi⟩ => ⟨i, by rw [← hocc]; exact hi⟩, fun ⟨i, hi⟩ => ⟨i, by rw [hocc]; exact hi⟩⟩,
      fun Φ hΦ => oneAt_eraseForeign_iff hML hl hΦ.2 hF⟩

/-- **Every test at `L` eliminates to one at `M ⊆ L` for `O¹`**, by induction on its
occurrences. -/
theorem eliminatesToOne (hML : ∀ ℓ, M ℓ → L ℓ) :
    ∀ (n : Nat) (τ : RawConstellation signature) (N : Nat), τ.SupportBelow N → τ.occCount N ≤ n →
      stableLocations.UniverseAt selectStable linearBase L τ → EliminatesToOne M L τ := by
  intro n
  induction n with
  | zero =>
      intro τ N hN hc hτ
      exact eliminateOne_step hML τ N hN hτ fun _ _ hlt _ => absurd hlt (by omega)
  | succ n ih =>
      intro τ N hN hc hτ
      exact eliminateOne_step hML τ N hN hτ fun τ' hN' hlt hτ' => ih τ' N hN' (by omega) hτ'

/-- **Foreign sites are eliminable for `O¹`** (the one-class companion of
`sitesEliminable_linear`): for `M ⊆ L`, every member `τ` of `𝒰_L` has a member `σ` of `𝒰_M`, with a
star exactly when `τ` has one, such that `Φ O¹_L τ ↔ Φ O¹_M σ` for every member `Φ` of `𝒰_M`. -/
theorem sitesEliminable_oneAt (hML : ∀ ℓ, M ℓ → L ℓ) {τ : RawConstellation signature}
    (hτ : stableLocations.UniverseAt selectStable linearBase L τ) : EliminatesToOne M L τ := by
  obtain ⟨N, hN⟩ := hτ.1.1
  exact eliminatesToOne hML _ τ N hN (Nat.le_refl _) hτ

/-- **Closures extend for `O¹`** (the one-class companion of `biorthogonalIn_extend_linear`): for
`M ⊆ L`, the `O¹_M`-closure in `𝒰_M` of a pre-behaviour of `𝒰_M` lies in its `O¹_L`-closure in
`𝒰_L`. A test `τ` at `L` gives a test `σ` at `M` that meets each member of `𝒰_M` as `τ` does. -/
theorem biorthogonalIn_extend_oneAt (hML : ∀ ℓ, M ℓ → L ℓ) {X : PreBehaviour signature}
    (hX : ∀ Φ, X Φ → stableLocations.UniverseAt selectStable linearBase M Φ)
    {Φ : RawConstellation signature}
    (h : PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable linearBase M) (OneAt M)
      (PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable linearBase M) (OneAt M)
        X) Φ) :
    PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable linearBase L) (OneAt L)
      (PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable linearBase L) (OneAt L)
        X) Φ := by
  refine ⟨Locations.UniverseAt.mono hML h.1, fun τ hτ => ?_⟩
  obtain ⟨σ', hσ', -, hiff⟩ := sitesEliminable_oneAt hML hτ.1
  have hσX : PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable linearBase M)
      (OneAt M) X σ' := ⟨hσ', fun x hx => (hiff x (hX x hx)).mp (hτ.2 x hx)⟩
  exact oneAt_symm ((hiff Φ h.1).mpr (oneAt_symm (h.2 σ' hσX)))

end OneElimination

end TranscendentalSyntax.MLL
