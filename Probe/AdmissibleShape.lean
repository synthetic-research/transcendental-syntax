import Probe.SeparationTerms

/-!
# Research probe (#58, C3), review 29: the admissible shape, and Fact 0

**Never merged into main.** Part of the probe of review 29 on R00 separation and the reusable
objects, branch `research/c3-r00-separation`.

**The erased side** (`ShapedSide`). Erasing the plain rays of an admissible-shaped constellation
(`AdmissibleShaped.erase`) leaves a *shaped side*: finite support, every ray a site ray of the
members' sign at a leaf, at most one at each leaf (`VehicleSide`), every leaf held, every star
holding a leaf. It is main's `VariableSide` without its conditions (b), variable payloads, and (e),
the tree. Erasing keeps the stars, the leaves they hold, the star partition and the payloads at the
leaves (`holdsSite_erasePlain_iff`, `starPartition_erasePlain`, `payloadAt_erasePlain`). Uniqueness
at a site survives erasure through main's sorting of the rays (`sortRaysEquiv`,
`truncation_keepRays`): `atMostOneRayPerSite_erasePlain`.

**D's note** (`admissibleShaped_of_isAdmissibleArrow`): every admissible arrow over a nonempty
placement is admissible-shaped, from main's `placed`, `AdmissibleAt` (through `sign_of_admissible`
and `leafCoverage_iff_starPartition`), `placed_atMostOneRayPerSite` and `placed_holdsSite`.

**Fact 0** (`erasedEquivalent_iff_blocks`). Two admissible-shaped constellations are `~E` exactly
when their star partitions are equal and, block by block, their payload tuples are variants.
- `(⇒)`: the erasures have no plain ray, so `~E` is presentation equivalence of the erasures
  (`erasedEquivalent_iff_presentationEquivalent`); an equivalence keeps the star partition (main's
  `starPartition_presentationEquivalent`) and renames each star's payloads by its permutation (main's
  `presentationEquiv_refMap`).
- `(⇐)`: M2.9's construction of an equivalence (`ErasedSeparation`: `occBijection`, `rayBijection`,
  `starVariant`), with any payloads: the stars matched by their leaves, the rays of matched stars by
  their leaves, and the variables of each star by the permutation of its block
  (`presentationEquivalent_of_blocks`).

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.ProbeR00

open SourceStellar
open LocalisedStellar
open SitePartition (siteOf siteOf_key)

open Classical

/-! ## The erased side -/

section Side

/-- **A shaped side over `Θ`**: what erasing the plain rays leaves of an admissible-shaped
constellation. Main's `VariableSide` without (b) and (e). -/
structure ShapedSide (Θ : Placement) (Ψ : RawConstellation signature) : Prop where
  /-- Its support is finite. -/
  support : ∃ N, Ψ.SupportBelow N
  /-- Every ray is a site ray of the members' sign at a leaf, at most one at each leaf. -/
  side : VehicleSide Ψ (placedSites Θ) (placedSign Θ)
  /-- Every leaf is held. -/
  cover : ∀ ℓ, placedSites Θ ℓ → ∃ k, HoldsSite Ψ (placedSign Θ) k ℓ
  /-- Every star holds a leaf. -/
  holds : ∀ k, (Ψ k).isSome → ∃ ℓ, HoldsSite Ψ (placedSign Θ) k ℓ

variable {Θ : Placement} {Φ Ψ : RawConstellation signature}

/-- **Uniqueness at a site survives a change of presentation.** -/
theorem atMostOneRayPerSite_of_presentationEquiv {s : StableSite → Bool}
    (h : AtMostOneRayPerSite Φ s) (e : Φ.PresentationEquiv Ψ) : AtMostOneRayPerSite Ψ s := by
  obtain ⟨κ, β, π, -, -, hb, -⟩ := presentationEquiv_refMap e
  refine ⟨fun {ℓ k₁ p₁ k₂ p₂ w₁ w₂} h₁ h₂ => ?_⟩
  obtain ⟨k, p, rfl, rfl, hr⟩ := hb h₁
  obtain ⟨k', p', rfl, rfl, hr'⟩ := hb h₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.eq (t := Term.rename (π k).backward w₁)
    (t' := Term.rename (π k').backward w₂) hr hr')
  rfl

/-- **Uniqueness at a site survives the erasure of the plain rays**: the erasure is a truncation of
the sorted stars, which are a change of presentation. -/
theorem atMostOneRayPerSite_erasePlain {s : StableSite → Bool} (h : AtMostOneRayPerSite Φ s) :
    AtMostOneRayPerSite (erasePlain Φ) s := by
  have hs := atMostOneRayPerSite_of_presentationEquiv h (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)
  have ht := truncation_keepRays (S := selectStable) not_selected_of_not_not_plain Φ
  exact ⟨fun h₁ h₂ => hs.eq (ht.sub h₁) (ht.sub h₂)⟩

/-- **A ray of the erasure** is a ray of `Φ` that is not plain. -/
theorem rayRef_erasePlain {k p : Nat} {x : Term signature} (h : (erasePlain Φ).rayRef k p = some x) :
    ¬ PlainTerm x ∧ ∃ q, Φ.rayRef k q = some x :=
  rayRef_keepRays h

/-- **The erasure holds the leaves that `Φ` holds, star by star.** -/
theorem holdsSite_erasePlain_iff {s : StableSite → Bool} {k : Nat} {ℓ : StableSite} :
    HoldsSite (erasePlain Φ) s k ℓ ↔ HoldsSite Φ s k ℓ := by
  constructor
  · rintro ⟨p, t, hp⟩
    obtain ⟨-, q, hq⟩ := rayRef_erasePlain hp
    exact ⟨q, t, hq⟩
  · rintro ⟨q, t, hq⟩
    obtain ⟨p, hp⟩ := rayRef_keepRays_of (P := fun t => ¬ PlainTerm t) hq siteRay_not_plain
    exact ⟨p, t, hp⟩

/-- **The erasure has the star partition of `Φ`.** -/
theorem starPartition_erasePlain (s : StableSite → Bool) :
    starPartition (erasePlain Φ) s = starPartition Φ s := by
  funext x y
  apply propext
  simp only [starPartition, holdsSite_erasePlain_iff]

theorem isSome_erasePlain (k : Nat) : ((erasePlain Φ) k).isSome = (Φ k).isSome :=
  keepRays_isSome _ Φ k

/-- **The payload at a leaf**, read off a ray there. -/
theorem payloadAt_eq {s : StableSite → Bool} (hu : AtMostOneRayPerSite Φ s) {k p : Nat}
    {ℓ : StableSite} {t : Term signature} (h : Φ.rayRef k p = some (siteRay (s ℓ) ℓ t)) :
    payloadAt Φ s ℓ = t := by
  have hspec : ∃ k p, Φ.rayRef k p = some (siteRay (s ℓ) ℓ (payloadAt Φ s ℓ)) :=
    Classical.epsilon_spec (p := fun t => ∃ k p, Φ.rayRef k p = some (siteRay (s ℓ) ℓ t))
      ⟨t, k, p, h⟩
  obtain ⟨k', p', h'⟩ := hspec
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu.eq h' h)
  exact (siteRay_inj (Option.some.inj (h'.symm.trans h))).2.2

/-- **The payload at a held leaf is that of the ray there.** -/
theorem payloadAt_spec {s : StableSite → Bool} (hu : AtMostOneRayPerSite Φ s) {k : Nat}
    {ℓ : StableSite} (h : HoldsSite Φ s k ℓ) :
    ∃ p, Φ.rayRef k p = some (siteRay (s ℓ) ℓ (payloadAt Φ s ℓ)) := by
  obtain ⟨p, t, hp⟩ := h
  exact ⟨p, by rw [payloadAt_eq hu hp]; exact hp⟩

/-- **The erasure has the payloads of `Φ`.** -/
theorem payloadAt_erasePlain {s : StableSite → Bool} (hu : AtMostOneRayPerSite Φ s)
    {ℓ : StableSite} (h : ∃ k, HoldsSite Φ s k ℓ) :
    payloadAt (erasePlain Φ) s ℓ = payloadAt Φ s ℓ := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨q, hq⟩ := payloadAt_spec hu hk
  obtain ⟨p, hp⟩ := rayRef_keepRays_of (P := fun t => ¬ PlainTerm t) hq siteRay_not_plain
  exact payloadAt_eq (atMostOneRayPerSite_erasePlain hu) hp

/-- **The erased side of an admissible-shaped constellation.** -/
theorem AdmissibleShaped.erase (h : AdmissibleShaped Θ Φ) : ShapedSide Θ (erasePlain Φ) where
  support := by
    obtain ⟨N, hN⟩ := h.support
    exact ⟨N, fun k hk => hN k (by rwa [isSome_erasePlain] at hk)⟩
  side := by
    refine ⟨fun {k p x} hx => ?_, fun h₁ h₂ => (atMostOneRayPerSite_erasePlain h.uniq).eq h₁ h₂⟩
    obtain ⟨hnp, q, hq⟩ := rayRef_erasePlain hx
    rcases h.located _ _ _ hq with ⟨b, ℓ, w, hℓ, hw, rfl⟩ | hpl
    · exact ⟨ℓ, w, hℓ, hw, by rw [h.sign hq]⟩
    · exact absurd hpl hnp
  cover ℓ hℓ := by
    obtain ⟨k, hk⟩ := h.cover ℓ hℓ
    exact ⟨k, holdsSite_erasePlain_iff.mpr hk⟩
  holds k hk := by
    obtain ⟨ℓ, hℓ⟩ := h.holds k (by rwa [isSome_erasePlain] at hk)
    exact ⟨ℓ, holdsSite_erasePlain_iff.mpr hℓ⟩

/-- **D's note**: an admissible arrow over a nonempty placement is admissible-shaped. -/
theorem admissibleShaped_of_isAdmissibleArrow (hne : Θ ≠ []) (h : IsAdmissibleArrow Θ Φ) :
    AdmissibleShaped Θ Φ where
  support := h.arrow.mem.1.1.1
  located := h.arrow.mem.1.2
  sign hx := (sign_of_admissible h.arrow.apart h hx).1
  uniq := placed_atMostOneRayPerSite h.arrow.apart h.arrow.mem
  cover ℓ hℓ := by
    obtain ⟨c, hc, hcℓ⟩ := hℓ
    have hsign := placedSign_eq_leafSign h.arrow.apart hc hcℓ
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route c.1 c.2).mp hcℓ
    obtain ⟨-, k, ⟨p, t, hk⟩, -⟩ :=
      leafCoverage_iff_starPartition.mp ((h.admissible c hc).complete π hπ)
    exact ⟨k, p, t, by rw [hsign]; exact hk⟩
  holds k hk := placed_holdsSite h.arrow.apart hne h.arrow.mem hk

theorem shapedOfAdmissible : ShapedOfAdmissibleStatement :=
  fun _ _ hne h => admissibleShaped_of_isAdmissibleArrow hne h

/-- **A site held by a shaped side is a leaf.** -/
theorem ShapedSide.holds_site (hv : ShapedSide Θ Ψ) {k : Nat} {ℓ : StableSite}
    (h : HoldsSite Ψ (placedSign Θ) k ℓ) : placedSites Θ ℓ :=
  let ⟨_, _, hp⟩ := h
  (hv.side.rayRef_siteRay hp).2.1

/-- **A site held by an admissible-shaped constellation is a leaf.** -/
theorem AdmissibleShaped.holds_site (h : AdmissibleShaped Θ Φ) {k : Nat} {ℓ : StableSite}
    (hk : HoldsSite Φ (placedSign Θ) k ℓ) : placedSites Θ ℓ :=
  h.erase.holds_site (holdsSite_erasePlain_iff.mpr hk)

/-- **Renaming a site ray renames its payload.** -/
theorem rename_siteRay (ρ : Nat → Nat) (b : Bool) (ℓ : StableSite) (t : Term signature) :
    Term.rename ρ (siteRay b ℓ t) = siteRay b ℓ (Term.rename ρ t) := rfl

end Side

/-! ## `~E` on admissible-shaped constellations is presentation equivalence of the erasures -/

section Presentation

variable {Θ : Placement} {Φ Φ' : RawConstellation signature}

/-- **The erasure has no plain ray**, so forgetting the sites of plain rays leaves it unchanged. -/
theorem mapRays_forgetSite_erasePlain (Φ : RawConstellation signature) :
    (erasePlain Φ).mapRays forgetSite = erasePlain Φ :=
  TranscendentalSyntax.MLL.mapRays_eq_self fun r =>
    forgetSite_of_not_plain (rayRef_erasePlain r.rayRef_eq).1

/-- **`~E` is presentation equivalence of the erasures.** -/
theorem erasedEquivalent_iff_presentationEquivalent :
    ErasedEquivalent Φ Φ' ↔ (erasePlain Φ).PresentationEquivalent (erasePlain Φ') := by
  show (PlainSiteEquivalent _ _) ↔ _
  unfold PlainSiteEquivalent
  rw [mapRays_forgetSite_erasePlain, mapRays_forgetSite_erasePlain]

/-- **Fact 0, `(⇒)`.** -/
theorem blocks_of_erasedEquivalent (h₁ : AdmissibleShaped Θ Φ) (h₂ : AdmissibleShaped Θ Φ')
    (h : ErasedEquivalent Φ Φ') :
    starPartition Φ (placedSign Θ) = starPartition Φ' (placedSign Θ) ∧ BlocksVariant Θ Φ Φ' := by
  have he := erasedEquivalent_iff_presentationEquivalent.mp h
  refine ⟨?_, fun k _ => ?_⟩
  · rw [← starPartition_erasePlain (Φ := Φ), ← starPartition_erasePlain (Φ := Φ')]
    exact (starPartition_presentationEquivalent he _).symm
  · obtain ⟨e⟩ := he
    obtain ⟨κ, β, π, hf, -, -, -⟩ := presentationEquiv_refMap e
    refine ⟨π k, fun ℓ hℓ => ?_⟩
    obtain ⟨q, hq⟩ := payloadAt_spec h₁.uniq hℓ
    obtain ⟨p, hp⟩ := rayRef_keepRays_of (P := fun t => ¬ PlainTerm t) hq siteRay_not_plain
    have h' := hf hp
    rw [rename_siteRay] at h'
    have e₂ := payloadAt_eq (atMostOneRayPerSite_erasePlain h₂.uniq) h'
    rw [payloadAt_erasePlain h₂.uniq (h₂.cover ℓ (h₁.holds_site hℓ))] at e₂
    exact e₂

end Presentation

/-! ## Equal partitions and variant blocks give an equivalence of presentations -/

section Construction

variable {Θ : Placement} {Ψ Ψ' : RawConstellation signature}

/-- **The leaf of the ray at a position of a star**, chosen. -/
noncomputable def shapeLeaf (Ψ : RawConstellation signature) (o : Ψ.Occurrence)
    (i : Fin (Ψ.starAt o).1) : StableSite :=
  Classical.epsilon fun ℓ => ∃ b t, (Ψ.starAt o).2 i = siteRay b ℓ t

/-- **The payload of the ray at a position of a star**, chosen. -/
noncomputable def shapePay (Ψ : RawConstellation signature) (o : Ψ.Occurrence)
    (i : Fin (Ψ.starAt o).1) : Term signature :=
  Classical.epsilon fun t => ∃ b, (Ψ.starAt o).2 i = siteRay b (shapeLeaf Ψ o i) t

theorem starAt_eq_shape (hv : ShapedSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    (Ψ.starAt o).2 i =
      siteRay (placedSign Θ (shapeLeaf Ψ o i)) (shapeLeaf Ψ o i) (shapePay Ψ o i) := by
  have hr := rayRef_starAt o i
  obtain ⟨ℓ, w, -, -, e⟩ := hv.side.isSiteRay hr
  have h₁ : ∃ b t, (Ψ.starAt o).2 i = siteRay b (shapeLeaf Ψ o i) t :=
    Classical.epsilon_spec (p := fun ℓ => ∃ b t, (Ψ.starAt o).2 i = siteRay b ℓ t) ⟨ℓ, _, w, e⟩
  obtain ⟨b₁, t₁, e₁⟩ := h₁
  have h₂ : ∃ b, (Ψ.starAt o).2 i = siteRay b (shapeLeaf Ψ o i) (shapePay Ψ o i) :=
    Classical.epsilon_spec
      (p := fun t => ∃ b, (Ψ.starAt o).2 i = siteRay b (shapeLeaf Ψ o i) t) ⟨t₁, b₁, e₁⟩
  obtain ⟨b₂, e₂⟩ := h₂
  have hs := (hv.side.rayRef_siteRay (hr.trans (congrArg some e₂))).2.2
  rw [e₂, hs]

theorem rayRef_shape (hv : ShapedSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    Ψ.rayRef o.val i.val =
      some (siteRay (placedSign Θ (shapeLeaf Ψ o i)) (shapeLeaf Ψ o i) (shapePay Ψ o i)) :=
  (rayRef_starAt o i).trans (congrArg some (starAt_eq_shape hv o i))

theorem holds_shapeLeaf (hv : ShapedSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    HoldsSite Ψ (placedSign Θ) o.val (shapeLeaf Ψ o i) :=
  ⟨i.val, _, rayRef_shape hv o i⟩

/-- **The payload of a position is the payload at its leaf.** -/
theorem shapePay_eq (hv : ShapedSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    shapePay Ψ o i = payloadAt Ψ (placedSign Θ) (shapeLeaf Ψ o i) :=
  (payloadAt_eq ⟨hv.side.uniq⟩ (rayRef_shape hv o i)).symm

/-- **The leaf of the ray at the position of a leaf is that leaf.** -/
theorem shapeLeaf_posOfLeaf (hv : ShapedSide Θ Ψ) {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ (placedSign Θ) o.val ℓ) :
    shapeLeaf Ψ o ⟨posOfLeaf Ψ (placedSign Θ) o.val ℓ, posOfLeaf_lt h⟩ = ℓ := by
  obtain ⟨t, ht⟩ := posOfLeaf_spec h
  have e := (rayRef_shape hv o ⟨_, posOfLeaf_lt h⟩).symm.trans ht
  exact (siteRay_inj (Option.some.inj e)).2.1

/-- **The position of the leaf of a position is that position.** -/
theorem posOfLeaf_shapeLeaf (hv : ShapedSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    posOfLeaf Ψ (placedSign Θ) o.val (shapeLeaf Ψ o i) = i.val := by
  obtain ⟨t, ht⟩ := posOfLeaf_spec (holds_shapeLeaf hv o i)
  have e := hv.side.uniq ht (rayRef_shape hv o i)
  simp only [Prod.mk.injEq] at e
  exact e.2

/-- **The star of `Ψ'` holding a chosen leaf of a star of `Ψ`.** -/
noncomputable def shapeTransfer (hv : ShapedSide Θ Ψ) (hv' : ShapedSide Θ Ψ')
    (o : Ψ.Occurrence) : Ψ'.Occurrence :=
  ⟨Classical.choose
      (hv'.cover _ (hv.holds_site (Classical.choose_spec (hv.holds o.val o.property)))),
    holds_isSome (Classical.choose_spec
      (hv'.cover _ (hv.holds_site (Classical.choose_spec (hv.holds o.val o.property)))))⟩

variable (hv : ShapedSide Θ Ψ) (hv' : ShapedSide Θ Ψ')
  (hP : starPartition Ψ (placedSign Θ) = starPartition Ψ' (placedSign Θ))

include hP in
/-- **The transferred star holds every leaf of the star**, with equal star partitions. -/
theorem holds_shapeTransfer {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ (placedSign Θ) o.val ℓ) :
    HoldsSite Ψ' (placedSign Θ) (shapeTransfer hv hv' o).val ℓ := by
  have hℓ := Classical.choose_spec (hv.holds o.val o.property)
  have hc := Classical.choose_spec (hv'.cover _ (hv.holds_site hℓ))
  have hpart :
      starPartition Ψ' (placedSign Θ) ℓ (Classical.choose (hv.holds o.val o.property)) := by
    rw [← hP]
    exact ⟨o.val, h, hℓ⟩
  obtain ⟨k, h₁, h₂⟩ := hpart
  have e := AtMostOneRayPerSite.star_eq ⟨hv'.side.uniq⟩ h₂ hc
  have e' : (shapeTransfer hv hv' o).val = Classical.choose (hv'.cover _ (hv.holds_site hℓ)) := rfl
  rw [e', ← e]
  exact h₁

include hP in
theorem shapeTransfer_shapeTransfer (o : Ψ.Occurrence) :
    shapeTransfer hv' hv (shapeTransfer hv hv' o) = o := by
  obtain ⟨ℓ, hℓ⟩ := hv.holds o.val o.property
  have h₁ := holds_shapeTransfer hv hv' hP hℓ
  have h₂ := holds_shapeTransfer hv' hv hP.symm h₁
  exact Subtype.ext (AtMostOneRayPerSite.star_eq ⟨hv.side.uniq⟩ h₂ hℓ)

include hP in
theorem holds_of_shapeTransfer {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ' (placedSign Θ) (shapeTransfer hv hv' o).val ℓ) :
    HoldsSite Ψ (placedSign Θ) o.val ℓ := by
  have h' := holds_shapeTransfer hv' hv hP.symm h
  rwa [shapeTransfer_shapeTransfer hv hv' hP] at h'

/-- **The stars, matched by their leaves.** -/
noncomputable def shapeOccBij : IndexBijection Ψ.Occurrence Ψ'.Occurrence where
  forward := shapeTransfer hv hv'
  backward := shapeTransfer hv' hv
  leftInv := shapeTransfer_shapeTransfer hv hv' hP
  rightInv := shapeTransfer_shapeTransfer hv' hv hP.symm

/-- **The rays of matched stars, matched by their leaves.** -/
noncomputable def shapeRayBij (o : Ψ.Occurrence) :
    IndexBijection (Fin (Ψ.starAt o).1) (Fin (Ψ'.starAt (shapeTransfer hv hv' o)).1) where
  forward i := ⟨posOfLeaf Ψ' (placedSign Θ) (shapeTransfer hv hv' o).val (shapeLeaf Ψ o i),
    posOfLeaf_lt (holds_shapeTransfer hv hv' hP (holds_shapeLeaf hv o i))⟩
  backward j := ⟨posOfLeaf Ψ (placedSign Θ) o.val (shapeLeaf Ψ' (shapeTransfer hv hv' o) j),
    posOfLeaf_lt (holds_of_shapeTransfer hv hv' hP (holds_shapeLeaf hv' _ j))⟩
  leftInv i := by
    apply Fin.ext
    simp only
    rw [shapeLeaf_posOfLeaf hv' (holds_shapeTransfer hv hv' hP (holds_shapeLeaf hv o i))]
    exact posOfLeaf_shapeLeaf hv o i
  rightInv j := by
    apply Fin.ext
    simp only
    rw [shapeLeaf_posOfLeaf hv (holds_of_shapeTransfer hv hv' hP (holds_shapeLeaf hv' _ j))]
    exact posOfLeaf_shapeLeaf hv' _ j

theorem shapeLeaf_shapeRayBij (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    shapeLeaf Ψ' (shapeTransfer hv hv' o) ((shapeRayBij hv hv' hP o).forward i) =
      shapeLeaf Ψ o i :=
  shapeLeaf_posOfLeaf hv' (holds_shapeTransfer hv hv' hP (holds_shapeLeaf hv o i))

variable {hv hv' hP} in
/-- **Matched stars are variants**: the rays matched by their leaves, the variables by the
permutation of the block. -/
noncomputable def shapeStarVariant (hB : BlocksVariant Θ Ψ Ψ') (o : Ψ.Occurrence) :
    (Ψ.starAt o).VariantMap (Ψ'.starAt (shapeTransfer hv hv' o)) where
  rays := shapeRayBij hv hv' hP o
  permutation := Classical.choose (hB o.val o.property)
  maps i := by
    rw [starAt_eq_shape hv o i, starAt_eq_shape hv' _ ((shapeRayBij hv hv' hP o).forward i),
      shapeLeaf_shapeRayBij, rename_siteRay, shapePay_eq hv, shapePay_eq hv',
      shapeLeaf_shapeRayBij]
    congr 1
    exact (Classical.choose_spec (hB o.val o.property) _ (holds_shapeLeaf hv o i)).symm

include hv hv' hP in
/-- **Equal star partitions and variant blocks give an equivalence of presentations.** -/
theorem presentationEquivalent_of_blocks (hB : BlocksVariant Θ Ψ Ψ') :
    Ψ.PresentationEquivalent Ψ' :=
  ⟨⟨shapeOccBij hv hv' hP, shapeStarVariant (hv := hv) (hv' := hv') (hP := hP) hB⟩⟩

end Construction

/-! ## Fact 0 -/

section Fact0

variable {Θ : Placement} {Φ₁ Φ₂ : RawConstellation signature}

/-- **Variant blocks pass to the erasures.** -/
theorem blocksVariant_erasePlain (h₁ : AdmissibleShaped Θ Φ₁) (h₂ : AdmissibleShaped Θ Φ₂)
    (hB : BlocksVariant Θ Φ₁ Φ₂) : BlocksVariant Θ (erasePlain Φ₁) (erasePlain Φ₂) := by
  intro k hk
  obtain ⟨ν, hν⟩ := hB k (by rwa [isSome_erasePlain] at hk)
  refine ⟨ν, fun ℓ hℓ => ?_⟩
  have hℓ' := holdsSite_erasePlain_iff.mp hℓ
  rw [payloadAt_erasePlain h₂.uniq (h₂.cover ℓ (h₁.holds_site hℓ')),
    payloadAt_erasePlain h₁.uniq ⟨k, hℓ'⟩]
  exact hν ℓ hℓ'

/-- **Fact 0** (agent D, §1): on admissible-shaped constellations, `~E` is equality of the star
partitions with variant payload tuples, block by block. -/
theorem erasedEquivalent_iff_blocks (h₁ : AdmissibleShaped Θ Φ₁) (h₂ : AdmissibleShaped Θ Φ₂) :
    ErasedEquivalent Φ₁ Φ₂ ↔
      starPartition Φ₁ (placedSign Θ) = starPartition Φ₂ (placedSign Θ) ∧
        BlocksVariant Θ Φ₁ Φ₂ := by
  refine ⟨blocks_of_erasedEquivalent h₁ h₂, fun ⟨hP, hB⟩ => ?_⟩
  have hP' : starPartition (erasePlain Φ₁) (placedSign Θ) =
      starPartition (erasePlain Φ₂) (placedSign Θ) := by
    rw [starPartition_erasePlain, starPartition_erasePlain, hP]
  exact (erasedEquivalent_erasePlain Φ₁).trans
    ((ErasedEquivalent.of_equivalent (presentationEquivalent_of_blocks h₁.erase h₂.erase hP'
      (blocksVariant_erasePlain h₁ h₂ hB))).trans (erasedEquivalent_erasePlain Φ₂).symm)

theorem fact0 : Fact0Statement := fun _ _ _ h₁ h₂ => erasedEquivalent_iff_blocks h₁ h₂

end Fact0

end TranscendentalSyntax.MLL.ProbeR00
