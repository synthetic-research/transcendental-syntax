import Probe.Bracketing
import Probe.RelocParLeft

/-!
# Probe (blocks, #58 C3): relocating the formula of a bracketing onto its placement

Research probe for #58 (C3), the block decomposition. For a bracketing `b` of an apart placement,
the formula of its shape (`Bracketing.formula`, a par at each node), put at a fresh address
(`Bracketing.source`), is relocated onto the placement: every leaf's subtree below the source goes
onto the subtree below the leaf's own address. Then `Par_b` and its tests are the images of the
formula and its tests (`Bracketing.iterPar_eq_image`, `Bracketing.tests_eq_image`), with the sites
(`Bracketing.imageSites_formula`) and the placement's signs (`Bracketing.placedSign_relocate`)
moved along.

- **Exchanging two subtrees** (`swapReloc s t`): the addresses below `s` and those below `t`
  exchanged, route by route, every other site kept, when the two subtrees are apart (the identity
  otherwise). It is an involution (`swapSite_swapSite`), moves `s` onto `t`
  (`swapReloc_movesBelow`), and keeps every site outside the two subtrees (`swapReloc_fix`).
- **Along a bracketing** (`Bracketing.reloc`): the exchange at each leaf of its source address and
  its own address, composed over the nodes (`relocTrans`). When the bracketing fits at the source
  (`Bracketing.Fits`: at each leaf the two subtrees apart, at each node the two sides' regions
  apart) it keeps every site outside its region (`Bracketing.reloc_fix`), maps the region into
  itself (`Bracketing.reloc_region`), is an involution (`Bracketing.reloc_map_map`), and moves
  every leaf (`Bracketing.movesLeaves_reloc`).
- **The fresh source** (`freshIndex`, `Bracketing.source`): a conclusion index above every index
  of the placement, so an apart placement fits there (`Bracketing.fits_source`).
- **Images, for any relocation moving the leaves** (`MovesLeaves`): of the formula's
  interpretation (`image_interp_formula`), of its sites (`imageSites_formula`), of its tests
  (`image_tests_formula`), and its leaf signs are the placement's (`placedSign_relocate`).

Nothing here changes the model: relocation is the model's `SiteRelocation.relocate`, and the
images are the library's `PreBehaviour.image`.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.BlockFacts

open SourceStellar

/-! ## Routes below an address -/

section Routes

/-- **The rest of a route after a prefix**, if it is a prefix. -/
def stripPrefix : List Branch → List Branch → Option (List Branch)
  | [], l => some l
  | _ :: _, [] => none
  | a :: p, b :: l => if a = b then stripPrefix p l else none

theorem stripPrefix_append : ∀ (p π : List Branch), stripPrefix p (p ++ π) = some π
  | [], _ => rfl
  | a :: p, π => by
      show (if a = a then stripPrefix p (p ++ π) else none) = some π
      rw [ite_eq_left rfl, stripPrefix_append p π]

theorem eq_append_of_stripPrefix : ∀ {p l π : List Branch}, stripPrefix p l = some π → l = p ++ π
  | [], _, _, h => (Option.some.inj h).symm ▸ rfl
  | _ :: _, [], _, h => by cases h
  | a :: p, b :: l, π, h => by
      by_cases e : a = b
      · subst e
        have h' : stripPrefix p l = some π := by
          have := h
          simp only [stripPrefix] at this
          exact this
        rw [eq_append_of_stripPrefix h']
        rfl
      · simp only [stripPrefix, e, ↓reduceIte, reduceCtorEq] at h

/-- **The route from `u` down to `v`**, if `v` is at or below `u`. -/
def routeBelow (u v : SequentVertex) : Option (List Branch) :=
  if v.1 = u.1 then stripPrefix u.2 v.2 else none

theorem routeBelow_append (u : SequentVertex) (π : List Branch) :
    routeBelow u (u.1, u.2 ++ π) = some π := by
  simp only [routeBelow, ↓reduceIte, stripPrefix_append]

theorem eq_of_routeBelow {u v : SequentVertex} {π : List Branch} (h : routeBelow u v = some π) :
    v = (u.1, u.2 ++ π) := by
  obtain ⟨v₁, v₂⟩ := v
  unfold routeBelow at h
  split at h
  · rename_i e
    simp only at e h
    rw [e, eq_append_of_stripPrefix h]
  · cases h

theorem below_of_routeBelow {u v : SequentVertex} {π : List Branch}
    (h : routeBelow u v = some π) : Below u (.address v) :=
  ⟨π, by rw [eq_of_routeBelow h]⟩

theorem routeBelow_eq_none {u v : SequentVertex} (h : ¬ Below u (.address v)) :
    routeBelow u v = none := by
  cases e : routeBelow u v with
  | none => rfl
  | some π => exact (h (below_of_routeBelow e)).elim

theorem below_address {u : SequentVertex} (π : List Branch) :
    Below u (.address (u.1, u.2 ++ π)) :=
  ⟨π, rfl⟩

end Routes

/-! ## Exchanging two subtrees -/

section Swap

variable {s t : SequentVertex}

/-- **The exchange of the subtrees below `s` and `t`**, on sequent addresses. -/
def swapAddr (s t v : SequentVertex) : SequentVertex :=
  match routeBelow s v with
  | some π => (t.1, t.2 ++ π)
  | none =>
    match routeBelow t v with
    | some π => (s.1, s.2 ++ π)
    | none => v

/-- **The exchange on sites**: positions are kept. -/
def swapSite (s t : SequentVertex) : StableSite → StableSite
  | .address v => .address (swapAddr s t v)
  | .position w => .position w

theorem swapAddr_source (s t : SequentVertex) (π : List Branch) :
    swapAddr s t (s.1, s.2 ++ π) = (t.1, t.2 ++ π) := by
  simp only [swapAddr, routeBelow_append]

theorem routeBelow_target_none (hap : Apart (Below s) (Below t)) (π : List Branch) :
    routeBelow s (t.1, t.2 ++ π) = none :=
  routeBelow_eq_none fun h => hap _ h (below_address π)

theorem swapAddr_target (hap : Apart (Below s) (Below t)) (π : List Branch) :
    swapAddr s t (t.1, t.2 ++ π) = (s.1, s.2 ++ π) := by
  simp only [swapAddr, routeBelow_target_none hap, routeBelow_append]

theorem swapAddr_other {v : SequentVertex} (hs : routeBelow s v = none)
    (ht : routeBelow t v = none) : swapAddr s t v = v := by
  simp only [swapAddr, hs, ht]

/-- **The exchange is an involution**, when the two subtrees are apart. -/
theorem swapAddr_swapAddr (hap : Apart (Below s) (Below t)) (v : SequentVertex) :
    swapAddr s t (swapAddr s t v) = v := by
  cases hs : routeBelow s v with
  | some π =>
      rw [eq_of_routeBelow hs, swapAddr_source, swapAddr_target hap]
  | none =>
      cases ht : routeBelow t v with
      | some π =>
          rw [eq_of_routeBelow ht, swapAddr_target hap, swapAddr_source]
      | none => rw [swapAddr_other hs ht, swapAddr_other hs ht]

theorem swapSite_swapSite (hap : Apart (Below s) (Below t)) (ℓ : StableSite) :
    swapSite s t (swapSite s t ℓ) = ℓ := by
  cases ℓ with
  | address v => show StableSite.address (swapAddr s t (swapAddr s t v)) = _; rw [swapAddr_swapAddr hap]
  | position w => rfl

open Classical in
/-- **The relocation exchanging the subtrees below `s` and `t`**, when they are apart; the
identity otherwise. -/
noncomputable def swapReloc (s t : SequentVertex) : SiteRelocation where
  map ℓ := if Apart (Below s) (Below t) then swapSite s t ℓ else ℓ
  injective {ℓ ℓ'} h := by
    have h' : (if Apart (Below s) (Below t) then swapSite s t ℓ else ℓ) =
        (if Apart (Below s) (Below t) then swapSite s t ℓ' else ℓ') := h
    by_cases hap : Apart (Below s) (Below t)
    · rw [ite_eq_left hap, ite_eq_left hap] at h'
      rw [← swapSite_swapSite hap ℓ, h', swapSite_swapSite hap]
    · rwa [ite_eq_right hap, ite_eq_right hap] at h'

theorem swapReloc_map (hap : Apart (Below s) (Below t)) (ℓ : StableSite) :
    (swapReloc s t).map ℓ = swapSite s t ℓ :=
  ite_eq_left hap

/-- **It moves the subtree below `s` onto the one below `t`.** -/
theorem swapReloc_movesBelow (hap : Apart (Below s) (Below t)) : (swapReloc s t).MovesBelow s t :=
  fun π => by
    rw [swapReloc_map hap]
    show StableSite.address (swapAddr s t (s.1, s.2 ++ π)) = _
    rw [swapAddr_source]

/-- **It keeps every site outside the two subtrees.** -/
theorem swapReloc_fix (hap : Apart (Below s) (Below t)) {ℓ : StableSite} (hs : ¬ Below s ℓ)
    (ht : ¬ Below t ℓ) : (swapReloc s t).map ℓ = ℓ := by
  rw [swapReloc_map hap]
  cases ℓ with
  | address v =>
      show StableSite.address (swapAddr s t v) = _
      rw [swapAddr_other (routeBelow_eq_none hs) (routeBelow_eq_none ht)]
  | position w => rfl

/-- **It sends the subtree below `s` into the one below `t`, and back.** -/
theorem swapReloc_below (hap : Apart (Below s) (Below t)) {ℓ : StableSite} :
    (Below s ℓ → Below t ((swapReloc s t).map ℓ)) ∧
      (Below t ℓ → Below s ((swapReloc s t).map ℓ)) := by
  rw [swapReloc_map hap]
  refine ⟨fun ⟨π, e⟩ => ?_, fun ⟨π, e⟩ => ?_⟩
  · subst e
    show Below t (.address (swapAddr s t _))
    rw [swapAddr_source]
    exact below_address π
  · subst e
    show Below s (.address (swapAddr s t _))
    rw [swapAddr_target hap]
    exact below_address π

theorem swapReloc_map_map (hap : Apart (Below s) (Below t)) (ℓ : StableSite) :
    (swapReloc s t).map ((swapReloc s t).map ℓ) = ℓ := by
  rw [swapReloc_map hap, swapReloc_map hap, swapSite_swapSite hap]

/-- **One relocation after another.** -/
def relocTrans (ρ₁ ρ₂ : SiteRelocation) : SiteRelocation where
  map ℓ := ρ₂.map (ρ₁.map ℓ)
  injective h := ρ₁.injective (ρ₂.injective h)

theorem relocTrans_map (ρ₁ ρ₂ : SiteRelocation) (ℓ : StableSite) :
    (relocTrans ρ₁ ρ₂).map ℓ = ρ₂.map (ρ₁.map ℓ) := rfl

end Swap

/-! ## Relocations moving the leaves of a bracketing -/

section Leaves

/-- **`ρ` moves every leaf of `b` below `v`**: the leaf at the route `π` below `v` (the address of
the corresponding subformula of `b.formula` at `v`) goes onto the leaf's own address. -/
def MovesLeaves (ρ : SiteRelocation) : Bracketing → SequentVertex → Prop
  | .leaf _ w, v => ρ.MovesBelow v w
  | .node l r, v => MovesLeaves ρ l (child v .left) ∧ MovesLeaves ρ r (child v .right)

/-- **The region a bracketing's relocation acts on, from the source `v`**: at each leaf, the
subtree below its source address and the subtree below its own address. -/
def Bracketing.region : Bracketing → SequentVertex → StableSite → Prop
  | .leaf _ w, v => fun ℓ => Below v ℓ ∨ Below w ℓ
  | .node l r, v => fun ℓ => l.region (child v .left) ℓ ∨ r.region (child v .right) ℓ

/-- **The bracketing fits at the source `v`**: at each leaf, the source's subtree and the leaf's
subtree are apart; at each node, the regions of the two sides are apart. -/
def Bracketing.Fits : Bracketing → SequentVertex → Prop
  | .leaf _ w, v => Apart (Below v) (Below w)
  | .node l r, v => l.Fits (child v .left) ∧ r.Fits (child v .right) ∧
      Apart (l.region (child v .left)) (r.region (child v .right))

/-- **The relocation of a bracketing from the source `v`**: the exchange of each leaf's source
subtree with its own subtree, the left side's first. -/
noncomputable def Bracketing.reloc : Bracketing → SequentVertex → SiteRelocation
  | .leaf _ w, v => swapReloc v w
  | .node l r, v => relocTrans (l.reloc (child v .left)) (r.reloc (child v .right))

theorem Bracketing.reloc_fix : ∀ (b : Bracketing) (v : SequentVertex), b.Fits v →
    ∀ {ℓ}, ¬ b.region v ℓ → (b.reloc v).map ℓ = ℓ
  | .leaf _ _, _, hf, _, hℓ => swapReloc_fix hf (fun h => hℓ (.inl h)) (fun h => hℓ (.inr h))
  | .node l r, v, ⟨hl, hr, _⟩, ℓ, hℓ => by
      show (r.reloc _).map ((l.reloc _).map ℓ) = ℓ
      rw [l.reloc_fix _ hl (fun h => hℓ (.inl h)), r.reloc_fix _ hr (fun h => hℓ (.inr h))]

theorem Bracketing.reloc_region : ∀ (b : Bracketing) (v : SequentVertex), b.Fits v →
    ∀ {ℓ}, b.region v ℓ → b.region v ((b.reloc v).map ℓ)
  | .leaf _ _, _, hf, _, hℓ => hℓ.elim (fun h => .inr ((swapReloc_below hf).1 h))
      (fun h => .inl ((swapReloc_below hf).2 h))
  | .node l r, v, ⟨hl, hr, hlr⟩, ℓ, hℓ => by
      show l.region _ ((r.reloc _).map ((l.reloc _).map ℓ)) ∨
        r.region _ ((r.reloc _).map ((l.reloc _).map ℓ))
      rcases hℓ with h | h
      · have h' := l.reloc_region _ hl h
        rw [r.reloc_fix _ hr (hlr _ h')]
        exact .inl h'
      · rw [l.reloc_fix _ hl (fun h' => hlr _ h' h)]
        exact .inr (r.reloc_region _ hr h)

/-- **The relocation of a fitting bracketing is an involution.** -/
theorem Bracketing.reloc_map_map : ∀ (b : Bracketing) (v : SequentVertex), b.Fits v →
    ∀ ℓ, (b.reloc v).map ((b.reloc v).map ℓ) = ℓ
  | .leaf _ _, _, hf, ℓ => swapReloc_map_map hf ℓ
  | .node l r, v, ⟨hl, hr, hlr⟩, ℓ => by
      show (r.reloc _).map ((l.reloc _).map ((r.reloc _).map ((l.reloc _).map ℓ))) = ℓ
      by_cases h₁ : l.region (child v .left) ℓ
      · have h₁' := l.reloc_region _ hl h₁
        rw [r.reloc_fix _ hr (hlr _ h₁'), l.reloc_map_map _ hl, r.reloc_fix _ hr (hlr _ h₁)]
      · by_cases h₂ : r.region (child v .right) ℓ
        · have h₂' := r.reloc_region _ hr h₂
          rw [l.reloc_fix _ hl h₁, l.reloc_fix _ hl (fun h => hlr _ h h₂'),
            r.reloc_map_map _ hr]
        · rw [l.reloc_fix _ hl h₁, r.reloc_fix _ hr h₂, l.reloc_fix _ hl h₁,
            r.reloc_fix _ hr h₂]

/-- **A relocation followed by one keeping the region moves the same leaves.** -/
theorem movesLeaves_trans_left {ρ₁ ρ₂ : SiteRelocation} :
    ∀ (b : Bracketing) (v : SequentVertex), MovesLeaves ρ₁ b v →
      (∀ ℓ, b.region v ℓ → ρ₂.map ℓ = ℓ) → MovesLeaves (relocTrans ρ₁ ρ₂) b v
  | .leaf _ _, _, h, hfix => fun π => by
      rw [relocTrans_map, h π]
      exact hfix _ (.inr (below_address π))
  | .node l r, _, ⟨hl, hr⟩, hfix =>
      ⟨movesLeaves_trans_left l _ hl fun ℓ h => hfix ℓ (.inl h),
        movesLeaves_trans_left r _ hr fun ℓ h => hfix ℓ (.inr h)⟩

/-- **A relocation keeping the region followed by one moving the leaves moves them.** -/
theorem movesLeaves_trans_right {ρ₁ ρ₂ : SiteRelocation} :
    ∀ (b : Bracketing) (v : SequentVertex), (∀ ℓ, b.region v ℓ → ρ₁.map ℓ = ℓ) →
      MovesLeaves ρ₂ b v → MovesLeaves (relocTrans ρ₁ ρ₂) b v
  | .leaf _ _, _, hfix, h => fun π => by
      rw [relocTrans_map, hfix _ (.inl (below_address π)), h π]
  | .node l r, _, hfix, ⟨hl, hr⟩ =>
      ⟨movesLeaves_trans_right l _ (fun ℓ h => hfix ℓ (.inl h)) hl,
        movesLeaves_trans_right r _ (fun ℓ h => hfix ℓ (.inr h)) hr⟩

/-- **The relocation of a fitting bracketing moves every leaf.** -/
theorem Bracketing.movesLeaves_reloc : ∀ (b : Bracketing) (v : SequentVertex), b.Fits v →
    MovesLeaves (b.reloc v) b v
  | .leaf _ _, _, hf => swapReloc_movesBelow hf
  | .node l r, _, ⟨hl, hr, hlr⟩ =>
      ⟨movesLeaves_trans_left l _ (l.movesLeaves_reloc _ hl)
          fun _ h => r.reloc_fix _ hr (hlr _ h),
        movesLeaves_trans_right r _ (fun _ h => l.reloc_fix _ hl fun h' => hlr _ h' h)
          (r.movesLeaves_reloc _ hr)⟩

end Leaves

/-! ## A fresh source -/

section Fresh

/-- **A conclusion index above every index of the placement.** -/
def freshIndex (Θ : Placement) : Nat :=
  Θ.foldr (fun c n => max (c.2.1 + 1) n) 0

theorem lt_freshIndex : ∀ {Θ : Placement} {c : Formula × SequentVertex}, c ∈ Θ →
    c.2.1 < freshIndex Θ
  | d :: Θ, c, h => by
      show c.2.1 < max (d.2.1 + 1) (freshIndex Θ)
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := lt_freshIndex h
        omega

/-- **The source of a bracketing**: the root of a fresh conclusion index. -/
def Bracketing.source (b : Bracketing) : SequentVertex := (freshIndex b.placement, [])

/-- **A region lies below the source or below a leaf's address.** -/
theorem Bracketing.region_sub : ∀ (b : Bracketing) (v : SequentVertex) {ℓ : StableSite},
    b.region v ℓ → Below v ℓ ∨ ∃ c ∈ b.placement, Below c.2 ℓ
  | .leaf C w, v, ℓ, h => h.elim .inl fun h => .inr ⟨(C, w), List.mem_singleton_self _, h⟩
  | .node l r, v, ℓ, h => by
      rcases h with h | h
      · rcases l.region_sub _ h with h | ⟨c, hc, h⟩
        · exact .inl (below_of_child h)
        · exact .inr ⟨c, List.mem_append_left _ hc, h⟩
      · rcases r.region_sub _ h with h | ⟨c, hc, h⟩
        · exact .inl (below_of_child h)
        · exact .inr ⟨c, List.mem_append_right _ hc, h⟩

/-- **An apart placement fits at any source whose index none of its addresses has.** -/
theorem Bracketing.fits_of_placedApart : ∀ (b : Bracketing) (v : SequentVertex),
    PlacedApart b.placement → (∀ c ∈ b.placement, c.2.1 ≠ v.1) → b.Fits v
  | .leaf C w, v, _, hk => fun ℓ h₁ h₂ =>
      hk (C, w) (List.mem_singleton_self _)
        ((index_of_below h₂).symm.trans (index_of_below h₁))
  | .node l r, v, hap, hk => by
      refine ⟨l.fits_of_placedApart _ (placedApart_append_left hap)
          (fun c hc => hk c (List.mem_append_left _ hc)),
        r.fits_of_placedApart _ (placedApart_append_right hap)
          (fun c hc => hk c (List.mem_append_right _ hc)), fun ℓ h₁ h₂ => ?_⟩
      rcases l.region_sub _ h₁ with b₁ | ⟨c, hc, b₁⟩ <;>
        rcases r.region_sub _ h₂ with b₂ | ⟨d, hd, b₂⟩
      · exact apart_children v ℓ b₁ b₂
      · exact hk d (List.mem_append_right _ hd)
          ((index_of_below b₂).symm.trans (index_of_below (below_of_child b₁)))
      · exact hk c (List.mem_append_left _ hc)
          ((index_of_below b₁).symm.trans (index_of_below (below_of_child b₂)))
      · exact placedApart_append_across hap c hc d hd ℓ b₁ b₂

/-- **An apart placement fits at its bracketing's source.** -/
theorem Bracketing.fits_source (b : Bracketing) (hap : PlacedApart b.placement) : b.Fits b.source :=
  b.fits_of_placedApart _ hap fun c hc e => by
    have := lt_freshIndex hc
    simp only [Bracketing.source] at e
    omega

/-- **The block relocation**: the bracketing's relocation from its source. -/
noncomputable abbrev Bracketing.blockReloc (b : Bracketing) : SiteRelocation := b.reloc b.source

end Fresh

/-! ## Images under a relocation moving the leaves -/

section Images

variable {ρ : SiteRelocation}

/-- **The sites of the formula of the shape, relocated, are the bracketing's.** -/
theorem imageSites_formula : ∀ (b : Bracketing) {v : SequentVertex}, MovesLeaves ρ b v →
    ρ.imageSites (formulaSites b.formula v) = b.sites
  | .leaf C w, _, h => SiteRelocation.imageSites_formulaSites C h
  | .node l r, _, ⟨hl, hr⟩ => by
      show ρ.imageSites (sitesUnion _ _) = sitesUnion _ _
      rw [SiteRelocation.imageSites_sitesUnion, imageSites_formula l hl, imageSites_formula r hr]

/-- **The interpretation of the formula of the shape, relocated, is `Par_b`.** -/
theorem image_interp_formula : ∀ (b : Bracketing) {v : SequentVertex}, MovesLeaves ρ b v →
    PreBehaviour.image ρ.relocate (interp b.formula v) = b.iterPar
  | .leaf C w, _, h => (interp_reloc C h).symm
  | .node l r, _, ⟨hl, hr⟩ => by
      show PreBehaviour.image ρ.relocate (par (formulaSites l.formula _) (formulaSites r.formula _)
        (interp l.formula _) (interp r.formula _)) = par l.sites r.sites l.iterPar r.iterPar
      rw [← RelocPar.image_par _ _ (interp_sub l.formula _) (interp_sub r.formula _),
        imageSites_formula l hl, imageSites_formula r hr, image_interp_formula l hl,
        image_interp_formula r hr]

/-- **The tests of the formula of the shape, relocated, are the tests of `Par_b` at its sites.** -/
theorem image_tests_formula (b : Bracketing) {v : SequentVertex} (h : MovesLeaves ρ b v) :
    PreBehaviour.image ρ.relocate (tests b.formula v) = neg b.sites b.iterPar := by
  unfold tests
  rw [← image_neg _ (fun Φ hΦ => (interp_sub _ _ Φ hΦ).sitePrefixed), image_interp_formula b h,
    imageSites_formula b h]

/-- **The leaf signs of the formula of the shape are the relocated signs of the placement**, at
every site. -/
theorem placedSign_relocate : ∀ (b : Bracketing) {v : SequentVertex}, MovesLeaves ρ b v →
    ∀ ℓ, placedSign b.placement (ρ.map ℓ) = leafSign b.formula v ℓ
  | .leaf C w, _, h, ℓ => by
      show (leafSign C w (ρ.map ℓ) && true) = leafSign C _ ℓ
      rw [Bool.and_true]
      simp only [leafSign, RelocPar.isNegativeLeaf_relocate C h ℓ]
  | .node l r, _, ⟨hl, hr⟩, ℓ => by
      show placedSign (l.placement ++ r.placement) (ρ.map ℓ) =
        !(isNegativeLeaf l.formula _ ℓ || isNegativeLeaf r.formula _ ℓ)
      rw [placedSign_append, placedSign_relocate l hl ℓ, placedSign_relocate r hr ℓ, Bool.not_or]

end Images

/-! ## The block relocation -/

section Block

variable {b : Bracketing}

theorem Bracketing.movesLeaves_blockReloc (hap : PlacedApart b.placement) :
    MovesLeaves b.blockReloc b b.source :=
  b.movesLeaves_reloc _ (b.fits_source hap)

theorem Bracketing.blockReloc_map_map (hap : PlacedApart b.placement) (ℓ : StableSite) :
    b.blockReloc.map (b.blockReloc.map ℓ) = ℓ :=
  b.reloc_map_map _ (b.fits_source hap) ℓ

/-- **`Par_b` is the relocated interpretation of the formula of the shape at the source.** -/
theorem Bracketing.iterPar_eq_image (hap : PlacedApart b.placement) :
    b.iterPar = PreBehaviour.image b.blockReloc.relocate (interp b.formula b.source) :=
  (image_interp_formula b (b.movesLeaves_blockReloc hap)).symm

/-- **The tests of `Par_b` at its sites are the relocated tests of the formula of the shape.** -/
theorem Bracketing.tests_eq_image (hap : PlacedApart b.placement) :
    neg b.sites b.iterPar = PreBehaviour.image b.blockReloc.relocate (tests b.formula b.source) :=
  (image_tests_formula b (b.movesLeaves_blockReloc hap)).symm

theorem Bracketing.imageSites_blockReloc (hap : PlacedApart b.placement) :
    b.blockReloc.imageSites (formulaSites b.formula b.source) = b.sites :=
  imageSites_formula b (b.movesLeaves_blockReloc hap)

theorem Bracketing.placedSign_blockReloc (hap : PlacedApart b.placement) (ℓ : StableSite) :
    placedSign b.placement (b.blockReloc.map ℓ) = leafSign b.formula b.source ℓ :=
  placedSign_relocate b (b.movesLeaves_blockReloc hap) ℓ

end Block

end TranscendentalSyntax.MLL.LocalisedStellar.BlockFacts
