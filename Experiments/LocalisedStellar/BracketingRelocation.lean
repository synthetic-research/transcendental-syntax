import Experiments.LocalisedStellar.Bracketings
import Experiments.LocalisedStellar.Representation
import Experiments.LocalisedStellar.SubtreeExchange

/-!
# The localised stellar model: relocating a formula onto a bracketing

The iterated par of a bracketing is the relocation of the interpretation of one formula, in the
localised stellar model ((V0) in #58, C3): the formula of the bracketing's shape, with a `⅋` at each
node, put at a fresh conclusion and relocated leaf by leaf onto the bracketing. So are its tests,
its sites and its signs, and what is proved of one formula's members and tests moves to iterated
pars (`LocalisedStellar.IteratedPars`). Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**What it proves.** A relocation *moves the leaves* of `b` below `v` (`MovesLeaves ρ b v`) when it
moves the subtree below each leaf's address in the formula `b.formula` at `v` onto the subtree below
the leaf's own address.
- *There is one* (`Bracketing.exists_movesLeaves`), and it is an involution, for an apart
  bracketing.
- *Images* along any relocation that moves the leaves: the sites of `b.formula` at `v` go onto those
  of `b` (`MovesLeaves.imageSites`), its interpretation onto the iterated par
  (`MovesLeaves.image_interp`), its tests onto the tests of the iterated par
  (`MovesLeaves.image_tests`), and its leaf signs are the relocated signs of the placement
  (`MovesLeaves.placedSign_map`).

**The proof** (#58 issuecomment-7129265830). The relocation exchanges each leaf's subtree below `v`
with the leaf's own subtree (`Bracketing.reloc`, `swapReloc`), one leaf after the other. When the
bracketing fits at `v` (`Bracketing.Fits`: at each leaf the two subtrees are apart, at each node the
regions of the two sides are), it keeps every site outside its region (`Bracketing.reloc_fix`), so
the exchanges of different leaves do not disturb each other (`MovesLeaves.comp_left`,
`MovesLeaves.comp_right`). An apart bracketing fits at the root of a fresh conclusion
(`Bracketing.fits_of_placedApart`, `freshIndex`). The images are the naturality of the model's
interpretation (`interp_reloc`, `image_par`, `image_neg`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Items 6–8 [H1, H2]: relative negation, the basis and the interpretation of every formula, and
  their relocation, which is the model's `SiteRelocation.relocate`.
The other items are used only through these.

**Changes from the research proofs.** The probe names the source and the relocation of a bracketing,
and states its images for them; here `Bracketing.exists_movesLeaves` gives one, and the images are
stated for every relocation that moves the leaves, as `MovesLeaves.imageSites`,
`MovesLeaves.image_interp`, `MovesLeaves.image_tests` and `MovesLeaves.placedSign_map` (the probe's
`imageSites_formula`, `image_interp_formula`, `image_tests_formula` and `placedSign_relocate`).
`MovesLeaves.comp_left` and `MovesLeaves.comp_right` are its `movesLeaves_trans_left` and
`movesLeaves_trans_right`, in terms of the main library's `SiteRelocation.comp`. Its `image_par` and
`isNegativeLeaf_relocate` are in `LocalisedStellar.Representation`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed.

Statements of the research probe `Probe/BlockFactsRelocation.lean` (but for what is in
`LocalisedStellar.SubtreeExchange`), of branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Relocations moving the leaves of a bracketing -/

section Leaves

/-- **`ρ` moves every leaf of `b` below `v`**: the leaf at the route `π` below `v`, where the
corresponding subformula of `b.formula` is when the formula is at `v`, goes onto the leaf's own
address, with the subtree below it. -/
def MovesLeaves (ρ : SiteRelocation) : Bracketing → SequentVertex → Prop
  | .leaf _ w, v => ρ.MovesBelow v w
  | .node l r, v => MovesLeaves ρ l (child v .left) ∧ MovesLeaves ρ r (child v .right)

/-- **The region of a bracketing from the source `v`**: at each leaf, the subtree below its source
address and the subtree below its own address. -/
def Bracketing.region : Bracketing → SequentVertex → StableSite → Prop
  | .leaf _ w, v => fun ℓ => Below v ℓ ∨ Below w ℓ
  | .node l r, v => fun ℓ => l.region (child v .left) ℓ ∨ r.region (child v .right) ℓ

/-- **A bracketing fits at the source `v`**: at each leaf, the source's subtree and the leaf's are
apart; at each node, the regions of the two sides are apart. -/
def Bracketing.Fits : Bracketing → SequentVertex → Prop
  | .leaf _ w, v => Apart (Below v) (Below w)
  | .node l r, v => l.Fits (child v .left) ∧ r.Fits (child v .right) ∧
      Apart (l.region (child v .left)) (r.region (child v .right))

/-- **The relocation of a bracketing from the source `v`**: the exchange of each leaf's source
subtree with its own subtree, the left side's first. -/
noncomputable def Bracketing.reloc : Bracketing → SequentVertex → SiteRelocation
  | .leaf _ w, v => swapReloc v w
  | .node l r, v => (r.reloc (child v .right)).comp (l.reloc (child v .left))

/-- **It keeps every site outside the region.** -/
theorem Bracketing.reloc_fix : ∀ (b : Bracketing) (v : SequentVertex), b.Fits v →
    ∀ {ℓ}, ¬ b.region v ℓ → (b.reloc v).map ℓ = ℓ
  | .leaf _ _, _, hf, _, hℓ => swapReloc_fix hf (fun h => hℓ (.inl h)) (fun h => hℓ (.inr h))
  | .node l r, v, ⟨hl, hr, _⟩, ℓ, hℓ => by
      show (r.reloc _).map ((l.reloc _).map ℓ) = ℓ
      rw [l.reloc_fix _ hl (fun h => hℓ (.inl h)), r.reloc_fix _ hr (fun h => hℓ (.inr h))]

/-- **It maps the region into itself.** -/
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

/-- **It is an involution.** -/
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

/-- **A relocation moving the leaves, followed by one that keeps the region, moves them.** -/
theorem MovesLeaves.comp_left {ρ₁ ρ₂ : SiteRelocation} :
    ∀ {b : Bracketing} {v : SequentVertex}, MovesLeaves ρ₁ b v →
      (∀ ℓ, b.region v ℓ → ρ₂.map ℓ = ℓ) → MovesLeaves (ρ₂.comp ρ₁) b v
  | .leaf _ _, _, h, hfix => fun π => by
      show ρ₂.map (ρ₁.map _) = _
      rw [h π]
      exact hfix _ (.inr (below_address π))
  | .node _ _, _, ⟨hl, hr⟩, hfix =>
      ⟨hl.comp_left fun ℓ h => hfix ℓ (.inl h), hr.comp_left fun ℓ h => hfix ℓ (.inr h)⟩

/-- **A relocation that keeps the region, followed by one moving the leaves, moves them.** -/
theorem MovesLeaves.comp_right {ρ₁ ρ₂ : SiteRelocation} :
    ∀ {b : Bracketing} {v : SequentVertex}, MovesLeaves ρ₂ b v →
      (∀ ℓ, b.region v ℓ → ρ₁.map ℓ = ℓ) → MovesLeaves (ρ₂.comp ρ₁) b v
  | .leaf _ _, _, h, hfix => fun π => by
      show ρ₂.map (ρ₁.map _) = _
      rw [hfix _ (.inl (below_address π)), h π]
  | .node _ _, _, ⟨hl, hr⟩, hfix =>
      ⟨hl.comp_right fun ℓ h => hfix ℓ (.inl h), hr.comp_right fun ℓ h => hfix ℓ (.inr h)⟩

/-- **The relocation of a bracketing that fits moves every leaf.** -/
theorem Bracketing.movesLeaves_reloc : ∀ (b : Bracketing) (v : SequentVertex), b.Fits v →
    MovesLeaves (b.reloc v) b v
  | .leaf _ _, _, hf => swapReloc_movesBelow hf
  | .node l r, _, ⟨hl, hr, hlr⟩ =>
      ⟨(l.movesLeaves_reloc _ hl).comp_left fun _ h => r.reloc_fix _ hr (hlr _ h),
        (r.movesLeaves_reloc _ hr).comp_right fun _ h => l.reloc_fix _ hl fun h' => hlr _ h' h⟩

end Leaves

/-! ## A fresh source -/

section Source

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

/-- **An apart bracketing fits at every source whose index none of its addresses has.** -/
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

/-- **An involutive relocation moves the leaves of an apart bracketing**, from the root of a fresh
conclusion. -/
theorem Bracketing.exists_movesLeaves (b : Bracketing) (hap : PlacedApart b.placement) :
    ∃ (ρ : SiteRelocation) (v : SequentVertex),
      (∀ ℓ, ρ.map (ρ.map ℓ) = ℓ) ∧ MovesLeaves ρ b v := by
  have hf : b.Fits (freshIndex b.placement, []) := b.fits_of_placedApart _ hap fun c hc e => by
    have := lt_freshIndex hc
    simp only at e
    omega
  exact ⟨_, _, b.reloc_map_map _ hf, b.movesLeaves_reloc _ hf⟩

end Source

/-! ## Images under a relocation moving the leaves -/

section Images

variable {ρ : SiteRelocation}

/-- **The sites of the formula of the shape, relocated, are the bracketing's.** -/
theorem MovesLeaves.imageSites : ∀ {b : Bracketing} {v : SequentVertex}, MovesLeaves ρ b v →
    ρ.imageSites (formulaSites b.formula v) = b.sites
  | .leaf C _, _, h => SiteRelocation.imageSites_formulaSites C h
  | .node _ _, _, ⟨hl, hr⟩ => by
      show ρ.imageSites (sitesUnion _ _) = sitesUnion _ _
      rw [SiteRelocation.imageSites_sitesUnion, hl.imageSites, hr.imageSites]

/-- **The interpretation of the formula of the shape, relocated, is the iterated par.** -/
theorem MovesLeaves.image_interp : ∀ {b : Bracketing} {v : SequentVertex}, MovesLeaves ρ b v →
    PreBehaviour.image ρ.relocate (interp b.formula v) = b.iterPar
  | .leaf C _, _, h => (interp_reloc C h).symm
  | .node l r, _, ⟨hl, hr⟩ => by
      show PreBehaviour.image ρ.relocate (par (formulaSites l.formula _) (formulaSites r.formula _)
        (interp l.formula _) (interp r.formula _)) = par l.sites r.sites l.iterPar r.iterPar
      rw [← image_par _ _ (interp_sub l.formula _) (interp_sub r.formula _), hl.imageSites,
        hr.imageSites, hl.image_interp, hr.image_interp]

/-- **The tests of the formula of the shape, relocated, are the tests of the iterated par.** -/
theorem MovesLeaves.image_tests {b : Bracketing} {v : SequentVertex} (h : MovesLeaves ρ b v) :
    PreBehaviour.image ρ.relocate (tests b.formula v) = neg b.sites b.iterPar := by
  unfold tests
  rw [← image_neg _ (fun Φ hΦ => (interp_sub _ _ Φ hΦ).sitePrefixed), h.image_interp, h.imageSites]

/-- **The leaf signs of the formula of the shape are the relocated signs of the placement**, at
every site. -/
theorem MovesLeaves.placedSign_map : ∀ {b : Bracketing} {v : SequentVertex}, MovesLeaves ρ b v →
    ∀ ℓ, placedSign b.placement (ρ.map ℓ) = leafSign b.formula v ℓ
  | .leaf C w, _, h, ℓ => by
      show (leafSign C w (ρ.map ℓ) && true) = leafSign C _ ℓ
      rw [Bool.and_true]
      simp only [leafSign, isNegativeLeaf_relocate C h ℓ]
  | .node l r, _, ⟨hl, hr⟩, ℓ => by
      show placedSign (l.placement ++ r.placement) (ρ.map ℓ) =
        !(isNegativeLeaf l.formula _ ℓ || isNegativeLeaf r.formula _ ℓ)
      rw [placedSign_append, hl.placedSign_map ℓ, hr.placedSign_map ℓ, Bool.not_or]

end Images

end TranscendentalSyntax.MLL.LocalisedStellar
