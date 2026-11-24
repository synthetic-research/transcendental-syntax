import Probe.RelocParTransfer

/-!
# Probe (B3, partitions): the partition theorem at the root placement

Research probe for #58 (C3), track B, part of task B3. The partition theorem (`partition_tree`) is
indexed by a formula at an address, and the bracketings of `⊢ C₁, C₂, C₃` are not formulas at an
address of the root placement. Their relocations are (`Probe.RelocParRelocation`), and partitions
move along an involution of the sites by pulling back (`comap`), which for an involution is also
pushing forward.

- **Partitions along an involution `f`** (`comap f P x y := P (f x) (f y)`): partitions go to
  partitions (`isPart_comap`), twice is once (`comap_comap`), one block to one block
  (`comap_single`), unions to unions (`comap_union`) and fusions to fusions (`comap_fuse`).
- **Trees go to trees** (`tree_comap`): `Tree N P Q` gives `Tree N' (comap f P) (comap f Q)`, for
  `N` bounding the keys of the domains of `P` and `Q` and any `N'`. The incidence constellation is
  relabelled along `acyclic_map` (`forest_comap`); blocks and paths move with the sites
  (`blockPath_comap`). The key bound matters on the side the links come from: below the keys a
  ray has no position.
- **Witnesses go to witnesses** (`wit_comap`): if the involution `ρ` moves the subtree below `v`
  onto the one below `v'`, it sends `W(C)` at `v` into `W(C)` at `v'`.
- **Star partitions move with the constellation** (`starPartition_relocate`): the star partition of
  a relocated located constellation is the pulled-back star partition, for the pulled-back signs.

**The theorem at the root placement** (`partition_tree_rootRight`, `partition_tree_rootLeft`). For
`N` bounding the keys of the sequent's sites, every `P` orthogonal to the witnesses of
`C₁ ⅋ (C₂ ⅋ C₃)` at the root placement and every `Q` orthogonal to those of its dual, both on the
sequent's sites, are orthogonal; and the same for `(C₁ ⅋ C₂) ⅋ C₃`. No "not both empty"
hypothesis: the top connective is a par (B1's `partition_tree_par`).
-/

namespace TranscendentalSyntax.MLL.SitePartition.RelocPar

open SourceStellar

/-! ## Partitions along an involution -/

section Comap

variable {f : StableSite → StableSite}

/-- **A partition pulled back along a map of sites.** -/
def comap (f : StableSite → StableSite) (P : Part) : Part := fun x y => P (f x) (f y)

theorem isPart_comap {P : Part} (hP : IsPart P) : IsPart (comap f P) :=
  ⟨fun h => hP.symm h, fun h h' => hP.trans h h'⟩

theorem comap_comap (hf : ∀ ℓ, f (f ℓ) = ℓ) (P : Part) : comap f (comap f P) = P :=
  funext fun x => funext fun y => by simp only [comap, hf]

theorem comap_single (hf : ∀ ℓ, f (f ℓ) = ℓ) (ℓ : StableSite) : comap f (single ℓ) = single (f ℓ) :=
  funext fun x => funext fun y => propext
    ⟨fun ⟨hx, hy⟩ => ⟨by rw [← hx, hf], by rw [← hy, hf]⟩,
      fun ⟨hx, hy⟩ => ⟨by rw [hx, hf], by rw [hy, hf]⟩⟩

theorem comap_union (P Q : Part) : comap f (union P Q) = union (comap f P) (comap f Q) := rfl

theorem comap_fuse (hf : ∀ ℓ, f (f ℓ) = ℓ) (P Q : Part) (a b : StableSite) :
    comap f (fuse P Q a b) = fuse (comap f P) (comap f Q) (f a) (f b) :=
  funext fun x => funext fun y => by simp only [comap, fuse, hf]

theorem dom_comap (hf : ∀ ℓ, f (f ℓ) = ℓ) {P Q : Part} {x : StableSite} :
    Dom (comap f P) (comap f Q) (f x) ↔ Dom P Q x := by
  simp only [Dom, comap, hf]

/-- **Paths through blocks move with the sites.** -/
theorem blockPath_comap (hf : ∀ ℓ, f (f ℓ) = ℓ) {P Q : Part} {x y : StableSite}
    (h : BlockPath P Q x y) : BlockPath (comap f P) (comap f Q) (f x) (f y) := by
  induction h with
  | left h => exact .left (by simp only [comap, hf]; exact h)
  | right h => exact .right (by simp only [comap, hf]; exact h)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- **Forests go to forests**, for `N` bounding the keys of the domains of `P` and `Q` and any
`N'`: the incidence constellation of the pulled-back partitions is relabelled into that of `P` and
`Q`, a link at the site `z` going to the link at `f z` (`acyclic_map`). -/
theorem forest_comap (hf : ∀ ℓ, f (f ℓ) = ℓ) {N N' : Nat} {P Q : Part} (hP : IsPart P)
    (hQ : IsPart Q) (hN : ∀ ℓ, Dom P Q ℓ → ℓ.key < N) (h : Forest N P Q) :
    Forest N' (comap f P) (comap f Q) := by
  let g : Nat × Nat → Nat × Nat := fun a =>
    if a.1 % 2 = 0 then (2 * blockIndex P (f (siteOf (a.1 / 2))), (f (siteOf a.2)).key)
    else (2 * blockIndex Q (f (siteOf (a.1 / 2))) + 1, (f (siteOf a.2)).key)
  have gP : ∀ {z : StableSite}, comap f P z z →
      g (2 * blockIndex (comap f P) z, z.key) = (2 * blockIndex P (f z), (f z).key) := by
    intro z hz
    have e₁ : 2 * blockIndex (comap f P) z % 2 = 0 := by omega
    have e₂ : 2 * blockIndex (comap f P) z / 2 = blockIndex (comap f P) z := by omega
    have hc : P (f (canon (comap f P) z)) (f z) := canon_spec (P := comap f P) hz
    simp only [g, e₁, ↓reduceIte, e₂, siteOf_key]
    rw [show siteOf (blockIndex (comap f P) z) = canon (comap f P) z from siteOf_key _,
      blockIndex_eq hP hc]
  have gQ : ∀ {z : StableSite}, comap f Q z z →
      g (2 * blockIndex (comap f Q) z + 1, z.key) = (2 * blockIndex Q (f z) + 1, (f z).key) := by
    intro z hz
    have e₁ : (2 * blockIndex (comap f Q) z + 1) % 2 ≠ 0 := by omega
    have e₂ : (2 * blockIndex (comap f Q) z + 1) / 2 = blockIndex (comap f Q) z := by omega
    have hc : Q (f (canon (comap f Q) z)) (f z) := canon_spec (P := comap f Q) hz
    simp only [g, e₁, ↓reduceIte, e₂, siteOf_key]
    rw [show siteOf (blockIndex (comap f Q) z) = canon (comap f Q) z from siteOf_key _,
      blockIndex_eq hQ hc]
  refine acyclic_map (R' := incidence N P Q) g ?_ ?_ ?_ h
  · intro a b v w ha hb hd
    obtain ⟨z, hz, hz', -, H⟩ := incidence_dual_lt ha hb hd
    have hkey := hN (f z) (.inl hz)
    rcases H with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    · rw [gP hz, gQ hz']
      exact ⟨_, _, incidence_left hz hkey, incidence_right hz' hkey, dual_site_stable (f z)⟩
    · rw [gQ hz', gP hz]
      exact ⟨_, _, incidence_right hz' hkey, incidence_left hz hkey,
        (dual_site_stable (f z)).symm⟩
  · intro a b e
    simp only [g, e]
    split <;> rfl
  · intro a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hd hd' e
    obtain ⟨z, hz, hz', -, H⟩ := incidence_dual_lt ha ha₀ hd
    obtain ⟨z', hy, hy', -, H'⟩ := incidence_dual_lt hb hb₀ hd'
    have inj : ∀ {x y : StableSite}, (f x).key = (f y).key → x = y := fun {x y} e => by
      rw [← hf x, ← hf y, StableSite.key_injective e]
    rcases H with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ <;>
      rcases H' with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩
    · rw [gP hz, gP hy] at e
      obtain rfl := inj (congrArg Prod.snd e)
      rfl
    · rw [gP hz, gQ hy'] at e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · rw [gQ hz', gP hy] at e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · rw [gQ hz', gQ hy'] at e
      obtain rfl := inj (congrArg Prod.snd e)
      rfl

/-- **Trees go to trees**, for `N` bounding the keys of the domains of `P` and `Q`, and any
`N'`. -/
theorem tree_comap (hf : ∀ ℓ, f (f ℓ) = ℓ) {N N' : Nat} {P Q : Part} (hP : IsPart P)
    (hQ : IsPart Q) (hN : ∀ ℓ, Dom P Q ℓ → ℓ.key < N) (h : Tree N P Q) :
    Tree N' (comap f P) (comap f Q) := by
  refine ⟨forest_comap hf hP hQ hN h.forest, fun x y hx hy => ?_, ?_⟩
  · have hx' : Dom P Q (f x) := by rw [← dom_comap hf, hf]; exact hx
    have hy' : Dom P Q (f y) := by rw [← dom_comap hf, hf]; exact hy
    have := blockPath_comap hf (h.connected _ _ hx' hy')
    rwa [hf, hf] at this
  · obtain ⟨x, hx⟩ := h.nonempty
    exact ⟨f x, (dom_comap hf).mpr hx⟩

/-- **Witnesses go to witnesses**: an involution `ρ` moving the subtree below `v` onto the one
below `v'` sends every witness partition of `C` at `v` to one at `v'`. -/
theorem wit_comap {ρ : SiteRelocation} (hf : ∀ ℓ, ρ.map (ρ.map ℓ) = ℓ) :
    ∀ (C : Formula) {v v' : SequentVertex}, ρ.MovesBelow v v' → ∀ {W : Part}, Wit C v W →
      Wit C v' (comap ρ.map W)
  | .atom _, _, _, h, _, rfl => by
      show comap ρ.map (single _) = single _
      rw [comap_single hf, h.root]
  | .negAtom _, _, _, h, _, rfl => by
      show comap ρ.map (single _) = single _
      rw [comap_single hf, h.root]
  | .tensor a b, _, _, h, _, ⟨W₁, W₂, h₁, h₂, rfl⟩ =>
      ⟨_, _, wit_comap hf a (h.child .left) h₁, wit_comap hf b (h.child .right) h₂, rfl⟩
  | .par a b, _, _, h, _, ⟨W₁, W₂, x, y, h₁, h₂, hx, hy, rfl⟩ =>
      ⟨_, _, ρ.map x, ρ.map y, wit_comap hf a (h.child .left) h₁,
        wit_comap hf b (h.child .right) h₂, by simp only [comap, hf]; exact hx,
        by simp only [comap, hf]; exact hy, comap_fuse hf _ _ _ _⟩

/-- **Domains move with the sites.** -/
theorem comap_dom {L L' : StableSite → Prop} (hf : ∀ ℓ, f (f ℓ) = ℓ)
    (hL : ∀ ℓ, L ℓ → L' (f ℓ)) {P : Part} (hP : ∀ ℓ, P ℓ ℓ → L ℓ) :
    ∀ ℓ, comap f P ℓ ℓ → L' ℓ := fun ℓ h => by
  have := hL _ (hP _ h)
  rwa [hf] at this

end Comap

end TranscendentalSyntax.MLL.SitePartition.RelocPar

namespace TranscendentalSyntax.MLL.LocalisedStellar.RelocPar

open SourceStellar
open SitePartition (Part IsPart Tree Forest Connected BlockPath Dom Orth Wit)
open SitePartition.RelocPar (comap isPart_comap comap_comap comap_fuse tree_comap wit_comap
  comap_dom rootRightSites rootRightWit rootRightWitDual FuseFamily UnionFamily partition_tree_par)

/-! ## Star partitions, relocated -/

section StarPartitions

variable {ρ : SiteRelocation}

/-- **The star partition of a relocated located constellation** is its star partition pulled back
along the involution, for the pulled-back signs. -/
theorem starPartition_relocate (hf : ∀ ℓ, ρ.map (ρ.map ℓ) = ℓ) {L : StableSite → Prop}
    {Φ : RawConstellation signature} (hl : Located L Φ) (s : StableSite → Bool) :
    starPartition (ρ.relocate Φ) s = comap ρ.map (starPartition Φ (fun ℓ => s (ρ.map ℓ))) := by
  have hold : ∀ k x, HoldsSite (ρ.relocate Φ) s k x ↔
      HoldsSite Φ (fun ℓ => s (ρ.map ℓ)) k (ρ.map x) := fun k x => by
    unfold HoldsSite
    simp only [hf]
    constructor
    · rintro ⟨p, t, h⟩
      refine ⟨p, t, (rayRef_relocate_iff (ρ := ρ) hl).mp ?_⟩
      rw [hf]
      exact h
    · rintro ⟨p, t, h⟩
      refine ⟨p, t, ?_⟩
      have := rayRef_relocate_of_rayRef (ρ := ρ) h
      rwa [hf] at this
  funext x y
  exact propext ⟨fun ⟨k, hx, hy⟩ => ⟨k, (hold k x).mp hx, (hold k y).mp hy⟩,
    fun ⟨k, hx, hy⟩ => ⟨k, (hold k x).mpr hx, (hold k y).mpr hy⟩⟩

end StarPartitions

/-! ## The partition theorem at the root placement -/

section Roots

variable (C₁ C₂ C₃ : Formula)

/-- **The sites of `C₁ ⅋ (C₂ ⅋ C₃)` at `(3, [])`, relocated, are the sequent's sites.** -/
theorem imageSites_rootRight :
    rightReloc.imageSites (formulaSites (.par C₁ (.par C₂ C₃)) (3, [])) =
      rootRightSites C₁ C₂ C₃ := by
  show rightReloc.imageSites (sitesUnion _ (formulaSites (.par C₂ C₃) _)) = _
  rw [SiteRelocation.imageSites_sitesUnion, SiteRelocation.imageSites_formulaSites C₁ rightReloc_first,
    imageSites_formulaSites_par C₂ C₃ rightReloc_second rightReloc_third]

/-- **The sites of the sequent, bracketed to the left.** -/
abbrev rootLeftSites : StableSite → Prop :=
  sitesUnion (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, []))) (formulaSites C₃ (2, []))

/-- **The witness partitions of `(C₁ ⅋ C₂) ⅋ C₃` at the root placement.** -/
abbrev rootLeftWit : Part → Prop :=
  FuseFamily (FuseFamily (Wit C₁ (0, [])) (Wit C₂ (1, []))) (Wit C₃ (2, []))

/-- **Its dual witness partitions.** -/
abbrev rootLeftWitDual : Part → Prop :=
  UnionFamily (UnionFamily (Wit C₁.dual (0, [])) (Wit C₂.dual (1, []))) (Wit C₃.dual (2, []))

/-- **The sites of `(C₁ ⅋ C₂) ⅋ C₃` at `(3, [])`, relocated, are the sequent's sites.** -/
theorem imageSites_rootLeft :
    leftReloc.imageSites (formulaSites (.par (.par C₁ C₂) C₃) (3, [])) = rootLeftSites C₁ C₂ C₃ := by
  show leftReloc.imageSites (sitesUnion (formulaSites (.par C₁ C₂) _) _) = _
  rw [SiteRelocation.imageSites_sitesUnion, SiteRelocation.imageSites_formulaSites C₃ leftReloc_third,
    imageSites_formulaSites_par C₁ C₂ leftReloc_first leftReloc_second]

/-- **The partition theorem, moved along an involutive relocation**: if `ρ` is an involution
sending the sites of the par `A ⅋ B` at `w` onto `L`, `S` contains the images of the witnesses of
`A ⅋ B` at `w` and `S'` those of its dual, then, for `N` bounding the keys of `L`, every `P` on
`L` orthogonal to `S` and every `Q` on `L` orthogonal to `S'` are orthogonal. The partitions are
pulled back to `w`, where `partition_tree_par` applies with a bound of its own, and pushed back. -/
theorem partition_tree_relocate {ρ : SiteRelocation} (hf : ∀ ℓ, ρ.map (ρ.map ℓ) = ℓ)
    {A B : Formula} {w : SequentVertex} {L : StableSite → Prop}
    (himg : ρ.imageSites (formulaSites (.par A B) w) = L) {S S' : Part → Prop}
    (hS : ∀ {W}, Wit (.par A B) w W → S (comap ρ.map W))
    (hS' : ∀ {W}, Wit (Formula.par A B).dual w W → S' (comap ρ.map W)) {N : Nat}
    (hN : ∀ ℓ, L ℓ → ℓ.key < N) {P Q : Part} (hP : IsPart P) (hQ : IsPart Q)
    (hPd : ∀ ℓ, P ℓ ℓ → L ℓ) (hQd : ∀ ℓ, Q ℓ ℓ → L ℓ) (hPo : Orth N S P) (hQo : Orth N S' Q) :
    Tree N P Q := by
  obtain ⟨N₀, hN₀⟩ := SitePartition.keys_bounded (.par A B) w
  have toSrc : ∀ ℓ, L ℓ → formulaSites (.par A B) w (ρ.map ℓ) := fun ℓ h => by
    rw [← himg] at h
    obtain ⟨ℓ₀, h₀, rfl⟩ := h
    rwa [hf]
  have toTgt : ∀ ℓ, formulaSites (.par A B) w ℓ → L (ρ.map ℓ) := fun ℓ h => by
    rw [← himg]
    exact ⟨ℓ, h, rfl⟩
  -- a tree at `L` against a relocated witness is a tree at `w` against the witness
  have pull : ∀ {X : Part}, IsPart X → (∀ ℓ, X ℓ ℓ → L ℓ) → ∀ {W : Part}, IsPart W →
      (∀ ℓ, W ℓ ℓ → formulaSites (.par A B) w ℓ) → Tree N (comap ρ.map W) X →
        Tree N₀ W (comap ρ.map X) := by
    intro X hX hXd W pW dW t
    have t' := tree_comap hf (N' := N₀) (isPart_comap pW) hX
      (fun ℓ h => hN ℓ (h.elim (comap_dom hf toTgt dW ℓ) (hXd ℓ))) t
    rwa [comap_comap hf] at t'
  have hPo' : Orth N₀ (Wit (.par A B) w) (comap ρ.map P) := fun W hW =>
    pull hP hPd (SitePartition.wit_basic hW).1 (SitePartition.wit_basic hW).2.1 (hPo _ (hS hW))
  have hQo' : Orth N₀ (Wit (Formula.par A B).dual w) (comap ρ.map Q) := fun W hW =>
    pull hQ hQd (SitePartition.wit_dual_basic hW).1 (SitePartition.wit_dual_basic hW).2
      (hQo _ (hS' hW))
  have t := partition_tree_par hN₀ (isPart_comap hP) (isPart_comap hQ)
    (comap_dom hf toSrc hPd) (comap_dom hf toSrc hQd) hPo' hQo'
  have t' := tree_comap hf (N' := N) (isPart_comap hP) (isPart_comap hQ)
    (fun ℓ h => hN₀ ℓ (h.elim (comap_dom hf toSrc hPd ℓ) (comap_dom hf toSrc hQd ℓ))) t
  rwa [comap_comap hf, comap_comap hf] at t'

/-- **The witnesses of `C₁ ⅋ (C₂ ⅋ C₃)` at `(3, [])`, relocated, are witnesses at the root
placement.** -/
theorem rootRightWit_comap {W : Part} (h : Wit (.par C₁ (.par C₂ C₃)) (3, []) W) :
    rootRightWit C₁ C₂ C₃ (comap rightReloc.map W) := by
  obtain ⟨W₁, W₂₃, x, y, h₁, h₂₃, hx, hy, rfl⟩ := h
  obtain ⟨W₂, W₃, x', y', h₂, h₃, hx', hy', rfl⟩ := h₂₃
  refine ⟨comap rightReloc.map W₁, comap rightReloc.map (SitePartition.fuse W₂ W₃ x' y'),
    rightReloc.map x, rightReloc.map y, wit_comap rightReloc_map_map C₁ rightReloc_first h₁,
    ⟨comap rightReloc.map W₂, comap rightReloc.map W₃, rightReloc.map x', rightReloc.map y',
      wit_comap rightReloc_map_map C₂ rightReloc_second h₂,
      wit_comap rightReloc_map_map C₃ rightReloc_third h₃,
      by simp only [comap, rightReloc_map_map]; exact hx',
      by simp only [comap, rightReloc_map_map]; exact hy', comap_fuse rightReloc_map_map _ _ _ _⟩,
    by simp only [comap, rightReloc_map_map]; exact hx,
    by simp only [comap, rightReloc_map_map]; exact hy, comap_fuse rightReloc_map_map _ _ _ _⟩

/-- **And those of its dual.** -/
theorem rootRightWitDual_comap {W : Part} (h : Wit (Formula.par C₁ (.par C₂ C₃)).dual (3, []) W) :
    rootRightWitDual C₁ C₂ C₃ (comap rightReloc.map W) := by
  obtain ⟨W₁, W₂₃, h₁, ⟨W₂, W₃, h₂, h₃, rfl⟩, rfl⟩ := h
  exact ⟨comap rightReloc.map W₁, comap rightReloc.map (SitePartition.union W₂ W₃),
    wit_comap rightReloc_map_map C₁.dual rightReloc_first h₁,
    ⟨comap rightReloc.map W₂, comap rightReloc.map W₃,
      wit_comap rightReloc_map_map C₂.dual rightReloc_second h₂,
      wit_comap rightReloc_map_map C₃.dual rightReloc_third h₃, rfl⟩, rfl⟩

/-- **The partition theorem for the right bracketing at the root placement**: for `N` bounding
the keys of the sequent's sites, every `P` on them orthogonal to the witnesses of
`C₁ ⅋ (C₂ ⅋ C₃)` at the root placement and every `Q` on them orthogonal to its dual witnesses are
orthogonal. With `P = P(t₁ ⊎ u)` (`tests_starPartition_orth_rootRight`) and `Q = P(Φ)`, this is
the tree of the reflection step's step 2. No "not both empty" hypothesis. -/
theorem partition_tree_rootRight {N : Nat} (hN : ∀ ℓ, rootRightSites C₁ C₂ C₃ ℓ → ℓ.key < N)
    {P Q : Part} (hP : IsPart P) (hQ : IsPart Q) (hPd : ∀ ℓ, P ℓ ℓ → rootRightSites C₁ C₂ C₃ ℓ)
    (hQd : ∀ ℓ, Q ℓ ℓ → rootRightSites C₁ C₂ C₃ ℓ) (hPo : Orth N (rootRightWit C₁ C₂ C₃) P)
    (hQo : Orth N (rootRightWitDual C₁ C₂ C₃) Q) : Tree N P Q :=
  partition_tree_relocate rightReloc_map_map (imageSites_rootRight C₁ C₂ C₃)
    (rootRightWit_comap C₁ C₂ C₃) (rootRightWitDual_comap C₁ C₂ C₃) hN hP hQ hPd hQd hPo hQo

/-- **The witnesses of `(C₁ ⅋ C₂) ⅋ C₃` at `(3, [])`, relocated, are witnesses at the root
placement.** -/
theorem rootLeftWit_comap {W : Part} (h : Wit (.par (.par C₁ C₂) C₃) (3, []) W) :
    rootLeftWit C₁ C₂ C₃ (comap leftReloc.map W) := by
  obtain ⟨W₁₂, W₃, x, y, h₁₂, h₃, hx, hy, rfl⟩ := h
  obtain ⟨W₁, W₂, x', y', h₁, h₂, hx', hy', rfl⟩ := h₁₂
  refine ⟨comap leftReloc.map (SitePartition.fuse W₁ W₂ x' y'), comap leftReloc.map W₃,
    leftReloc.map x, leftReloc.map y,
    ⟨comap leftReloc.map W₁, comap leftReloc.map W₂, leftReloc.map x', leftReloc.map y',
      wit_comap leftReloc_map_map C₁ leftReloc_first h₁,
      wit_comap leftReloc_map_map C₂ leftReloc_second h₂,
      by simp only [comap, leftReloc_map_map]; exact hx',
      by simp only [comap, leftReloc_map_map]; exact hy', comap_fuse leftReloc_map_map _ _ _ _⟩,
    wit_comap leftReloc_map_map C₃ leftReloc_third h₃,
    by simp only [comap, leftReloc_map_map]; exact hx,
    by simp only [comap, leftReloc_map_map]; exact hy, comap_fuse leftReloc_map_map _ _ _ _⟩

/-- **And those of its dual.** -/
theorem rootLeftWitDual_comap {W : Part} (h : Wit (Formula.par (.par C₁ C₂) C₃).dual (3, []) W) :
    rootLeftWitDual C₁ C₂ C₃ (comap leftReloc.map W) := by
  obtain ⟨W₁₂, W₃, ⟨W₁, W₂, h₁, h₂, rfl⟩, h₃, rfl⟩ := h
  exact ⟨comap leftReloc.map (SitePartition.union W₁ W₂), comap leftReloc.map W₃,
    ⟨comap leftReloc.map W₁, comap leftReloc.map W₂,
      wit_comap leftReloc_map_map C₁.dual leftReloc_first h₁,
      wit_comap leftReloc_map_map C₂.dual leftReloc_second h₂, rfl⟩,
    wit_comap leftReloc_map_map C₃.dual leftReloc_third h₃, rfl⟩

/-- **The partition theorem for the left bracketing at the root placement.** -/
theorem partition_tree_rootLeft {N : Nat} (hN : ∀ ℓ, rootLeftSites C₁ C₂ C₃ ℓ → ℓ.key < N)
    {P Q : Part} (hP : IsPart P) (hQ : IsPart Q) (hPd : ∀ ℓ, P ℓ ℓ → rootLeftSites C₁ C₂ C₃ ℓ)
    (hQd : ∀ ℓ, Q ℓ ℓ → rootLeftSites C₁ C₂ C₃ ℓ) (hPo : Orth N (rootLeftWit C₁ C₂ C₃) P)
    (hQo : Orth N (rootLeftWitDual C₁ C₂ C₃) Q) : Tree N P Q :=
  partition_tree_relocate leftReloc_map_map (imageSites_rootLeft C₁ C₂ C₃)
    (rootLeftWit_comap C₁ C₂ C₃) (rootLeftWitDual_comap C₁ C₂ C₃) hN hP hQ hPd hQd hPo hQo

end Roots

end TranscendentalSyntax.MLL.LocalisedStellar.RelocPar
