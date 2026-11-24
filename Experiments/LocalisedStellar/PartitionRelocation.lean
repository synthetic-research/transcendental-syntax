import Experiments.LocalisedStellar.PartitionGluing

/-!
# The localised stellar model: partitions along an involution of the sites

Trees of the main library's partitions of sites (`SitePartition`, #364) go to trees along an
involution of the sites, and the partition theorem moves along an involutive relocation, for the
bracketings of the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**What it proves.** Let `f` be an involution of the sites. A partition is moved along `f` by pulling
it back, `comapPart f P x y := P (f x) (f y)`, which for an involution is also pushing it forward.
- Partitions go to partitions (`isPart_comapPart`), twice is once (`comapPart_comapPart`), one block
  to one block (`comapPart_single`), fusions to fusions (`comapPart_fuse`), domains and paths with
  the sites (`dom_comapPart`, `blockPath_comapPart`, `comapPart_dom`).
- *Trees go to trees* (`tree_comapPart`): `Tree N P Q` gives
  `Tree N' (comapPart f P) (comapPart f Q)`, for `N` bounding the keys of the domains of `P` and
  `Q`, and any `N'`.
- *Witness partitions go to witness partitions* (`wit_comapPart`): if the involution `ρ` moves the
  subtree below `v` onto the one below `v'`, it sends those of `C` at `v` to those at `v'`.
- *The partition theorem, along an involutive relocation* (`partition_tree_relocate`): if `ρ` sends
  the sites of `A ⅋ B` at `w` onto `L`, and the witness partitions of `A ⅋ B` at `w` and of its dual
  into `S` and `S'`, then two partitions on `L`, one orthogonal to `S` and one to `S'`, are
  orthogonal. No partition needs to be nonempty (`partition_tree_par`).

**The proof** (#58 issuecomment-7127004433, track B). The incidence constellation of the moved
partitions is relabelled into that of the partitions, a link at `z` going to the link at `f z`
(`forest_comapPart`, along the main library's `SitePartition.acyclic_map`). The partition theorem is
applied at `w`, with a bound of its own there, to the partitions pulled back.

**The key bound.** The statements on trees ask `N` to bound the keys of the domains on the side that
the links come from; below the keys a ray has no position.

**Its contract here.** None of the items of `LocalisedStellar.Core`: only the main library's
partitions, their incidence multigraph, the witness partitions of a formula, and relocations of the
sites.

**Changes from the research proofs.** The statements are those of the probe, with its `comap` named
`comapPart` here, and so in the names of the lemmas.

**Scope.** Orthogonality of partitions is `PartitionOrthogonality`'s, on partial partitions. The
facts are the main library's kind, and are here because the model's bracketings are what uses them.

**Not here.** Star partitions along a relocation, and the instances at the root placement.
Statements of the research probe `Probe/RelocParPartitions.lean` (branch
`research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Forest Connected BlockPath Dom Orth Wit single fuse canon
  canon_spec siteOf siteOf_key blockIndex blockIndex_eq incidence incidence_left incidence_right
  incidence_dual_lt dual_site_stable acyclic_map)

/-! ## Partitions along an involution -/

section Comap

variable {f : StableSite → StableSite}

/-- **A partition pulled back along a map of sites.** -/
def comapPart (f : StableSite → StableSite) (P : Part) : Part := fun x y => P (f x) (f y)

/-- **It is a partition.** -/
theorem isPart_comapPart {P : Part} (hP : IsPart P) : IsPart (comapPart f P) :=
  ⟨fun h => hP.symm h, fun h h' => hP.trans h h'⟩

/-- **Along an involution, twice is once.** -/
theorem comapPart_comapPart (hf : ∀ ℓ, f (f ℓ) = ℓ) (P : Part) : comapPart f (comapPart f P) = P :=
  funext fun x => funext fun y => by simp only [comapPart, hf]

/-- **One block goes to one block.** -/
theorem comapPart_single (hf : ∀ ℓ, f (f ℓ) = ℓ) (ℓ : StableSite) :
    comapPart f (single ℓ) = single (f ℓ) :=
  funext fun x => funext fun y => propext
    ⟨fun ⟨hx, hy⟩ => ⟨by rw [← hx, hf], by rw [← hy, hf]⟩,
      fun ⟨hx, hy⟩ => ⟨by rw [hx, hf], by rw [hy, hf]⟩⟩

/-- **Fusions go to fusions.** -/
theorem comapPart_fuse (hf : ∀ ℓ, f (f ℓ) = ℓ) (P Q : Part) (a b : StableSite) :
    comapPart f (fuse P Q a b) = fuse (comapPart f P) (comapPart f Q) (f a) (f b) :=
  funext fun x => funext fun y => by simp only [comapPart, fuse, hf]

/-- **The domain moves with the sites.** -/
theorem dom_comapPart (hf : ∀ ℓ, f (f ℓ) = ℓ) {P Q : Part} {x : StableSite} :
    Dom (comapPart f P) (comapPart f Q) (f x) ↔ Dom P Q x := by
  simp only [Dom, comapPart, hf]

/-- **Paths through blocks move with the sites.** -/
theorem blockPath_comapPart (hf : ∀ ℓ, f (f ℓ) = ℓ) {P Q : Part} {x y : StableSite}
    (h : BlockPath P Q x y) : BlockPath (comapPart f P) (comapPart f Q) (f x) (f y) := by
  induction h with
  | left h => exact .left (by simp only [comapPart, hf]; exact h)
  | right h => exact .right (by simp only [comapPart, hf]; exact h)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- **Forests go to forests**, for `N` bounding the keys of the domains of `P` and `Q` and any
`N'`: the incidence constellation of the pulled-back partitions is relabelled into that of `P` and
`Q`, a link at the site `z` going to the link at `f z` (`acyclic_map`). -/
theorem forest_comapPart (hf : ∀ ℓ, f (f ℓ) = ℓ) {N N' : Nat} {P Q : Part} (hP : IsPart P)
    (hQ : IsPart Q) (hN : ∀ ℓ, Dom P Q ℓ → ℓ.key < N) (h : Forest N P Q) :
    Forest N' (comapPart f P) (comapPart f Q) := by
  let g : Nat × Nat → Nat × Nat := fun a =>
    if a.1 % 2 = 0 then (2 * blockIndex P (f (siteOf (a.1 / 2))), (f (siteOf a.2)).key)
    else (2 * blockIndex Q (f (siteOf (a.1 / 2))) + 1, (f (siteOf a.2)).key)
  have gP : ∀ {z : StableSite}, comapPart f P z z →
      g (2 * blockIndex (comapPart f P) z, z.key) = (2 * blockIndex P (f z), (f z).key) := by
    intro z hz
    have e₁ : 2 * blockIndex (comapPart f P) z % 2 = 0 := by omega
    have e₂ : 2 * blockIndex (comapPart f P) z / 2 = blockIndex (comapPart f P) z := by omega
    have hc : P (f (canon (comapPart f P) z)) (f z) := canon_spec (P := comapPart f P) hz
    simp only [g, e₁, ↓reduceIte, e₂, siteOf_key]
    rw [show siteOf (blockIndex (comapPart f P) z) = canon (comapPart f P) z from siteOf_key _,
      blockIndex_eq hP hc]
  have gQ : ∀ {z : StableSite}, comapPart f Q z z →
      g (2 * blockIndex (comapPart f Q) z + 1, z.key) =
        (2 * blockIndex Q (f z) + 1, (f z).key) := by
    intro z hz
    have e₁ : (2 * blockIndex (comapPart f Q) z + 1) % 2 ≠ 0 := by omega
    have e₂ : (2 * blockIndex (comapPart f Q) z + 1) / 2 = blockIndex (comapPart f Q) z := by omega
    have hc : Q (f (canon (comapPart f Q) z)) (f z) := canon_spec (P := comapPart f Q) hz
    simp only [g, e₁, ↓reduceIte, e₂, siteOf_key]
    rw [show siteOf (blockIndex (comapPart f Q) z) = canon (comapPart f Q) z from siteOf_key _,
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
theorem tree_comapPart (hf : ∀ ℓ, f (f ℓ) = ℓ) {N N' : Nat} {P Q : Part} (hP : IsPart P)
    (hQ : IsPart Q) (hN : ∀ ℓ, Dom P Q ℓ → ℓ.key < N) (h : Tree N P Q) :
    Tree N' (comapPart f P) (comapPart f Q) := by
  refine ⟨forest_comapPart hf hP hQ hN h.forest, fun x y hx hy => ?_, ?_⟩
  · have hx' : Dom P Q (f x) := by rw [← dom_comapPart hf, hf]; exact hx
    have hy' : Dom P Q (f y) := by rw [← dom_comapPart hf, hf]; exact hy
    have := blockPath_comapPart hf (h.connected _ _ hx' hy')
    rwa [hf, hf] at this
  · obtain ⟨x, hx⟩ := h.nonempty
    exact ⟨f x, (dom_comapPart hf).mpr hx⟩

/-- **Witnesses go to witnesses**: an involution `ρ` moving the subtree below `v` onto the one
below `v'` sends every witness partition of `C` at `v` to one at `v'`. -/
theorem wit_comapPart {ρ : SiteRelocation} (hf : ∀ ℓ, ρ.map (ρ.map ℓ) = ℓ) :
    ∀ (C : Formula) {v v' : SequentVertex}, ρ.MovesBelow v v' → ∀ {W : Part}, Wit C v W →
      Wit C v' (comapPart ρ.map W)
  | .atom _, _, _, h, _, rfl => by
      show comapPart ρ.map (single _) = single _
      rw [comapPart_single hf, h.root]
  | .negAtom _, _, _, h, _, rfl => by
      show comapPart ρ.map (single _) = single _
      rw [comapPart_single hf, h.root]
  | .tensor a b, _, _, h, _, ⟨W₁, W₂, h₁, h₂, rfl⟩ =>
      ⟨_, _, wit_comapPart hf a (h.child .left) h₁, wit_comapPart hf b (h.child .right) h₂, rfl⟩
  | .par a b, _, _, h, _, ⟨W₁, W₂, x, y, h₁, h₂, hx, hy, rfl⟩ =>
      ⟨_, _, ρ.map x, ρ.map y, wit_comapPart hf a (h.child .left) h₁,
        wit_comapPart hf b (h.child .right) h₂, by simp only [comapPart, hf]; exact hx,
        by simp only [comapPart, hf]; exact hy, comapPart_fuse hf _ _ _ _⟩

/-- **Domains move with the sites.** -/
theorem comapPart_dom {L L' : StableSite → Prop} (hf : ∀ ℓ, f (f ℓ) = ℓ)
    (hL : ∀ ℓ, L ℓ → L' (f ℓ)) {P : Part} (hP : ∀ ℓ, P ℓ ℓ → L ℓ) :
    ∀ ℓ, comapPart f P ℓ ℓ → L' ℓ := fun ℓ h => by
  have := hL _ (hP _ h)
  rwa [hf] at this

end Comap

/-! ## The partition theorem along a relocation -/

section Relocation

/-- **The partition theorem, moved along an involutive relocation**: if `ρ` is an involution
sending the sites of the par `A ⅋ B` at `w` onto `L`, `S` contains the images of the witnesses of
`A ⅋ B` at `w` and `S'` those of its dual, then, for `N` bounding the keys of `L`, every `P` on
`L` orthogonal to `S` and every `Q` on `L` orthogonal to `S'` are orthogonal. The partitions are
pulled back to `w`, where `partition_tree_par` applies with a bound of its own, and pushed back. -/
theorem partition_tree_relocate {ρ : SiteRelocation} (hf : ∀ ℓ, ρ.map (ρ.map ℓ) = ℓ)
    {A B : Formula} {w : SequentVertex} {L : StableSite → Prop}
    (himg : ρ.imageSites (formulaSites (.par A B) w) = L) {S S' : Part → Prop}
    (hS : ∀ {W}, Wit (.par A B) w W → S (comapPart ρ.map W))
    (hS' : ∀ {W}, Wit (Formula.par A B).dual w W → S' (comapPart ρ.map W)) {N : Nat}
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
      (∀ ℓ, W ℓ ℓ → formulaSites (.par A B) w ℓ) → Tree N (comapPart ρ.map W) X →
        Tree N₀ W (comapPart ρ.map X) := by
    intro X hX hXd W pW dW t
    have t' := tree_comapPart hf (N' := N₀) (isPart_comapPart pW) hX
      (fun ℓ h => hN ℓ (h.elim (comapPart_dom hf toTgt dW ℓ) (hXd ℓ))) t
    rwa [comapPart_comapPart hf] at t'
  have hPo' : Orth N₀ (Wit (.par A B) w) (comapPart ρ.map P) := fun W hW =>
    pull hP hPd (SitePartition.wit_basic hW).1 (SitePartition.wit_basic hW).2.1 (hPo _ (hS hW))
  have hQo' : Orth N₀ (Wit (Formula.par A B).dual w) (comapPart ρ.map Q) := fun W hW =>
    pull hQ hQd (SitePartition.wit_dual_basic hW).1 (SitePartition.wit_dual_basic hW).2
      (hQo _ (hS' hW))
  have t := partition_tree_par hN₀ (isPart_comapPart hP) (isPart_comapPart hQ)
    (comapPart_dom hf toSrc hPd) (comapPart_dom hf toSrc hQd) hPo' hQo'
  have t' := tree_comapPart hf (N' := N) (isPart_comapPart hP) (isPart_comapPart hQ)
    (fun ℓ h => hN₀ ℓ (h.elim (comapPart_dom hf toSrc hPd ℓ) (comapPart_dom hf toSrc hQd ℓ))) t
  rwa [comapPart_comapPart hf, comapPart_comapPart hf] at t'

end Relocation

end TranscendentalSyntax.MLL.LocalisedStellar
