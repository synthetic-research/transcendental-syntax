import Probe.BlockFactsRelocation

/-!
# Probe (blocks, #58 C3): the block facts

Research probe for #58 (C3), the block decomposition. For a bracketing `b` of an apart placement
`Θ` (a block), the facts that the assembly of the block decomposition needs about the tests of
`Par_b` (`Bracketing.iterPar`), and then about those of `placed Θ` given the block decomposition's
induction hypothesis `placed Θ = Par_b`.

**Two routes, as for `P₂₃`.**
- *The interface, by induction on the bracketing* (`Bracketing.interface`): `Interface.par` is
  generic in its operands, so `Par_b` has the interface of the iterated joins of the leaves'
  witnesses (`Bracketing.witness`), for any sign map with the leaf signs. Its witness partitions are
  realised by generic witnesses (`Bracketing.exists_witness_starPartition`). This gives the test
  side of every test (`Bracketing.testSide`), the test-sign ray held by each of its stars
  (`Bracketing.tests_holdsSite`), and the orthogonality of its star partition with the block's
  witness family (`Bracketing.tests_starPartition_orth`).
- *Relocation from the formula of the shape* (`Probe.BlockFactsRelocation`): `Par_b` and its tests
  are the images of `⟦b.formula⟧` and its tests at a fresh source. This carries #379's
  `member_test_tree` (`Bracketing.member_test_tree`), the sign normal form
  (`Bracketing.signNormalForm`), the absence of wrong-sign pairs (`Bracketing.no_wrongSign_pair`),
  the unification of right-sign pairs (`Bracketing.unifiable_rightSign_pair`), and, with the
  partitions pulled back along the involution, the partition theorem for a block of two or more
  formulas (`Bracketing.partition_tree_node`).

**At a node** (`Bracketing.tests_starPartition_orth_node`): for tests of the two sides, the star
partition of their union is orthogonal to the node's witness family, by the gluing
(`union_orth_fuseFamily`), the analogue of `tests_starPartition_orth_rootRight`.

**The block facts for `placed Θ`** (`block_member_test_tree`, `block_testSide`,
`block_tests_holdsSite`, `block_signNormalForm`, `block_no_wrongSign_pair`,
`block_unifiable_rightSign_pair`, `block_tests_starPartition_orth`), for a bracketing `b` with
`b.placement = Θ`, an apart `Θ`, and the hypothesis `placed Θ = b.iterPar`. The signs are the
placement's own (`placedSign Θ`); the key bound is any `N` bounding the keys of `placedSites Θ`.

A key bound (`Bracketing.keys_bounded`, `block_keys_bounded`) and the agreement of the split
placement's signs with each block's own on that block's sites (`placedSign_append_left`,
`placedSign_append_right`) are companions of the two facts.

`TestSide` keeps its exact strength: at most one ray of the test sign at each site, unifying with
none of the side's own member-sign rays there; inert member-sign rays are not excluded by it, and
the sign normal form is what excludes the negative ones at negative leaves. No `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.BlockFacts

open SourceStellar
open SitePartition (Part IsPart Tree Orth Wit)
open SitePartition.RelocPar (FuseFamily UnionFamily OnSites union_orth_fuseFamily comap comap_fuse
  wit_comap)

/-! ## The interface of `Par_b` -/

section Interface

/-- **The witnesses of a bracketing**: the formula's witnesses at a leaf, the joins of the two
sides' witnesses at a node (`ParWitness`). -/
def Bracketing.witness :
    Bracketing → RawConstellation signature → RawConstellation signature → Prop
  | .leaf C w => FormulaWitness C w
  | .node l r => ParWitness l.witness r.witness

variable {σ : StableSite → Bool}

/-- **The interface of `Par_b`**, for an apart placement and a sign map with the leaf signs:
`Interface.par` at each node, the formulas' interfaces at the leaves. -/
theorem Bracketing.interface : ∀ b : Bracketing, PlacedApart b.placement → b.LeafSigns σ →
    Interface b.iterPar b.sites σ b.witness
  | .leaf C w, _, h => interface_interp_of_hasLeafSigns C w h
  | .node l r, hap, ⟨hl, hr⟩ =>
      Interface.par (l.interface (placedApart_append_left hap) hl)
        (r.interface (placedApart_append_right hap) hr) (Bracketing.sites_apart hap)
        l.sites_nonempty r.sites_nonempty

/-- **Every witness partition of a bracketing is the star partition of a generic witness**: the
formula's at a leaf, the join at the two chosen stars at a node. -/
theorem Bracketing.exists_witness_starPartition : ∀ b : Bracketing, PlacedApart b.placement →
    b.LeafSigns σ → ∀ {W : Part}, b.wit W → ∃ G, b.witness G G ∧ starPartition G σ = W
  | .leaf C w, _, h, _, hW => exists_formulaWitness_starPartition C w h hW
  | .node l r, hap, ⟨hl, hr⟩, _, ⟨W₁, W₂, x, y, w₁, w₂, hx, hy, rfl⟩ => by
      have hapl := placedApart_append_left hap
      have hapr := placedApart_append_right hap
      obtain ⟨G₁, g₁, e₁⟩ := l.exists_witness_starPartition hapl hl w₁
      obtain ⟨G₂, g₂, e₂⟩ := r.exists_witness_starPartition hapr hr w₂
      have hx' : starPartition G₁ σ x x := by rw [e₁]; exact hx
      have hy' : starPartition G₂ σ y y := by rw [e₂]; exact hy
      obtain ⟨k₁, hk₁, -⟩ := hx'
      obtain ⟨k₂, hk₂, -⟩ := hy'
      have v₁ := ((l.interface hapl hl).generic g₁).2.vehicleSide
      have v₂ := ((r.interface hapr hr).generic g₂).2.vehicleSide
      have o₁ : (G₁ k₁).isSome := by
        obtain ⟨p, t, h⟩ := hk₁; exact RawConstellation.isSome_of_rayRef h
      have o₂ : (G₂ k₂).isSome := by
        obtain ⟨p, t, h⟩ := hk₂; exact RawConstellation.isSome_of_rayRef h
      refine ⟨joinedUnion G₁ k₁ G₂ k₂, ⟨G₁, G₁, G₂, G₂, k₁, k₂, g₁, g₂, o₁, o₂, rfl, rfl⟩, ?_⟩
      rw [starPartition_joinedUnion v₁ v₂ hk₁ hk₂, e₁, e₂]

/-- **The witness partitions of a bracketing are partitions of its sites.** -/
theorem Bracketing.onSites_wit : ∀ b : Bracketing, PlacedApart b.placement → OnSites b.wit b.sites
  | .leaf C w, _ => SitePartition.RelocPar.onSites_wit C w
  | .node l r, hap => (l.onSites_wit (placedApart_append_left hap)).fuseFamily
      (r.onSites_wit (placedApart_append_right hap)) (Bracketing.sites_apart hap)

/-- **So are its dual witness partitions.** -/
theorem Bracketing.onSites_witDual : ∀ b : Bracketing, PlacedApart b.placement →
    OnSites b.witDual b.sites
  | .leaf C w, _ => SitePartition.RelocPar.onSites_wit_dual C w
  | .node l r, hap => (l.onSites_witDual (placedApart_append_left hap)).unionFamily
      (r.onSites_witDual (placedApart_append_right hap)) (Bracketing.sites_apart hap)

end Interface

/-! ## The facts for `Par_b` -/

section Facts

variable {b : Bracketing} {σ : StableSite → Bool}

/-- **The keys of a bracketing's sites are bounded.** -/
theorem Bracketing.keys_bounded : ∀ b : Bracketing, ∃ N, ∀ ℓ, b.sites ℓ → ℓ.key < N
  | .leaf C w => SitePartition.keys_bounded C w
  | .node l r => by
      obtain ⟨N₁, h₁⟩ := l.keys_bounded
      obtain ⟨N₂, h₂⟩ := r.keys_bounded
      exact ⟨N₁ + N₂, fun ℓ h => h.elim (fun h => by have := h₁ ℓ h; omega)
        (fun h => by have := h₂ ℓ h; omega)⟩

/-- **(i) The member–test tree of `Par_b`**: for a member `Ψ` and a test `u` of `Par_b` at its
sites, `Ψ ⊎ u` is acyclic and every star reaches every star (#379's `member_test_tree`,
relocated from the formula of the shape). -/
theorem Bracketing.member_test_tree (hap : PlacedApart b.placement) {Ψ u : RawConstellation signature}
    (hΨ : b.iterPar Ψ) (hu : neg b.sites b.iterPar u) :
    DependencyAcyclic (Ψ.disjointUnion u) selectStable ∧
      ∀ o o' : (Ψ.disjointUnion u).Occurrence,
        (Ψ.disjointUnion u).LinkReach selectStable o.val o'.val :=
  RelocPar.member_test_tree_ofImage (b.iterPar_eq_image hap) (b.tests_eq_image hap) hΨ hu

/-- **(ii) The tests of `Par_b` are test sides**, for any sign map with the leaf signs. -/
theorem Bracketing.testSide (hap : PlacedApart b.placement) (hσ : b.LeafSigns σ)
    {u : RawConstellation signature} (hu : neg b.sites b.iterPar u) : TestSide u b.sites σ :=
  ((b.interface hap hσ).test_facts hu).1

/-- **Every star of a test of `Par_b` holds a ray of the test sign.** -/
theorem Bracketing.tests_holdsSite (hap : PlacedApart b.placement) (hσ : b.LeafSigns σ)
    {u : RawConstellation signature} (hu : neg b.sites b.iterPar u) {k : Nat} (hk : (u k).isSome) :
    ∃ ℓ, HoldsSite u (fun ℓ => !σ ℓ) k ℓ :=
  RelocPar.interface_tests_holdsSite (b.interface hap hσ) b.sites_nonempty hu hk

/-- **(ii) The star partition of every test of `Par_b` is orthogonal to the block's witness
partitions**, with `N` bounding the keys of its sites. -/
theorem Bracketing.tests_starPartition_orth (hap : PlacedApart b.placement) (hσ : b.LeafSigns σ)
    {N : Nat} (hN : ∀ ℓ, b.sites ℓ → ℓ.key < N) {u : RawConstellation signature}
    (hu : neg b.sites b.iterPar u) : Orth N b.wit (starPartition u (fun ℓ => !σ ℓ)) :=
  RelocPar.interface_tests_starPartition_orth (b.interface hap hσ) b.sites_nonempty
    (fun hW => b.exists_witness_starPartition hap hσ hW) hN hu

/-- **(ii) The sign normal form of `Par_b`**, for the placement's signs: where the sign is
positive its members carry no negative ray; where it is negative its tests carry none. -/
theorem Bracketing.signNormalForm (hap : PlacedApart b.placement) :
    (∀ ℓ, b.sites ℓ → placedSign b.placement ℓ = true → NoNegativeRayAt b.iterPar ℓ) ∧
      (∀ ℓ, b.sites ℓ → placedSign b.placement ℓ = false →
        NoNegativeRayAt (neg b.sites b.iterPar) ℓ) :=
  RelocPar.signNormalForm_ofImage (b.iterPar_eq_image hap) (b.tests_eq_image hap)
    (b.imageSites_blockReloc hap) (b.placedSign_blockReloc hap)

/-- **No wrong-sign pair**: a test's ray of the member sign and a member's ray of the test sign
never meet at a site of `Par_b`. -/
theorem Bracketing.no_wrongSign_pair (hap : PlacedApart b.placement)
    {T M : RawConstellation signature} (hT : neg b.sites b.iterPar T) (hM : b.iterPar M)
    {ℓ : StableSite} (hℓ : b.sites ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (placedSign b.placement ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (!placedSign b.placement ℓ) ℓ s)) : False :=
  RelocPar.no_wrongSign_pair_ofImage (b.iterPar_eq_image hap) (b.tests_eq_image hap)
    (b.imageSites_blockReloc hap) (b.placedSign_blockReloc hap) hT hM hℓ ht hs

/-- **Right-sign pairs unify**: a test's ray of the test sign and a member's ray of the member sign
at a site of `Par_b` unify. -/
theorem Bracketing.unifiable_rightSign_pair (hap : PlacedApart b.placement)
    {T M : RawConstellation signature} (hT : neg b.sites b.iterPar T) (hM : b.iterPar M)
    {ℓ : StableSite} (hℓ : b.sites ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (!placedSign b.placement ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (placedSign b.placement ℓ) ℓ s)) : Unifiable t s :=
  RelocPar.unifiable_rightSign_pair_ofImage (b.iterPar_eq_image hap) (b.tests_eq_image hap)
    (b.imageSites_blockReloc hap) (b.placedSign_blockReloc hap) hT hM hℓ ht hs

end Facts

/-! ## At a node: gluing, and the partition theorem -/

section Node

variable {σ : StableSite → Bool}

/-- **The star partition of the union of a test of each side** is orthogonal to the node's
witness partitions (B1's gluing), the analogue of `tests_starPartition_orth_rootRight`. -/
theorem Bracketing.tests_starPartition_orth_node {l r : Bracketing}
    (hap : PlacedApart (Bracketing.node l r).placement) (hσ : (Bracketing.node l r).LeafSigns σ)
    {N : Nat} (hN : ∀ ℓ, (Bracketing.node l r).sites ℓ → ℓ.key < N)
    {tl tr : RawConstellation signature} (htl : neg l.sites l.iterPar tl)
    (htr : neg r.sites r.iterPar tr) :
    Orth N (Bracketing.node l r).wit (starPartition (tl.disjointUnion tr) (fun ℓ => !σ ℓ)) := by
  rw [starPartition_disjointUnion]
  have hapl := placedApart_append_left hap
  have hapr := placedApart_append_right hap
  have pl := l.testSide hapl hσ.1 htl
  have pr := r.testSide hapr hσ.2 htr
  exact union_orth_fuseFamily (Bracketing.sites_apart hap) (l.onSites_wit hapl)
    (r.onSites_wit hapr) hN (isPart_starPartition ⟨pl.uniq⟩) (isPart_starPartition ⟨pr.uniq⟩)
    (fun _ h => pl.loc.mem_of_starPartition h) (fun _ h => pr.loc.mem_of_starPartition h)
    (l.tests_starPartition_orth hapl hσ.1 (fun ℓ h => hN ℓ (.inl h)) htl)
    (r.tests_starPartition_orth hapr hσ.2 (fun ℓ h => hN ℓ (.inr h)) htr)

variable {ρ : SiteRelocation}

/-- **The witness partitions of the formula of the shape go to those of the bracketing**, along
an involution moving the leaves. -/
theorem wit_comap_formula (hf : ∀ ℓ, ρ.map (ρ.map ℓ) = ℓ) :
    ∀ (b : Bracketing) {v : SequentVertex}, MovesLeaves ρ b v → ∀ {W : Part},
      Wit b.formula v W → b.wit (comap ρ.map W)
  | .leaf C _, _, h, _, hW => wit_comap hf C h hW
  | .node l r, _, ⟨hl, hr⟩, _, ⟨W₁, W₂, x, y, w₁, w₂, hx, hy, rfl⟩ =>
      ⟨_, _, ρ.map x, ρ.map y, wit_comap_formula hf l hl w₁, wit_comap_formula hf r hr w₂,
        by simp only [comap, hf]; exact hx, by simp only [comap, hf]; exact hy,
        comap_fuse hf _ _ _ _⟩

/-- **And its dual witness partitions to the bracketing's dual ones.** -/
theorem witDual_comap_formula (hf : ∀ ℓ, ρ.map (ρ.map ℓ) = ℓ) :
    ∀ (b : Bracketing) {v : SequentVertex}, MovesLeaves ρ b v → ∀ {W : Part},
      Wit b.formula.dual v W → b.witDual (comap ρ.map W)
  | .leaf C _, _, h, _, hW => wit_comap hf C.dual h hW
  | .node l r, _, ⟨hl, hr⟩, _, ⟨W₁, W₂, w₁, w₂, rfl⟩ =>
      ⟨_, _, witDual_comap_formula hf l hl w₁, witDual_comap_formula hf r hr w₂, rfl⟩

/-- **The partition theorem for a block of two or more formulas**: for `N` bounding the keys of
its sites, every partition on its sites orthogonal to its witness partitions and every one
orthogonal to its dual witness partitions are orthogonal. The partitions are pulled back along the
block relocation, an involution, to the formula of the shape, where `partition_tree_par` applies.
No "not both empty" hypothesis. -/
theorem Bracketing.partition_tree_node {l r : Bracketing}
    (hap : PlacedApart (Bracketing.node l r).placement) {N : Nat}
    (hN : ∀ ℓ, (Bracketing.node l r).sites ℓ → ℓ.key < N) {P Q : Part} (hP : IsPart P)
    (hQ : IsPart Q) (hPd : ∀ ℓ, P ℓ ℓ → (Bracketing.node l r).sites ℓ)
    (hQd : ∀ ℓ, Q ℓ ℓ → (Bracketing.node l r).sites ℓ)
    (hPo : Orth N (Bracketing.node l r).wit P) (hQo : Orth N (Bracketing.node l r).witDual Q) :
    Tree N P Q := by
  have hm := (Bracketing.node l r).movesLeaves_blockReloc hap
  exact RelocPar.partition_tree_relocate (A := l.formula) (B := r.formula)
    ((Bracketing.node l r).blockReloc_map_map hap)
    ((Bracketing.node l r).imageSites_blockReloc hap)
    (fun hW => wit_comap_formula ((Bracketing.node l r).blockReloc_map_map hap) _ hm hW)
    (fun hW => witDual_comap_formula ((Bracketing.node l r).blockReloc_map_map hap) _ hm hW)
    hN hP hQ hPd hQd hPo hQo

end Node

/-! ## The block facts for `placed Θ`, given `placed Θ = Par_b` -/

section Block

variable {Θ : Placement} {b : Bracketing}

theorem placedSites_eq_sites (hbΘ : b.placement = Θ) : placedSites Θ = b.sites := by
  rw [← hbΘ, b.sites_eq_placedSites]

/-- **(i) The member–test tree of a block**: for a bracketing `b` of the apart placement `Θ` with
`placed Θ = Par_b`, a member `Ψ` and a test `u` of `placed Θ` at its sites make an acyclic union in
which every star reaches every star. -/
theorem block_member_test_tree (hbΘ : b.placement = Θ) (hap : PlacedApart Θ)
    (hb : placed Θ = b.iterPar) {Ψ u : RawConstellation signature} (hΨ : placed Θ Ψ)
    (hu : neg (placedSites Θ) (placed Θ) u) :
    DependencyAcyclic (Ψ.disjointUnion u) selectStable ∧
      ∀ o o' : (Ψ.disjointUnion u).Occurrence,
        (Ψ.disjointUnion u).LinkReach selectStable o.val o'.val := by
  rw [hb] at hΨ hu
  rw [placedSites_eq_sites hbΘ] at hu
  exact b.member_test_tree (hbΘ ▸ hap) hΨ hu

/-- **(ii) The tests of a block are test sides**, for the placement's signs. -/
theorem block_testSide (hbΘ : b.placement = Θ) (hap : PlacedApart Θ) (hb : placed Θ = b.iterPar)
    {u : RawConstellation signature} (hu : neg (placedSites Θ) (placed Θ) u) :
    TestSide u (placedSites Θ) (placedSign Θ) := by
  subst hbΘ
  rw [hb] at hu
  rw [← b.sites_eq_placedSites] at hu ⊢
  exact b.testSide hap (b.leafSigns_placedSign hap) hu

/-- **The tests of a block are test sides for every sign map with the block's leaf signs.** -/
theorem block_testSide_of_leafSigns {σ : StableSite → Bool} (hbΘ : b.placement = Θ)
    (hap : PlacedApart Θ) (hb : placed Θ = b.iterPar) (hσ : b.LeafSigns σ)
    {u : RawConstellation signature} (hu : neg (placedSites Θ) (placed Θ) u) :
    TestSide u (placedSites Θ) σ := by
  subst hbΘ
  rw [hb] at hu
  rw [← b.sites_eq_placedSites] at hu ⊢
  exact b.testSide hap hσ hu

/-- **Every star of a test of a block holds a ray of the test sign.** -/
theorem block_tests_holdsSite (hbΘ : b.placement = Θ) (hap : PlacedApart Θ)
    (hb : placed Θ = b.iterPar) {u : RawConstellation signature}
    (hu : neg (placedSites Θ) (placed Θ) u) {k : Nat} (hk : (u k).isSome) :
    ∃ ℓ, HoldsSite u (fun ℓ => !placedSign Θ ℓ) k ℓ := by
  subst hbΘ
  rw [hb] at hu
  rw [← b.sites_eq_placedSites] at hu
  exact b.tests_holdsSite hap (b.leafSigns_placedSign hap) hu hk

/-- **(ii) The sign normal form of a block**, for the placement's signs: where the sign is
positive its members carry no negative ray; where it is negative its tests carry none. -/
theorem block_signNormalForm (hbΘ : b.placement = Θ) (hap : PlacedApart Θ)
    (hb : placed Θ = b.iterPar) :
    (∀ ℓ, placedSites Θ ℓ → placedSign Θ ℓ = true → NoNegativeRayAt (placed Θ) ℓ) ∧
      (∀ ℓ, placedSites Θ ℓ → placedSign Θ ℓ = false →
        NoNegativeRayAt (neg (placedSites Θ) (placed Θ)) ℓ) := by
  subst hbΘ
  rw [hb, ← b.sites_eq_placedSites]
  exact b.signNormalForm hap

/-- **No wrong-sign pair at a block.** -/
theorem block_no_wrongSign_pair (hbΘ : b.placement = Θ) (hap : PlacedApart Θ)
    (hb : placed Θ = b.iterPar) {T M : RawConstellation signature}
    (hT : neg (placedSites Θ) (placed Θ) T) (hM : placed Θ M) {ℓ : StableSite}
    (hℓ : placedSites Θ ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (!placedSign Θ ℓ) ℓ s)) : False := by
  subst hbΘ
  rw [hb, ← b.sites_eq_placedSites] at hT
  rw [hb] at hM
  rw [← b.sites_eq_placedSites] at hℓ
  exact b.no_wrongSign_pair hap hT hM hℓ ht hs

/-- **Right-sign pairs unify at a block.** -/
theorem block_unifiable_rightSign_pair (hbΘ : b.placement = Θ) (hap : PlacedApart Θ)
    (hb : placed Θ = b.iterPar) {T M : RawConstellation signature}
    (hT : neg (placedSites Θ) (placed Θ) T) (hM : placed Θ M) {ℓ : StableSite}
    (hℓ : placedSites Θ ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (!placedSign Θ ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (placedSign Θ ℓ) ℓ s)) : Unifiable t s := by
  subst hbΘ
  rw [hb, ← b.sites_eq_placedSites] at hT
  rw [hb] at hM
  rw [← b.sites_eq_placedSites] at hℓ
  exact b.unifiable_rightSign_pair hap hT hM hℓ ht hs

/-- **(ii) The star partition of every test of a block is orthogonal to the block's witness
partitions**, for the placement's signs and `N` bounding the keys of its sites. -/
theorem block_tests_starPartition_orth (hbΘ : b.placement = Θ) (hap : PlacedApart Θ)
    (hb : placed Θ = b.iterPar) {N : Nat} (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)
    {u : RawConstellation signature} (hu : neg (placedSites Θ) (placed Θ) u) :
    Orth N b.wit (starPartition u (fun ℓ => !placedSign Θ ℓ)) := by
  subst hbΘ
  rw [hb, ← b.sites_eq_placedSites] at hu
  rw [← b.sites_eq_placedSites] at hN
  exact b.tests_starPartition_orth hap (b.leafSigns_placedSign hap) hN hu

/-- **The keys of a block's sites are bounded.** -/
theorem block_keys_bounded (hbΘ : b.placement = Θ) : ∃ N, ∀ ℓ, placedSites Θ ℓ → ℓ.key < N := by
  rw [placedSites_eq_sites hbΘ]
  exact b.keys_bounded

/-- **The signs of `Θ₁ ++ Θ₂` agree with those of `Θ₂` on `Θ₂`'s sites**, for an apart placement. -/
theorem placedSign_append_right {Θ₁ Θ₂ : Placement} (hap : PlacedApart (Θ₁ ++ Θ₂))
    {ℓ : StableSite} (hℓ : placedSites Θ₂ ℓ) : placedSign (Θ₁ ++ Θ₂) ℓ = placedSign Θ₂ ℓ := by
  rw [placedSign_append, placedSign_of_not_placedSites Θ₁ fun h => ?_, Bool.true_and]
  obtain ⟨c, hc, h₁⟩ := h
  obtain ⟨d, hd, h₂⟩ := hℓ
  exact placedApart_append_across hap c hc d hd ℓ (formulaSites_below _ _ h₁)
    (formulaSites_below _ _ h₂)

/-- **And with those of `Θ₁` on `Θ₁`'s sites.** -/
theorem placedSign_append_left {Θ₁ Θ₂ : Placement} (hap : PlacedApart (Θ₁ ++ Θ₂))
    {ℓ : StableSite} (hℓ : placedSites Θ₁ ℓ) : placedSign (Θ₁ ++ Θ₂) ℓ = placedSign Θ₁ ℓ := by
  rw [placedSign_append, placedSign_of_not_placedSites Θ₂ fun h => ?_, Bool.and_true]
  obtain ⟨c, hc, h₁⟩ := hℓ
  obtain ⟨d, hd, h₂⟩ := h
  exact placedApart_append_across hap c hc d hd ℓ (formulaSites_below _ _ h₁)
    (formulaSites_below _ _ h₂)

end Block

end TranscendentalSyntax.MLL.LocalisedStellar.BlockFacts
