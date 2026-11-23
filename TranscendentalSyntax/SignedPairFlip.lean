import TranscendentalSyntax.LocatedSoundnessWithCut

/-!
# Signs flipped at a set of sites, on lists of binary stars

Supporting lemmas (role S) for `PolarisedCutExecution`, #58 (C3, the (V0) cut experiment), on
#347's lists of binary stars of signed sites (`SignedSite`, `ofPairs`) and their contractions
(`PairStep`, `PairReduces`). The polarised cut composite is #347's composite with the signs
flipped at the negative leaves (`PolarisedCutComposite`); this module says what such a flip keeps.
Syntax and lists of stars: no execution, basis or behaviour.

**The flip** (`flipSiteAt`, `flipPairAt`). `flipSiteAt N y` is the opposite signed site of `y`
(`siteOpposite`) when the site of `y` is in `N`, and `y` otherwise; `flipPairAt N e` flips both ends
of a binary star. It keeps the site (`flipSiteAt_snd`), commutes with `siteOpposite`
(`flipSiteAt_siteOpposite`), is an involution (`flipSiteAt_flipSiteAt`), so injective
(`flipSiteAt_injective`), and depends on `N` only at the site (`flipSiteAt_congr`). It is not
`DerivationTransport`'s `flipPair`, which negates both signs of every pair.

**Rays and constellations.** The ray of a flipped signed site is the flipped ray of
`LocatedPolarityFlip` (`signedRay_flipSiteAt`, through `flipRay`), so the polarity flip at `N` of a
list's constellation is the constellation of the flipped list (`flipAt_ofPairs`), as
`flip_ofPairs` is for `flip`.

**Contractions.** The flip keeps the two signs of a site opposite, so every contraction of a list is
one of the flipped list (`pairStep_flipPairAt`, `pairReduces_flipPairAt`); it keeps distinct ends
(`pairEnds_map_flipPairAt_nodup`) and lists with no link (`linkless_flipPairAt`). A contraction never
ends at the empty list (`pairReduces_nil`).

**The multigraph.** #351's multigraph of a list, its pairs read as edges between their addresses
(`vertexEdges`), does not see the signs (`vertexEdges_map_flipPairAt`, `addressVertex_flipSiteAt`).

**Not claimed.** No statement here is about execution: the flip is moved along contractions of
lists, and #347's `PairReduces.execution` turns a contraction into an execution, in
`PolarisedCutExecution`. That executing a flipped constellation gives the flipped execution is not
stated.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

section Flip

variable (N : StableSite → Prop)

open Classical in
/-- **A signed site with its sign flipped when its site is in `N`.** -/
noncomputable def flipSiteAt (y : SignedSite) : SignedSite :=
  if N y.2 then siteOpposite y else y

/-- **Both ends of a binary star flipped at `N`.** -/
noncomputable def flipPairAt (e : SignedSite × SignedSite) : SignedSite × SignedSite :=
  (flipSiteAt N e.1, flipSiteAt N e.2)

variable {N}

@[simp] theorem flipSiteAt_snd (y : SignedSite) : (flipSiteAt N y).2 = y.2 := by
  unfold flipSiteAt
  split <;> rfl

theorem flipSiteAt_of_mem {y : SignedSite} (h : N y.2) : flipSiteAt N y = siteOpposite y := by
  simp [flipSiteAt, h]

theorem flipSiteAt_of_not_mem {y : SignedSite} (h : ¬ N y.2) : flipSiteAt N y = y := by
  simp [flipSiteAt, h]

theorem flipSiteAt_siteOpposite (y : SignedSite) :
    flipSiteAt N (siteOpposite y) = siteOpposite (flipSiteAt N y) := by
  by_cases h : N y.2
  · rw [flipSiteAt_of_mem (by simpa using h), flipSiteAt_of_mem h]
  · rw [flipSiteAt_of_not_mem (by simpa using h), flipSiteAt_of_not_mem h]

theorem flipSiteAt_flipSiteAt (y : SignedSite) : flipSiteAt N (flipSiteAt N y) = y := by
  by_cases h : N y.2
  · rw [flipSiteAt_of_mem h, flipSiteAt_of_mem (by simpa using h), siteOpposite_siteOpposite]
  · rw [flipSiteAt_of_not_mem h, flipSiteAt_of_not_mem h]

theorem flipSiteAt_congr {N' : StableSite → Prop} {y : SignedSite} (h : N y.2 ↔ N' y.2) :
    flipSiteAt N y = flipSiteAt N' y := by
  by_cases hN : N y.2
  · rw [flipSiteAt_of_mem hN, flipSiteAt_of_mem (h.mp hN)]
  · rw [flipSiteAt_of_not_mem hN, flipSiteAt_of_not_mem (fun h' => hN (h.mpr h'))]

theorem flipSiteAt_injective {y y' : SignedSite} (h : flipSiteAt N y = flipSiteAt N y') : y = y' := by
  rw [← flipSiteAt_flipSiteAt (N := N) y, h, flipSiteAt_flipSiteAt]

/-- **The ray of a flipped signed site is the flipped ray.** -/
theorem signedRay_flipSiteAt (y : SignedSite) :
    signedRay (flipSiteAt N y) = flipRay N (signedRay y) := by
  obtain ⟨b, ℓ⟩ := y
  by_cases h : N ℓ
  · rw [flipSiteAt_of_mem h, show signedRay (b, ℓ) = stableRay b ℓ from rfl,
      flipRay_stableRay_of_mem h]
    rfl
  · rw [flipSiteAt_of_not_mem h, show signedRay (b, ℓ) = stableRay b ℓ from rfl,
      flipRay_stableRay_of_not_mem h]

/-- **The flip of a list of binary stars at `N`** is the list of flipped pairs. -/
theorem flipAt_ofPairs (l : List (SignedSite × SignedSite)) :
    flipAt N (ofPairs l) = ofPairs (l.map (flipPairAt N)) := by
  unfold flipAt ofPairs
  rw [RawConstellation.mapRays_ofList, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  show RawStar.mapRays _ (binaryStar _ _) = binaryStar _ _
  rw [mapRays_binaryStar, ← signedRay_flipSiteAt, ← signedRay_flipSiteAt]
  rfl

theorem pairEnds_map_flipPairAt : ∀ l : List (SignedSite × SignedSite),
    pairEnds (l.map (flipPairAt N)) = (pairEnds l).map (flipSiteAt N)
  | [] => rfl
  | e :: l => by
      simp only [List.map_cons, pairEnds, pairEnds_map_flipPairAt l]
      rfl

theorem pairEnds_map_flipPairAt_nodup {l : List (SignedSite × SignedSite)}
    (h : (pairEnds l).Nodup) : (pairEnds (l.map (flipPairAt N))).Nodup := by
  rw [pairEnds_map_flipPairAt]
  exact nodup_map_of_inj (fun _ _ e => flipSiteAt_injective e) h

theorem samePair_flipPairAt {e : SignedSite × SignedSite} {a b : SignedSite} (h : SamePair e a b) :
    SamePair (flipPairAt N e) (flipSiteAt N a) (flipSiteAt N b) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- **A contraction commutes with the flip**: the flip at `N` keeps the two signs of a site
opposite. -/
theorem pairStep_flipPairAt {l l' : List (SignedSite × SignedSite)} (h : PairStep l l') :
    PairStep (l.map (flipPairAt N)) (l'.map (flipPairAt N)) := by
  obtain ⟨hp, h₁, h₂⟩ := h
  have h₂' := samePair_flipPairAt (N := N) h₂
  rw [flipSiteAt_siteOpposite] at h₂'
  exact .contract (hp.map _) (samePair_flipPairAt h₁) h₂'

theorem pairReduces_flipPairAt {l E : List (SignedSite × SignedSite)} (h : PairReduces l E) :
    PairReduces (l.map (flipPairAt N)) (E.map (flipPairAt N)) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (pairStep_flipPairAt hs) ih

theorem linkless_flipPairAt {l : List (SignedSite × SignedSite)} (h : Linkless l) :
    Linkless (l.map (flipPairAt N)) := by
  intro y hy hy'
  rw [pairEnds_map_flipPairAt] at hy hy'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨x', hx', e⟩ := List.mem_map.mp hy'
  rw [← flipSiteAt_siteOpposite] at e
  exact h x hx (flipSiteAt_injective e ▸ hx')

theorem addressVertex_flipSiteAt (y : SignedSite) :
    addressVertex (flipSiteAt N y) = addressVertex y := by
  unfold addressVertex
  rw [flipSiteAt_snd]

/-- **The multigraph of a list does not see the signs.** -/
theorem vertexEdges_map_flipPairAt (l : List (SignedSite × SignedSite)) :
    vertexEdges (l.map (flipPairAt N)) = vertexEdges l := by
  unfold vertexEdges
  rw [List.map_map]
  refine List.map_congr_left fun e _ => ?_
  show (addressVertex (flipSiteAt N e.1), addressVertex (flipSiteAt N e.2)) = _
  rw [addressVertex_flipSiteAt, addressVertex_flipSiteAt]

end Flip

/-- **A contraction never ends at the empty list.** -/
theorem pairReduces_nil {l E : List (SignedSite × SignedSite)} (h : PairReduces l E)
    (hE : E = []) : l = [] := by
  induction h with
  | refl => exact hE
  | step hs _ ih =>
      cases hs with
      | contract => exact absurd (ih hE) (List.cons_ne_nil _ _)

end TranscendentalSyntax.MLL
