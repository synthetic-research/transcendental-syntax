import Experiments.LocalisedStellar.Recognition

/-!
# The localised stellar model: the recogniser at every apart placement

**The recogniser at a placement** (`recogniseAt Θ N Φ`): the recogniser of
`LocalisedStellar.Recognition` with another reading of the rays. A ray is read at a leaf `w·π` of
the `m`-th formula `(C, w)` of `Θ`, and recorded at the root leaf `(m, π)` (`leafTable`,
`rayLeafAt`); the links read off are then checked at the root placement of the formulas of `Θ`,
`checkLinking (Θ.map Prod.fst)`, as before. It needs no relocation, and it is computable. In the
localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**Its contract: an apart placement and the support bound.** `recogniseAt Θ N Φ` assumes both
`PlacedApart Θ` and `Φ.SupportBelow N`, and checks neither: it reads the leaves of `Θ` whether or
not they are apart, and, as `recognise`, only the stars of `Φ` below `N`. Every theorem here takes
both as hypotheses, so the placements that are not apart and the constellations outside the bound
are not covered. A wrapper for finite inputs would have to establish both, and could not advertise
arbitrary placements.

**The theorem** (`recogniseAt_iff_definableUpToErased`). For every apart placement `Θ`, every `N`
and every constellation `Φ` with support below `N`,

  `recogniseAt Θ N Φ = true ↔ DefinableUpToErased Θ Φ`,

as at the root placement (`recognise_iff_definableUpToErased`), with no `hMGU`. With the
zero-defect condition and `Θ ≠ []` it decides the members that pass the sign test
(`recogniseAt_iff_placed_signTest`). The three examples at the end, at `⊢ X₀, X₀^⊥` placed at the
addresses `(5, [])` and `(7, [l])`, are checked by the kernel (`decide`): the axiom's vehicle there
is accepted, its reversal and the vehicle at the root addresses are not.

**The proof.** A relocation `ρ` that moves `Θ` onto its root placement (`exists_movesPlacement`)
sends each leaf of `Θ` to its root leaf (`moves_leafTable`), so the reading at `Θ` is the reading at
the root of the relocated constellation (`rayLeafAt_eq`, through `colourMap_colour` and
`colourMap_injective`), and `recogniseAt Θ N Φ = recognise Γ N (ρ.relocate Φ)`
(`recogniseAt_eq_recognise`). Definability up to erasure moves along relocations
(`IsDefinableArrow.relocate`, `erasedEquivalent_relocate`). Back from the root, a relocation `σ`
that moves the root placement onto `Θ` undoes `ρ` on a constellation located at `Θ`, since `σ ∘ ρ`
moves `Θ` onto itself (`MovesPlacement.comp`, `SiteRelocation.relocate_comp`,
`MovesPlacement.relocate_self`), and an accepted constellation is located there
(`located_of_recogniseAt`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.Recognition` and `LocalisedStellar.PlacementRelocation`, through their theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryRecognitionAt.lean`, of branch `research/c3-v0-membership` at f419a66, unchanged
but for the names, `hMGU` and the relocations.
- Names: `SameErased` is `ErasedEquivalent`, `placedLeaves` is `placedLeafCount`, and the probes'
  `Moves` is `MovesPlacement`.
- `hMGU`: the probe took it only through the root recogniser, that is for its forms of
  `vehicle_isDefinableArrow` and `exists_correctLinking`, whose forms in
  `LocalisedStellar.CorrectLinkings` have none since #399. So, as with the root recogniser of
  `LocalisedStellar.Recognition`, `recogniseAt_iff_definableUpToErased` and
  `recogniseAt_iff_placed_signTest` do not take it. This is the one change of statement: each is
  the probe's with the hypothesis removed.
- The relocations: the probe's `exists_moves` and `relocate_back`, with what they use
  (`Moves.map_fixed`, `relocate_fixed`, `relocate_congr_located`, `mapRays_congr_ref`,
  `mapRays_eq_self` and `relocate_eq_of_moves`), are not ported: the proof uses
  `exists_movesPlacement`, `MovesPlacement.comp`, `SiteRelocation.relocate_comp` and
  `MovesPlacement.relocate_self` of the model and of the main library.
- By the role rule, `formulaSites_of_mem_routes` is in the main library's
  `LocatedOneClassSoundness`, after `formulaSites_below`, with no new import, and gains a
  docstring: it uses only the main library's notions, and that module, where `formulaSites` is,
  reaches all that it uses. The table of leaves (`leafTable`, with `map_snd_leafTable` and
  `placedSites_of_leafTable`) and the reading by any reader (`wireWith`, with
  `wireWith_listStar_map`) use only the main library's notions too, but they stay here with the
  recogniser, as in `LocalisedStellar.Recognition`.
- Docstrings: that of `recogniseAt` states its contract, an apart placement and the support
  bound, neither of which it checks.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. Apart placements; MLL without units.

**Not here.** A verified bound on the running time.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar ProofLikeStructure

/-! ## The leaves of a placement, beside their root leaves -/

section Table

/-- **The leaves of a placement beside their root leaves**: the leaf `w·π` of the `m`-th formula
`(C, w)` beside `(m, π)`. -/
def leafTable : Placement → Nat → List (SequentVertex × SequentVertex)
  | [], _ => []
  | (C, w) :: Θ, m => (routes C).map (fun π => ((w.1, w.2 ++ π), (m, π))) ++ leafTable Θ (m + 1)

theorem map_snd_leafTable : ∀ (Θ : Placement) (m : Nat),
    (leafTable Θ m).map Prod.snd = leafVertices (Θ.map Prod.fst) m
  | [], _ => rfl
  | (C, w) :: Θ, m => by
      simp only [leafTable, leafVertices, List.map_append, List.map_map, List.map_cons,
        map_snd_leafTable Θ (m + 1)]
      rfl

theorem placedSites_of_leafTable : ∀ {Θ : Placement} {m : Nat} {e : SequentVertex × SequentVertex},
    e ∈ leafTable Θ m → placedSites Θ (.address e.1)
  | [], _, _, h => by cases h
  | (C, w) :: Θ, m, e, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp h
        exact ⟨(C, w), List.mem_cons_self, formulaSites_of_mem_routes C w hπ⟩
      · obtain ⟨c, hc, hs⟩ := placedSites_of_leafTable h
        exact ⟨c, List.mem_cons_of_mem _ hc, hs⟩

/-- **A relocation moving a placement onto its root placement sends each leaf to its root leaf.** -/
theorem moves_leafTable {ρ : SiteRelocation} : ∀ {Θ : Placement} {m : Nat},
    MovesPlacement ρ Θ (rootPlacement (Θ.map Prod.fst) m) →
      ∀ e ∈ leafTable Θ m, ρ.map (.address e.1) = .address e.2
  | [], _, _, e, he => by cases he
  | (C, w) :: Θ, m, h, e, he => by
      cases h with
      | cons _ hw t =>
          rcases List.mem_append.mp he with he | he
          · obtain ⟨π, -, rfl⟩ := List.mem_map.mp he
            simpa using hw π
          · exact moves_leafTable t e he

end Table

/-! ## Reading a ray at a leaf of the placement -/

section Read

variable {Θ : Placement}

/-- **A ray read at a leaf of `Θ`**: its sign, the root leaf of its leaf, and its variable. -/
def rayLeafAt (Θ : Placement) (t : Term signature) : Option (Bool × SequentVertex × Nat) :=
  match siteRayParts t with
  | some (b, f, .var x) =>
      ((leafTable Θ 0).find? fun e => (StableSite.address e.1).colour == f).map
        fun e => (b, e.2, x)
  | _ => none

theorem rayLeafAt_spec {t : Term signature} {b : Bool} {u : SequentVertex} {x : Nat}
    (h : rayLeafAt Θ t = some (b, u, x)) :
    ∃ e ∈ leafTable Θ 0, t = siteRay b (.address e.1) (.var x) ∧ e.2 = u := by
  unfold rayLeafAt at h
  split at h
  · rename_i b' f x' heq
    obtain ⟨e, he, hb⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    have hc := List.find?_some he
    simp only [beq_iff_eq] at hc
    exact ⟨e, List.mem_of_find?_eq_some he, eq_siteRay_of_parts heq hc.symm, rfl⟩
  · cases h

theorem siteRayParts_colouredBy (f : Nat) (hf : signature.colourable f) (b : Bool)
    (u : Term signature) : siteRayParts (colouredBy f hf b u) = some (b, f, u) := by
  have h : 0 < signature.arity f := by rw [arity_of_colourable hf]; exact Nat.one_pos
  show (if h : 0 < signature.arity f then some (b, f, u) else none) = _
  rw [dite_eq_left h]

/-- **Reading at `Θ` is reading at the root after relocation.** -/
theorem rayLeafAt_eq {ρ : SiteRelocation}
    (hA : ∀ e ∈ leafTable Θ 0, ρ.map (.address e.1) = .address e.2) (t : Term signature) :
    rayLeaf (leafVertices (Θ.map Prod.fst) 0) (ρ.ray t) = rayLeafAt Θ t := by
  have hroot := map_snd_leafTable Θ 0
  cases t with
  | var x => rfl
  | app head args =>
    cases head with
    | plain f => rfl
    | colour b f hf =>
      have hr : ρ.ray (.app (.colour b f hf) args) =
          colouredBy (ρ.colourMap f) (ρ.colourMap_colourable hf) b (args ⟨0, by
            rw [show (Head.colour b f hf : Head signature).arity = signature.arity f from rfl,
              arity_of_colourable hf]; exact Nat.one_pos⟩) := rfl
      have hp : siteRayParts (.app (.colour b f hf) args) = some (b, f, args ⟨0, by
            rw [show (Head.colour b f hf : Head signature).arity = signature.arity f from rfl,
              arity_of_colourable hf]; exact Nat.one_pos⟩) :=
        siteRayParts_colouredBy f hf b _ ▸ rfl
      unfold rayLeaf rayLeafAt
      rw [hr, siteRayParts_colouredBy, hp]
      generalize args _ = a
      cases a with
      | app _ _ => rfl
      | var x =>
        simp only
        cases hfind : (leafTable Θ 0).find? fun e => (StableSite.address e.1).colour == f with
        | some e =>
            have hc := List.find?_some hfind
            simp only [beq_iff_eq] at hc
            have he := List.mem_of_find?_eq_some hfind
            have hu : e.2 ∈ leafVertices (Θ.map Prod.fst) 0 := by
              rw [← hroot]; exact List.mem_map_of_mem he
            have hcol : (StableSite.address e.2).colour = ρ.colourMap f := by
              rw [← hc, SiteRelocation.colourMap_colour, hA e he]
            rw [← hcol, leafOfColour_eq hu]
            rfl
        | none =>
            cases hl : leafOfColour (leafVertices (Θ.map Prod.fst) 0) (ρ.colourMap f) with
            | none => rfl
            | some u =>
                exfalso
                obtain ⟨hu, hcu⟩ := leafOfColour_spec hl
                rw [← hroot] at hu
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
                rw [← hA e he, ← SiteRelocation.colourMap_colour] at hcu
                have := List.find?_eq_none.mp hfind e he
                simp only [beq_iff_eq] at this
                exact this (ρ.colourMap_injective hcu)

end Read

/-! ## The recogniser at a placement -/

section Recognise

variable {Θ : Placement} {N : Nat} {Φ : RawConstellation signature}

/-- **A star read as a polarised link star, by a reading of rays**: `wireOf` with any reading. -/
def wireWith (rd : Term signature → Option (Bool × SequentVertex × Nat)) (s : RawStar signature) :
    Option (SequentVertex × SequentVertex) :=
  if h : s.1 = 2 then
    match rd (s.2 ⟨0, by omega⟩), rd (s.2 ⟨1, by omega⟩) with
    | some (b, u, x), some (b', u', x') =>
        if b ≠ b' ∧ x = x' then some (if b then (u, u') else (u', u)) else none
    | _, _ => none
  else none

theorem wireOf_eq_wireWith (leaves : List SequentVertex) (s : RawStar signature) :
    wireOf leaves s = wireWith (rayLeaf leaves) s := rfl

theorem wireWith_listStar_map {rd rd' : Term signature → Option (Bool × SequentVertex × Nat)}
    {f : Term signature → Term signature} (h : ∀ t, rd (f t) = rd' t) :
    ∀ l : List (Term signature), wireWith rd (listStar (l.map f)) = wireWith rd' (listStar l)
  | [a, c] => by
      unfold wireWith
      simp only [listStar, List.length_map, List.length_cons, List.length_nil]
      show (match rd (f a), rd (f c) with
        | some (b, u, x), some (b', u', x') =>
            if b ≠ b' ∧ x = x' then some (if b then (u, u') else (u', u)) else none
        | _, _ => none) = (match rd' a, rd' c with
        | some (b, u, x), some (b', u', x') =>
            if b ≠ b' ∧ x = x' then some (if b then (u, u') else (u', u)) else none
        | _, _ => none)
      rw [h a, h c]
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ :: l => by
      unfold wireWith
      simp [listStar]

/-- **The link of the star `k`, read at `Θ`**, at the root leaves. -/
def linkAtPlaced (Θ : Placement) (Φ : RawConstellation signature) (k : Nat) :
    Option (SequentVertex × SequentVertex) :=
  ((Φ k).map fun s => listStar (colouredRays s)).bind (wireWith (rayLeafAt Θ))

/-- **The recogniser at an apart placement `Θ`**, for a constellation with support below `N`: every
star below `N`, its plain rays erased, reads at `Θ` as a polarised link star, and the links, at the
root leaves, are a correct linking of the formulas of `Θ`. It checks neither that `Θ` is apart nor,
as `recognise`, the bound: its theorems take both as hypotheses. -/
def recogniseAt (Θ : Placement) (N : Nat) (Φ : RawConstellation signature) : Bool :=
  (occupied N Φ).all (fun k => (linkAtPlaced Θ Φ k).isSome) &&
    checkLinking (Θ.map Prod.fst) ((occupied N Φ).filterMap (linkAtPlaced Θ Φ))

theorem colouredRays_mapRays (ρ : SiteRelocation) (s : RawStar signature) :
    colouredRays (s.mapRays ρ.ray) = (colouredRays s).map ρ.ray := by
  unfold colouredRays RawStar.mapRays
  rw [show List.ofFn (fun k => ρ.ray (s.2 k)) = (List.ofFn s.2).map ρ.ray from
    (List.map_ofFn (f := s.2) (g := ρ.ray)).symm, List.filter_map]
  congr 1
  refine List.filter_congr fun t _ => ?_
  show (ρ.ray t).hasColour = t.hasColour
  cases h : t.hasColour
  · exact (plainTerm_iff_hasColour_eq_false _).mp
      ((plainTerm_ray_iff ρ t).mpr ((plainTerm_iff_hasColour_eq_false t).mpr h))
  · cases h' : (ρ.ray t).hasColour
    · exact absurd ((plainTerm_ray_iff ρ t).mp ((plainTerm_iff_hasColour_eq_false _).mpr h'))
        (fun hp => by rw [(plainTerm_iff_hasColour_eq_false t).mp hp] at h; cases h)
    · rfl

/-- **The recogniser at `Θ` is the root recogniser after relocation.** -/
theorem recogniseAt_eq_recognise {ρ : SiteRelocation}
    (hρ : MovesPlacement ρ Θ (rootPlacement (Θ.map Prod.fst) 0)) :
    recogniseAt Θ N Φ = recognise (Θ.map Prod.fst) N (ρ.relocate Φ) := by
  have hA := moves_leafTable hρ
  have hocc : occupied N (ρ.relocate Φ) = occupied N Φ := by
    unfold occupied
    exact List.filter_congr fun k _ => by rw [isSome_mapRays]
  have hlink : ∀ k, linkAt (Θ.map Prod.fst) (ρ.relocate Φ) k = linkAtPlaced Θ Φ k := fun k => by
    unfold linkAt linkAtPlaced
    show (((Φ k).map (RawStar.mapRays ρ.ray)).map _).bind _ = _
    cases Φ k with
    | none => rfl
    | some s =>
        simp only [Option.map_some, Option.bind_some]
        rw [colouredRays_mapRays, wireOf_eq_wireWith]
        exact wireWith_listStar_map (rayLeafAt_eq hA) _
  have hfun : linkAt (Θ.map Prod.fst) (ρ.relocate Φ) = linkAtPlaced Θ Φ := funext hlink
  unfold recogniseAt recognise allLinks readLinks
  rw [hocc, hfun]

/-- **What the recogniser at `Θ` accepts is located at `Θ`**: its plain rays, and site rays at its
leaves. -/
theorem located_of_recogniseAt (hN : Φ.SupportBelow N) (h : recogniseAt Θ N Φ = true) :
    Located (placedSites Θ) Φ := by
  intro k p x hx
  by_cases hpl : PlainTerm x
  · exact .inr hpl
  · have hk := RawConstellation.isSome_of_rayRef hx
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    have hmem : k ∈ occupied N Φ := List.mem_filter.mpr ⟨List.mem_range.mpr (hN k hk), hk⟩
    have hall := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).1 k hmem
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp hall
    unfold linkAtPlaced at hpr
    rw [hs, Option.map_some, Option.bind_some] at hpr
    -- the coloured rays of the star: `x` is one of two, each read at a leaf
    have hxc : x ∈ colouredRays s := by
      refine List.mem_filter.mpr ⟨?_, ?_⟩
      · rw [rayRef_of_some hs] at hx
        split at hx
        · exact List.mem_ofFn.mpr ⟨_, Option.some.inj hx⟩
        · cases hx
      · cases hc : x.hasColour
        · exact absurd ((plainTerm_iff_hasColour_eq_false x).mpr hc) hpl
        · rfl
    generalize colouredRays s = l at hpr hxc
    unfold wireWith at hpr
    split at hpr
    · rename_i h2
      match l, h2, hxc, hpr with
      | [a, c], _, hxc, hpr =>
          simp only [listStar] at hpr
          split at hpr
          · rename_i b u y b' u' y' ha hc
            have hread : ∀ t, t = a ∨ t = c → ∃ b u y, rayLeafAt Θ t = some (b, u, y) :=
              fun t ht => ht.elim (fun e => ⟨_, _, _, e ▸ ha⟩) (fun e => ⟨_, _, _, e ▸ hc⟩)
            obtain ⟨b₀, u₀, y₀, hr⟩ := hread x (by simpa using hxc)
            obtain ⟨e, he, rfl, -⟩ := rayLeafAt_spec hr
            exact .inl ⟨b₀, _, _, placedSites_of_leafTable he, .var y₀, rfl⟩
          · cases hpr
    · cases hpr

/-- **The recogniser decides definability up to erasing the plain rays, at every apart
placement.** -/
theorem recogniseAt_iff_definableUpToErased (hΘ : PlacedApart Θ) (hN : Φ.SupportBelow N) :
    recogniseAt Θ N Φ = true ↔ DefinableUpToErased Θ Φ := by
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := Θ) (Θ' := rootPlacement (Θ.map Prod.fst) 0)
    (map_fst_rootPlacement _ _).symm hΘ (rootPlacement_apart _ _) [] fun _ _ _ hc =>
      absurd hc List.not_mem_nil
  obtain ⟨σ, hσ, -⟩ := exists_movesPlacement (Θ := rootPlacement (Θ.map Prod.fst) 0) (Θ' := Θ)
    (map_fst_rootPlacement _ _) (rootPlacement_apart _ _) hΘ [] fun _ _ _ hc =>
      absurd hc List.not_mem_nil
  have hN' : (ρ.relocate Φ).SupportBelow N := fun k hk =>
    hN k ((isSome_mapRays _ _ k).symm.trans hk)
  rw [recogniseAt_eq_recognise hρ, recognise_iff_definableUpToErased hN']
  constructor
  · intro ⟨Φ', hd, e⟩
    have hl : Located (placedSites Θ) Φ := by
      refine located_of_recogniseAt hN ?_
      rw [recogniseAt_eq_recognise hρ, recognise_iff_definableUpToErased hN']
      exact ⟨Φ', hd, e⟩
    have h' : DefinableUpToErased Θ (σ.relocate (ρ.relocate Φ)) :=
      ⟨σ.relocate Φ', hd.relocate hσ, erasedEquivalent_relocate σ e⟩
    rwa [SiteRelocation.relocate_comp, (hρ.comp hσ).relocate_self hl] at h'
  · intro ⟨Φ', hd, e⟩
    exact ⟨ρ.relocate Φ', hd.relocate hρ, erasedEquivalent_relocate ρ e⟩

/-- **With the count, the members that pass the sign test**, at every nonempty apart placement. -/
theorem recogniseAt_iff_placed_signTest (hΘ : PlacedApart Θ) (hne : Θ ≠ [])
    (hn : 2 * (placedTensors Θ + 1) = placedLeafCount Θ)
    (hN : Φ.SupportBelow N) :
    recogniseAt Θ N Φ = true ↔
      placed Θ Φ ∧ Orthogonal (placedSites Θ) (signTest Θ) Φ :=
  (recogniseAt_iff_definableUpToErased hΘ hN).trans (definableUpToErased_iff hΘ hne hn)

end Recognise

/-! ## Examples, checked by the kernel

At `⊢ X₀, X₀^⊥` placed at the addresses `(5, [])` and `(7, [l])`: the axiom's vehicle there is
accepted, its reversal and the vehicle at the root addresses are not. -/

section Examples

example : recogniseAt [(.atom 0, (5, [])), (.negAtom 0, (7, [.left]))] 1
    (oneLinkingVehicle [((5, []), (7, [.left]))]) = true := by
  decide

example : recogniseAt [(.atom 0, (5, [])), (.negAtom 0, (7, [.left]))] 1
    (oneLinkingVehicle [((7, [.left]), (5, []))]) = false := by
  decide

example : recogniseAt [(.atom 0, (5, [])), (.negAtom 0, (7, [.left]))] 1
    (oneLinkingVehicle [((0, []), (1, []))]) = false := by
  decide

end Examples

end TranscendentalSyntax.MLL.LocalisedStellar
