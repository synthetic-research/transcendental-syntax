import TranscendentalSyntax.LocatedSoundness
import TranscendentalSyntax.MultiLeafTransport

/-!
# The multi-star transport of a derivation's vehicle, and transported membership

#58's C3 programme, the step #322's review (sections 1, 2 and 5) asks for: the transported-membership
hypothesis of #322's `cut_mem_of_transport`, derived for actual derivation-generated right
premises. A reconstruction (#58's evidence label 6), on the library's ray-injective execution,
which ES2022 Def 2.16 does not ask for, under `hMGU`, at #294's stable sites, in #292's linear base
(counting classes), up to equivalence of presentations (multiplicities included), with `Δ` empty.
`K_A` is #312's `cutWiring`, a leafwise elaboration motivated by ES2022 Def 4.17, not a proved
translation of it. No source item states these results.

**The multi-star transport** (`transport_linking`, `transport_derivation`,
`transport_derivation_relocate`). #322 proved the transport for a *one-star* premise with one ray
per leaf. Here `Q` is the vehicle of a cut-free derivation `d` of `⊢ A^⊥` placed at `(m, ε)`
(#321's `Derivation.links`): binary link stars `[+(m, π)(X), +(m, π')(X)]`, one per axiom. The side
conditions #322's review asks for are met, and proved, for such `Q`: each leaf of `A^⊥` is used
exactly once (#321's `links_ends`, `linkEnds_perm_leaves`); `Δ` is empty, so there is no context
ray; every ray is positive, at an interface site, so no two premise stars are linked; `k ≠ m`. Then
`Ex(K_A ⊎ Q) ≃ flip Q_k`, `Q_k` the vehicle of the same derivation placed at `(k, ε)`, which is
`ρ(flip Q)` for every relocation `ρ` sending each `(m, π)` to `(k, π)`.

**The proof.** The cut stars and the link stars are rearranged into one component per link
(`perm_componentPairs`): the path `cut_u — link — cut_v`, which is #322's `wired` for `n = 2`, so it
executes to `[−(k, π)(X), −(k, π')(X)]` (`component_execution`). The components are at pairwise
distinct sites, so no link joins two of them, and the execution of the union is the union of the
executions (#211's `rayInjectiveExecutionRaw_disjointUnion`, `components_execution`). Moving the
placement from `m` to `k` moves every link (`Derivation.links_map`, `links_reindex`). The binary
stars are handled as lists of signed sites (`ofPairs`), the main-library counterpart of
`LocatedDenotationalCutExamples.ofEnds`.

**Transported membership** (`LocatedBasis.transport_mem`). Over a flip-closed located basis of the
linear base that realises every atomic axiom, `Ex(K_A ⊎ Q) ∈ ⟦A⟧^⊥` at `(k, ε)`. #321's
soundness is placement-parametric, so the derivation is placed directly at `A`'s address `(k, ε)`:
`Q_k ∈ ⟦A^⊥⟧_(k, ε)` (`LocatedBasis.links_mem`), its flip stays there (#317's `interp_flipClosed`),
and `⟦A^⊥⟧_(k, ε) = ⟦A⟧_(k, ε)^⊥` (#302's `interp_dual`) (`flip_vehicle_mem_neg`). No relocation of
a compound behaviour is used, so #322's missing compound relocation naturality is not needed.

**What is not claimed.** Not `Ex(flip R) ≃ flip(Ex R)` in general: the transport is the flip of
`Q_k`, computed. Not transported membership for arbitrary members of `⟦A^⊥⟧`, nor for premises
with `Δ` rays, internal links or mixed polarities. No compound relocation naturality of
`⟦A⟧`. Not cut elimination, ES2022 Lemma 4.18, Thm 4.19 or Thm 6.12.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## Lists of binary stars at the stable sites -/

section Pairs

/-- **A signed site**: a polarity and a stable site, the ray `±ℓ(X)`. -/
abbrev SignedSite := Bool × StableSite

/-- The ray `±ℓ(X)` of a signed site. -/
abbrev signedRay (e : SignedSite) : Term signature := stableRay e.1 e.2

/-- The binary star of two signed sites. -/
abbrev pairStar (e : SignedSite × SignedSite) : RawStar signature :=
  binaryStar (signedRay e.1) (signedRay e.2)

/-- **The signed sites of a list of binary stars**, star by star. -/
def pairEnds : List (SignedSite × SignedSite) → List SignedSite
  | [] => []
  | e :: l => e.1 :: e.2 :: pairEnds l

/-- **The constellation of a list of binary stars.** -/
def ofPairs (l : List (SignedSite × SignedSite)) : RawConstellation signature :=
  RawConstellation.ofList (l.map pairStar)

theorem pairEnds_append : ∀ l l' : List (SignedSite × SignedSite),
    pairEnds (l ++ l') = pairEnds l ++ pairEnds l'
  | [], _ => rfl
  | _ :: l, l' => by simp [pairEnds, pairEnds_append l l']

theorem mem_pairEnds {l : List (SignedSite × SignedSite)} {x : SignedSite} :
    x ∈ pairEnds l ↔ ∃ e ∈ l, x = e.1 ∨ x = e.2 := by
  induction l with
  | nil => simp [pairEnds]
  | cons e l ih =>
      simp only [pairEnds, List.mem_cons, ih]
      constructor
      · rintro (h | h | ⟨e', h', h''⟩)
        · exact ⟨e, .inl rfl, .inl h⟩
        · exact ⟨e, .inl rfl, .inr h⟩
        · exact ⟨e', .inr h', h''⟩
      · rintro ⟨e', rfl | h', h''⟩
        · exact h''.elim .inl (fun h => .inr (.inl h))
        · exact .inr (.inr ⟨e', h', h''⟩)

theorem length_pairEnds : ∀ l : List (SignedSite × SignedSite), (pairEnds l).length = 2 * l.length
  | [] => rfl
  | _ :: l => by simp [pairEnds, length_pairEnds l]; omega

/-- **The ray at a reference** is the ray of the signed site at `2 i + t`. -/
theorem rayRef_ofPairs : ∀ (l : List (SignedSite × SignedSite)) (i t : Nat),
    (ofPairs l).rayRef i t = if t < 2 then ((pairEnds l)[2 * i + t]?).map signedRay else none
  | [], i, t => by
      by_cases ht : t < 2 <;>
        simp [ht, RawConstellation.rayRef, ofPairs, RawConstellation.ofList, pairEnds]
  | e :: l, 0, t => by
      by_cases ht : t < 2
      · have ht' : t = 0 ∨ t = 1 := by omega
        rcases ht' with rfl | rfl <;>
          simp [RawConstellation.rayRef, ofPairs, RawConstellation.ofList, pairEnds, binaryStar]
      · simp [ht, RawConstellation.rayRef, ofPairs, RawConstellation.ofList, binaryStar]
  | e :: l, i + 1, t => by
      have ih := rayRef_ofPairs l i t
      unfold ofPairs RawConstellation.rayRef at ih ⊢
      simp only [RawConstellation.ofList, List.map_cons, List.getElem?_cons_succ] at ih ⊢
      rw [ih]
      by_cases ht : t < 2
      · simp only [ht, ↓reduceIte, pairEnds]
        rw [show 2 * (i + 1) + t = (2 * i + t) + 1 + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_cons_succ]
      · simp [ht]

/-- **An indexed ray is the ray of a signed site of the list.** -/
theorem ray_ofPairs {l : List (SignedSite × SignedSite)} {i : Nat} (r : IndexedRay (ofPairs l) i) :
    ∃ x, (pairEnds l)[2 * i + r.index.val]? = some x ∧ r.value = signedRay x := by
  have h := r.rayRef_eq
  rw [rayRef_ofPairs] at h
  by_cases ht : r.index.val < 2
  · rw [ite_eq_left_iff.mpr fun h' => absurd ht h'] at h
    obtain ⟨x, hx, hv⟩ := Option.map_eq_some_iff.mp h
    exact ⟨x, hx, hv.symm⟩
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' ht] at h
    cases h

theorem ray_mem_ofPairs {l : List (SignedSite × SignedSite)} {i : Nat}
    (r : IndexedRay (ofPairs l) i) : ∃ x ∈ pairEnds l, r.value = signedRay x := by
  obtain ⟨x, hx, hv⟩ := ray_ofPairs r
  exact ⟨x, List.mem_of_getElem? hx, hv⟩

/-- **Two signed sites are linked exactly when they are at one site with opposite signs.** -/
theorem dual_signedRay_iff {x y : SignedSite} :
    Dual selectStable (signedRay x) (signedRay y) ↔ y = (!x.1, x.2) := by
  obtain ⟨b, ℓ⟩ := x
  obtain ⟨b', ℓ'⟩ := y
  show Dual selectStable (stableRay b ℓ) (stableRay b' ℓ') ↔ (b', ℓ') = (!b, ℓ)
  rw [dual_stableRay_iff]
  constructor
  · rintro ⟨-, -, rfl, rfl⟩
    simp
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, by simp, rfl⟩

private theorem getElem?_inj {l : List SignedSite} (h : l.Nodup) {p q : Nat} {x : SignedSite}
    (hp : l[p]? = some x) (hq : l[q]? = some x) : p = q := by
  obtain ⟨hp', -⟩ := List.getElem?_eq_some_iff.mp hp
  exact h.eq_of_getElem?_eq hp' (hp.trans hq.symm)

/-- **Distinct signed sites give at most one partner for each ray.** -/
theorem atMostOnePartner_ofPairs {l : List (SignedSite × SignedSite)} (h : (pairEnds l).Nodup) :
    (ofPairs l).AtMostOnePartner selectStable := by
  rw [RawConstellation.atMostOnePartner_iff_refs]
  intro a b c v w w' ha hb hc hw hw'
  rw [rayRef_ofPairs] at ha hb hc
  by_cases h₁ : a.2 < 2 <;> by_cases h₂ : b.2 < 2 <;> by_cases h₃ : c.2 < 2 <;>
    simp only [h₁, h₂, h₃, ↓reduceIte, reduceCtorEq] at ha hb hc
  obtain ⟨xa, hxa, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨xc, hxc, rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [dual_signedRay_iff] at hw hw'
  subst hw hw'
  have := getElem?_inj h hxb hxc
  exact Prod.ext (by omega) (by omega)

/-- **Every signed site is the site of a ray.** -/
theorem ray_of_mem_pairEnds {l : List (SignedSite × SignedSite)} {x : SignedSite}
    (h : x ∈ pairEnds l) : ∃ (j : Nat) (s : IndexedRay (ofPairs l) j), s.value = signedRay x := by
  obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem h
  have hr : (ofPairs l).rayRef (p / 2) (p % 2) = some (signedRay x) := by
    rw [rayRef_ofPairs, ite_eq_left_iff.mpr fun h' => absurd (Nat.mod_lt _ (by decide)) h',
      show 2 * (p / 2) + p % 2 = p by omega, List.getElem?_eq_getElem hp, hpx]
    rfl
  obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef hr
  exact ⟨_, s, hs⟩

theorem site_of_signedRay {ℓ : StableSite} {x : SignedSite} (h : stableLocations.At ℓ (signedRay x)) :
    ℓ = x.2 :=
  stableLocations_colourSeparated h (stableRay_at x.1 x.2) (f := x.2.colour) rfl rfl

/-- **Located at the sites of its signed sites.** -/
theorem locatedAt_ofPairs {l : List (SignedSite × SignedSite)} {L : StableSite → Prop}
    (h : ∀ x ∈ pairEnds l, L x.2) : stableLocations.LocatedAt L selectStable (ofPairs l) := by
  intro i r _
  obtain ⟨x, hx, hv⟩ := ray_mem_ofPairs r
  exact ⟨x.2, h x hx, hv ▸ stableRay_at _ _⟩

theorem objective_ofPairs (l : List (SignedSite × SignedSite)) : (ofPairs l).Objective := by
  intro i r
  obtain ⟨x, -, hv⟩ := ray_mem_ofPairs r
  rw [hv]
  exact objectiveRay_colouredBy plainTerm_X

theorem supportBelow_ofPairs (l : List (SignedSite × SignedSite)) :
    (ofPairs l).SupportBelow l.length := fun i hi => by
  have := RawConstellation.ofList_isSome_iff.mp hi
  simpa using this

private theorem stableRay_oneVariable (p : Bool) (ℓ : StableSite) :
    (stableRay p ℓ).HasVar 0 ∧ ∀ z, (stableRay p ℓ).HasVar z → z = 0 := by
  have hpos : 0 < (Head.colour p ℓ.colour ℓ.colour_colourable : Head signature).arity := by
    rw [show (Head.colour p ℓ.colour ℓ.colour_colourable : Head signature).arity =
      signature.arity ℓ.colour from rfl, arity_of_colourable ℓ.colour_colourable]
    exact Nat.one_pos
  exact ⟨⟨⟨0, hpos⟩, rfl⟩, fun _ ⟨_, h⟩ => h.symm⟩

/-- **Every ray has the one variable `X`.** -/
theorem oneVariable_ofPairs (l : List (SignedSite × SignedSite)) : (ofPairs l).OneVariable := by
  intro i r
  obtain ⟨x, -, hv⟩ := ray_mem_ofPairs r
  rw [hv]
  exact stableRay_oneVariable _ _

/-- **Every ray at a site of `C` has its partner**: its signed site's opposite is in the list. -/
theorem consumes_ofPairs {l : List (SignedSite × SignedSite)} {C : StableSite → Prop}
    (h : ∀ x ∈ pairEnds l, C x.2 → (!x.1, x.2) ∈ pairEnds l) : Consumes (ofPairs l) C := by
  intro i r _ ⟨ℓ, hℓ, hat⟩
  obtain ⟨x, hx, hv⟩ := ray_mem_ofPairs r
  rw [hv] at hat
  obtain rfl := site_of_signedRay hat
  obtain ⟨j, s, hs⟩ := ray_of_mem_pairEnds (h x hx hℓ)
  exact ⟨j, s, by rw [hv, hs]; exact dual_signedRay_iff.mpr rfl⟩

/-- **No link across two lists at disjoint sites.** -/
theorem noLinkAcross_ofPairs {l l' : List (SignedSite × SignedSite)}
    (h : ∀ x ∈ pairEnds l, ∀ y ∈ pairEnds l', x.2 ≠ y.2) :
    (ofPairs l).NoLinkAcross (ofPairs l') selectStable := by
  intro i j r s
  obtain ⟨x, hx, hv⟩ := ray_mem_ofPairs r
  obtain ⟨y, hy, hv'⟩ := ray_mem_ofPairs s
  rw [hv, hv', dual_signedRay_iff, dual_signedRay_iff]
  exact ⟨fun e => h x hx y hy (by rw [e]), fun e => h x hx y hy (by rw [e])⟩

/-- **The union of two lists is the list of their union**, up to presentation. -/
noncomputable def ofPairsAppend (l l' : List (SignedSite × SignedSite)) :
    (ofPairs (l ++ l')).PresentationEquiv ((ofPairs l).disjointUnion (ofPairs l')) := by
  unfold ofPairs
  rw [List.map_append]
  exact RawConstellation.ofListAppend _ _

/-- **One variable in each ray, through a union.** -/
theorem oneVariable_disjointUnion {X Y : RawConstellation signature}
    (hX : X.OneVariable) (hY : Y.OneVariable) : (X.disjointUnion Y).OneVariable := by
  intro k r
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact hX (r.relabel (RawConstellation.disjointUnion_of_even X Y hk).symm)
  · exact hY (r.relabel (RawConstellation.disjointUnion_of_odd X Y hk).symm)

end Pairs

/-! ## Binary stars and the flip -/

section Flip

theorem mapRays_binaryStar (f : Term signature → Term signature) (a b : Term signature) :
    RawStar.mapRays f (binaryStar a b) = binaryStar (f a) (f b) := by
  unfold RawStar.mapRays binaryStar
  congr 1
  funext i
  show f (if i.val = 0 then a else b) = if i.val = 0 then f a else f b
  split <;> rfl

/-- **Both signs of a binary star negated.** -/
def flipPair (e : SignedSite × SignedSite) : SignedSite × SignedSite :=
  ((!e.1.1, e.1.2), (!e.2.1, e.2.2))

/-- **The flip of a list of binary stars** negates both signs of each. -/
theorem flip_ofPairs (l : List (SignedSite × SignedSite)) :
    flip (ofPairs l) = ofPairs (l.map flipPair) := by
  unfold MLL.flip flipAt ofPairs
  rw [RawConstellation.mapRays_ofList, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  show RawStar.mapRays _ (binaryStar _ _) = _
  rw [mapRays_binaryStar, flipRay_stableRay_of_mem (M := fun _ => True) trivial,
    flipRay_stableRay_of_mem (M := fun _ => True) trivial]
  rfl

end Flip

/-! ## The transport of a linking through the cut wiring -/

section Linking

/-- **The link star `[+s_u(X), +s_v(X)]` as a pair.** -/
def linkPair (e : SequentVertex × SequentVertex) : SignedSite × SignedSite :=
  ((true, .address e.1), (true, .address e.2))

theorem linkingVehicle_eq_ofPairs (L : List (SequentVertex × SequentVertex)) :
    linkingVehicle L = ofPairs (L.map linkPair) := by
  unfold linkingVehicle ofPairs
  rw [List.map_map]
  rfl

theorem pairEnds_map_linkPair : ∀ L : List (SequentVertex × SequentVertex),
    pairEnds (L.map linkPair) = (linkEnds L).map fun u => (true, .address u)
  | [] => rfl
  | e :: L => by
      simp only [List.map_cons, pairEnds, linkEnds, List.flatMap_cons, List.cons_append,
        List.nil_append, List.map_cons]
      rw [pairEnds_map_linkPair L]
      rfl

/-- **The cut star of the vertex `u` of `A^⊥`**, `[−(k, π)(X), −u(X)]` for `u = (m, π)`. -/
def cutPairAt (k : Nat) (u : SequentVertex) : SignedSite × SignedSite :=
  ((false, .address (k, u.2)), (false, .address u))

/-- **`K_A` is the cut stars of `A^⊥`'s leaves at `m`.** -/
theorem cutWiring_eq_ofPairs (A : Formula) (k m : Nat) :
    cutWiring A k m = ofPairs ((A.leafRoutes.map (m, ·)).map (cutPairAt k)) := by
  unfold cutWiring ofPairs
  rw [List.map_map, List.map_map]
  rfl

/-- **The link `(u, v)` moved to the index `k`**: `((k, π), (k, π'))` for `u = (m, π)`,
`v = (m, π')`. -/
def reindexLink (k : Nat) (e : SequentVertex × SequentVertex) : SequentVertex × SequentVertex :=
  ((k, e.1.2), (k, e.2.2))

/-- **The flip of the link moved to `k`**: `[−(k, π)(X), −(k, π')(X)]`. -/
def transportPair (k : Nat) (e : SequentVertex × SequentVertex) : SignedSite × SignedSite :=
  ((false, .address (k, e.1.2)), (false, .address (k, e.2.2)))

theorem flip_linkingVehicle_reindex (k : Nat) (L : List (SequentVertex × SequentVertex)) :
    flip (linkingVehicle (L.map (reindexLink k))) = ofPairs (L.map (transportPair k)) := by
  rw [linkingVehicle_eq_ofPairs, flip_ofPairs, List.map_map, List.map_map]
  rfl

/-- **The component of a link**: its two cut stars and its link star, a path of three binary stars,
`[−(k, π), −(m, π)] + [−(k, π'), −(m, π')] + [+(m, π), +(m, π')]`. -/
def componentPairs (k : Nat) (e : SequentVertex × SequentVertex) : List (SignedSite × SignedSite) :=
  [cutPairAt k e.1, cutPairAt k e.2, linkPair e]

/-- **The cut stars and the link stars, rearranged into components.** -/
theorem perm_componentPairs (k : Nat) : ∀ L : List (SequentVertex × SequentVertex),
    ((linkEnds L).map (cutPairAt k) ++ L.map linkPair).Perm (L.flatMap (componentPairs k))
  | [] => .nil
  | e :: L => by
      simp only [linkEnds, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        componentPairs] at *
      refine .cons _ (.cons _ ?_)
      exact List.perm_middle.trans (.cons _ (perm_componentPairs k L))

/-- **The sites of the components** are the leaves `u` of the links and their counterparts
`(k, u.2)`. -/
theorem site_of_mem_componentPairs {k : Nat} : ∀ {L : List (SequentVertex × SequentVertex)}
    {y : SignedSite}, y ∈ pairEnds (L.flatMap (componentPairs k)) →
      ∃ u ∈ linkEnds L, y.2 = .address (k, u.2) ∨ y.2 = .address u
  | [], _, h => by simp [pairEnds] at h
  | e :: L, y, h => by
      rw [List.flatMap_cons, pairEnds_append] at h
      rcases List.mem_append.mp h with h | h
      · simp only [componentPairs, pairEnds, cutPairAt, linkPair, List.mem_cons,
          List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨e.1, by simp [linkEnds], .inl rfl⟩
        · exact ⟨e.1, by simp [linkEnds], .inr rfl⟩
        · exact ⟨e.2, by simp [linkEnds], .inl rfl⟩
        · exact ⟨e.2, by simp [linkEnds], .inr rfl⟩
        · exact ⟨e.1, by simp [linkEnds], .inr rfl⟩
        · exact ⟨e.2, by simp [linkEnds], .inr rfl⟩
      · obtain ⟨u, hu, hy⟩ := site_of_mem_componentPairs h
        exact ⟨u, by simp only [linkEnds, List.flatMap_cons] at hu ⊢; simp [hu], hy⟩

/-- **Two leaves at index `m` with one of these sites are equal**, for `k ≠ m`. -/
theorem vertex_eq_of_site {k m : Nat} (hkm : k ≠ m) {u u' : SequentVertex} (hu : u.1 = m)
    (hu' : u'.1 = m) {ℓ : StableSite} (h : ℓ = .address (k, u.2) ∨ ℓ = .address u)
    (h' : ℓ = .address (k, u'.2) ∨ ℓ = .address u') : u = u' := by
  rcases h with rfl | rfl <;> rcases h' with h' | h' <;> have e := StableSite.address.inj h'
  · exact Prod.ext (hu.trans hu'.symm) (Prod.mk.inj e).2
  · exact absurd ((congrArg Prod.fst e).trans hu') hkm
  · exact absurd ((congrArg Prod.fst e).symm.trans hu) hkm
  · exact e

/-- **The sites of a link's component, distinct**: `(k, π)`, `(k, π')` and `(m, π)`, `(m, π')`,
when the two leaves are distinct and `k ≠ m`. -/
theorem transportSites_component {k m : Nat} (hkm : k ≠ m) {e : SequentVertex × SequentVertex}
    (h₁ : e.1.1 = m) (h₂ : e.2.1 = m) (hne : e.1 ≠ e.2) :
    TransportSites 2
      (fun i => if i = 0 then .address (k, e.1.2) else .address (k, e.2.2))
      (fun i => if i = 0 then .address e.1 else .address e.2) := by
  have two : ∀ i : Nat, i < 2 → i = 0 ∨ i = 1 := fun i hi => by omega
  refine ⟨fun {i j} hi hj h => ?_, fun {i j} hi hj h => ?_, fun {i j} hi hj h => ?_⟩
  · rcases two i hi with rfl | rfl <;> rcases two j hj with rfl | rfl <;> simp at h ⊢
    · exact hne (Prod.ext (h₁.trans h₂.symm) h)
    · exact hne (Prod.ext (h₁.trans h₂.symm) h.symm)
  · rcases two i hi with rfl | rfl <;> rcases two j hj with rfl | rfl <;> simp at h ⊢
    · exact hne h
    · exact hne h.symm
  · rcases two i hi with rfl | rfl <;> rcases two j hj with rfl | rfl <;> simp at h <;>
      first
        | exact hkm ((congrArg Prod.fst h).trans h₁)
        | exact hkm ((congrArg Prod.fst h).trans h₂)

theorem componentPairs_eq_wired (k : Nat) (e : SequentVertex × SequentVertex) :
    ofPairs (componentPairs k e) =
      wired 2 (fun i => if i = 0 then .address (k, e.1.2) else .address (k, e.2.2))
        (fun i => if i = 0 then .address e.1 else .address e.2) := by
  have hp : premiseStar 2 (fun i => if i = 0 then StableSite.address e.1 else .address e.2) =
      pairStar (linkPair e) := by
    show (⟨2, _⟩ : RawStar signature) = ⟨2, _⟩
    congr 1
    funext i
    by_cases h : i.val = 0 <;> simp [h, linkPair]
  unfold ofPairs componentPairs wired wireStars
  rw [hp]
  rfl

theorem transportStar_eq (k : Nat) (e : SequentVertex × SequentVertex) :
    RawConstellation.ofList [transportStar 2
        (fun i => if i = 0 then StableSite.address (k, e.1.2) else .address (k, e.2.2))] =
      ofPairs [transportPair k e] := by
  unfold ofPairs
  congr 2
  show (⟨2, _⟩ : RawStar signature) = ⟨2, _⟩
  congr 1
  funext i
  by_cases h : i.val = 0 <;> simp [h, transportPair]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A link's component executes to the link flipped and moved to `k`**: #322's `wired_execution`
for `n = 2`, the cut stars of the link's two leaves and the link star. -/
theorem component_execution {k m : Nat} (hkm : k ≠ m) {e : SequentVertex × SequentVertex}
    (h₁ : e.1.1 = m) (h₂ : e.2.1 = m) (hne : e.1 ≠ e.2) :
    (rayInjectiveExecutionRaw hMGU (ofPairs (componentPairs k e)) selectStable).PresentationEquivalent
      (ofPairs [transportPair k e]) := by
  rw [componentPairs_eq_wired, ← transportStar_eq]
  exact wired_execution (transportSites_component hkm h₁ h₂ hne) hMGU

/-- **The components execute one by one**: no link joins two of them (#211's
`rayInjectiveExecutionRaw_disjointUnion`), as their sites are distinct. -/
theorem components_execution {k m : Nat} (hkm : k ≠ m) :
    ∀ (L : List (SequentVertex × SequentVertex)), (∀ u ∈ linkEnds L, u.1 = m) →
      (linkEnds L).Nodup →
      (rayInjectiveExecutionRaw hMGU (ofPairs (L.flatMap (componentPairs k)))
        selectStable).PresentationEquivalent (ofPairs (L.map (transportPair k)))
  | [], _, _ => ⟨rayInjectiveExecutionRaw_unlinked hMGU fun d => by
      have := d.left.found
      simp [ofPairs, RawConstellation.ofList] at this⟩
  | e :: L, hm, hnd => by
      have hends : linkEnds (e :: L) = e.1 :: e.2 :: linkEnds L := by simp [linkEnds]
      rw [hends] at hm hnd
      have hm₁ := hm e.1 (by simp)
      have hm₂ := hm e.2 (by simp)
      have hmL : ∀ u ∈ linkEnds L, u.1 = m := fun u hu => hm u (by simp [hu])
      obtain ⟨hn₁, hn₂⟩ := List.nodup_cons.mp hnd
      obtain ⟨hn₂, hnL⟩ := List.nodup_cons.mp hn₂
      have hne : e.1 ≠ e.2 := fun h => hn₁ (by simp [h])
      have hno : (ofPairs (componentPairs k e)).NoLinkAcross
          (ofPairs (L.flatMap (componentPairs k))) selectStable := by
        refine noLinkAcross_ofPairs fun x hx y hy hxy => ?_
        obtain ⟨u, hu, hxu⟩ := site_of_mem_componentPairs (L := [e])
          (by rwa [List.flatMap_cons, List.flatMap_nil, List.append_nil])
        obtain ⟨u', hu', hyu⟩ := site_of_mem_componentPairs hy
        have hu₁ : u = e.1 ∨ u = e.2 := by simpa [linkEnds] using hu
        have hum : u.1 = m := hu₁.elim (· ▸ hm₁) (· ▸ hm₂)
        have := vertex_eq_of_site hkm hum (hmL u' hu') (hxy ▸ hxu) hyu
        subst this
        rcases hu₁ with rfl | rfl
        · exact hn₁ (List.mem_cons_of_mem _ hu')
        · exact hn₂ hu'
      rw [List.flatMap_cons]
      obtain ⟨e₁⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
        (ofPairsAppend (componentPairs k e) (L.flatMap (componentPairs k)))
      obtain ⟨c⟩ := component_execution hMGU hkm hm₁ hm₂ hne
      obtain ⟨ih⟩ := components_execution hkm L hmL hnL
      exact ⟨e₁.trans ((rayInjectiveExecutionRaw_disjointUnion hMGU hno).trans
        ((c.disjointUnion ih).trans (ofPairsAppend [transportPair k e] _).symm))⟩

/-- **The transport of a linking**, the core of the multi-star transport: for a list `L` of links
whose ends are exactly the leaves of `A^⊥` at the index `m`, each once
(`linkEnds L ~ [(m, π₀), …, (m, πₙ₋₁)]`), and `k ≠ m`,
`Ex(K_A ⊎ linkingVehicle L) ≃ flip (linkingVehicle L')`, `L'` the links moved to `k`. Each link
`(u, v)` is one component, the path `cut_u — link — cut_v`, whose free rays are the two cut stars'
rays at `A`: `[−(k, π)(X), −(k, π')(X)]`. -/
theorem transport_linking (A : Formula) {k m : Nat} (hkm : k ≠ m)
    (L : List (SequentVertex × SequentVertex))
    (hL : (linkEnds L).Perm (A.leafRoutes.map (m, ·))) :
    (rayInjectiveExecutionRaw hMGU ((cutWiring A k m).disjointUnion (linkingVehicle L))
      selectStable).PresentationEquivalent (flip (linkingVehicle (L.map (reindexLink k)))) := by
  have hm : ∀ u ∈ linkEnds L, u.1 = m := fun u hu => by
    obtain ⟨π, -, rfl⟩ := List.mem_map.mp (hL.subset hu)
    rfl
  have hnd : (linkEnds L).Nodup := hL.nodup_iff.mpr
    (List.Pairwise.map _ (fun _ _ hne e => hne (Prod.mk.inj e).2) (Formula.leafRoutes_nodup A))
  rw [cutWiring_eq_ofPairs, linkingVehicle_eq_ofPairs, flip_linkingVehicle_reindex]
  have hp : (((A.leafRoutes.map (m, ·)).map (cutPairAt k) ++ L.map linkPair).map pairStar).Perm
      ((L.flatMap (componentPairs k)).map pairStar) :=
    ((List.Perm.append_right _ (hL.symm.map _)).trans (perm_componentPairs k L)).map _
  obtain ⟨ep⟩ := RawConstellation.ofList_perm hp
  obtain ⟨e₁⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    ((ofPairsAppend _ _).symm.trans ep)
  obtain ⟨e₂⟩ := components_execution hMGU hkm L hm hnd
  exact ⟨e₁.trans e₂⟩

end Linking

/-! ## Derivation-generated premises -/

section Derivations

/-- **#315's leaf routes are `LocatedComposition`'s.** -/
theorem routes_eq_leafRoutes : ∀ A : Formula, routes A = A.leafRoutes
  | .atom _ | .negAtom _ => rfl
  | .tensor a b | .par a b => by
      simp only [routes, Formula.leafRoutes, routes_eq_leafRoutes a, routes_eq_leafRoutes b]

/-- **The links are natural in the addresses**: moving every address of a placement by a map `f`
that commutes with `child` moves every link by `f`. -/
theorem Derivation.links_map (f : SequentVertex → SequentVertex)
    (hf : ∀ w b, f (child w b) = child (f w) b) :
    ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
      d.links (Θ.map fun c => (c.1, f c.2)) = (d.links Θ).map fun e => (f e.1, f e.2)
  | _, .ax _, Θ => by
      match Θ with
      | [] => rfl
      | [_] => rfl
      | [(_, _), (_, _)] => rfl
      | _ :: _ :: _ :: _ => rfl
  | _, .par (A := A) (B := B) d, Θ => by
      match Θ with
      | [] => rfl
      | (C, w) :: Θ =>
          show d.links ((A, child (f w) .left) :: (B, child (f w) .right) :: _) = _
          rw [← hf, ← hf]
          exact Derivation.links_map f hf d ((A, child w .left) :: (B, child w .right) :: Θ)
  | _, .tensor (A := A) (B := B) (Γ := Γ) d₁ d₂, Θ => by
      match Θ with
      | [] => rfl
      | (C, w) :: Θ =>
          show d₁.links ((A, child (f w) .left) :: (Θ.map _).take Γ.length) ++
            d₂.links ((B, child (f w) .right) :: (Θ.map _).drop Γ.length) = _
          rw [← hf, ← hf, ← List.map_take, ← List.map_drop]
          rw [show (A, f (child w .left)) :: (Θ.take Γ.length).map (fun c => (c.1, f c.2)) =
            ((A, child w .left) :: Θ.take Γ.length).map (fun c => (c.1, f c.2)) from rfl,
            show (B, f (child w .right)) :: (Θ.drop Γ.length).map (fun c => (c.1, f c.2)) =
            ((B, child w .right) :: Θ.drop Γ.length).map (fun c => (c.1, f c.2)) from rfl,
            Derivation.links_map f hf d₁, Derivation.links_map f hf d₂, ← List.map_append]
          rfl
  | _, .mix (Γ := Γ) d₁ d₂, Θ => by
      show d₁.links ((Θ.map _).take Γ.length) ++ d₂.links ((Θ.map _).drop Γ.length) = _
      rw [← List.map_take, ← List.map_drop, Derivation.links_map f hf d₁,
        Derivation.links_map f hf d₂, ← List.map_append]
      rfl
  | _, .exch Γ d, Θ => by
      show d.links (swapAt Γ.length (Θ.map _)) = _
      rw [← map_swapAt, Derivation.links_map f hf d]
      rfl

/-- **A derivation of `⊢ A^⊥` placed at `(m, ε)` links the leaves of `A^⊥` at `m`**, each once. -/
theorem linkEnds_perm_leaves {A : Formula} (d : Derivation [A.dual]) (m : Nat) :
    (linkEnds (d.links [(A.dual, (m, []))])).Perm (A.leafRoutes.map (m, ·)) := by
  have h := links_ends d [(A.dual, (m, []))] rfl
  simpa [placedLeaves, routes_eq_leafRoutes, Formula.leafRoutes_dual] using h

/-- **The links of `⊢ A^⊥` placed at `(k, ε)` are those placed at `(m, ε)`, moved to `k`.** -/
theorem links_reindex {A : Formula} (d : Derivation [A.dual]) (k m : Nat) :
    d.links [(A.dual, (k, []))] = (d.links [(A.dual, (m, []))]).map (reindexLink k) :=
  Derivation.links_map (fun u => (k, u.2)) (fun _ _ => rfl) d [(A.dual, (m, []))]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The multi-star transport, for a derivation-generated premise, `Δ` empty.** For a cut-free
derivation `d` of `⊢ A^⊥`, `Q` its links' vehicle placed at `(m, ε)` (binary link stars, one per
axiom, every leaf of `A^⊥` used once, no context ray) and `k ≠ m`:
`Ex(K_A ⊎ Q) ≃ flip Q_k`, `Q_k` the vehicle of the same derivation placed at `(k, ε)`. -/
theorem transport_derivation (A : Formula) {k m : Nat} (hkm : k ≠ m) (d : Derivation [A.dual]) :
    (rayInjectiveExecutionRaw hMGU
      ((cutWiring A k m).disjointUnion (linkingVehicle (d.links [(A.dual, (m, []))])))
      selectStable).PresentationEquivalent
      (flip (linkingVehicle (d.links [(A.dual, (k, []))]))) := by
  rw [links_reindex d k m]
  exact transport_linking hMGU A hkm _ (linkEnds_perm_leaves d m)

/-- **Moving the flipped linking from `m` to `k` by a relocation** that sends each leaf `(m, π)`
of `A^⊥` to `(k, π)` gives the flip of the linking moved to `k`. -/
theorem relocate_flip_linking (A : Formula) {k m : Nat} (ρ : SiteRelocation)
    (hρ : ∀ π ∈ A.leafRoutes, ρ.map (.address (m, π)) = .address (k, π))
    (L : List (SequentVertex × SequentVertex))
    (hL : (linkEnds L).Perm (A.leafRoutes.map (m, ·))) :
    ρ.relocate (flip (linkingVehicle L)) = flip (linkingVehicle (L.map (reindexLink k))) := by
  have hv : ∀ u ∈ linkEnds L, ρ.map (.address u) = .address (k, u.2) := fun u hu => by
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp (hL.subset hu)
    exact hρ π hπ
  rw [linkingVehicle_eq_ofPairs, flip_ofPairs, flip_linkingVehicle_reindex]
  unfold ofPairs SiteRelocation.relocate
  rw [RawConstellation.mapRays_ofList, List.map_map, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  show RawStar.mapRays _ (binaryStar _ _) = _
  rw [mapRays_binaryStar, SiteRelocation.ray_stableRay, SiteRelocation.ray_stableRay]
  show binaryStar (stableRay false (ρ.map (.address e.1))) (stableRay false (ρ.map (.address e.2))) = _
  rw [hv e.1 (by simp only [linkEnds, List.mem_flatMap]; exact ⟨e, he, by simp⟩),
    hv e.2 (by simp only [linkEnds, List.mem_flatMap]; exact ⟨e, he, by simp⟩)]
  rfl

/-- **The same, as `ρ(flip Q)`** (#322's `transport_leafPremise_flip` for a derivation's
multi-star vehicle): `Ex(K_A ⊎ Q) ≃ ρ(flip Q)` for every relocation `ρ` sending each leaf `(m, π)`
of `A^⊥` to `(k, π)`. -/
theorem transport_derivation_relocate (A : Formula) {k m : Nat} (hkm : k ≠ m)
    (d : Derivation [A.dual]) (ρ : SiteRelocation)
    (hρ : ∀ π ∈ A.leafRoutes, ρ.map (.address (m, π)) = .address (k, π)) :
    (rayInjectiveExecutionRaw hMGU
      ((cutWiring A k m).disjointUnion (linkingVehicle (d.links [(A.dual, (m, []))])))
      selectStable).PresentationEquivalent
      (ρ.relocate (flip (linkingVehicle (d.links [(A.dual, (m, []))])))) := by
  rw [relocate_flip_linking A ρ hρ _ (linkEnds_perm_leaves d m), ← links_reindex d k m]
  exact transport_derivation hMGU A hkm d

end Derivations

/-! ## Transported membership -/

section Membership

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

namespace LocatedBasis

variable {Ω : LocatedBasis linearBase}

/-- **A formula placed alone is its interpretation.** -/
theorem placed_singleton (Ω : LocatedBasis linearBase) (C : Formula) (w : SequentVertex)
    (h : PlacedApart [(C, w)]) : Ω.placed [(C, w)] h = Ω.interp C w :=
  IndexedBehaviour.par_one baseUniverse_linearBase _

/-- **The flipped vehicle of a derivation of `⊢ A^⊥` placed at `w` lies in `⟦A⟧^⊥` at `w`**, over a
flip-closed located basis of the linear base that realises every atomic axiom: #321's
placement-parametric soundness puts the vehicle in `⟦A^⊥⟧_w`, flip-closure keeps its flip there
(#317's `interp_flipClosed`), and `⟦A^⊥⟧_w = ⟦A⟧_w^⊥` (#302's `interp_dual`). No relocation of a
compound behaviour is used. -/
theorem flip_vehicle_mem_neg (hflip : Ω.FlipClosed)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {A : Formula}
    (d : Derivation [A.dual]) (w : SequentVertex) :
    (Ω.interp A w).neg.carrier (flip (linkingVehicle (d.links [(A.dual, w)]))) := by
  have h : PlacedApart [(A.dual, w)] := List.pairwise_singleton _ _
  have hm := Ω.links_mem (fun i => (Ω.axiomVehicle_mem_iff i).mp (hax i)) d [(A.dual, w)] rfl h
  rw [placed_singleton] at hm
  rw [← Ω.interp_dual baseUniverse_linearBase A w]
  exact interp_flipClosed hflip A.dual w _ hm

/-- **Transported membership for derivation-generated premises, `Δ` empty** (the hypothesis
`Ex(R) ∈ A^⊥` of #322's `cut_mem_of_transport`, derived): for a cut-free derivation `d` of
`⊢ A^⊥`, `Q` its vehicle placed at `(m, ε)` and `k ≠ m`, `Ex(K_A ⊎ Q) ∈ ⟦A⟧^⊥` at `(k, ε)`, over a
flip-closed located basis of the linear base that realises every atomic axiom. By the
multi-star transport `Ex(K_A ⊎ Q) ≃ flip Q_k` (`transport_derivation`) and
`flip_vehicle_mem_neg` at `(k, ε)`. -/
theorem transport_mem (hflip : Ω.FlipClosed)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) (A : Formula) {k m : Nat}
    (hkm : k ≠ m) (d : Derivation [A.dual]) :
    (Ω.interp A (k, [])).neg.carrier (rayInjectiveExecutionRaw hMGU
      ((cutWiring A k m).disjointUnion (linkingVehicle (d.links [(A.dual, (m, []))])))
      selectStable) := by
  obtain ⟨e⟩ := transport_derivation hMGU A hkm d
  exact IndexedBehaviour.carrier_of_presentationEquiv baseUniverse_linearBase _ e.symm
    (flip_vehicle_mem_neg hflip hax d (k, []))

end LocatedBasis

end Membership

end TranscendentalSyntax.MLL
