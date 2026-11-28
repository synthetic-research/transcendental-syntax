import Experiments.LocalisedStellar.MemberCount

/-!
# The localised stellar model: the links of the union of a member, the cut's wiring and a duplicator

The facts that the proof of Theorem N2 (`LocalisedStellar.UniformDuplicator`) uses about the union
that the wired cut executes, `U_x = compose x K d`: an admissible member `x` of `⊢ A` at the address
`w`, the wiring `K = wiring A w w'` of the cut of `A` (`LocalisedStellar.WiredCut`), and a
constellation `d` located at the sites of `A^⊥` at `w'` and of a placement `Δ`, with `(A, w)`,
`(A, w')` and `Δ` apart. In the localised stellar model ((V0) in #58, C3), in its regime R00. Like
the rest of the model, this is an experimental alternative in the blueprint's sense (role X), not
ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, each with its
exact hypotheses. The leaf at the route `π` of a formula at `w` is the site `routeSite w π`, the
address `(w.1, w.2 ++ π)`; `isNegativeRoute A π` says that its literal is negative, and the members'
sign there is `!isNegativeRoute A π`.
- **The layout of `compose x K d`** (the main library's `(x ⊎ K) ⊎ d`, by `disjointUnion`): the star
  `i` of `x` at `composeMemberIndex i = 4i`, the star `k` of `K` at `composeWiringIndex k = 4k + 2`,
  the star `m` of `d` at `composeDuplicatorIndex m = 2m + 1` (`compose_iA`, `compose_iK`,
  `compose_iD`, and `rayRef_iA`, `rayRef_iK`, `rayRef_iD` for the rays), and every index is one of
  the three (`index_cases`).
- **The wiring, ray by ray.** `cutWirePairs_eq`: the wires of the cut of `A` are, along its leaf
  routes `π`, the pairs
  `((isNegativeRoute A π, routeSite w π), (!isNegativeRoute A π, routeSite w' π))`. `wiring_rayRef`:
  a ray `v` of `wiring A w w'` at `(k, p)` is at a leaf route `π`, the `k`-th, and is
  `siteRay (isNegativeRoute A π) (routeSite w π) X` (`p = 0`, the side of `w`: the members' sign
  reversed) or `siteRay (!isNegativeRoute A π) (routeSite w' π) X` (`p = 1`, the side of `w'`), with
  the payload the variable `X`. Through `pairEnds_getElem?_two_mul_add`: the entry `2k + p` of
  `pairEnds l`, for `p < 2`, is an end of the `k`-th pair.
- **The sites** (`sites_apart`): under `hap : PlacedApart ((A, w) :: (A, w') :: Δ)`, the sites of
  `A` at `w`, of `A` at `w'` and of `Δ` are pairwise apart; `leafAt_inj`: `routeSite w` is
  injective; `formulaSites_leafAt`: `routeSite w π` is a site of `C` at `w` for every leaf route `π`
  of `C`.
- **The rays of an admissible member**, for `hx : IsAdmissibleArrow [(A, w)] x`: each ray is plain
  or the site ray of the members' sign at a leaf, with a plain payload (`member_ray`); every leaf
  has one (`member_covers`); and two at one leaf are at one position (`member_ray_unique`).
- **The partners of a ray of `x`.** `member_partner`: under `hap`,
  `hd : Located (placedSites ((A.dual, w') :: Δ)) d` and `hx`, a ray `u` of `x`
  (`hu : x.rayRef i p = some u`) dual, for `selectStable`, to a ray `v` of `U_x` at `(j, q)` is the
  site ray of the members' sign at a leaf `π`, with a plain payload, and `v` is the wire's ray at
  that leaf on the side of `w` (`j = composeWiringIndex k`, `q = 0`). `member_dual_wire`: that
  wire's ray is dual to every ray of the members' sign at its leaf with a plain payload
  (`ht : PlainTerm t`).

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states its
contract in full, in the regime R00: intrinsic polarity, the one-class pole, H3 and static
saturation, under the hypotheses H1–H4. Admissible members are the model's
(`LocalisedStellar.Admissibility`), the wiring and the union those of the model's wired cut, as N2
has them in agent N's formulation (issuecomment-7223562759); duality is the library's, for
`selectStable`. These statements are about constellations and their rays only: no execution, so no
`hMGU`.

**What is not claimed.**
- Anything about the partners of the rays of `d`, or of the wiring: those need a hypothesis on `d`
  (N2's special form proves them, `LocalisedStellar.UniformDuplicator`).
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification.
- A result of the sources: these are tools of #58's research for N2.

**The public surface.** All 22 declarations are public, as the promotion's map keeps them:
`composeMemberIndex`, `composeWiringIndex`, `composeDuplicatorIndex`, `compose_iA`, `compose_iK`,
`compose_iD`, `rayRef_iA`, `rayRef_iK`, `rayRef_iD`, `index_cases`, `routeSite`, `cutWirePairs_eq`,
`pairEnds_getElem?_two_mul_add`, `wiring_rayRef`, `leafAt_inj`, `formulaSites_leafAt`,
`sites_apart`, `member_ray`, `member_covers`, `member_ray_unique`, `member_dual_wire` and
`member_partner`. The lemma names keep the probe's `iA`, `iK`, `iD` and `leafAt`, whose definitions
the map renamed. No declaration of the module is private.

**Its place.** An experimental alternative (role X), in `Experiments`, as the rest of the model,
beside N2, its only use, as the promotion's map places it.

**The records** (#58). Agent N stated and proved Theorem N2 by hand (issuecomment-7223562759); agent
L3 proved it in Lean, with these facts (issuecomment-7228250117). Review 32
(issuecomment-7235747978) decided to promote the R00 results; agent PP's package
(issuecomment-7236523004), review 33 (issuecomment-7236752909) and PP's addendum
(issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** 22 of the 23 declarations of the probe
`Probe/DuplicatorLinks.lean` of branch `research/c3-r00-obstructions` at 3af604e (blob bada515,
unchanged since its one commit, 94010e6), with their statements and proofs unchanged but for the
names: the probes' namespace `MLL.R00Obstructions` is the model's, `MLL.LocalisedStellar`; `iA`,
`iK` and `iD` are `composeMemberIndex`, `composeWiringIndex` and `composeDuplicatorIndex`; `leafAt`
is `routeSite`; and `pairEnds_getElem?` is `pairEnds_getElem?_two_mul_add` (a later PR of the
package, E6, has another `pairEnds_getElem?`, which the map names `pairEnds_getElem?_of_getElem?`).
The 23rd, `exists_wiring_ray`, is not promoted: an unused helper of the proof (the map). The three
indices get a docstring each, and the two statements that the renames pushed past 100 characters are
re-wrapped. The module header is new.

**Imports.** `LocalisedStellar.MemberCount`, which owns at most one ray per site for members
(`placed_atMostOneRayPerSite`). Every other module that owns a declaration the proofs use is in its
import closure: in the model, `WiredCut` (`wiring`), `CutWirings` (`cutWirePairs`), `Admissibility`,
`CutArrows`, `ExternalCoverage` (the leaf routes and their signs), `FrozenWires`, `StarPartitions`,
`Interpretation` and `Core`; in the main library, `LocatedComposition` (`compose`),
`DerivationTransport` (`pairEnds`, `ofPairs`), `ConstellationUnion`, and the placements, sites,
signs, formulas and terms below them.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The layout of the union -/

section Layout

/-- **The index of the star `i` of `x` in `compose x K d`**: `4i`. -/
abbrev composeMemberIndex (i : Nat) : Nat := 2 * (2 * i)

/-- **The index of the star `k` of `K` in `compose x K d`**: `4k + 2`. -/
abbrev composeWiringIndex (k : Nat) : Nat := 2 * (2 * k + 1)

/-- **The index of the star `m` of `d` in `compose x K d`**: `2m + 1`. -/
abbrev composeDuplicatorIndex (m : Nat) : Nat := 2 * m + 1

variable (x K d : RawConstellation signature)

theorem compose_iA (i : Nat) : compose x K d (composeMemberIndex i) = x i := by
  unfold compose
  rw [RawConstellation.disjointUnion_even, RawConstellation.disjointUnion_even]

theorem compose_iK (k : Nat) : compose x K d (composeWiringIndex k) = K k := by
  unfold compose
  rw [RawConstellation.disjointUnion_even, RawConstellation.disjointUnion_odd]

theorem compose_iD (m : Nat) : compose x K d (composeDuplicatorIndex m) = d m := by
  unfold compose
  rw [RawConstellation.disjointUnion_odd]

theorem rayRef_iA (i p : Nat) : (compose x K d).rayRef (composeMemberIndex i) p = x.rayRef i p := by
  unfold RawConstellation.rayRef
  rw [compose_iA]

theorem rayRef_iK (k p : Nat) : (compose x K d).rayRef (composeWiringIndex k) p = K.rayRef k p := by
  unfold RawConstellation.rayRef
  rw [compose_iK]

theorem rayRef_iD (m p : Nat) :
    (compose x K d).rayRef (composeDuplicatorIndex m) p = d.rayRef m p := by
  unfold RawConstellation.rayRef
  rw [compose_iD]

theorem index_cases (j : Nat) :
    (∃ i, j = composeMemberIndex i) ∨ (∃ k, j = composeWiringIndex k) ∨
      (∃ m, j = composeDuplicatorIndex m) := by
  by_cases h₁ : j % 2 = 0
  · by_cases h₂ : (j / 2) % 2 = 0
    · exact .inl ⟨j / 4, by show j = 2 * (2 * (j / 4)); omega⟩
    · exact .inr (.inl ⟨j / 4, by show j = 2 * (2 * (j / 4) + 1); omega⟩)
  · exact .inr (.inr ⟨j / 2, by show j = 2 * (j / 2) + 1; omega⟩)

end Layout

/-! ## The wiring, ray by ray -/

section Wiring

/-- **The address of the leaf at route `π` of a formula at `w`.** -/
abbrev routeSite (w : SequentVertex) (π : List Branch) : StableSite := .address (w.1, w.2 ++ π)

/-- **The wires of the cut of `A`, along its leaf routes.** -/
theorem cutWirePairs_eq : ∀ (A : Formula) (w w' : SequentVertex),
    cutWirePairs A w w' = A.leafRoutes.map fun π =>
      ((isNegativeRoute A π, routeSite w π), (!isNegativeRoute A π, routeSite w' π))
  | .atom _, w, w' => by simp [cutWirePairs, Formula.leafRoutes, isNegativeRoute, routeSite]
  | .negAtom _, w, w' => by simp [cutWirePairs, Formula.leafRoutes, isNegativeRoute, routeSite]
  | .tensor a b, w, w' => by
      rw [cutWirePairs, cutWirePairs_eq a, cutWirePairs_eq b]
      simp only [Formula.leafRoutes, List.map_append, List.map_map, Function.comp_def,
        isNegativeRoute, routeSite, child, List.append_assoc, List.singleton_append]
  | .par a b, w, w' => by
      rw [cutWirePairs, cutWirePairs_eq a, cutWirePairs_eq b]
      simp only [Formula.leafRoutes, List.map_append, List.map_map, Function.comp_def,
        isNegativeRoute, routeSite, child, List.append_assoc, List.singleton_append]

theorem pairEnds_getElem?_two_mul_add : ∀ (l : List (SignedSite × SignedSite)) (k p : Nat), p < 2 →
    (pairEnds l)[2 * k + p]? = l[k]?.map fun e => if p = 0 then e.1 else e.2
  | [], _, _, _ => by simp [pairEnds]
  | e :: l, 0, p, hp => by
      have : p = 0 ∨ p = 1 := by omega
      rcases this with rfl | rfl <;> simp [pairEnds]
  | e :: l, k + 1, p, hp => by
      have ih := pairEnds_getElem?_two_mul_add l k p hp
      simp only [pairEnds, List.getElem?_cons_succ]
      rw [show 2 * (k + 1) + p = (2 * k + p) + 1 + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_cons_succ, ih]

variable {A : Formula} {w w' : SequentVertex}

/-- **The rays of the wiring**: at the leaf `π` on the side of `w`, the sign of `π` in `A`
reversed; on the side of `w'`, the sign of `π` in `A`; the payload `X`. -/
theorem wiring_rayRef {k p : Nat} {v : Term signature} (h : (wiring A w w').rayRef k p = some v) :
    ∃ π ∈ A.leafRoutes, (A.leafRoutes)[k]? = some π ∧
      ((p = 0 ∧ v = siteRay (isNegativeRoute A π) (routeSite w π) X) ∨
        (p = 1 ∧ v = siteRay (!isNegativeRoute A π) (routeSite w' π) X)) := by
  unfold wiring at h
  rw [rayRef_ofPairs, cutWirePairs_eq] at h
  split at h
  · next hp =>
      rw [pairEnds_getElem?_two_mul_add _ k p hp, List.getElem?_map] at h
      cases hπ : (A.leafRoutes)[k]? with
      | none => rw [hπ] at h; cases h
      | some π =>
          rw [hπ] at h
          refine ⟨π, List.mem_of_getElem? hπ, rfl, ?_⟩
          have : p = 0 ∨ p = 1 := by omega
          rcases this with rfl | rfl
          · refine .inl ⟨rfl, ?_⟩
            simp only [Option.map_some, ↓reduceIte, Option.some.injEq] at h
            rw [← h]; rfl
          · refine .inr ⟨rfl, ?_⟩
            simp only [Option.map_some, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at h
            rw [← h]; rfl
  · cases h

end Wiring

/-! ## Sites -/

section Sites

variable {A : Formula} {w w' : SequentVertex} {Δ : Placement}

theorem leafAt_inj {w : SequentVertex} {π π' : List Branch} (h : routeSite w π = routeSite w π') :
    π = π' := by
  have h' := StableSite.address.inj h
  simp only [Prod.mk.injEq] at h'
  exact List.append_cancel_left h'.2

theorem formulaSites_leafAt {C : Formula} {w : SequentVertex} {π : List Branch}
    (h : π ∈ C.leafRoutes) : formulaSites C w (routeSite w π) :=
  (formulaSites_iff_route C w).mpr ⟨π, h, rfl⟩

/-- **The three sets of sites are apart.** -/
theorem sites_apart (hap : PlacedApart ((A, w) :: (A, w') :: Δ)) :
    (∀ ℓ, formulaSites A w ℓ → ¬ formulaSites A w' ℓ) ∧
      (∀ ℓ, formulaSites A w ℓ → ¬ placedSites Δ ℓ) ∧
      (∀ ℓ, formulaSites A w' ℓ → ¬ placedSites Δ ℓ) := by
  have h₁ := hap.head
  have h₂ := hap.tail.head
  refine ⟨fun ℓ hℓ hℓ' => ?_, fun ℓ hℓ ⟨c, hc, hc'⟩ => ?_, fun ℓ hℓ ⟨c, hc, hc'⟩ => ?_⟩
  · exact h₁ (A, w') List.mem_cons_self ℓ (formulaSites_below A w hℓ) (formulaSites_below A w' hℓ')
  · exact h₁ c (List.mem_cons_of_mem _ hc) ℓ (formulaSites_below A w hℓ)
      (formulaSites_below c.1 c.2 hc')
  · exact h₂ c hc ℓ (formulaSites_below A w' hℓ) (formulaSites_below c.1 c.2 hc')

end Sites

/-! ## The rays of an admissible member -/

section Members

variable {A : Formula} {w : SequentVertex} {x : RawConstellation signature}

/-- **A ray of an admissible member** is plain, or the site ray of the members' sign at a leaf,
with a plain payload. -/
theorem member_ray (hx : IsAdmissibleArrow [(A, w)] x) {i p : Nat} {v : Term signature}
    (h : x.rayRef i p = some v) :
    PlainTerm v ∨ ∃ π ∈ A.leafRoutes, ∃ t, PlainTerm t ∧
      v = siteRay (!isNegativeRoute A π) (routeSite w π) t := by
  have hl : Located (placedSites [(A, w)]) x := hx.arrow.mem.1.2
  rcases hl i p v h with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
  · rw [placedSites_cons] at hℓ
    rcases hℓ with hℓ | ⟨c, hc, -⟩
    · obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route A w).mp hℓ
      refine .inr ⟨π, hπ, t, ht, ?_⟩
      have hs : ¬ HasSiteRay x (isNegativeRoute A π) (routeSite w π) :=
        (hx.admissible (A, w) List.mem_cons_self).rightSigns π hπ
      have key : b = !isNegativeRoute A π := Classical.byContradiction fun hne => by
        have e : b = isNegativeRoute A π := by
          cases b <;> cases hn : isNegativeRoute A π <;> simp_all
        exact hs ⟨i, p, t, by rw [← e]; exact h⟩
      rw [key]
    · cases hc
  · exact .inl hp

/-- **An admissible member has a ray of the members' sign at every leaf.** -/
theorem member_covers (hx : IsAdmissibleArrow [(A, w)] x) {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    ∃ i p t, x.rayRef i p = some (siteRay (!isNegativeRoute A π) (routeSite w π) t) :=
  ((hx.admissible (A, w) List.mem_cons_self).complete π hπ).2

/-- **At most one ray of the members' sign at each leaf.** -/
theorem member_ray_unique (hx : IsAdmissibleArrow [(A, w)] x) {π : List Branch}
    (hπ : π ∈ A.leafRoutes) {i p i' p' : Nat} {t t' : Term signature}
    (h : x.rayRef i p = some (siteRay (!isNegativeRoute A π) (routeSite w π) t))
    (h' : x.rayRef i' p' = some (siteRay (!isNegativeRoute A π) (routeSite w π) t')) :
    (i, p) = (i', p') := by
  have hu := placed_atMostOneRayPerSite (List.pairwise_singleton _ _) hx.arrow.mem
  have hs : placedSign [(A, w)] (routeSite w π) = !isNegativeRoute A π := by
    show (leafSign A w (routeSite w π) && true) = _
    rw [Bool.and_true, leafSign_route A w hπ]
  rw [← hs] at h h'
  exact hu.eq h h'

end Members

/-! ## The partners of a ray of `x` -/

section Partners

variable {A : Formula} {w w' : SequentVertex} {Δ : Placement} {x d : RawConstellation signature}

/-- **A wire and the member's ray at its leaf are linked**: the wire's payload is a variable. -/
theorem member_dual_wire {π : List Branch} {t : Term signature} (ht : PlainTerm t) :
    Dual selectStable (siteRay (!isNegativeRoute A π) (routeSite w π) t)
      (siteRay (isNegativeRoute A π) (routeSite w π) X) :=
  (dual_siteRay_iff ht (PlainTerm.var 0)).mpr
    ⟨rfl, rfl, fun y => Term.var y, fun _ => t, Term.subst_var t⟩

/-- **The only partner of a ray of `x` is the wire at its leaf, on the side of `w`.** -/
theorem member_partner (hap : PlacedApart ((A, w) :: (A, w') :: Δ))
    (hd : Located (placedSites ((A.dual, w') :: Δ)) d) (hx : IsAdmissibleArrow [(A, w)] x)
    {i p j q : Nat} {u v : Term signature} (hu : x.rayRef i p = some u)
    (hv : (compose x (wiring A w w') d).rayRef j q = some v) (h : Dual selectStable u v) :
    ∃ π ∈ A.leafRoutes, ∃ k t, j = composeWiringIndex k ∧ q = 0 ∧ PlainTerm t ∧
      u = siteRay (!isNegativeRoute A π) (routeSite w π) t ∧
      v = siteRay (isNegativeRoute A π) (routeSite w π) X := by
  obtain ⟨hww', hwΔ, -⟩ := sites_apart hap
  rcases member_ray hx hu with hp | ⟨π, hπ, t, ht, rfl⟩
  · exact absurd h (not_dual_plain_left hp)
  rcases index_cases j with ⟨i', rfl⟩ | ⟨k, rfl⟩ | ⟨m, rfl⟩
  · rw [rayRef_iA] at hv
    rcases member_ray hx hv with hp | ⟨π', hπ', t', ht', rfl⟩
    · exact absurd h (not_dual_plain_right hp)
    obtain ⟨hb, hℓ, -⟩ := (dual_siteRay_iff ht ht').mp h
    rw [leafAt_inj hℓ] at hb
    cases hn : isNegativeRoute A π' <;> rw [hn] at hb <;> cases hb
  · rw [rayRef_iK] at hv
    obtain ⟨π', hπ', -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := wiring_rayRef hv
    · obtain ⟨-, hℓ, -⟩ := (dual_siteRay_iff ht (PlainTerm.var 0)).mp h
      rw [← leafAt_inj hℓ]
      exact ⟨π, hπ, k, t, rfl, rfl, ht, rfl, rfl⟩
    · obtain ⟨-, hℓ, -⟩ := (dual_siteRay_iff ht (PlainTerm.var 0)).mp h
      exact absurd (hℓ ▸ formulaSites_leafAt hπ') (hww' _ (formulaSites_leafAt hπ))
  · rw [rayRef_iD] at hv
    rcases hd m q v hv with ⟨b', ℓ', t', hℓ', ht', rfl⟩ | hp
    · obtain ⟨-, rfl, -⟩ := (dual_siteRay_iff ht ht').mp h
      rw [placedSites_cons, formulaSites_dual] at hℓ'
      rcases hℓ' with hℓ' | hℓ'
      · exact absurd hℓ' (hww' _ (formulaSites_leafAt hπ))
      · exact absurd hℓ' (hwΔ _ (formulaSites_leafAt hπ))
    · exact absurd h (not_dual_plain_right hp)

end Partners

end TranscendentalSyntax.MLL.LocalisedStellar
