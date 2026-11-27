import Probe.StarSites

/-!
# Research probe (#58, C3): the links of `U_x = x ⊎ K ⊎ d`

**Never merged into main.** Part of the probe of review 29 on the R00 product and duplication
obstructions, branch `research/c3-r00-obstructions`. The MLL facts that the proof of Theorem N2
uses about the union executed by the wired cut, `compose x K d`, for an admissible member `x` of
`⊢ A` at `w`, the wiring `K = wiring A w w'` and a constellation `d` located at `A^⊥` at `w'` and
at `Δ`, with `(A, w)`, `(A, w')` and `Δ` apart.

- **The layout** of `compose x K d`: `x` at `4i`, `K` at `4k + 2`, `d` at `2m + 1` (`iA`, `iK`,
  `iD`, `index_cases`).
- **The wiring**, ray by ray (`cutWirePairs_eq`, `wiring_rayRef`): for each leaf route `π` of `A`,
  one star `[∓(w·π)(X), ±(w'·π)(X)]`, with `−` where `π` is a positive leaf.
- **The rays of an admissible member** (`member_ray`): plain, or `±(w·π)(t)` with the members'
  sign and `t` plain; at most one at each site (`member_ray_unique`).
- **The partners of a ray of `x`** (`member_partner`): only the ray of the wiring at its site, on
  the side of `w`; and that ray is always one (`member_dual_wire`).
-/

namespace TranscendentalSyntax.MLL.R00Obstructions

open SourceStellar LocalisedStellar

/-! ## The layout of the union -/

section Layout

/-- **The indices of `x`, `K` and `d` in `compose x K d`.** -/
abbrev iA (i : Nat) : Nat := 2 * (2 * i)
abbrev iK (k : Nat) : Nat := 2 * (2 * k + 1)
abbrev iD (m : Nat) : Nat := 2 * m + 1

variable (x K d : RawConstellation signature)

theorem compose_iA (i : Nat) : compose x K d (iA i) = x i := by
  unfold compose
  rw [RawConstellation.disjointUnion_even, RawConstellation.disjointUnion_even]

theorem compose_iK (k : Nat) : compose x K d (iK k) = K k := by
  unfold compose
  rw [RawConstellation.disjointUnion_even, RawConstellation.disjointUnion_odd]

theorem compose_iD (m : Nat) : compose x K d (iD m) = d m := by
  unfold compose
  rw [RawConstellation.disjointUnion_odd]

theorem rayRef_iA (i p : Nat) : (compose x K d).rayRef (iA i) p = x.rayRef i p := by
  unfold RawConstellation.rayRef
  rw [compose_iA]

theorem rayRef_iK (k p : Nat) : (compose x K d).rayRef (iK k) p = K.rayRef k p := by
  unfold RawConstellation.rayRef
  rw [compose_iK]

theorem rayRef_iD (m p : Nat) : (compose x K d).rayRef (iD m) p = d.rayRef m p := by
  unfold RawConstellation.rayRef
  rw [compose_iD]

theorem index_cases (j : Nat) : (∃ i, j = iA i) ∨ (∃ k, j = iK k) ∨ (∃ m, j = iD m) := by
  by_cases h₁ : j % 2 = 0
  · by_cases h₂ : (j / 2) % 2 = 0
    · exact .inl ⟨j / 4, by show j = 2 * (2 * (j / 4)); omega⟩
    · exact .inr (.inl ⟨j / 4, by show j = 2 * (2 * (j / 4) + 1); omega⟩)
  · exact .inr (.inr ⟨j / 2, by show j = 2 * (j / 2) + 1; omega⟩)

end Layout

/-! ## The wiring, ray by ray -/

section Wiring

/-- **The address of the leaf at route `π` of a formula at `w`.** -/
abbrev leafAt (w : SequentVertex) (π : List Branch) : StableSite := .address (w.1, w.2 ++ π)

/-- **The wires of the cut of `A`, along its leaf routes.** -/
theorem cutWirePairs_eq : ∀ (A : Formula) (w w' : SequentVertex),
    cutWirePairs A w w' = A.leafRoutes.map fun π =>
      ((isNegativeRoute A π, leafAt w π), (!isNegativeRoute A π, leafAt w' π))
  | .atom _, w, w' => by simp [cutWirePairs, Formula.leafRoutes, isNegativeRoute, leafAt]
  | .negAtom _, w, w' => by simp [cutWirePairs, Formula.leafRoutes, isNegativeRoute, leafAt]
  | .tensor a b, w, w' => by
      rw [cutWirePairs, cutWirePairs_eq a, cutWirePairs_eq b]
      simp only [Formula.leafRoutes, List.map_append, List.map_map, Function.comp_def,
        isNegativeRoute, leafAt, child, List.append_assoc, List.singleton_append]
  | .par a b, w, w' => by
      rw [cutWirePairs, cutWirePairs_eq a, cutWirePairs_eq b]
      simp only [Formula.leafRoutes, List.map_append, List.map_map, Function.comp_def,
        isNegativeRoute, leafAt, child, List.append_assoc, List.singleton_append]

theorem pairEnds_getElem? : ∀ (l : List (SignedSite × SignedSite)) (k p : Nat), p < 2 →
    (pairEnds l)[2 * k + p]? = l[k]?.map fun e => if p = 0 then e.1 else e.2
  | [], _, _, _ => by simp [pairEnds]
  | e :: l, 0, p, hp => by
      have : p = 0 ∨ p = 1 := by omega
      rcases this with rfl | rfl <;> simp [pairEnds]
  | e :: l, k + 1, p, hp => by
      have ih := pairEnds_getElem? l k p hp
      simp only [pairEnds, List.getElem?_cons_succ]
      rw [show 2 * (k + 1) + p = (2 * k + p) + 1 + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_cons_succ, ih]

variable {A : Formula} {w w' : SequentVertex}

/-- **The rays of the wiring**: at the leaf `π` on the side of `w`, the sign of `π` in `A`
reversed; on the side of `w'`, the sign of `π` in `A`; the payload `X`. -/
theorem wiring_rayRef {k p : Nat} {v : Term signature} (h : (wiring A w w').rayRef k p = some v) :
    ∃ π ∈ A.leafRoutes, (A.leafRoutes)[k]? = some π ∧
      ((p = 0 ∧ v = siteRay (isNegativeRoute A π) (leafAt w π) X) ∨
        (p = 1 ∧ v = siteRay (!isNegativeRoute A π) (leafAt w' π) X)) := by
  unfold wiring at h
  rw [rayRef_ofPairs, cutWirePairs_eq] at h
  split at h
  · next hp =>
      rw [pairEnds_getElem? _ k p hp, List.getElem?_map] at h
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

/-- **Every leaf has its ray of the wiring on the side of `w`.** -/
theorem exists_wiring_ray {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    ∃ k, (wiring A w w').rayRef k 0 = some (siteRay (isNegativeRoute A π) (leafAt w π) X) := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hπ
  refine ⟨k, ?_⟩
  unfold wiring
  rw [rayRef_ofPairs, cutWirePairs_eq, ite_eq_left (by omega : 0 < 2), pairEnds_getElem? _ k 0 (by omega),
    List.getElem?_map, List.getElem?_eq_getElem hk, e]
  simp [stableRay_eq_siteRay]

end Wiring

/-! ## Sites -/

section Sites

variable {A : Formula} {w w' : SequentVertex} {Δ : Placement}

theorem leafAt_inj {w : SequentVertex} {π π' : List Branch} (h : leafAt w π = leafAt w π') :
    π = π' := by
  have h' := StableSite.address.inj h
  simp only [Prod.mk.injEq] at h'
  exact List.append_cancel_left h'.2

theorem formulaSites_leafAt {C : Formula} {w : SequentVertex} {π : List Branch}
    (h : π ∈ C.leafRoutes) : formulaSites C w (leafAt w π) :=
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
      v = siteRay (!isNegativeRoute A π) (leafAt w π) t := by
  have hl : Located (placedSites [(A, w)]) x := hx.arrow.mem.1.2
  rcases hl i p v h with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
  · rw [placedSites_cons] at hℓ
    rcases hℓ with hℓ | ⟨c, hc, -⟩
    · obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route A w).mp hℓ
      refine .inr ⟨π, hπ, t, ht, ?_⟩
      have hs : ¬ HasSiteRay x (isNegativeRoute A π) (leafAt w π) :=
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
    ∃ i p t, x.rayRef i p = some (siteRay (!isNegativeRoute A π) (leafAt w π) t) :=
  ((hx.admissible (A, w) List.mem_cons_self).complete π hπ).2

/-- **At most one ray of the members' sign at each leaf.** -/
theorem member_ray_unique (hx : IsAdmissibleArrow [(A, w)] x) {π : List Branch}
    (hπ : π ∈ A.leafRoutes) {i p i' p' : Nat} {t t' : Term signature}
    (h : x.rayRef i p = some (siteRay (!isNegativeRoute A π) (leafAt w π) t))
    (h' : x.rayRef i' p' = some (siteRay (!isNegativeRoute A π) (leafAt w π) t')) :
    (i, p) = (i', p') := by
  have hu := placed_atMostOneRayPerSite (List.pairwise_singleton _ _) hx.arrow.mem
  have hs : placedSign [(A, w)] (leafAt w π) = !isNegativeRoute A π := by
    show (leafSign A w (leafAt w π) && true) = _
    rw [Bool.and_true, leafSign_route A w hπ]
  rw [← hs] at h h'
  exact hu.eq h h'

end Members

/-! ## The partners of a ray of `x` -/

section Partners

variable {A : Formula} {w w' : SequentVertex} {Δ : Placement} {x d : RawConstellation signature}

/-- **A wire and the member's ray at its leaf are linked**: the wire's payload is a variable. -/
theorem member_dual_wire {π : List Branch} {t : Term signature} (ht : PlainTerm t) :
    Dual selectStable (siteRay (!isNegativeRoute A π) (leafAt w π) t)
      (siteRay (isNegativeRoute A π) (leafAt w π) X) :=
  (dual_siteRay_iff ht (PlainTerm.var 0)).mpr
    ⟨rfl, rfl, fun y => Term.var y, fun _ => t, Term.subst_var t⟩

/-- **The only partner of a ray of `x` is the wire at its leaf, on the side of `w`.** -/
theorem member_partner (hap : PlacedApart ((A, w) :: (A, w') :: Δ))
    (hd : Located (placedSites ((A.dual, w') :: Δ)) d) (hx : IsAdmissibleArrow [(A, w)] x)
    {i p j q : Nat} {u v : Term signature} (hu : x.rayRef i p = some u)
    (hv : (compose x (wiring A w w') d).rayRef j q = some v) (h : Dual selectStable u v) :
    ∃ π ∈ A.leafRoutes, ∃ k t, j = iK k ∧ q = 0 ∧ PlainTerm t ∧
      u = siteRay (!isNegativeRoute A π) (leafAt w π) t ∧
      v = siteRay (isNegativeRoute A π) (leafAt w π) X := by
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

end TranscendentalSyntax.MLL.R00Obstructions
