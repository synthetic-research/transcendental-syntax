import Probe.UniformDuplicatorProof

/-!
# Research probe (#58, C3): Theorem N2, the special form

**Never merged into main.** Part of the probe of review 29 on the R00 product and duplication
obstructions, branch `research/c3-r00-obstructions`. Agent N's Theorem N2 as the #58 record states
it: a duplicator with at most one site ray at each site duplicates separately at most one
admissible member, up to `~E` (`TheoremN2`, proved as `theoremN2`).

- **The partners in `U_x = x ⊎ K ⊎ d`**, when `d` has at most one site ray at each site: a ray of
  `x` has only the wire at its leaf on the side of `w` (`partner_of_member`); that wire has only
  the members' rays at its leaf (`partner_of_wireLeft`); a wire on the side of `w'` has only the
  rays of `d` at its leaf (`partner_of_wireRight`); a ray of `d` has only the wire at its site,
  which is a leaf of `A` at `w'` (`partner_of_duplicator`). Two rays of `d` are never linked: they
  would be at one site, so they would be one ray.
- **N's step 0** (`atMostOnePartner_of_atMostOneSiteRay`): so every ray of `U_x` has at most one
  partner, for every admissible member `x`.
- **N's step 1 bounds `d`** (`supportBelow_of_finiteClasses`): with finitely many classes in
  `U_x`, `d` has bounded support. A star of `d` with no partner is a class on its own
  (`singleClass`), so these stars are finitely many; a star of `d` with a partner holds a site ray
  at a leaf of `A` at `w'`, and only one star of `d` holds a site ray there. This is the addition to
  N's step 1 that the statements' docstring records.
- **Theorem N2** (`theoremN2`): `n2_core`, with steps 0 and 1 for `U_a`.
-/

namespace TranscendentalSyntax.MLL.R00Obstructions

open SourceStellar LocalisedStellar

/-! ## Lists -/

section Lists

theorem getElem?_inj_of_nodup {α : Type} {l : List α} (h : l.Nodup) {k k' : Nat} {y : α}
    (hk : l[k]? = some y) (hk' : l[k']? = some y) : k = k' := by
  obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.mp hk'
  exact (List.Nodup.getElem_inj h).mp (e₁.trans e₂.symm)

theorem leafRoutes_nodup (A : Formula) : A.leafRoutes.Nodup := by
  rw [leafRoutes_eq_routes]
  exact ProofLikeStructure.routes_nodup A

/-- **A list of numbers is bounded.** -/
theorem exists_bound : ∀ l : List Nat, ∃ M, ∀ n ∈ l, n < M
  | [] => ⟨0, fun _ h => by cases h⟩
  | a :: l => by
      obtain ⟨M, hM⟩ := exists_bound l
      refine ⟨a + 1 + M, fun n hn => ?_⟩
      rcases List.mem_cons.mp hn with rfl | hn
      · omega
      · have := hM n hn
        omega

end Lists

/-! ## The partners in `U_x` -/

section Partners

variable {A : Formula} {w w' : SequentVertex} {Δ : Placement} {d x : RawConstellation signature}

/-- **A ray of `d`** is plain, or a site ray at `A` at `w'` or at `Δ` with a plain payload. -/
theorem duplicator_ray (hd : Located (placedSites ((A.dual, w') :: Δ)) d) {m p : Nat}
    {y : Term signature} (hy : d.rayRef m p = some y) :
    PlainTerm y ∨ ∃ b ℓ t, (formulaSites A w' ℓ ∨ placedSites Δ ℓ) ∧ PlainTerm t ∧
      y = siteRay b ℓ t := by
  rcases hd m p y hy with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
  · rw [placedSites_cons, formulaSites_dual] at hℓ
    exact .inr ⟨b, ℓ, t, hℓ, ht, rfl⟩
  · exact .inl hp

variable (hap : PlacedApart ((A, w) :: (A, w') :: Δ))
  (hd : Located (placedSites ((A.dual, w') :: Δ)) d) (hx : IsAdmissibleArrow [(A, w)] x)

include hap hd hx

/-- **A ray of `x` has only the wire at its leaf, on the side of `w`.** -/
theorem partner_of_member {i₀ p j q : Nat} {u v : Term signature}
    (hu : (compose x (wiring A w w') d).rayRef (iA i₀) p = some u)
    (hv : (compose x (wiring A w w') d).rayRef j q = some v) (h : Dual selectStable u v) :
    ∃ π k t, j = iK k ∧ q = 0 ∧ (A.leafRoutes)[k]? = some π ∧
      u = siteRay (!isNegativeRoute A π) (leafAt w π) t := by
  rw [rayRef_iA] at hu
  obtain ⟨π, -, k, t, rfl, rfl, -, rfl, rfl⟩ := member_partner hap hd hx hu hv h
  rw [rayRef_iK] at hv
  obtain ⟨π', -, hk, ⟨-, e⟩ | ⟨h0, -⟩⟩ := wiring_rayRef hv
  · rw [← leafAt_inj (siteRay_inj e).2.1] at hk
    exact ⟨π, k, t, rfl, rfl, hk, rfl⟩
  · cases h0

/-- **A wire on the side of `w` has only the members' rays at its leaf.** -/
theorem partner_of_wireLeft {k j q : Nat} {u v : Term signature}
    (hu : (compose x (wiring A w w') d).rayRef (iK k) 0 = some u)
    (hv : (compose x (wiring A w w') d).rayRef j q = some v) (h : Dual selectStable u v) :
    ∃ π, (A.leafRoutes)[k]? = some π ∧ ∃ j₀ t, j = iA j₀ ∧ PlainTerm t ∧
      v = siteRay (!isNegativeRoute A π) (leafAt w π) t := by
  obtain ⟨hww', hwΔ, -⟩ := sites_apart hap
  have hu' := hu
  rw [rayRef_iK] at hu'
  obtain ⟨π, hπ, hk, hw⟩ := wiring_rayRef hu'
  obtain ⟨-, rfl⟩ := hw.resolve_right fun ⟨h0, _⟩ => by cases h0
  refine ⟨π, hk, ?_⟩
  rcases index_cases j with ⟨j₀, rfl⟩ | ⟨k', rfl⟩ | ⟨m, rfl⟩
  · rw [rayRef_iA] at hv
    obtain ⟨π', -, k'', t, -, -, ht, rfl, e⟩ := member_partner hap hd hx hv hu h.symm
    have e' := leafAt_inj (siteRay_inj e).2.1
    subst e'
    exact ⟨j₀, t, rfl, ht, rfl⟩
  · rw [rayRef_iK] at hv
    obtain ⟨π', hπ', -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := wiring_rayRef hv
    · obtain ⟨hb, hℓ, -⟩ := (dual_siteRay_iff (PlainTerm.var 0) (PlainTerm.var 0)).mp h
      rw [← leafAt_inj hℓ] at hb
      cases hn : isNegativeRoute A π <;> rw [hn] at hb <;> cases hb
    · obtain ⟨-, hℓ, -⟩ := (dual_siteRay_iff (PlainTerm.var 0) (PlainTerm.var 0)).mp h
      exact absurd (hℓ ▸ formulaSites_leafAt (w := w') hπ')
        (hww' _ (formulaSites_leafAt (w := w) hπ))
  · rw [rayRef_iD] at hv
    rcases duplicator_ray hd hv with hp | ⟨b, ℓ, t, hℓ, ht, rfl⟩
    · exact absurd h (not_dual_plain_right hp)
    · obtain ⟨-, rfl, -⟩ := (dual_siteRay_iff (PlainTerm.var 0) ht).mp h
      rcases hℓ with hℓ | hℓ
      · exact absurd hℓ (hww' _ (formulaSites_leafAt hπ))
      · exact absurd hℓ (hwΔ _ (formulaSites_leafAt hπ))

/-- **A wire on the side of `w'` has only the rays of `d` at its leaf.** -/
theorem partner_of_wireRight {k j q : Nat} {u v : Term signature}
    (hu : (compose x (wiring A w w') d).rayRef (iK k) 1 = some u)
    (hv : (compose x (wiring A w w') d).rayRef j q = some v) (h : Dual selectStable u v) :
    ∃ π, (A.leafRoutes)[k]? = some π ∧ ∃ m t, j = iD m ∧
      v = siteRay (isNegativeRoute A π) (leafAt w' π) t := by
  obtain ⟨hww', -, -⟩ := sites_apart hap
  have hu' := hu
  rw [rayRef_iK] at hu'
  obtain ⟨π, hπ, hk, ⟨h0, -⟩ | ⟨-, rfl⟩⟩ := wiring_rayRef hu'
  · cases h0
  refine ⟨π, hk, ?_⟩
  rcases index_cases j with ⟨j₀, rfl⟩ | ⟨k', rfl⟩ | ⟨m, rfl⟩
  · rw [rayRef_iA] at hv
    obtain ⟨-, -, -, -, -, h0, -⟩ := member_partner hap hd hx hv hu h.symm
    cases h0
  · rw [rayRef_iK] at hv
    obtain ⟨π', hπ', -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := wiring_rayRef hv
    · obtain ⟨-, hℓ, -⟩ := (dual_siteRay_iff (PlainTerm.var 0) (PlainTerm.var 0)).mp h
      exact absurd (hℓ ▸ formulaSites_leafAt (w := w') hπ)
        (hww' _ (formulaSites_leafAt (w := w) hπ'))
    · obtain ⟨hb, hℓ, -⟩ := (dual_siteRay_iff (PlainTerm.var 0) (PlainTerm.var 0)).mp h
      rw [← leafAt_inj hℓ] at hb
      cases hn : isNegativeRoute A π <;> rw [hn] at hb <;> cases hb
  · rw [rayRef_iD] at hv
    rcases duplicator_ray hd hv with hp | ⟨b, ℓ, t, -, ht, rfl⟩
    · exact absurd h (not_dual_plain_right hp)
    · obtain ⟨hb, rfl, -⟩ := (dual_siteRay_iff (PlainTerm.var 0) ht).mp h
      refine ⟨m, t, rfl, ?_⟩
      have e : b = isNegativeRoute A π := by
        cases b <;> cases hn : isNegativeRoute A π <;> rw [hn] at hb <;> first | rfl | cases hb
      rw [e]

/-- **A ray of `d` has only the wire at its site**, which is a leaf of `A` at `w'`: two rays of `d`
at one site are one ray, and a ray is not linked to itself. -/
theorem partner_of_duplicator (h1 : AtMostOneSiteRay d) {m p j q : Nat} {u v : Term signature}
    (hu : (compose x (wiring A w w') d).rayRef (iD m) p = some u)
    (hv : (compose x (wiring A w w') d).rayRef j q = some v) (h : Dual selectStable u v) :
    ∃ π, π ∈ A.leafRoutes ∧ ∃ k t, j = iK k ∧ q = 1 ∧ (A.leafRoutes)[k]? = some π ∧
      u = siteRay (isNegativeRoute A π) (leafAt w' π) t := by
  obtain ⟨hww', hwΔ, -⟩ := sites_apart hap
  have hu' := hu
  rw [rayRef_iD] at hu'
  rcases duplicator_ray hd hu' with hp | ⟨b, ℓ, t, hℓ, ht, rfl⟩
  · exact absurd h (not_dual_plain_left hp)
  rcases index_cases j with ⟨j₀, rfl⟩ | ⟨k, rfl⟩ | ⟨m', rfl⟩
  · rw [rayRef_iA] at hv
    obtain ⟨-, -, k, -, e, -⟩ := member_partner hap hd hx hv hu h.symm
    have e' : 2 * m + 1 = 2 * (2 * k + 1) := e
    omega
  · rw [rayRef_iK] at hv
    obtain ⟨π, hπ, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := wiring_rayRef hv
    · obtain ⟨-, rfl, -⟩ := (dual_siteRay_iff ht (PlainTerm.var 0)).mp h
      rcases hℓ with hℓ | hℓ
      · exact absurd hℓ (hww' _ (formulaSites_leafAt hπ))
      · exact absurd hℓ (hwΔ _ (formulaSites_leafAt hπ))
    · obtain ⟨hb, rfl, -⟩ := (dual_siteRay_iff ht (PlainTerm.var 0)).mp h
      refine ⟨π, hπ, k, t, rfl, rfl, hk, ?_⟩
      rw [hb, Bool.not_not]
  · rw [rayRef_iD] at hv
    rcases duplicator_ray hd hv with hp | ⟨b', ℓ', t', -, ht', rfl⟩
    · exact absurd h (not_dual_plain_right hp)
    · obtain ⟨-, rfl, -⟩ := (dual_siteRay_iff ht ht').mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h1 hu' hv)
      rw [hu'] at hv
      rw [← Option.some.inj hv] at h
      exact absurd h (not_dual_self _ _)

/-- **N's step 0**: with at most one site ray at each site in `d`, every ray of `U_x` has at most
one partner. -/
theorem atMostOnePartner_of_atMostOneSiteRay (h1 : AtMostOneSiteRay d) :
    (compose x (wiring A w w') d).AtMostOnePartner selectStable := by
  intro i j j' r s s' hs hs'
  have hu := r.rayRef_eq
  have hv := s.rayRef_eq
  have hv' := s'.rayRef_eq
  generalize r.index.val = p at hu
  generalize r.value = u at hu hs hs'
  generalize s.index.val = q at hv ⊢
  generalize s.value = v at hv hs
  generalize s'.index.val = q' at hv' ⊢
  generalize s'.value = v' at hv' hs'
  rcases index_cases i with ⟨i₀, rfl⟩ | ⟨k, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨π, k, t, rfl, rfl, hk, e⟩ := partner_of_member hap hd hx hu hv hs
    obtain ⟨π', k', t', rfl, rfl, hk', e'⟩ := partner_of_member hap hd hx hu hv' hs'
    rw [e] at e'
    have eπ := leafAt_inj (siteRay_inj e').2.1
    subst eπ
    exact ⟨by rw [getElem?_inj_of_nodup (leafRoutes_nodup A) hk hk'], rfl⟩
  · have hu₀ := hu
    rw [rayRef_iK] at hu₀
    obtain ⟨π, hπ, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := wiring_rayRef hu₀
    · obtain ⟨π₁, hk₁, j₀, t, rfl, -, rfl⟩ := partner_of_wireLeft hap hd hx hu hv hs
      obtain ⟨π₂, hk₂, j₀', t', rfl, -, rfl⟩ := partner_of_wireLeft hap hd hx hu hv' hs'
      rw [hk] at hk₁ hk₂
      obtain rfl := Option.some.inj hk₁
      obtain rfl := Option.some.inj hk₂
      rw [rayRef_iA] at hv hv'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (member_ray_unique hx hπ hv hv')
      exact ⟨rfl, rfl⟩
    · obtain ⟨π₁, hk₁, m, t, rfl, rfl⟩ := partner_of_wireRight hap hd hx hu hv hs
      obtain ⟨π₂, hk₂, m', t', rfl, rfl⟩ := partner_of_wireRight hap hd hx hu hv' hs'
      rw [hk] at hk₁ hk₂
      obtain rfl := Option.some.inj hk₁
      obtain rfl := Option.some.inj hk₂
      rw [rayRef_iD] at hv hv'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h1 hv hv')
      exact ⟨rfl, rfl⟩
  · obtain ⟨π, -, k, t, rfl, rfl, hk, e⟩ := partner_of_duplicator hap hd hx h1 hu hv hs
    obtain ⟨π', -, k', t', rfl, rfl, hk', e'⟩ := partner_of_duplicator hap hd hx h1 hu hv' hs'
    rw [e] at e'
    have eπ := leafAt_inj (siteRay_inj e').2.1
    subst eπ
    exact ⟨by rw [getElem?_inj_of_nodup (leafRoutes_nodup A) hk hk'], rfl⟩

/-- **N's step 1 bounds `d`**: with finitely many classes in `U_x`, a duplicator with at most one
site ray at each site has bounded support. -/
theorem supportBelow_of_finiteClasses (h1 : AtMostOneSiteRay d)
    (hfin : (compose x (wiring A w w') d).FiniteClasses selectStable) : ∃ M, d.SupportBelow M := by
  classical
  obtain ⟨L, hL⟩ := hfin
  -- a vertex of each class, and the star of `d` with a site ray at each leaf at `w'`
  have hvert : ∀ c : Cls (compose x (wiring A w w') d), ∃ o, c.HasVertexAt o := fun c =>
    ⟨_, presentedDiagramOver c.onRaw, c.onRaw_class, ⟨0, c.onRaw.connected.1⟩, rfl⟩
  let f : Cls (compose x (wiring A w w') d) → Nat := fun c => Classical.choose (hvert c)
  let g : List Branch → Nat := fun π =>
    if h : ∃ m p b t, d.rayRef m p = some (siteRay b (leafAt w' π) t) then Classical.choose h
    else 0
  obtain ⟨M, hM⟩ := exists_bound (L.map f ++ A.leafRoutes.map g)
  refine ⟨M, fun m hm => ?_⟩
  by_cases hlink : ∃ (r : IndexedRay (compose x (wiring A w w') d) (iD m)) (j : Nat)
      (s : IndexedRay (compose x (wiring A w w') d) j), Dual selectStable r.value s.value
  · -- a star with a partner: the star of `d` at a leaf at `w'`
    obtain ⟨r, j, s, hrs⟩ := hlink
    obtain ⟨π, hπ, -, t, -, -, -, e⟩ :=
      partner_of_duplicator hap hd hx h1 r.rayRef_eq s.rayRef_eq hrs
    have hr := r.rayRef_eq
    rw [rayRef_iD, e] at hr
    have hex : ∃ m p b t, d.rayRef m p = some (siteRay b (leafAt w' π) t) := ⟨m, _, _, t, hr⟩
    have hg : g π = Classical.choose hex := by simp only [g, hex, ↓reduceDIte]
    obtain ⟨p', b', t', hp'⟩ := Classical.choose_spec hex
    have hmg : g π = m := by
      rw [hg]
      exact (congrArg Prod.fst (h1 hr hp')).symm
    exact hM m (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨π, hπ, hmg⟩)))
  · -- a star with no partner: a class on its own
    let o : (compose x (wiring A w w') d).Occurrence := ⟨iD m, by rw [compose_iD]; exact hm⟩
    have hno : ∀ (r : IndexedRay (compose x (wiring A w w') d) o.val) {j : Nat}
        (s : IndexedRay (compose x (wiring A w w') d) j), ¬ Dual selectStable r.value s.value :=
      fun r {j} s hrs => hlink ⟨r, j, s, hrs⟩
    have hfo : f (singleClass o hno) = iD m :=
      singleClass_hasVertexAt_iff o hno (Classical.choose_spec (hvert (singleClass o hno)))
    have := hM _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨singleClass o hno, hL _, hfo⟩)))
    have h' : 2 * m + 1 < M := this
    omega

end Partners

/-! ## Theorem N2 -/

/-- **Theorem N2**, proved: a duplicator with at most one site ray at each site duplicates
separately at most one admissible member, up to `~E`. -/
theorem theoremN2 : TheoremN2 := by
  intro hMGU A w w' v₁ v₂ Δ d ρ₁ ρ₂ hap hd h1 hρ₁ hρ₂ hv a b ha hb hda hdb
  have honea : (compose a (wiring A w w') d).AtMostOnePartner selectStable :=
    atMostOnePartner_of_atMostOneSiteRay hap hd ha h1
  obtain ⟨M, hM⟩ := supportBelow_of_finiteClasses hap hd ha h1
    (finiteClasses_of_duplicatesSeparately hMGU ha hda)
  obtain ⟨N, hN⟩ := supportBelow_compose (w' := w') ha hM
  exact n2_core hMGU hap hd hρ₁ hρ₂ hv ha hb hN honea hda hdb

end TranscendentalSyntax.MLL.R00Obstructions
