import Experiments.CaseTyped.CoPoints

/-!
# R_c⁺: internal completeness, the members of a type and of an arrow's sequent (IC3, IC6)

(Draft header; the final one is written once the proofs are in.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Pairs with no link -/

section NoLink

variable {L : Location S} {M T : RawConstellation signature}

/-- **No link when every site ray has one sign** (support; ledger S0.duality): a link of `D_c`
joins two site rays of opposite signs. -/
theorem noLink_of_sign (b : Bool)
    (h : ∀ k p c ℓ u, (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay c ℓ u) →
      c = b) :
    LinkEdge (pairUnion M T) (DualC L) → False := by
  intro d
  obtain ⟨c, ℓ, t, u, hx, hy, -⟩ := d.link
  have h₁ := h _ _ _ _ _ (d.left.rayRef_eq.trans (congrArg some hx))
  have h₂ := h _ _ _ _ _ (d.right.rayRef_eq.trans (congrArg some hy))
  subst h₁
  cases c <;> cases h₂

/-- **With no link, two stars with no common label leave no count of one** (support; ledger
S0.psh): their one-star diagrams are correct and saturated, and a shadow isomorphism between them
would give the one's label to the other. -/
theorem not_shadowClassCount_one_of_noLink (hR : LinkEdge (pairUnion M T) (DualC L) → False)
    {k₁ k₂ : Nat} (h₁ : Occurs (pairUnion M T) k₁) (h₂ : Occurs (pairUnion M T) k₂)
    (hlab : ∀ lab, VertexLabelOf L M T k₁ lab → ¬ VertexLabelOf L M T k₂ lab) :
    ¬ ShadowClassCount L M T 1 := by
  rintro ⟨rep, -, -, hcov⟩
  obtain ⟨i₁, e₁⟩ := hcov _ (LinkDiagram.single_correctSaturated hR k₁ h₁)
  obtain ⟨i₂, e₂⟩ := hcov _ (LinkDiagram.single_correctSaturated hR k₂ h₂)
  have hi : i₁ = i₂ := Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)
  subst hi
  obtain ⟨iso⟩ := e₁.trans e₂.symm
  exact not_not_exists_vertexLabelOf (L := L) (M := M) (T := T) k₁ fun ⟨lab, hl⟩ =>
    hlab lab hl ((iso.vertexLabel ⟨0, Nat.one_pos⟩ lab).mp hl)

/-- **A pair whose union has no star has no class** (support; ledger S0.psh): a diagram has a
vertex. -/
theorem not_shadowClassCount_one_of_empty (h : ∀ k, ¬ Occurs (pairUnion M T) k) :
    ¬ ShadowClassCount L M T 1 := by
  rintro ⟨rep, -, -, -⟩
  exact h _ ((rep ⟨0, Nat.one_pos⟩).map.vertexDefined ⟨0, (rep ⟨0, Nat.one_pos⟩).connected.1⟩)

/-- **The member's star `k` is star `2k` of `M ⊎ T`** (support; ledger S0.pres). -/
theorem occurs_pairUnion_even {k : Nat} (h : Occurs M k) : Occurs (pairUnion M T) (2 * k) := by
  show (M.disjointUnion T (2 * k)).isSome = true
  rw [RawConstellation.disjointUnion_even]
  exact h

/-- **The test's star `k` is star `2k + 1` of `M ⊎ T`** (support; ledger S0.pres). -/
theorem occurs_pairUnion_odd {k : Nat} (h : Occurs T k) : Occurs (pairUnion M T) (2 * k + 1) := by
  show (M.disjointUnion T (2 * k + 1)).isSome = true
  rw [RawConstellation.disjointUnion_odd]
  exact h

/-- **A star of `M ⊎ T` is a member's or a test's** (support; ledger S0.pres). -/
theorem occurs_pairUnion_cases {n : Nat} (h : Occurs (pairUnion M T) n) :
    (n % 2 = 0 ∧ Occurs M (n / 2)) ∨ (n % 2 = 1 ∧ Occurs T (n / 2)) := by
  unfold Occurs pairUnion RawConstellation.disjointUnion at h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h
    exact .inl ⟨hn, h⟩
  · rw [ite_eq_right hn] at h
    exact .inr ⟨by omega, h⟩

/-- **With no partner, H3_c is the shape of the splits** (support; ledger S0.H3c): its clauses (ii)
and (iii) are about partners. -/
theorem h3c_of_noPartner (hM : SplitsWellShaped L M) (hT : SplitsWellShaped L T)
    (h : ∀ k p j q, ¬ PartnerC L (pairUnion M T) k p j q) : H3c L M T where
  splitsMember := hM
  splitsTest := hT
  skeleton _ _ _ _ _ _ _ _ _ _ _ _ _ hp := (h _ _ _ _ hp).elim
  oneRayPerStar _ _ _ _ _ hp := (h _ _ _ _ hp).elim

end NoLink

/-! ## Exactly two co-points (the review of #484, P2)

`∅` and `ε = [+o(X)]` are co-points (`copoints_holds` classifies the rest up to `≃_c`), and the
empty interface test separates them: `∅ ⊎ ∅` has no star, so no diagram and no class, while
`ε ⊎ ∅` is `ε`'s one star, whose ray has no partner, with one correct saturated diagram. -/

section TwoCoPoints

variable {L : Location S}

/-- **`∅` is an interface test** (support; ledger S0.interface): typed, of empty support, with no
ray to link. -/
theorem testUniverse_empty : TestUniverse L (emptyConstellation signature) :=
  ⟨⟨typed_empty, 0, fun _ h => by cases h⟩, fun _ _ _ _ _ _ h => by cases h⟩

/-- **`∅` fails `∅`** (support; ledger S0.psh): `∅ ⊎ ∅` has no star, so no diagram. -/
theorem not_pSh_empty_empty :
    ¬ PSh L (emptyConstellation signature) (emptyConstellation signature) := fun h =>
  not_shadowClassCount_one_of_empty (fun k hk => by
    unfold Occurs pairUnion RawConstellation.disjointUnion emptyConstellation at hk
    split at hk <;> cases hk) h.2

variable {o : StableSite}

/-- **The rays of `M ⊎ ε`** (support; ledger S0.pres): `M`'s, at the even stars, and `ε`'s one ray
`+o(X)`, at `(1, 0)`. -/
theorem rayRef_pairUnion_discard {M : RawConstellation signature} {n p : Nat}
    {x : Term signature} (h : (pairUnion M (discardStar o)).rayRef n p = some x) :
    (n % 2 = 0 ∧ M.rayRef (n / 2) p = some x) ∨
      (n = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true o X) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h
    exact .inl ⟨hn, h⟩
  · rw [ite_eq_right hn] at h
    obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
    exact .inr ⟨by omega, rfl, rfl⟩

/-- **`ε`'s star in `M ⊎ ε` is no alternative** (support; ledger S0.H3c): `ε` has one star. -/
theorem not_altIn_discard (M : RawConstellation signature) (d : StableSite) :
    ¬ AltIn L M (discardStar o) 1 d := by
  rintro (⟨h, -⟩ | ⟨-, -, ⟨q, u, hq⟩, k', hk', q', u', hq'⟩)
  · exact absurd h (by decide)
  · exact hk' ((LocalisedStellar.oneRay_rayRef hq').1.trans
      (LocalisedStellar.oneRay_rayRef hq).1.symm)

/-- **The label of `ε`'s star in `M ⊎ ε` is the star itself** (support; ledger S0.psh). -/
theorem vertexLabelOf_discard_iff (M : RawConstellation signature) (lab : VertexLabel) :
    VertexLabelOf L M (discardStar o) 1 lab ↔ lab = .star 1 :=
  vertexLabelOf_iff_of_noAlt (not_altIn_discard M) lab

/-- **No star of `M` shares a label with `ε`'s** (support; ledger S0.psh): a member's star is
labelled by its split or by its own, even, index. -/
theorem not_vertexLabelOf_even_discard (M : RawConstellation signature) (k : Nat)
    (lab : VertexLabel) (h : VertexLabelOf L M (discardStar o) (2 * k) lab) :
    ¬ VertexLabelOf L M (discardStar o) 1 lab := by
  rw [vertexLabelOf_discard_iff]
  rintro rfl
  rcases h with ⟨d, -, hd⟩ | ⟨-, hd⟩
  · cases hd
  · injection hd with hd
    omega

/-- **`ε` passes `∅`** (support; ledger G0.copoints): `ε ⊎ ∅` is `ε`'s one star, whose ray has no
partner, so its one-star diagram is correct and saturated, and every diagram is it. -/
theorem psh_discardStar_empty {τ : CaseSort S.Base} (hτ : SortInhabited S τ) :
    PSh (Location.single o τ) (discardStar o) (emptyConstellation signature) := by
  have hray : ∀ {n p : Nat} {x : Term signature},
      (pairUnion (discardStar o) (emptyConstellation signature)).rayRef n p = some x →
        n = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true o X := by
    intro n p x h
    rcases LocalisedStellar.rayRef_oneRay_union h with h0 | ⟨-, h1⟩
    · exact h0
    · cases h1
  have hR : LinkEdge (pairUnion (discardStar o) (emptyConstellation signature))
      (DualC (Location.single o τ)) → False :=
    noLink_of_sign true fun _ _ _ _ _ h => (LocalisedStellar.siteRay_inj (hray h).2.2).1
  have hnp : ∀ k p j q, ¬ PartnerC (Location.single o τ)
      (pairUnion (discardStar o) (emptyConstellation signature)) k p j q := by
    rintro k p j q ⟨x, y, hx, hy, hxy⟩
    rw [(hray hx).2.2] at hxy
    rw [(hray hy).2.2] at hxy
    exact not_dualC_self hxy
  have hocc : ∀ {n : Nat},
      Occurs (pairUnion (discardStar o) (emptyConstellation signature)) n → n = 0 := by
    intro n hn
    rcases occurs_pairUnion_cases hn with ⟨h2, h0⟩ | ⟨-, h1⟩
    · have := RawConstellation.ofList_isSome_iff.mp h0
      simp only [List.length_singleton] at this
      omega
    · cases h1
  have h0 : Occurs (pairUnion (discardStar o) (emptyConstellation signature)) 0 := rfl
  have hone : ShadowClassCount (Location.single o τ) (discardStar o)
      (emptyConstellation signature) 1 :=
    ⟨fun _ => LinkDiagram.single _ _ 0 h0, fun _ => LinkDiagram.single_correctSaturated hR 0 h0,
      fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      fun δ _ => ⟨⟨0, Nat.one_pos⟩, ⟨shadowIsoSingle hR δ ⟨0, δ.connected.1⟩ 0 h0
        (hocc (δ.map.vertexDefined _))⟩⟩⟩
  have hnoAltε : ∀ k d, ¬ IsAlternative (Location.single o τ) (discardStar o) k d := by
    rintro k d ⟨-, ⟨q, u, hq⟩, k', hk', q', u', hq'⟩
    exact hk' ((LocalisedStellar.oneRay_rayRef hq').1.trans
      (LocalisedStellar.oneRay_rayRef hq).1.symm)
  have hnoAltE : ∀ k d, ¬ IsAlternative (Location.single o τ) (emptyConstellation signature) k d :=
    fun _ _ ⟨_, ⟨_, _, h⟩, _⟩ => by cases h
  exact ⟨⟨⟨(testUniverse_discardStar hτ).1, testUniverse_empty.1,
    h3c_of_noPartner (splitsWellShaped_of_noAlt hnoAltε) (splitsWellShaped_of_noAlt hnoAltE) hnp⟩,
    1, hone⟩, hone⟩

/-- **`∅` and `ε` are not `≃_c`** (generated; ledger G0.copoints, given S0.*; the review of #484,
P2, its hand witness): the empty interface test separates them. `∅ ⊎ ∅` has no diagram, so no class
(`not_pSh_empty_empty`), and `ε ⊎ ∅` has one (`psh_discardStar_empty`). At any location `{o : τ}`
with `τ` inhabited. -/
theorem not_equivC_empty_discard {τ : CaseSort S.Base} (hτ : SortInhabited S τ) :
    ¬ EquivC (Location.single o τ) (emptyConstellation signature) (discardStar o) := fun h =>
  not_pSh_empty_empty ((h _ testUniverse_empty).mpr (psh_discardStar_empty hτ))

/-- **Exactly two co-points up to `≃_c`** (generated; ledger G0.copoints, given S0.*; TFa record
7230024791 §1, "Up to ≃_c only two remain, ∅ and ε"; the review of #484, P2): at a generated type
`τ` at its own site, `∅` and `ε` are co-points, they are not `≃_c`, and every co-point is `≃_c` to
exactly one of them (`copoints_holds`, `not_equivC_empty_discard`). -/
theorem coPoints_two_classes (τ : CaseSort genSignature.Base) (o : StableSite) :
    coPoints τ o (emptyConstellation signature) ∧ coPoints τ o (discardStar o) ∧
      ¬ EquivC (Location.single o τ) (emptyConstellation signature) (discardStar o) ∧
      ∀ T, coPoints τ o T →
        (EquivC (Location.single o τ) T (emptyConstellation signature) ∧
            ¬ EquivC (Location.single o τ) T (discardStar o)) ∨
          (EquivC (Location.single o τ) T (discardStar o) ∧
            ¬ EquivC (Location.single o τ) T (emptyConstellation signature)) := by
  have hne := not_equivC_empty_discard (o := o) (sortInhabited_gen τ)
  refine ⟨coPoints_of_shape testUniverse_empty (.inl (LocalisedStellar.ErasedEquivalent.refl _)),
    discardStar_coPoints (sortInhabited_gen τ), hne, fun T hT => ?_⟩
  rcases (copoints_holds τ o T).2 hT with h | h
  · exact .inl ⟨h, fun h' => hne (h.symm.trans h')⟩
  · exact .inr ⟨h, fun h' => hne (h'.symm.trans h)⟩

end TwoCoPoints

/-! ## Passing `∅` and `ε` forces a point (TFa record §3, "IC5, literally")

A member at `{o : τ}` that passes `∅` and `ε` is one star with one `−` ray at `o`, up to pads:
- against `ε`, a `+` ray at `o` would leave no link at all, since the member then has no `−` ray
  (an internal link fails H3_c against `ε`, `not_h3c_of_internalLink`), and `ε`'s star would make
  a second class (`not_shadowClassCount_one_of_noLink`);
- against `∅`, with no `+` ray, nothing is linked, so each star is a class of its own: one star;
- against `ε` again, that star needs a `−` ray, or `ε` stands apart; and H3_c (iii) leaves it one.
Its other rays are pads, so it is `~E` to `[−o(t)]`, `t` its payload, in `T_τ` by the typing. -/

section Points

variable {o : StableSite} {τ : CaseSort S.Base}

/-- **A constellation of one star with one ray that is not plain is `~E` to that ray's one-ray
star** (support; ledger S0.interface). -/
theorem erasedEquivalent_unaryStar_of_single {Φ : RawConstellation signature} {k₀ : Nat}
    {s : RawStar signature} (hs : Φ k₀ = some s) (huniq : ∀ k, Occurs Φ k → k = k₀)
    {p : Fin s.1} (hp : ¬ PlainTerm (s.2 p)) (hothers : ∀ i, ¬ PlainTerm (s.2 i) → i = p) :
    LocalisedStellar.ErasedEquivalent Φ (RawConstellation.ofList [unaryStar (s.2 p)]) := by
  have h₀ : (Φ k₀).isSome := by rw [hs]; rfl
  refine LocalisedStellar.erasedEquivalent_iff_stars.mpr
    ⟨⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨k₀, h₀⟩, fun o' => Subtype.ext (huniq o'.val o'.property).symm,
      fun o' => Subtype.ext (LocalisedStellar.single_val o').symm⟩, fun o' => ?_⟩
  have ho : Φ o'.val = some s := by rw [huniq o'.val o'.property]; exact hs
  rw [starAt_of_eq_some ho, RawConstellation.ofList_starAt]
  exact eStar_of_eraseStar_eq ((eraseStar_of_one hp hothers).trans (eraseStar_unaryStar hp).symm)

/-- **A member that passes `∅` and `ε` is a point of `T_τ`, up to pads and renaming** (support;
ledger G0.members; TFa record 7230024791 §3, "IC5, literally": "passing ∅ and ε forces one star
with one − ray"), at `{o : τ}`, over any sort signature. Whether the star has a `−` ray is decided
classically; the statement mentions `~E`, which R00 defines classically. -/
theorem point_of_psh_empty_discard {Φ : RawConstellation signature}
    (hΦ : UniverseOne (Location.single o τ) Φ)
    (h₀ : PSh (Location.single o τ) Φ (emptyConstellation signature))
    (hε : PSh (Location.single o τ) Φ (discardStar o)) :
    ∃ Γ t, InT S Γ τ t ∧ LocalisedStellar.ErasedEquivalent Φ (point o t) := by
  have hT := hΦ.1
  have hct : (Location.single o τ).IsCaseTyped o := ⟨τ, rfl, ite_eq_left rfl⟩
  have hεray : (discardStar o).rayRef 0 0 = some (LocalisedStellar.siteRay true o X) := rfl
  have hεalt : ∀ d, ¬ IsAlternative (Location.single o τ) (discardStar o) 0 d := by
    rintro d ⟨-, -, k', hk', q', u', hq'⟩
    exact hk' (LocalisedStellar.oneRay_rayRef hq').1
  -- The site rays of `Φ` are at `o`, with payloads in `T_τ`.
  have hsite := fun {k p : Nat} {b : Bool} {ℓ : StableSite} {u : Term signature}
    (h : Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ u)) => siteRay_of_typed_single hT h
  -- No `+` ray at `o`.
  have hnoPlus : ∀ k p u, Φ.rayRef k p ≠ some (LocalisedStellar.siteRay true o u) := by
    intro k p u hku
    obtain ⟨-, Γu, hu⟩ := hsite hku
    have hnoMinus : ∀ k' p' u', Φ.rayRef k' p' ≠ some (LocalisedStellar.siteRay false o u') := by
      intro k' p' u' hku'
      obtain ⟨-, Γu', hu'⟩ := hsite hku'
      exact not_h3c_of_internalLink hct true hku' hku hεray hu'.plainTerm hu.plainTerm plainTerm_X
        hεalt hε.1.core.h3c
    have hR : LinkEdge (pairUnion Φ (discardStar o)) (DualC (Location.single o τ)) → False := by
      refine noLink_of_sign true fun n q c ℓ w h => ?_
      rcases rayRef_pairUnion_discard h with ⟨-, h'⟩ | ⟨-, -, he⟩
      · have hℓ := (hsite h').1
        rw [hℓ] at h'
        cases c with
        | false => exact (hnoMinus _ _ _ h').elim
        | true => rfl
      · exact (LocalisedStellar.siteRay_inj he).1
    exact not_shadowClassCount_one_of_noLink hR
      (occurs_pairUnion_even (RawConstellation.isSome_of_rayRef hku)) (k₂ := 1) rfl
      (not_vertexLabelOf_even_discard Φ k) hε.2
  -- So `Φ` has no alternative, and no link against `∅`.
  have hnoAlt : ∀ n d, ¬ AltIn (Location.single o τ) Φ (emptyConstellation signature) n d := by
    rintro n d (⟨-, -, ⟨q, u, hq⟩, -⟩ | ⟨-, -, ⟨q, u, hq⟩, -⟩)
    · obtain ⟨rfl, -⟩ := hsite hq
      exact hnoPlus _ _ _ hq
    · cases hq
  have hR₀ : LinkEdge (pairUnion Φ (emptyConstellation signature))
      (DualC (Location.single o τ)) → False := by
    refine noLink_of_sign false fun n q c ℓ w h => ?_
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases hn : n % 2 = 0
    · rw [ite_eq_left hn] at h
      have hℓ := (hsite h).1
      rw [hℓ] at h
      cases c with
      | false => rfl
      | true => exact (hnoPlus _ _ _ h).elim
    · rw [ite_eq_right hn] at h
      cases h
  -- One star.
  have huniq : ∀ k k', Occurs Φ k → Occurs Φ k' → k = k' := by
    intro k k' hk hk'
    apply Classical.byContradiction
    intro hne
    refine not_shadowClassCount_one_of_noLink hR₀ (occurs_pairUnion_even (T :=
      emptyConstellation signature) hk) (occurs_pairUnion_even hk') (fun lab h h' => hne ?_) h₀.2
    have e := (vertexLabelOf_iff_of_noAlt (hnoAlt _) lab).mp h
    have e' := (vertexLabelOf_iff_of_noAlt (hnoAlt _) lab).mp h'
    rw [e] at e'
    injection e' with e'
    omega
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, Occurs Φ k₀ := by
    obtain ⟨rep, -, -, -⟩ := h₀.2
    have hv := (rep ⟨0, Nat.one_pos⟩).map.vertexDefined ⟨0, (rep ⟨0, Nat.one_pos⟩).connected.1⟩
    unfold Occurs pairUnion RawConstellation.disjointUnion at hv
    split at hv
    · exact ⟨_, hv⟩
    · cases hv
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk₀
  -- Its star has a `−` ray at `o`.
  have hminus : ∃ p u, Φ.rayRef k₀ p = some (LocalisedStellar.siteRay false o u) := by
    apply Classical.byContradiction
    intro hno
    have hR : LinkEdge (pairUnion Φ (discardStar o)) (DualC (Location.single o τ)) → False := by
      refine noLink_of_sign true fun n q c ℓ w h => ?_
      rcases rayRef_pairUnion_discard h with ⟨-, h'⟩ | ⟨-, -, he⟩
      · have hℓ := (hsite h').1
        rw [hℓ] at h'
        have hn : n / 2 = k₀ := huniq _ _ (RawConstellation.isSome_of_rayRef h') hk₀
        rw [hn] at h'
        cases c with
        | false => exact (hno ⟨_, _, h'⟩).elim
        | true => rfl
      · exact (LocalisedStellar.siteRay_inj he).1
    exact not_shadowClassCount_one_of_noLink hR (occurs_pairUnion_even hk₀) (k₂ := 1) rfl
      (not_vertexLabelOf_even_discard Φ k₀) hε.2
  obtain ⟨p, t, hpt⟩ := hminus
  obtain ⟨-, Γ, ht⟩ := hsite hpt
  -- Only one: H3_c (iii) against `ε`.
  have hpartner : ∀ {q u}, Φ.rayRef k₀ q = some (LocalisedStellar.siteRay false o u) →
      PartnerC (Location.single o τ) (pairUnion Φ (discardStar o)) 1 0 (2 * k₀) q := by
    intro q u hq
    obtain ⟨-, Γq, hu⟩ := hsite hq
    refine ⟨_, _, rfl, (rayRef_pairUnion_even Φ (discardStar o) k₀ q).trans hq, true, o, X, u, rfl,
      rfl, plainTerm_X, hu.plainTerm, .inl hct⟩
  have hp : p < s.1 := by
    have h := LocalisedStellar.rayRef_of_some hs p
    rw [hpt] at h
    split at h
    · assumption
    · cases h
  have hsp : s.2 ⟨p, hp⟩ = LocalisedStellar.siteRay false o t := by
    have h := LocalisedStellar.rayRef_of_some hs p
    rw [hpt, dite_eq_left hp] at h
    exact (Option.some.inj h).symm
  refine ⟨Γ, t, ht, ?_⟩
  have hE := erasedEquivalent_unaryStar_of_single hs (fun k hk => huniq k k₀ hk hk₀)
    (p := ⟨p, hp⟩) (by rw [hsp]; exact LocalisedStellar.siteRay_not_plain) fun i hi => ?_
  · rw [hsp] at hE
    exact hE
  · -- Every ray that is not plain is the `−` ray.
    have hri : Φ.rayRef k₀ i.val = some (s.2 i) := by
      rw [LocalisedStellar.rayRef_of_some hs, dite_eq_left i.isLt]
    obtain ⟨Γi, hΓi⟩ := hT.rayTyped hri
    rcases hΓi with ⟨b, ℓ, u, he, -, -⟩ | hpad
    · rw [he] at hri
      obtain ⟨rfl, -⟩ := hsite hri
      cases b with
      | true => exact (hnoPlus _ _ _ hri).elim
      | false => exact Fin.ext (hε.1.core.h3c.oneRayPerStar _ _ _ _ _ (hpartner hri) (hpartner hpt))
    · exact (hi hpad.1).elim

/-- **A point of `T_τ` passes every co-point** (support; ledger G0.members; TFa record 7230024791
§3), over the generated types, generic, partial and correlated points included: a co-point is `∅`
or an exhaustive disjoint family of consumers up to `~E` (`shape_of_coPoints`); `∅` is passed
(`psh_point_empty`), and a family is met by a guard, since a closed instance of the point's payload
(`exists_value_of_inT`) is an instance of a guard, which then unifies with the payload. -/
theorem psh_point_coPoint {τ : CaseSort genSignature.Base} {Γ : SortCtx genSignature}
    {t : Term signature} (ht : InT genSignature Γ τ t) {T : RawConstellation signature}
    (hT : coPoints τ o T) : PSh (Location.single o τ) (point o t) T := by
  obtain ⟨hTU, hE | ⟨G, -, hws, hdisj, hexh, hE⟩⟩ := shape_of_coPoints hT
  · exact (psh_iff_of_erasedEquivalent (typed_point ht) hTU.1.1 (typed_point ht) typed_empty
      (LocalisedStellar.ErasedEquivalent.refl _) hE).mpr (psh_point_empty ht)
  · obtain ⟨v, hv, α, β, hαβ⟩ := exists_value_of_inT ht
    rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv)] at hαβ
    obtain ⟨g, hg, θ, -, hθ⟩ := hexh v hv
    exact (psh_iff_of_erasedEquivalent (typed_point ht) hTU.1.1 (typed_point ht)
      (typed_familyConsumers hws) (LocalisedStellar.ErasedEquivalent.refl _) hE).mpr
      (psh_point_familyConsumers ht hws hdisj hg ⟨β, θ, hαβ.symm.trans hθ.symm⟩)

/-- **`∅` is a test of every set of points** (support; ledger G0.members): every point passes it
(`psh_point_empty`). -/
theorem testsOf_empty_of_points {X : PreBehaviour signature}
    (hX : ∀ Φ, X Φ → ∃ Γ t, InT S Γ τ t ∧ Φ = point o t) :
    testsOf (Location.single o τ) X (emptyConstellation signature) :=
  ⟨testUniverse_empty, fun _ hΦ => by
    obtain ⟨Γ, t, ht, rfl⟩ := hX _ hΦ
    exact psh_point_empty ht⟩

/-- **`ε` is a test of every set of points** (support; ledger G0.members), at an inhabited sort
(`psh_point_discardStar`). -/
theorem testsOf_discard_of_points (hτ : SortInhabited S τ) {X : PreBehaviour signature}
    (hX : ∀ Φ, X Φ → ∃ Γ t, InT S Γ τ t ∧ Φ = point o t) :
    testsOf (Location.single o τ) X (discardStar o) :=
  ⟨testUniverse_discardStar hτ, fun _ hΦ => by
    obtain ⟨Γ, t, ht, rfl⟩ := hX _ hΦ
    exact psh_point_discardStar hτ ht⟩

/-- **IC5, literally: every member of the biorthogonal of a set of points is a point** (generated;
ledger G0.members, given S0.*; TFa record 7230024791 §3, "IC5, literally. Every member of every
X^⊥⊥ is a single-star point, since passing ∅ and ε forces one star with one − ray"), at `{o : τ}`
with `τ` inhabited, over any sort signature: `∅` and `ε` are tests of every set of points
(`testsOf_empty_of_points`, `testsOf_discard_of_points`), and passing them forces a point
(`point_of_psh_empty_discard`). -/
theorem point_of_membersOf_testsOf_points (hτ : SortInhabited S τ) {X : PreBehaviour signature}
    (hX : ∀ Φ, X Φ → ∃ Γ t, InT S Γ τ t ∧ Φ = point o t) {Φ : RawConstellation signature}
    (hΦ : membersOf (Location.single o τ) (testsOf (Location.single o τ) X) Φ) :
    ∃ Γ t, InT S Γ τ t ∧ LocalisedStellar.ErasedEquivalent Φ (point o t) :=
  point_of_psh_empty_discard hΦ.1 (hΦ.2 _ (testsOf_empty_of_points hX))
    (hΦ.2 _ (testsOf_discard_of_points hτ hX))

end Points

/-- **IC3, G1 and IC5, the members of a type, proved** (generated; ledger G0.members, given S0.*;
TFa record 7230024791 §3, "G1, formation. Bas_τ^⊥⊥ = {[−ℓ(t)] : t ∈ T_τ}, with generic, partial
and correlated points included"): `typeMembers`. (⇒) A member passes `∅` and `ε`, both tests of the
closed points, so it is a point (`point_of_psh_empty_discard`). (⇐) The tests of the closed points
are the co-points (`coPoints_iff_testsOf_basis`), which every point of `T_τ` passes
(`psh_point_coPoint`), and `~E` keeps the verdict (F2, `psh_iff_of_erasedEquivalent`). -/
theorem typeMembers_holds : typeMembers := by
  intro τ o Φ
  have hbasis : ∀ Ψ, basisPoints genSignature τ o Ψ →
      ∃ Γ t, InT genSignature Γ τ t ∧ Ψ = point o t := fun _ ⟨v, hv, h⟩ =>
    ⟨_, v, isValue_iff_inT_none.mp hv, h⟩
  constructor
  · intro hΦ
    exact ⟨hΦ.1, point_of_membersOf_testsOf_points (sortInhabited_gen τ) hbasis hΦ⟩
  · rintro ⟨hU, Γ, t, ht, hE⟩
    refine ⟨hU, fun T hT => ?_⟩
    exact (psh_iff_of_erasedEquivalent hU.1 hT.1.1.1 (typed_point ht) hT.1.1.1 hE
      (LocalisedStellar.ErasedEquivalent.refl _)).mpr
      (psh_point_coPoint ht ((coPoints_iff_testsOf_basis T).mpr hT))

end TranscendentalSyntax.MLL.CaseTyped
