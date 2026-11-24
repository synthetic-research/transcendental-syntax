import Probe.AdmissibleMorphisms

/-!
# Probe (research only, #58 C3): fixed points of the canonical identities are admissible (I2)

**The canonical identity is admissible** (`canonicalIdentity_isAdmissible`). The wires of
`⊢ C, C^⊥` have, at each leaf of `C` and of `C^⊥`, an active ray of the members' sign, and no other
active ray (`hasSiteRay_etaWires`). So, at any two apart addresses, the canonical identity of `B` is
an admissible morphism `B → B`, and the class of I1 is inhabited at every object.

**Fixed points** (`IsLeftInvariant`, `IsRightInvariant`). A morphism `f : A → B` is *left-invariant*
when its composite with the canonical identity of `B`, at the addresses `b'` and `c`, is `f` with
its output relocated from `b` to `c`, up to `PlainSiteEquivalent`. This is the equation of X2's
`IsLeftIdentity`, for the canonical identity and for `f` alone. *Right-invariant* is the same with
the canonical identity of `A`, at the input.

**Necessity** (I2). At any apart addresses, for one choice of those of the identity:
- `fixed_point_admissible_left`: a left-invariant morphism is admissible at its output: it has the
  designated ray at every leaf of `B`, and no active ray of the tests' sign at any;
- `fixed_point_admissible_right`: a right-invariant one is admissible at its input;
- `fixed_point_admissible`: one that is both is admissible.

The argument is X1 for each sign (`signProfile_of_left_unit`, `signProfile_of_right_unit`): the
composite has at its output the signs of the identity, and at its input those of the identity on the
other side. Nothing is said of the execution.

**Uniqueness is not a further condition** (`AdmissibleAt.rays_unique`). A member has at most one ray
of the members' sign at a site (`placed_memberSign_unique`), so a member that is admissible at a
formula has exactly one active ray at each leaf of it.

**X2 for both signs** (`IsLeftIdentity.admissibleAt`, `IsRightIdentity.admissibleAt`). If there is a
left identity at `B`, whatever it is, then every morphism into `B` is admissible at its output, with
its signs as well as its coverage; and dually. At a leaf of a positive literal the condition on the
signs holds for every member (`placed_no_negativeRay_at_atom`).

**Not claimed.** That an admissible morphism is invariant (that is I3,
`Probe/IdentityAdmissible.lean`). `hMGU` appears through the composite only. Scope: the localised
stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (litNeg litNeg_dual wires etaWires etaWires_eq_ofPairs)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves apart_of_index apart_comm)

section Canonical

variable {C : Formula} {v v' : SequentVertex} {s : Bool} {ℓ : StableSite}

/-- **The wires of a formula** are one for each leaf route, from the positive literal to the
negative one. -/
theorem mem_wires_iff_route : ∀ (C : Formula) (v v' : SequentVertex)
    {e : SequentVertex × SequentVertex}, e ∈ wires C v v' ↔ ∃ π ∈ C.leafRoutes,
      e = if litNeg C π then ((v'.1, v'.2 ++ π), (v.1, v.2 ++ π))
        else ((v.1, v.2 ++ π), (v'.1, v'.2 ++ π))
  | .atom _, v, v', e => by simp [wires, Formula.leafRoutes, litNeg]
  | .negAtom _, v, v', e => by simp [wires, Formula.leafRoutes, litNeg]
  | .tensor a b, v, v', e => by
      simp only [wires, List.mem_append, mem_wires_iff_route a, mem_wires_iff_route b,
        Formula.leafRoutes, List.mem_map]
      constructor
      · rintro (⟨π, hπ, he⟩ | ⟨π, hπ, he⟩) <;>
          simp only [child, List.append_assoc, List.cons_append, List.nil_append] at he
        · exact ⟨.left :: π, .inl ⟨π, hπ, rfl⟩, he⟩
        · exact ⟨.right :: π, .inr ⟨π, hπ, rfl⟩, he⟩
      · rintro ⟨π, ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩, he⟩
        · refine .inl ⟨π', hπ', ?_⟩
          simp only [child, List.append_assoc, List.cons_append, List.nil_append]
          exact he
        · refine .inr ⟨π', hπ', ?_⟩
          simp only [child, List.append_assoc, List.cons_append, List.nil_append]
          exact he
  | .par a b, v, v', e => by
      simp only [wires, List.mem_append, mem_wires_iff_route a, mem_wires_iff_route b,
        Formula.leafRoutes, List.mem_map]
      constructor
      · rintro (⟨π, hπ, he⟩ | ⟨π, hπ, he⟩) <;>
          simp only [child, List.append_assoc, List.cons_append, List.nil_append] at he
        · exact ⟨.left :: π, .inl ⟨π, hπ, rfl⟩, he⟩
        · exact ⟨.right :: π, .inr ⟨π, hπ, rfl⟩, he⟩
      · rintro ⟨π, ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩, he⟩
        · refine .inl ⟨π', hπ', ?_⟩
          simp only [child, List.append_assoc, List.cons_append, List.nil_append]
          exact he
        · refine .inr ⟨π', hπ', ?_⟩
          simp only [child, List.append_assoc, List.cons_append, List.nil_append]
          exact he

/-- **The active rays of the wires of `⊢ C, C^⊥`**: at the leaf of a route of `C`, one of the
members' sign at `C`'s address and one of the members' sign at `C^⊥`'s. -/
theorem hasSiteRay_etaWires : HasSiteRay (etaWires C v v') s ℓ ↔ ∃ π ∈ C.leafRoutes,
    (s = (!litNeg C π) ∧ ℓ = .address (v.1, v.2 ++ π)) ∨
      (s = litNeg C π ∧ ℓ = .address (v'.1, v'.2 ++ π)) := by
  constructor
  · rintro ⟨k, p, t, h⟩
    rw [etaWires_eq_ofPairs] at h
    obtain ⟨-, y, hy, e⟩ := rayRef_ofPairs_lt h
    obtain ⟨rfl, rfl, -⟩ := siteRay_inj (e : siteRay s ℓ t = siteRay y.1 y.2 X)
    obtain ⟨e₁, he₁, hye⟩ := mem_pairEnds.mp (List.mem_of_getElem? hy)
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp he₁
    obtain ⟨π, hπ, rfl⟩ := (mem_wires_iff_route C v v').mp he₂
    refine ⟨π, hπ, ?_⟩
    cases hl : litNeg C π <;> simp only [hl] at hye <;> rcases hye with rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  · rintro ⟨π, hπ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (leafCoverage_etaWires_left hπ).2
    · have hπ' : π ∈ C.dual.leafRoutes := by rwa [Formula.leafRoutes_dual]
      have h := (leafCoverage_etaWires_right (C := C) (v := v) (v' := v') hπ').2
      rwa [litNeg_dual C hπ, Bool.not_not] at h

/-- **Two routes below apart addresses are not at one address.** -/
theorem address_ne_of_apart (hap : MLL.Apart (Below v) (Below v')) (π π' : List Branch) :
    StableSite.address (v.1, v.2 ++ π) ≠ .address (v'.1, v'.2 ++ π') :=
  fun e => hap _ ⟨π, rfl⟩ ⟨π', e⟩

theorem route_eq_of_address {π π' : List Branch}
    (e : StableSite.address (v.1, v.2 ++ π) = .address (v.1, v.2 ++ π')) : π = π' :=
  List.append_cancel_left (congrArg Prod.snd (StableSite.address.inj e))

/-- **The wires have the designated profile** at `C`. -/
theorem admissibleAt_etaWires_left (hap : MLL.Apart (Below v) (Below v')) :
    AdmissibleAt C v (etaWires C v v') where
  complete _ hπ := leafCoverage_etaWires_left hπ
  rightSigns π hπ h := by
    obtain ⟨π', -, ⟨hs, e⟩ | ⟨-, e⟩⟩ := hasSiteRay_etaWires.mp h
    · rw [← route_eq_of_address e] at hs
      exact Bool.eq_not.mp hs rfl
    · exact address_ne_of_apart hap _ _ e

/-- **And at `C^⊥`.** -/
theorem admissibleAt_etaWires_right (hap : MLL.Apart (Below v) (Below v')) :
    AdmissibleAt C.dual v' (etaWires C v v') where
  complete _ hπ := leafCoverage_etaWires_right hπ
  rightSigns π hπ h := by
    have hπ' : π ∈ C.leafRoutes := by rwa [Formula.leafRoutes_dual] at hπ
    rw [litNeg_dual C hπ'] at h
    obtain ⟨π', -, ⟨-, e⟩ | ⟨hs, e⟩⟩ := hasSiteRay_etaWires.mp h
    · exact address_ne_of_apart hap _ _ e.symm
    · rw [← route_eq_of_address e] at hs
      exact Bool.eq_not.mp hs.symm rfl

/-- **The canonical identity is admissible**, at any two apart addresses. -/
theorem canonicalIdentity_isAdmissible (B : Formula) {b' c : SequentVertex}
    (hap : MLL.Apart (Below b') (Below c)) : IsAdmissible B B b' c (etaWires B.dual b' c) where
  morphism := canonicalIdentity_isMorphism B hap
  input := admissibleAt_etaWires_left hap
  output := by
    have h := admissibleAt_etaWires_right (C := B.dual) hap
    rwa [Formula.dual_dual] at h

end Canonical

/-! ## Units and fixed points (I2) -/

section Fixed

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {a a₀ a₁ b b' c : SequentVertex} {f g u : RawConstellation signature}
  {ρ : SiteRelocation}

/-- **One equation, for each sign**: if the composite of `f : A → B` with `u : B → B` is `f`,
relocated at its output, then `f` has at its output the signs that `u` has. -/
theorem signProfile_of_left_unit
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)]) (hf : IsMorphism A B a b f)
    (hu : IsMorphism B B b' c u) (hρ : ρ.MovesBelow b c)
    (h : PlainSiteEquivalent (wiredCut hMGU B b b' f u) (ρ.relocate f)) :
    signProfile B b f = signProfile B c u := by
  rw [← signProfile_output hMGU hap hf hu, signProfile_plainSite h,
    signProfile_relocate hf.mem.1.2 hρ]

/-- **One equation, for each sign**, at the input: if the composite of `u : A → A` with `g : A → C`
is `g`, relocated at its input, then `g` has at its input the signs that `u` has. -/
theorem signProfile_of_right_unit
    (hap : PlacedApart [(A.dual, a), (A, b), (A.dual, b'), (C, c)]) (hu : IsMorphism A A a b u)
    (hg : IsMorphism A C b' c g) (hρ : ρ.MovesBelow b' a)
    (h : PlainSiteEquivalent (wiredCut hMGU A b b' u g) (ρ.relocate g)) :
    signProfile A.dual b' g = signProfile A.dual a u := by
  rw [← signProfile_input hMGU hap hu hg, signProfile_plainSite h,
    signProfile_relocate hg.mem.1.2 hρ]

/-- **`f : A → B` is left-invariant** under the canonical identity of `B`, at the addresses `b'`
and `c`: the composite of `f` with it is `f`, with its output relocated from `b` to `c` and its
input kept. -/
def IsLeftInvariant (A B : Formula) (a b b' c : SequentVertex)
    (f : RawConstellation signature) : Prop :=
  ∃ ρ : SiteRelocation, Moves ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, c)] ∧
    PlainSiteEquivalent (wiredCut hMGU B b b' f (etaWires B.dual b' c)) (ρ.relocate f)

/-- **`f : A → B` is right-invariant** under the canonical identity of `A`, at the addresses `a₀`
and `a₁`: the composite of it with `f` is `f`, with its input relocated from `a` to `a₀` and its
output kept. -/
def IsRightInvariant (A B : Formula) (a₀ a₁ a b : SequentVertex)
    (f : RawConstellation signature) : Prop :=
  ∃ ρ : SiteRelocation, Moves ρ [(A.dual, a), (B, b)] [(A.dual, a₀), (B, b)] ∧
    PlainSiteEquivalent (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f) (ρ.relocate f)

/-- **I2, at the output**: a left-invariant morphism is admissible at its output. It has the
designated ray at every leaf of `B`, and no active ray of the tests' sign. -/
theorem fixed_point_admissible_left
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)]) (hf : IsMorphism A B a b f)
    (h : IsLeftInvariant hMGU A B a b b' c f) : AdmissibleAt B b f := by
  obtain ⟨ρ, hρ, e⟩ := h
  have hid : IsAdmissible B B b' c (etaWires B.dual b' c) :=
    canonicalIdentity_isAdmissible B (hap.tail.tail.head (B, c) List.mem_cons_self)
  rw [admissibleAt_iff_signProfile, signProfile_of_left_unit hMGU hap hf hid.morphism
    (movesBelow_of_moves_pair hρ).2 e]
  exact admissibleAt_iff_signProfile.mp hid.output

/-- **I2, at the input**: a right-invariant morphism is admissible at its input. -/
theorem fixed_point_admissible_right
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)]) (hf : IsMorphism A B a b f)
    (h : IsRightInvariant hMGU A B a₀ a₁ a b f) : AdmissibleAt A.dual a f := by
  obtain ⟨ρ, hρ, e⟩ := h
  have hid : IsAdmissible A A a₀ a₁ (etaWires A.dual a₀ a₁) :=
    canonicalIdentity_isAdmissible A (hap.head (A, a₁) List.mem_cons_self)
  rw [admissibleAt_iff_signProfile, signProfile_of_right_unit hMGU hap hid.morphism hf
    (movesBelow_of_moves_pair hρ).1 e]
  exact admissibleAt_iff_signProfile.mp hid.input

/-- **I2**: a morphism that is left-invariant and right-invariant is admissible. -/
theorem fixed_point_admissible
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hap' : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)]) (hf : IsMorphism A B a b f)
    (hl : IsLeftInvariant hMGU A B a b b' c f) (hr : IsRightInvariant hMGU A B a₀ a₁ a b f) :
    IsAdmissible A B a b f :=
  ⟨hf, fixed_point_admissible_right hMGU hap' hf hr, fixed_point_admissible_left hMGU hap hf hl⟩

/-! ### The criterion of X2, for both signs -/

/-- **A left identity at `B` has the output signs of every morphism into `B`.** -/
theorem IsLeftIdentity.signProfile_eq (hu : IsLeftIdentity hMGU B b' c u)
    (hf : IsMorphism A B a b f) : signProfile B b f = signProfile B c u := by
  obtain ⟨a₀, b₀, σ, -, hσ, hσf, hap⟩ := exists_fresh_morphism B.dual B
    (hu.morphism.apart.head (B, c) List.mem_cons_self) hf
  obtain ⟨ρ, hρ, h⟩ := hu.law hap hσf
  rw [← signProfile_of_left_unit hMGU hap hσf hu.morphism (movesBelow_of_moves_pair hρ).2 h,
    signProfile_relocate hf.mem.1.2 hσ]

/-- **A right identity at `A` has the input signs of every morphism out of `A`.** -/
theorem IsRightIdentity.signProfile_eq (hu : IsRightIdentity hMGU A a b u)
    (hg : IsMorphism A C b' c g) : signProfile A.dual b' g = signProfile A.dual a u := by
  obtain ⟨b₀, c₀, σ, hσ, -, hσg, hap⟩ := exists_fresh_morphism A.dual A
    (hu.morphism.apart.head (A, b) List.mem_cons_self) hg
  have hap' : PlacedApart [(A.dual, a), (A, b), (A.dual, b₀), (C, c₀)] :=
    placedApart_of_snd_perm hap (List.perm_append_comm (l₁ := [b₀, c₀]) (l₂ := [a, b]))
  obtain ⟨ρ, hρ, h⟩ := hu.law hap' hσg
  rw [← signProfile_of_right_unit hMGU hap' hu.morphism hσg (movesBelow_of_moves_pair hρ).1 h,
    signProfile_relocate hg.mem.1.2 hσ]

/-- **If there is a left identity at `B`, every morphism into `B` is admissible at its output.** -/
theorem IsLeftIdentity.admissibleAt (hu : IsLeftIdentity hMGU B b' c u)
    (hf : IsMorphism A B a b f) : AdmissibleAt B b f := by
  have hid := canonicalIdentity_isAdmissible B (b' := (0, [])) (c := (1, []))
    (apart_of_index (by decide))
  rw [admissibleAt_iff_signProfile, hu.signProfile_eq hMGU hf,
    ← hu.signProfile_eq hMGU hid.morphism]
  exact admissibleAt_iff_signProfile.mp hid.output

/-- **If there is a right identity at `A`, every morphism out of `A` is admissible at its
input.** -/
theorem IsRightIdentity.admissibleAt (hu : IsRightIdentity hMGU A a b u)
    (hg : IsMorphism A C b' c g) : AdmissibleAt A.dual b' g := by
  have hid := canonicalIdentity_isAdmissible A (b' := (0, [])) (c := (1, []))
    (apart_of_index (by decide))
  rw [admissibleAt_iff_signProfile, hu.signProfile_eq hMGU hg,
    ← hu.signProfile_eq hMGU hid.morphism]
  exact admissibleAt_iff_signProfile.mp hid.input

end Fixed

/-! ## Uniqueness of the rays -/

section Unique

open ProbeFormulaAssociativity (placed_memberSign_unique)

/-- **A member that is admissible at a formula has at most one active ray at each of its leaves**,
so exactly one: a member has at most one ray of the members' sign at a site
(`placed_memberSign_unique`). -/
theorem AdmissibleAt.rays_unique {Θ : Placement} {Φ : RawConstellation signature} {C : Formula}
    {w : SequentVertex} (hΘ : PlacedApart Θ) (hΦ : placed Θ Φ) (hc : (C, w) ∈ Θ)
    (h : AdmissibleAt C w Φ) {ℓ : StableSite} (hℓ : formulaSites C w ℓ) {s s' : Bool}
    {k p k' p' : Nat} {t t' : Term signature} (hr : Φ.rayRef k p = some (siteRay s ℓ t))
    (hr' : Φ.rayRef k' p' = some (siteRay s' ℓ t')) : (k, p) = (k', p') := by
  have hs := (admissibleAt_iff_leafSign.mp h ℓ hℓ s).mp ⟨k, p, t, hr⟩
  have hs' := (admissibleAt_iff_leafSign.mp h ℓ hℓ s').mp ⟨k', p', t', hr'⟩
  rw [← placedSign_eq_leafSign hΘ hc hℓ] at hs hs'
  subst hs
  subst hs'
  exact placed_memberSign_unique hΘ hΦ hr hr'

end Unique

end TranscendentalSyntax.MLL.ProbeFrozenCut
