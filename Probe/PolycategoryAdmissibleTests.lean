import Probe.PolycategorySignTest

/-!
# Probe (research only, #58 C3): members that pass the sign test (P9 d′, step 3, (a))

Track P. Every result is [Lean].

**The theorem** (`isAdmissibleArrow_of_placedTest`, and `isAdmissibleArrow_of_signTest` for the sign
test). For every apart placement `Θ`, every member `Φ` of `placed Θ`, and every choice of colours of
the leaves, `Orthogonal (placedSites Θ) (placedTest Θ c) Φ` implies `IsAdmissibleArrow Θ Φ`.
- **The count `2(k⊗ + 1) = n` is not used.** The hand proof used it to make every payload a variable
  (each star holds exactly two leaves, which are in conflict). Here the payloads that matter are
  variables for another reason, which holds for every colour test:
  - *coverage* (`covered_of_colourNoClass`): the test star of a leaf with no ray of the members'
    sign is isolated, so it is a class;
  - *rays of the wrong sign* (`deaden_correspondence`): they are dual to nothing beside the test
    stars, which have the sign of the wrong ray, and a member's ray of the right sign does not unify
    with one of the wrong sign (`placed_testSide`); so they can be made plain, and the counting of
    `PolycategoryColourTests` applies to the rest (`unifiable_and_conflict_of_testSide`);
  - *positive leaves*: no member has a negative ray there (`placed_no_negativeRay_at_atom`);
  - *negative leaves* of `Xᵢ^⊥`: the payload unifies with `i·Y`, as for every member
    (`placed_unifiable_index_negAtom`), and with the constant of the test, so it is a variable, and
    it would unify with the payload of a ray of the wrong sign.
- **For members** (`orthogonal_placedTest_iff_of_placed`): `Φ` passes a colour test exactly when it
  is an admissible arrow, its payloads unify with the colours, and its stars are in conflict.

**The corollary** (`signTest_iff_definable_of_placed`). For every nonempty apart `Θ` with
`2(k⊗ + 1) = n` and every member `Φ`, with no admissibility hypothesis:
`(∃ a definable Φ' with SameErased Φ Φ') ↔ Orthogonal (placedSites Θ) (signTest Θ) Φ`. **The count
is used here**, from the test to the definable arrow only (through `signTest_iff_definable`, in
`no_three_leaves`); it is needed there (`signTest_count_needed`: the fused star).

**The biorthogonal** (`neg` in the universe `𝒰ᵒ_L` of `L = placedSites Θ`).
- `placed_signTest_biorthogonal`: the members that pass the sign test are closed under the
  biorthogonal they generate, as the orthogonal of `placedTests Θ` and `signTest Θ`
  (`neg_signTests_iff`), all in the universe. No count.
- `definable_biorthogonal`: for every nonempty apart `Θ`, the biorthogonal of the definable arrows
  is the definable arrows up to erasing plain rays (`DefinableUpToErased`). With the count these are
  the members that pass the sign test (`definableUpToErased_iff`); without it there is no definable
  arrow, and both sides are empty (`not_neg_neg_false`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
No `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open ProbeFormulaAssociativity (placed_testSide placed_no_negativeRay_at_atom
  placed_unifiable_index_negAtom)
open ProbeFrozenCut (HasSiteRay)

/-! ## The rays of the wrong sign, made plain -/

section Dead

open Classical

variable {L : StableSite → Prop} {s : StableSite → Bool} {V Φ : RawConstellation signature}
  {k p : Nat} {ℓ : StableSite} {t : Term signature}

/-- **A ray of the wrong sign**: the sign that is not `s`'s at its site. -/
def WrongSign (s : StableSite → Bool) (x : Term signature) : Prop :=
  ∃ ℓ t, x = siteRay (!s ℓ) ℓ t

/-- A plain ray for a ray of the wrong sign; every other ray as it is. -/
noncomputable def deadenRay (s : StableSite → Bool) (x : Term signature) : Term signature :=
  if WrongSign s x then .var 0 else x

/-- **`Φ` with its rays of the wrong sign made plain.** -/
noncomputable def deaden (s : StableSite → Bool) (Φ : RawConstellation signature) :
    RawConstellation signature := Φ.mapRays (deadenRay s)

theorem deadenRay_wrong {x : Term signature} (h : WrongSign s x) : PlainTerm (deadenRay s x) := by
  rw [deadenRay, ite_eq_left h]
  exact .var 0

theorem deadenRay_not {x : Term signature} (h : ¬ WrongSign s x) : deadenRay s x = x :=
  ite_eq_right h

theorem not_wrongSign_right : ¬ WrongSign s (siteRay (s ℓ) ℓ t) := by
  rintro ⟨ℓ', t', e⟩
  obtain ⟨e₁, rfl, -⟩ := siteRay_inj e
  cases hs : s ℓ <;> simp [hs] at e₁

theorem rayRef_deaden : (deaden s Φ).rayRef k p = (Φ.rayRef k p).map (deadenRay s) :=
  RawConstellation.rayRef_mapRays _ _ _ _

/-- The rays of the right sign are kept, and no other ray becomes one. -/
theorem rayRef_deaden_right : (deaden s Φ).rayRef k p = some (siteRay (s ℓ) ℓ t) ↔
    Φ.rayRef k p = some (siteRay (s ℓ) ℓ t) := by
  rw [rayRef_deaden]
  constructor
  · intro h
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp h
    by_cases hw : WrongSign s x
    · exact absurd (e ▸ deadenRay_wrong hw) siteRay_not_plain
    · rw [hx, ← e, deadenRay_not hw]
  · intro h
    rw [h, Option.map_some, deadenRay_not not_wrongSign_right]

theorem deaden_isSome : (deaden s Φ k).isSome = (Φ k).isSome := by
  unfold deaden RawConstellation.mapRays
  rw [Option.isSome_map]

/-- **The rays of the wrong sign of a test side are dual to nothing**, beside a vehicle side: making
them plain keeps the links and their solutions. -/
theorem deaden_correspondence (hV : VehicleSide V L fun ℓ => !s ℓ)
    (hT : TestSide Φ L fun ℓ => !s ℓ) :
    (V.disjointUnion Φ).LinkCorrespondence (V.disjointUnion (deaden s Φ))
      selectStable selectStable := by
  -- a ray is kept, or it is dual to nothing and made plain
  have key : ∀ {i : Nat} (r : IndexedRay (V.disjointUnion Φ) i)
      (r' : IndexedRay (V.disjointUnion (deaden s Φ)) i), r.index.val = r'.index.val →
        r'.value = r.value ∨ (PlainTerm r'.value ∧
          ∀ {j : Nat} (q : IndexedRay (V.disjointUnion Φ) j),
            ¬ Dual selectStable r.value q.value) := by
    intro i r r' e
    have h := r.rayRef_eq
    have h' := r'.rayRef_eq
    rw [← e] at h'
    rw [RawConstellation.rayRef_disjointUnion] at h h'
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · simp only [hi, ↓reduceIte] at h h'
      exact .inl (Option.some.inj (h'.symm.trans h))
    · simp only [hi, Nat.one_ne_zero, ↓reduceIte] at h h'
      rw [rayRef_deaden, h] at h'
      have e' : deadenRay s r.value = r'.value := Option.some.inj h'
      by_cases hw : WrongSign s r.value
      · refine .inr ⟨e' ▸ deadenRay_wrong hw, fun {j} q hd => ?_⟩
        rcases frameLink_of_linkedRefs hV hT (a := (i, r.index.val)) (b := (j, q.index.val))
          ⟨_, _, r.rayRef_eq, q.rayRef_eq, hd⟩ with H | H
        · have := H.parity.1
          simp only at this
          omega
        · obtain ⟨ℓ', k, p, k', p', w, t', -, h₂, -, -, eb⟩ := H
          obtain ⟨e₁, e₂⟩ := Prod.mk.inj eb
          rw [Bool.not_not, ← e₂, show k' = i / 2 by omega, h] at h₂
          exact not_wrongSign_right (Option.some.inj h₂ ▸ hw)
      · exact .inl (e'.symm.trans (deadenRay_not hw))
  refine ⟨fun i => ?_, fun r q r' q' er eq => ⟨fun hd => ?_, fun hd => ?_⟩,
    fun r q r' q' er eq hd => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · simp only [RawConstellation.disjointUnion, hi, ↓reduceIte]
    · simp only [RawConstellation.disjointUnion, hi, Nat.one_ne_zero, ↓reduceIte]
      exact RawConstellation.mapRays_shape _ _ _
  · rw [(key r r' er).resolve_right fun h => h.2 q hd,
      (key q q' eq).resolve_right fun h => h.2 r hd.symm]
    exact hd
  · rw [← (key r r' er).resolve_right fun h => not_dual_plain_left h.1 hd,
      ← (key q q' eq).resolve_right fun h => not_dual_plain_right h.1 hd]
    exact hd
  · rw [(key r r' er).resolve_right fun h => h.2 q hd,
      (key q q' eq).resolve_right fun h => h.2 r hd.symm]
    exact fun _ _ _ _ => Iff.rfl

end Dead

/-! ## What the colour test forces on a test side -/

section Members

variable {ls : List StableSite} {L : StableSite → Prop} {s : StableSite → Bool}
  {c : StableSite → Branch} {Φ : RawConstellation signature}

/-- The test stars are a vehicle side. -/
theorem colourStars_vehicleSide (hnd : ls.Nodup) (hL : ∀ ℓ ∈ ls, L ℓ) :
    VehicleSide (colourStars ls s c) L fun ℓ => !s ℓ where
  isSiteRay := fun {k p x} hx => by
    obtain ⟨ℓ, hℓ, -, rfl⟩ := colourStars_rayRef.mp hx
    exact ⟨ℓ, _, hL ℓ (List.mem_iff_getElem?.mpr ⟨k, hℓ⟩), plainTerm_branchTerm _, rfl⟩
  uniq := fun {ℓ k p k' p' w w'} hx hx' => by
    obtain ⟨ℓ₁, h₁, rfl, e₁⟩ := colourStars_rayRef.mp hx
    obtain ⟨ℓ₂, h₂, rfl, e₂⟩ := colourStars_rayRef.mp hx'
    obtain ⟨-, rfl, -⟩ := siteRay_inj e₁
    obtain ⟨-, rfl, -⟩ := siteRay_inj e₂
    rw [getElem?_unique hnd h₁ h₂]

/-- **A colour test is in the universe** of its leaves: it has no link. -/
theorem colourTest_universe (hnd : ls.Nodup) (hL : ∀ ℓ ∈ ls, L ℓ) :
    Universe L (colourTest ls s c) := by
  have hV : VehicleSide (colourStars ls s c) L fun ℓ => !s ℓ := colourStars_vehicleSide hnd hL
  have ray : ∀ {n q : Nat} {x : Term signature}, (colourTest ls s c).rayRef n q = some x →
      PlainTerm x ∨ ∃ ℓ w, L ℓ ∧ PlainTerm w ∧ x = siteRay (!s ℓ) ℓ w := fun {n q x} hx => by
    rw [colourTest, RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · exact .inl (blank_rayRef hx ▸ .var 0)
    · exact .inr (hV.isSiteRay hx)
  have hN : (colourTest ls s c).SupportBelow (2 * (ls.length + 1)) := fun n hn => by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show n = 2 * (n / 2) by omega, colourTest, RawConstellation.disjointUnion_even] at hn
      have := blank_isSome hn
      omega
    · rw [show n = 2 * (n / 2) + 1 by omega, colourTest, RawConstellation.disjointUnion_odd] at hn
      obtain ⟨ℓ, hℓ⟩ := colourStars_isSome.mp hn
      have := (List.getElem?_eq_some_iff.mp hℓ).1
      omega
  refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy hd => ?_) hN,
    fun k p x hx => ?_⟩
  · rcases ray hx with h | ⟨ℓ, w, -, hw, rfl⟩
    · exact not_dual_plain_left h hd
    · rcases ray hy with h | ⟨ℓ', w', -, hw', rfl⟩
      · exact not_dual_plain_right h hd
      · obtain ⟨e, rfl, -⟩ := (dual_siteRay_iff hw hw').mp hd
        exact absurd e (by cases s ℓ <;> decide)
  · rcases ray hx with h | ⟨ℓ, w, hℓ, hw, rfl⟩
    · exact .inr h
    · exact .inl ⟨_, ℓ, w, hℓ, hw, rfl⟩

variable (hnd : ls.Nodup) (hL : ∀ ℓ, ℓ ∈ ls ↔ L ℓ) (hT : TestSide Φ L fun ℓ => !s ℓ)
  (hsupp : ∃ N, Φ.SupportBelow N)
  (hno : ((colourStars ls s c).disjointUnion Φ).NoClass selectStable)
include hnd hL hT hsupp hno

/-- **Coverage**: with no class, each leaf has a ray of the right sign. The test star of a leaf
with none is isolated, so it is a class by itself. -/
theorem covered_of_colourNoClass {ℓ : StableSite} (hℓ : ℓ ∈ ls) :
    ∃ k p t, Φ.rayRef k p = some (siteRay (s ℓ) ℓ t) := by
  refine Classical.byContradiction fun hcon => ?_
  have hV : VehicleSide (colourStars ls s c) L fun ℓ => !s ℓ :=
    colourStars_vehicleSide hnd fun ℓ h => (hL ℓ).mp h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hℓ
  obtain ⟨N, hN⟩ := hsupp
  have hs : (colourStars ls s c).SupportBelow ls.length := fun n hn => by
    obtain ⟨ℓ', h⟩ := colourStars_isSome.mp hn
    exact (List.getElem?_eq_some_iff.mp h).1
  -- no link touches the test star of `ℓ`
  have none_ : ∀ {a b}, ((colourStars ls s c).disjointUnion Φ).LinkedRefs selectStable a b →
      a.1 ≠ 2 * i := fun {a b} hl ha => by
    rcases frameLink_of_linkedRefs hV hT hl with H | H
    · obtain ⟨ℓ', k, p, k', p', w, t, h₁, h₂, -, rfl, -⟩ := H
      obtain ⟨ℓ₁, h, -, e⟩ := colourStars_rayRef.mp h₁
      obtain ⟨-, rfl, -⟩ := siteRay_inj e
      simp only at ha
      obtain rfl : k = i := by omega
      obtain rfl : ℓ = ℓ' := Option.some.inj (hi.symm.trans h)
      exact hcon ⟨k', p', t, by rw [Bool.not_not] at h₂; exact h₂⟩
    · have := H.parity.2
      omega
  have hiso : ((colourStars ls s c).disjointUnion Φ (2 * i)).isSome := by
    rw [RawConstellation.disjointUnion_even]
    exact colourStars_isSome.mpr ⟨ℓ, hi⟩
  refine not_noClass_of_starTree (hs.disjointUnion hN) (frame_atMostOnePartner hV hT) hiso
    (P := (· = 2 * i)) rfl
    (fun a b hl => ⟨fun h => absurd h (none_ hl), fun h => absurd h (none_ hl.symm)⟩)
    (fun a b hl ha => absurd ha (none_ hl)) (fun a b a' b' hl _ ha => absurd ha (none_ hl))
    (fun j hj hne _ => absurd hj hne) Term.var (fun p x j q y hx hy hd => ?_) hno
  exact absurd rfl (none_ (a := (2 * i, p)) (b := (j, q)) ⟨x, y, hx, hy, hd⟩)

/-- With no class, `Φ` with its rays of the wrong sign made plain is a colour side. -/
theorem deaden_colourSide : ColourSide ls s (deaden s Φ) where
  nodup := hnd
  support := hsupp.imp fun N h i hi => h i (by rw [← deaden_isSome (s := s)]; exact hi)
  shape := fun {k p x} hx => by
    rw [rayRef_deaden] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    by_cases hw : WrongSign s y
    · exact .inl (deadenRay_wrong hw)
    · rw [deadenRay_not hw]
      rcases hT.loc k p y hy with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
      · obtain rfl : b = s ℓ := by
          refine Classical.byContradiction fun hb => hw ⟨ℓ, t, ?_⟩
          rw [Bool.eq_not.mpr hb]
        exact .inr ⟨ℓ, t, (hL ℓ).mpr hℓ, ht, rfl⟩
      · exact .inl hp
  unique := fun {ℓ k p k' p' t t'} hx hx' =>
    hT.uniq (ℓ := ℓ) (t := t) (t' := t') (by simpa using rayRef_deaden_right.mp hx)
      (by simpa using rayRef_deaden_right.mp hx')
  held := fun ℓ hℓ => by
    obtain ⟨k, p, t, h⟩ := covered_of_colourNoClass hnd hL hT hsupp hno hℓ
    exact ⟨k, p, t, rayRef_deaden_right.mpr h⟩

/-- **With no class, the payloads of the right sign unify with the colours of their leaves, and each
star is in conflict**: the rays of the wrong sign are dual to nothing, so they can be made plain
(`deaden_correspondence`). -/
theorem unifiable_and_conflict_of_testSide :
    (∀ {k p : Nat} {ℓ : StableSite} {t : Term signature},
      Φ.rayRef k p = some (siteRay (s ℓ) ℓ t) → Unifiable (branchTerm (c ℓ)) t) ∧
      ∀ k, (Φ k).isSome → ConflictAt s c Φ k := by
  have hside := deaden_colourSide hnd hL hT hsupp hno
  have hno' := (deaden_correspondence
    (colourStars_vehicleSide (c := c) hnd fun ℓ h => (hL ℓ).mp h) hT).noClass hno
  refine ⟨fun hr => unifiable_of_colourNoClass hside hno' (rayRef_deaden_right.mpr hr),
    fun k hk => ?_⟩
  obtain ⟨p, p', ℓ, ℓ', x, h, h', hc⟩ := conflict_of_colourNoClass hside hno' (k := k)
    (by rw [deaden_isSome]; exact hk)
  exact ⟨p, p', ℓ, ℓ', x, rayRef_deaden_right.mp h, rayRef_deaden_right.mp h', hc⟩

end Members

/-! ## Members that pass a colour test, with the count, are admissible -/

section Placement

open Classical

variable {Θ : Placement} {Φ : RawConstellation signature} {c : StableSite → Branch}

/-- **A member that passes a colour test** holds every leaf, with a payload that unifies with the
leaf's colour, and each of its stars is in conflict. -/
theorem colourNoClass_of_placedTest (hΘ : PlacedApart Θ) (h : placed Θ Φ)
    (hT : Orthogonal (placedSites Θ) (placedTest Θ c) Φ) :
    (∀ ℓ, placedSites Θ ℓ → ∃ k p t, Φ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t) ∧
        Unifiable (branchTerm (c ℓ)) t) ∧
      ∀ k, (Φ k).isSome → ConflictAt (placedSign Θ) c Φ k := by
  have hno := (blank_union_singleClass_iff _ Φ).mp hT.2
  have hside := placed_testSide hΘ h
  have hsupp : ∃ N, Φ.SupportBelow N := h.1.1.1
  have hfacts := unifiable_and_conflict_of_testSide (leafList_nodup hΘ) (fun ℓ => mem_leafList)
    hside hsupp hno
  refine ⟨fun ℓ hℓ => ?_, hfacts.2⟩
  obtain ⟨k, p, t, hr⟩ := covered_of_colourNoClass (leafList_nodup hΘ) (fun ℓ => mem_leafList)
    hside hsupp hno (mem_leafList.mpr hℓ)
  exact ⟨k, p, t, hr, hfacts.1 hr⟩

theorem not_unifiable_index_branchTerm (i : Nat) (b : Branch) :
    ¬ Unifiable (dot (indexTerm i) X) (branchTerm b) := by
  rintro ⟨α, β, e⟩
  rw [subst_branchTerm] at e
  cases b <;>
  · injection e with h
    injection h with h'
    omega

/-- **A member that passes a colour test is an admissible arrow**, for any colours of the leaves and
any apart placement: no count. Each leaf has its ray of the members' sign (coverage). No member has
a negative ray at a positive leaf (`placed_no_negativeRay_at_atom`). At a negative leaf of `Xᵢ^⊥`
the payload unifies with `i·Y`, as it does for every member (`placed_unifiable_index_negAtom`), and
with the constant of the test, so it is a variable, which would unify with the payload of a ray of
the wrong sign there. -/
theorem isAdmissibleArrow_of_placedTest (hΘ : PlacedApart Θ) (h : placed Θ Φ)
    (hT : Orthogonal (placedSites Θ) (placedTest Θ c) Φ) : IsAdmissibleArrow Θ Φ := by
  obtain ⟨hcov, -⟩ := colourNoClass_of_placedTest hΘ h hT
  refine ⟨⟨hΘ, h⟩, fun C hC =>
    ProbeFrozenCut.admissibleAt_iff_leafSign.mpr fun ℓ hℓ b => ?_⟩
  rw [← placedSign_eq_leafSign hΘ hC hℓ]
  obtain ⟨k, p, t, hr, hu⟩ := hcov ℓ ⟨C, hC, hℓ⟩
  refine ⟨fun ⟨k', p', t', ht⟩ => ?_, fun e => ⟨k, p, t, e ▸ hr⟩⟩
  refine Classical.byContradiction fun hb => ?_
  have e : b = !placedSign Θ ℓ := Bool.eq_not.mpr hb
  subst e
  obtain ⟨L, v, hl⟩ := exists_literalAt C.1 C.2 ℓ hℓ
  have hs := placedSign_eq_literalSign hΘ ⟨C, hC, _, hl⟩
  rcases atom_or_negAtom_of_literalAt hl with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [hs] at ht
    obtain ⟨j, hj⟩ := exists_negAtomAt_of_isNegativeLeaf C.1.dual C.2 ℓ
      (by rw [isNegativeLeaf_of_literalAt (literalAt_dual hl)]; rfl)
    exact placed_no_negativeRay_at_atom hΘ h hC hj ht
  · have hi := placed_unifiable_index_negAtom hΘ h hC hl (by rw [hs] at hr; exact hr)
    rcases var_or_eq_of_unifiable hu with ⟨x, rfl⟩ | rfl
    · exact (placed_testSide hΘ h).free (by rw [Bool.not_not]; exact hr) ht (unifiable_var x _)
    · exact not_unifiable_index_branchTerm i _ hi

/-- **Orthogonality of a member to a colour test**, with no admissibility hypothesis: the member is
an admissible arrow, its payloads unify with the colours, and its stars are in conflict. No
count. -/
theorem orthogonal_placedTest_iff_of_placed (hΘ : PlacedApart Θ) (h : placed Θ Φ) :
    Orthogonal (placedSites Θ) (placedTest Θ c) Φ ↔ IsAdmissibleArrow Θ Φ ∧
      (∀ k p ℓ t, Φ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t) →
        Unifiable (branchTerm (c ℓ)) t) ∧
      ∀ k, (Φ k).isSome → ConflictAt (placedSign Θ) c Φ k := by
  constructor
  · intro hT
    have hadm := isAdmissibleArrow_of_placedTest hΘ h hT
    exact ⟨hadm, (orthogonal_placedTest_iff hΘ hadm).mp hT⟩
  · rintro ⟨hadm, hT⟩
    exact (orthogonal_placedTest_iff hΘ hadm).mpr hT

/-- **The sign test makes a member admissible**, for every apart placement. -/
theorem isAdmissibleArrow_of_signTest (hΘ : PlacedApart Θ) (h : placed Θ Φ)
    (hT : Orthogonal (placedSites Θ) (signTest Θ) Φ) : IsAdmissibleArrow Θ Φ :=
  isAdmissibleArrow_of_placedTest hΘ h hT

/-- **The sign test for members**: for every nonempty apart placement with `2(k⊗ + 1) = n` and every
member `Φ`, there is a definable arrow `Φ'` with `Φ ~E Φ'` exactly when `Φ` passes the sign test.
No admissibility hypothesis. The count is used from the test to the definable arrow only. -/
theorem signTest_iff_definable_of_placed (hΘ : PlacedApart Θ) (hne : Θ ≠ [])
    (hn : 2 * (placedTensors Θ + 1) = placedLeaves Θ) (h : placed Θ Φ) :
    (∃ Φ', IsDefinableArrow Θ Φ' ∧ SameErased Φ Φ') ↔
      Orthogonal (placedSites Θ) (signTest Θ) Φ := by
  constructor
  · rintro ⟨Φ', hd, e⟩
    rw [orthogonal_sameErased_iff e]
    exact orthogonal_signTest_of_definable hΘ hd
  · intro hT
    exact (signTest_iff_definable hne (isAdmissibleArrow_of_signTest hΘ h hT) hn).mpr hT

/-! ## The biorthogonal of the definable arrows -/

/-- **The definable arrows up to erasing plain rays.** -/
def DefinableUpToErased (Θ : Placement) (Φ : RawConstellation signature) : Prop :=
  ∃ Φ', IsDefinableArrow Θ Φ' ∧ SameErased Φ Φ'

/-- **The tests of the placement and the sign test.** -/
def signTests (Θ : Placement) : PreBehaviour signature :=
  fun T => placedTests Θ T ∨ T = signTest Θ

/-- The members that pass the sign test are the orthogonal of the tests and the sign test. -/
theorem neg_signTests_iff : neg (placedSites Θ) (signTests Θ) Φ ↔
    placed Θ Φ ∧ Orthogonal (placedSites Θ) (signTest Θ) Φ :=
  ⟨fun h => ⟨⟨h.1, fun T hT => h.2 T (.inl hT)⟩, h.2 _ (.inr rfl)⟩,
    fun h => ⟨h.1.1, fun T hT => hT.elim (h.1.2 T) (fun e => e ▸ h.2)⟩⟩

/-- **The members that pass the sign test are closed under the biorthogonal they generate** in the
universe of the placement: they are the orthogonal of tests in the universe. No count. -/
theorem placed_signTest_biorthogonal (hΘ : PlacedApart Θ) :
    neg (placedSites Θ) (neg (placedSites Θ)
        fun Φ => placed Θ Φ ∧ Orthogonal (placedSites Θ) (signTest Θ) Φ) =
      fun Φ => placed Θ Φ ∧ Orthogonal (placedSites Θ) (signTest Θ) Φ := by
  have e : (fun Φ => placed Θ Φ ∧ Orthogonal (placedSites Θ) (signTest Θ) Φ) =
      neg (placedSites Θ) (signTests Θ) := funext fun Φ => propext neg_signTests_iff.symm
  rw [e]
  refine neg_neg_neg _ _ fun T hT => ?_
  rcases hT with hT | rfl
  · exact ProbeBlockDecomposition.placedTests_universe hΘ hT
  · exact colourTest_universe (leafList_nodup hΘ) fun ℓ h => mem_leafList.mp h

/-- **With the count, the definable arrows up to erasing plain rays are the members that pass the
sign test.** The count is used from the test to the definable arrow only. -/
theorem definableUpToErased_iff (hΘ : PlacedApart Θ) (hne : Θ ≠ [])
    (hn : 2 * (placedTensors Θ + 1) = placedLeaves Θ) :
    DefinableUpToErased Θ Φ ↔ placed Θ Φ ∧ Orthogonal (placedSites Θ) (signTest Θ) Φ := by
  refine ⟨fun hd => ?_, fun h => (signTest_iff_definable_of_placed hΘ hne hn h.1).mpr h.2⟩
  obtain ⟨Φ', hd', e⟩ := id hd
  have hΦ : placed Θ Φ := (placed_sameErased_iff e Θ).mpr hd'.admissible.arrow.mem
  exact ⟨hΦ, (signTest_iff_definable_of_placed hΘ hne hn hΦ).mp hd⟩

/-- **Nothing is in the biorthogonal of nothing**: no constellation is orthogonal both to `∅` and to
`[X]`. -/
theorem not_neg_neg_false {L : StableSite → Prop} : ¬ neg L (neg L fun _ => False) Φ := by
  intro h
  have h₁ : neg L (fun _ => False) (emptyConstellation signature) :=
    ⟨empty_universe L, fun _ hf => hf.elim⟩
  have h₂ : neg L (fun _ => False) (colourTest [] (fun _ => true) fun _ => .left) :=
    ⟨colourTest_universe .nil (by simp), fun _ hf => hf.elim⟩
  obtain ⟨d, -⟩ := (h.2 _ h₁).2
  exact (blank_union_singleClass_iff _ Φ).mp (h.2 _ h₂).2 d

/-- **The biorthogonal of the definable arrows is the definable arrows up to erasing plain rays**,
for every nonempty apart placement. With the count it is the members that pass the sign test
(`definableUpToErased_iff`); without it there is no definable arrow
(`pairing_count_of_wireShaped`), and both sides are empty. -/
theorem definable_biorthogonal (hΘ : PlacedApart Θ) (hne : Θ ≠ []) :
    neg (placedSites Θ) (neg (placedSites Θ) (IsDefinableArrow Θ)) = DefinableUpToErased Θ := by
  funext Φ
  refine propext ⟨fun h => ?_, fun ⟨Φ', hd, e⟩ => ?_⟩
  · by_cases hn : 2 * (placedTensors Θ + 1) = placedLeaves Θ
    · rw [definableUpToErased_iff hΘ hne hn]
      refine (congrFun (placed_signTest_biorthogonal hΘ) Φ).mp ?_
      refine PreBehaviour.orthogonalIn_antitone (PreBehaviour.orthogonalIn_antitone
        fun Φ' hd => ?_) Φ h
      exact ⟨hd.admissible.arrow.mem, orthogonal_signTest_of_definable hΘ hd⟩
    · refine (not_neg_neg_false (L := placedSites Θ) (Φ := Φ) ?_).elim
      refine PreBehaviour.orthogonalIn_antitone (PreBehaviour.orthogonalIn_antitone
        fun Φ' hd => ?_) Φ h
      exact hn (pairing_count_of_wireShaped hΘ hne hd.admissible hd.wires)
  · refine ⟨((placed_sameErased_iff e Θ).mpr hd.admissible.arrow.mem).1, fun T hT => ?_⟩
    exact (orthogonal_sameErased_iff e _ _).mpr (hT.2 Φ' hd).symm

end Placement

end TranscendentalSyntax.MLL.ProbeMultiplicative
