import Probe.AdmissibleSeparation

/-!
# Research probe (#58, C3), review 29: Theorem D4, (i) ⇒ (iii), the shape

**Never merged into main.** Part of the probe of review 29 on R00 separation and the reusable
objects, branch `research/c3-r00-separation`.

Agent D's proof of D4 (i) ⇒ (iii) (§5), steps 1–5, for admissible `δ ∈ 𝐀(A; A, A)` and
`ε ∈ 𝐀(A; )` with `ε ∘_b δ ~E id_A` and `σ·δ ~E δ` (`CounitCocomm`, `Probe.R00Statements`).
- **Step 1, the counts** (`starCount_copy`, `starCount_discard`): `δ` has `p + 2t + 1` stars and
  `ε` has `p + 1`, for `A` with `p` pars and `t` tensors (main's `admissible_starCount`).

The remaining steps are stated below as propositions (`D4SymmetryStatement`,
`D4TriplesStatement`, `D4ShapeStatement`, `D4PayloadStatement`, `D4SignStatement`); which of them
are proved is recorded at each.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.ProbeR00

open SourceStellar
open LocalisedStellar

/-! ## The counts -/

section Counts

theorem tensorCount_dual : ∀ C : Formula, tensorCount C.dual = parCount C
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by
      simp only [Formula.dual, tensorCount, parCount, tensorCount_dual a, tensorCount_dual b]
  | .par a b => by
      simp only [Formula.dual, tensorCount, parCount, tensorCount_dual a, tensorCount_dual b]

/-- **A formula's leaves are its connectives plus one.** -/
theorem leafCount_eq : ∀ C : Formula, leafCount C = tensorCount C + parCount C + 1
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by
      simp only [leafCount, tensorCount, parCount, leafCount_eq a, leafCount_eq b]
      omega
  | .par a b => by
      simp only [leafCount, tensorCount, parCount, leafCount_eq a, leafCount_eq b]
      omega

/-- **The copy placement** `A^⊥, A, A` at the roots `0, 1, 2`. -/
abbrev copyPlacement (A : Formula) : Placement := rootPlacement [A.dual, A, A] 0

/-- **The counit placement** `A^⊥` at the root `0`. -/
abbrev discardPlacement (A : Formula) : Placement := rootPlacement [A.dual] 0

theorem placedTensors_copy (A : Formula) :
    placedTensors (copyPlacement A) = parCount A + 2 * tensorCount A := by
  simp only [placedTensors, rootPlacement, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, tensorCount_dual]
  omega

theorem placedTensors_discard (A : Formula) :
    placedTensors (discardPlacement A) = parCount A := by
  simp only [placedTensors, rootPlacement, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, tensorCount_dual]
  omega

/-- **Step 1, `δ`'s stars**: `p + 2t + 1`. -/
theorem starCount_copy {A : Formula} {δ : RawConstellation signature}
    (h : IsAdmissibleArrow (copyPlacement A) δ) {M : Nat} (hM : δ.SupportBelow M) :
    starCount M δ = parCount A + 2 * tensorCount A + 1 := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (copyPlacement A)
  rw [admissible_starCount h.arrow.apart (by simp [rootPlacement]) h hM hN, placedTensors_copy]

/-- **Step 1, `ε`'s stars**: `p + 1`. -/
theorem starCount_discard {A : Formula} {ε : RawConstellation signature}
    (h : IsAdmissibleArrow (discardPlacement A) ε) {M : Nat} (hM : ε.SupportBelow M) :
    starCount M ε = parCount A + 1 := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (discardPlacement A)
  rw [admissible_starCount h.arrow.apart (by simp [rootPlacement]) h hM hN, placedTensors_discard]

end Counts

/-! ## The star partition of a frozen contraction, off the interface -/

section FrozenPartition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {R : RawConstellation signature} {L S : StableSite → Prop} {N : Nat}
  (H : SolvableForest R (siteColours L) N)

theorem subst_siteRay (θ : Nat → Term signature) (b : Bool) (ℓ : StableSite) (t : Term signature) :
    Term.subst θ (siteRay b ℓ t) = siteRay b ℓ (Term.subst θ t) := rfl

/-- **Colour erasure always gives a plain term.** -/
theorem plainTerm_underlying : ∀ t : Term signature, PlainTerm (Term.underlying t)
  | .var x => .var x
  | .app _ args => PlainTerm.app _ _ fun i => plainTerm_underlying (args i)

/-- **A site ray off the interface has no partner.** -/
theorem not_dual_outside {b : Bool} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t)
    (hℓ : ¬ L ℓ) (y : Term signature) : ¬ Dual (siteColours L) (siteRay b ℓ t) y :=
  fun hd => hℓ ((hasSelectedColour_siteRay_iff ht).mp hd.1)

include H in
/-- **A ray off the interface of a star that `o` reaches is in the frozen contraction's star of
`o`'s component**, with its sign and site. -/
theorem holdsSite_frozen_of_linkReach (hloc : Located S R) {s : StableSite → Bool}
    (o : R.Occurrence) {a : Nat × Nat} {ℓ : StableSite} {t : Term signature}
    (ha : R.rayRef a.1 a.2 = some (siteRay (s ℓ) ℓ t)) (hℓ : ¬ L ℓ)
    (hr : R.LinkReach (siteColours L) o.val a.1) :
    HoldsSite (frozenContraction hMGU L R) s (forestClass H o).val.val.natCode ℓ := by
  have ht : PlainTerm t := (hloc.rayRef_siteRay ha).1
  obtain ⟨q, hq, -⟩ := (contracted_star_rays hMGU H o).2.2.2 a _ ha hr
    (fun _ y _ hd => not_dual_outside ht hℓ y hd)
  have h1 := (contracted_star_rays hMGU H o).1 q
  rw [hq, ha] at h1
  refine ⟨q.val, Term.subst (vertexSubst hMGU (forestClass H o)
    (freePortAt (forestClass H o) q).val.vertex) t, ?_⟩
  rw [frozenContraction_rayRef, h1]
  simp only [Option.map_some, subst_siteRay]
  exact congrArg some (freezeRay_of_not_selected fun hs => hℓ ((hasSelectedColour_siteRay_iff
    (ht.subst_closed _ (plainTerm_vertexSubst hMGU _ _))).mp hs))

include H in
/-- **A site ray off the interface in the frozen contraction comes from a star of its component**,
with its sign and site. -/
theorem exists_origin_of_holdsSite_frozen (hloc : Located S R) {s : StableSite → Bool} {k : Nat}
    {ℓ : StableSite} (h : HoldsSite (frozenContraction hMGU L R) s k ℓ) :
    ∃ (o : R.Occurrence) (a : Nat × Nat) (t : Term signature),
      (forestClass H o).val.val.natCode = k ∧ R.LinkReach (siteColours L) o.val a.1 ∧
        R.rayRef a.1 a.2 = some (siteRay (s ℓ) ℓ t) := by
  obtain ⟨p, u, hp⟩ := h
  obtain ⟨o, a, x, hk, hr, hx, -, hy⟩ := frozenContraction_ray_origin hMGU H hp
  rcases hloc _ _ _ hx with ⟨b, ℓ', t, -, ht, rfl⟩ | hpl
  · rw [subst_siteRay] at hy
    have hpt : PlainTerm (Term.subst (principalSubst hMGU H a.1) t) :=
      ht.subst_closed _ (plainTerm_principalSubst hMGU H a.1)
    by_cases hsel : L ℓ'
    · have hs : HasSelectedColour (siteColours L) (siteRay b ℓ' (Term.subst (principalSubst hMGU H a.1) t)) :=
        (hasSelectedColour_siteRay_iff hpt).mpr hsel
      unfold freezeRay at hy
      rw [ite_eq_left hs] at hy
      exact absurd (hy ▸ plainTerm_underlying _) siteRay_not_plain
    · have hs : ¬ HasSelectedColour (siteColours L)
          (siteRay b ℓ' (Term.subst (principalSubst hMGU H a.1) t)) :=
        fun h' => hsel ((hasSelectedColour_siteRay_iff hpt).mp h')
      rw [freezeRay_of_not_selected hs] at hy
      obtain ⟨rfl, rfl, -⟩ := siteRay_inj hy
      exact ⟨o, a, t, hk, hr, hx⟩
  · have hpl' : PlainTerm (Term.subst (principalSubst hMGU H a.1) x) :=
      hpl.subst_closed _ (plainTerm_principalSubst hMGU H a.1)
    rw [freezeRay_of_not_selected (PlainTerm.not_hasSelectedColour hpl')] at hy
    exact absurd (hy ▸ hpl') siteRay_not_plain

include H in
/-- **The star partition of a frozen contraction, off the interface, is reachability**: two sites
off the interface are in one star exactly when the stars of the union holding them reach each
other. -/
theorem starPartition_frozen_iff (hloc : Located S R) {s : StableSite → Bool} {ℓ ℓ' : StableSite}
    (hℓ : ¬ L ℓ) (hℓ' : ¬ L ℓ') :
    starPartition (frozenContraction hMGU L R) s ℓ ℓ' ↔
      ∃ (a a' : Nat × Nat) (t t' : Term signature), R.rayRef a.1 a.2 = some (siteRay (s ℓ) ℓ t) ∧
        R.rayRef a'.1 a'.2 = some (siteRay (s ℓ') ℓ' t') ∧
          R.LinkReach (siteColours L) a.1 a'.1 := by
  constructor
  · rintro ⟨k, h, h'⟩
    obtain ⟨o, a, t, hk, hr, ha⟩ := exists_origin_of_holdsSite_frozen hMGU H hloc h
    obtain ⟨o', a', t', hk', hr', ha'⟩ := exists_origin_of_holdsSite_frozen hMGU H hloc h'
    have hc : forestClass H o = forestClass H o' :=
      RayInjectiveCorrectSaturatedDiagram.natCode_injective (hk.trans hk'.symm)
    have hoo := (forestClass_eq_iff H o o').mp hc
    exact ⟨a, a', t, t', ha, ha', hr.symm.trans (hoo.trans hr')⟩
  · rintro ⟨a, a', t, t', ha, ha', hr⟩
    let o : R.Occurrence := ⟨a.1, RawConstellation.isSome_of_rayRef ha⟩
    exact ⟨_, holdsSite_frozen_of_linkReach hMGU H hloc o ha hℓ .refl,
      holdsSite_frozen_of_linkReach hMGU H hloc o ha' hℓ' hr⟩

end FrozenPartition

/-! ## The remaining steps of (i) ⇒ (iii), as statements -/

section Remaining

/-- **Step 2, symmetry**: `σ·δ ~E δ` makes `δ`'s star partition invariant under the exchange of the
two outputs; for the star of an input leaf, it holds `π'@1` exactly when it holds `π'@2`. -/
def D4SymmetryStatement : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
    (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε →
    ∀ π π', π ∈ A.leafRoutes → π' ∈ A.leafRoutes →
      (starPartition δ (placedSign (copyPlacement A)) (.address (0, π)) (.address (1, π')) ↔
        starPartition δ (placedSign (copyPlacement A)) (.address (0, π)) (.address (2, π')))

/-- **Step 3, the counit law's partition**: the block of `π@0` in `ε ∘_b δ` is the wire
`{π@0, π@1}`. -/
def D4CounitPartitionStatement : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
    (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε →
    ∀ π, π ∈ A.leafRoutes → ∀ ℓ,
      (starPartition (repComp hMGU A [] [] [A.dual, A] [] ε δ)
          (placedSign (rootPlacement [A.dual, A] 0)) (.address (0, π)) ℓ ↔
        ℓ = .address (0, π) ∨ ℓ = .address (1, π))

/-- **Step 4, triples**: the star of `δ` holding `π@0` holds exactly `π@0`, `π@1` and `π@2`. -/
def D4TriplesStatement : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
    (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε →
    ∀ π, π ∈ A.leafRoutes → ∀ k, HoldsSite δ (placedSign (copyPlacement A)) k (.address (0, π)) →
      ∀ ℓ, (HoldsSite δ (placedSign (copyPlacement A)) k ℓ ↔
        ℓ = .address (0, π) ∨ ℓ = .address (1, π) ∨ ℓ = .address (2, π))

/-- **Step 5, no tensor**: `A` is a `⅋` of literals. -/
def D4NoTensorStatement : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
    (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε → tensorCount A = 0

/-- **Step 6, the payloads**: one variable in each triple of `δ`, and a variable in each star of
`ε` (the generic point). -/
def D4PayloadStatement : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
    (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε →
    ∀ π, π ∈ A.leafRoutes →
      (∃ x, ∀ i, i < 3 → payloadAt δ (placedSign (copyPlacement A)) (.address (i, π)) = .var x) ∧
        ∃ w, payloadAt ε (placedSign (discardPlacement A)) (.address (0, π)) = .var w

/-- **Step 7, the signs**: every literal of `A` is negative, so `A` is a `⅋` of negative literals. -/
def D4SignStatement : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula)
    (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε → IsNegPar A

end Remaining

/-! ## Step 2: symmetry -/

section Symmetry

/-- **`~E` keeps the star partition.** -/
theorem starPartition_of_erasedEquivalent {X Y : RawConstellation signature}
    (h : ErasedEquivalent X Y) (s : StableSite → Bool) : starPartition X s = starPartition Y s := by
  rw [← starPartition_erasePlain (Φ := X), ← starPartition_erasePlain (Φ := Y)]
  exact (starPartition_presentationEquivalent (erasedEquivalent_iff_presentationEquivalent.mp h)
    s).symm

/-- **A relocated located constellation holds the image of a site exactly when it held the site**,
with the signs read at the image. -/
theorem holdsSite_relocate_iff {ρ : SiteRelocation} {Φ : RawConstellation signature}
    {S : StableSite → Prop} (hl : Located S Φ) {s : StableSite → Bool} {k : Nat}
    {ℓ : StableSite} :
    HoldsSite (ρ.relocate Φ) s k (ρ.map ℓ) ↔ HoldsSite Φ (fun z => s (ρ.map z)) k ℓ :=
  ⟨fun ⟨p, t, h⟩ => ⟨p, t, (rayRef_relocate_iff (ρ := ρ) hl).mp h⟩,
    fun ⟨p, t, h⟩ => ⟨p, t, (rayRef_relocate_iff (ρ := ρ) hl).mpr h⟩⟩

theorem starPartition_relocate_iff {ρ : SiteRelocation} {Φ : RawConstellation signature}
    {S : StableSite → Prop} (hl : Located S Φ) {s : StableSite → Bool} {x y : StableSite} :
    starPartition (ρ.relocate Φ) s (ρ.map x) (ρ.map y) ↔
      starPartition Φ (fun z => s (ρ.map z)) x y := by
  simp only [starPartition, holdsSite_relocate_iff hl]

/-- **The star partition at two sites sees the signs there only.** -/
theorem starPartition_congr_sign {Φ : RawConstellation signature} {s s' : StableSite → Bool}
    {x y : StableSite} (hx : s x = s' x) (hy : s y = s' y) :
    starPartition Φ s x y ↔ starPartition Φ s' x y := by
  simp only [starPartition, HoldsSite, hx, hy]

/-- **The naming of the swap of the two outputs.** -/
abbrev swapPos (A : Formula) : List (Formula × Nat) := (ListIso.swap [A.dual] [A] [A] []).pos

/-- **The relocation of the swap.** -/
noncomputable abbrev swapRel (A : Formula) : SiteRelocation :=
  moveRel (rootsAt ((swapPos A).map Prod.fst).zipIdx) (rootsAt (swapPos A))

/-- **The swap fixes the input and exchanges the two outputs.** -/
theorem swapRel_moves (A : Formula) : (swapRel A).MovesBelow (0, []) (0, []) ∧
    (swapRel A).MovesBelow (1, []) (2, []) ∧ (swapRel A).MovesBelow (2, []) (1, []) := by
  have hm : MovesPlacement (swapRel A) [(A.dual, (0, [])), (A, (1, [])), (A, (2, []))]
      [(A.dual, (0, [])), (A, (2, [])), (A, (1, []))] :=
    named_moves (Q := swapPos A) (ListIso.nodup _)
  cases hm with
  | cons _ h₀ hm =>
      cases hm with
      | cons _ h₁ hm =>
          cases hm with
          | cons _ h₂ _ => exact ⟨h₀, h₁, h₂⟩

theorem leafSign_copy {A : Formula} (hΘ : PlacedApart (copyPlacement A)) {π : List Branch}
    (hπ : π ∈ A.leafRoutes) {i : Nat} (hi : i = 1 ∨ i = 2) :
    placedSign (copyPlacement A) (.address (i, π)) = !isNegativeRoute A π := by
  have hc : (A, ((i, []) : SequentVertex)) ∈ copyPlacement A := by
    rcases hi with rfl | rfl <;> simp [rootPlacement]
  have hs : formulaSites A (i, []) (.address (i, π)) := by
    have := formulaSites_of_route A (i, []) hπ
    simpa using this
  rw [placedSign_eq_leafSign hΘ hc hs]
  have := leafSign_route A (i, []) hπ
  simpa using this

/-- **Step 2, symmetry** (`D4SymmetryStatement`). -/
theorem copy_symmetry : D4SymmetryStatement := by
  intro hMGU A δ ε h π π' hπ hπ'
  obtain ⟨h₀, h₁, h₂⟩ := swapRel_moves A
  have e₀ : (swapRel A).map (.address (0, π)) = .address (0, π) := by
    have := h₀ π
    simpa using this
  have e₁ : (swapRel A).map (.address (1, π')) = .address (2, π') := by
    have := h₁ π'
    simpa using this
  have hP := starPartition_of_erasedEquivalent h.2.2.2 (placedSign (copyPlacement A))
  have hl : Located (placedSites (copyPlacement A)) δ := h.1.arrow.mem.1.2
  have hΘ := h.1.arrow.apart
  have key := starPartition_relocate_iff (ρ := swapRel A) (s := placedSign (copyPlacement A))
    (x := .address (0, π)) (y := .address (1, π')) hl
  rw [e₀, e₁] at key
  have hnamed : named (swapPos A) δ = (swapRel A).relocate δ := rfl
  rw [← hnamed, hP] at key
  rw [key]
  refine starPartition_congr_sign (by rw [e₀]) ?_
  rw [e₁, leafSign_copy hΘ hπ' (.inr rfl), leafSign_copy hΘ hπ' (.inl rfl)]

end Symmetry

/-! ## Step 3: the counit law's partition is the identity's -/

section Identity

theorem pairEnds_getElem?_even : ∀ (l : List (SignedSite × SignedSite)) (i : Nat),
    (pairEnds l)[2 * i]? = (l[i]?).map Prod.fst
  | [], _ => by simp [pairEnds]
  | _ :: _, 0 => by simp [pairEnds]
  | e :: l, i + 1 => by
      rw [show 2 * (i + 1) = 2 * i + 2 by omega]
      simp only [pairEnds, List.getElem?_cons_succ]
      exact pairEnds_getElem?_even l i

theorem pairEnds_getElem?_odd : ∀ (l : List (SignedSite × SignedSite)) (i : Nat),
    (pairEnds l)[2 * i + 1]? = (l[i]?).map Prod.snd
  | [], _ => by simp [pairEnds]
  | _ :: _, 0 => by simp [pairEnds]
  | e :: l, i + 1 => by
      rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega]
      simp only [pairEnds, List.getElem?_cons_succ]
      exact pairEnds_getElem?_odd l i

/-- **The star `k` of a list of binary stars holds the sites of the two ends of the `k`-th pair.** -/
theorem holdsSite_ofPairs_iff {l : List (SignedSite × SignedSite)} {s : StableSite → Bool}
    {k : Nat} {ℓ : StableSite} :
    HoldsSite (ofPairs l) s k ℓ ↔ ∃ e, l[k]? = some e ∧ (e.1 = (s ℓ, ℓ) ∨ e.2 = (s ℓ, ℓ)) := by
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨hp, y, hy, ey⟩ := rayRef_ofPairs_lt h
    obtain ⟨e₁, e₂, -⟩ := siteRay_inj (ey : siteRay (s ℓ) ℓ t = siteRay y.1 y.2 X)
    have hy' : y = (s ℓ, ℓ) := Prod.ext e₁.symm e₂.symm
    subst hy'
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · rw [Nat.add_zero, pairEnds_getElem?_even] at hy
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp hy
      exact ⟨e, he, .inl he'⟩
    · rw [pairEnds_getElem?_odd] at hy
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp hy
      exact ⟨e, he, .inr he'⟩
  · rintro ⟨e, he, h | h⟩
    · have hy : (pairEnds l)[2 * k]? = some e.1 := by rw [pairEnds_getElem?_even, he]; rfl
      have hr := rayRef_ofPairs_of_getElem? hy
      rw [show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega, h] at hr
      exact ⟨0, X, hr⟩
    · have hy : (pairEnds l)[2 * k + 1]? = some e.2 := by rw [pairEnds_getElem?_odd, he]; rfl
      have hr := rayRef_ofPairs_of_getElem? hy
      rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, h] at hr
      exact ⟨1, X, hr⟩

/-- **The identity's sign at its leaves.** -/
theorem placedSign_ident {A : Formula} {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    placedSign (rootPlacement [A.dual, A] 0) (.address (0, π)) = !isNegativeRoute A.dual π ∧
      placedSign (rootPlacement [A.dual, A] 0) (.address (1, π)) = isNegativeRoute A.dual π := by
  have hap : PlacedApart (rootPlacement [A.dual, A] 0) := by
    rw [rootPlacement_eq_rootsAt]
    exact rootsAt_apart (zipIdx_nodup _ 0)
  have hπ' : π ∈ A.dual.leafRoutes := by rwa [Formula.leafRoutes_dual]
  have h₀ : formulaSites A.dual (0, []) (.address (0, π)) := by
    simpa using formulaSites_of_route A.dual (0, []) hπ'
  have h₁ : formulaSites A (1, []) (.address (1, π)) := by
    simpa using formulaSites_of_route A (1, []) hπ
  refine ⟨?_, ?_⟩
  · rw [placedSign_eq_leafSign hap (c := (A.dual, (0, []))) (by simp [rootPlacement]) h₀]
    simpa using leafSign_route A.dual (0, []) hπ'
  · rw [placedSign_eq_leafSign hap (c := (A, (1, []))) (by simp [rootPlacement]) h₁,
      isNegativeRoute_dual A hπ]
    simpa using leafSign_route A (1, []) hπ

/-- **The block of `π@0` in the identity is the wire `{π@0, π@1}`.** -/
theorem starPartition_rootIdent {A : Formula} {π : List Branch} (hπ : π ∈ A.leafRoutes)
    (ℓ : StableSite) :
    starPartition (rootIdent A) (placedSign (rootPlacement [A.dual, A] 0)) (.address (0, π)) ℓ ↔
      ℓ = .address (0, π) ∨ ℓ = .address (1, π) := by
  have hπ' : π ∈ A.dual.leafRoutes := by rwa [Formula.leafRoutes_dual]
  obtain ⟨s₀, s₁⟩ := placedSign_ident hπ
  unfold rootIdent
  rw [etaWires_eq_ofPairs]
  constructor
  · rintro ⟨k, h₀, hℓ⟩
    rw [holdsSite_ofPairs_iff] at h₀ hℓ
    obtain ⟨e, he, h0⟩ := h₀
    obtain ⟨e', he', h1⟩ := hℓ
    rw [he] at he'
    obtain rfl := Option.some.inj he'
    rw [List.getElem?_map] at he
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨π₀, -, rfl⟩ := (mem_wires_iff_route _ _ _).mp (List.mem_of_getElem? hw)
    cases hneg : isNegativeRoute A.dual π₀ <;>
      simp only [hneg, oneLinkPair, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        Prod.mk.injEq, StableSite.address.injEq] at h0 h1 <;>
      · obtain e : π₀ = π := by rcases h0 with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> exact e
        subst e
        rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  · intro hℓ
    have hw : (if isNegativeRoute A.dual π = true then (((1 : Nat), π), ((0 : Nat), π))
        else ((0, π), (1, π))) ∈ wires A.dual (0, []) (1, []) :=
      (mem_wires_iff_route _ _ _).mpr ⟨π, hπ', by simp⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
    have hl : ((wires A.dual (0, []) (1, [])).map oneLinkPair)[k]? =
        some (oneLinkPair (if isNegativeRoute A.dual π = true then (((1 : Nat), π), ((0 : Nat), π))
          else ((0, π), (1, π)))) := by rw [List.getElem?_map, hk]; rfl
    have hold : ∀ ℓ', (ℓ' = .address (0, π) ∨ ℓ' = .address (1, π)) →
        HoldsSite (ofPairs ((wires A.dual (0, []) (1, [])).map oneLinkPair))
          (placedSign (rootPlacement [A.dual, A] 0)) k ℓ' := by
      rintro ℓ' (rfl | rfl) <;> refine holdsSite_ofPairs_iff.mpr ⟨_, hl, ?_⟩ <;>
        cases hneg : isNegativeRoute A.dual π <;> simp [hneg, oneLinkPair, s₀, s₁]
    exact ⟨k, hold _ (.inl rfl), hold ℓ hℓ⟩

/-- **Step 3, the counit law's partition** (`D4CounitPartitionStatement`): by `~E` with the
identity. -/
theorem counit_partition : D4CounitPartitionStatement := by
  intro hMGU A δ ε h π hπ ℓ
  rw [starPartition_of_erasedEquivalent h.2.2.1]
  exact starPartition_rootIdent hπ ℓ

end Identity

end TranscendentalSyntax.MLL.ProbeR00
