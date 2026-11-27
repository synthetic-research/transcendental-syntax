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

end TranscendentalSyntax.MLL.ProbeR00
