import Probe.FrozenCutCoherence

/-!
# Probe (#58, C3), task C7: examples for the coherence of frozen cuts

Research probe, never merged. Under `hMGU`, on explicit constellations, at distinct sites.

- **A frozen ray that the next cut instantiates.** For `Φ = [+ℓ₀(X)]`, `Ω = [−ℓ'(l)]`, with `l` a
  constant, and `Ψ = [−ℓ₀(X), +ℓ(X), +ℓ'(X)]`, with `L_A = {ℓ₀, ℓ}` and `L_B = {ℓ'}`: the hypotheses
  of `two_cuts_of_forest` hold, with a link at each interface (`exR_forest`, `ex_two_cuts`). The cut
  at `A` has the frozen ray `ℓ(z)`, with a variable `z` (`ex_frozen_ray`); every ray of the cut at
  `B` after it is the closed ray `ℓ(l)`, and there is one (`ex_instantiated`).
- **No link across is not enough** (`left_needs_noSelectedRay`). For `Φ = Ψ = ∅` and `Ω = [+ℓ(X)]`,
  with `ℓ` in `L_A` and not in `L_B`, every hypothesis of `frozenCut_left` holds, but with no link
  across at `L_A` in place of no ray of `Ω` there. Cutting `A` first and then `B` keeps `Ω`'s ray
  live, and the simultaneous frozen contraction freezes it.
- **Joint solvability is needed** (`solvability_needed`). For `Φ = [+a(l)]`, `Ψ = [−a(X), −b(X)]`
  and `Ω = [+b(r)]`, with `L_A = {a}` and `L_B = {b}`, every hypothesis of `two_cuts_of_forest`
  holds but joint solvability, and the links of each interface on their own are a solvable forest.
  The simultaneous frozen contraction has no star (`unR_no_class`). Cutting at `A` sends `X` to `l`
  (`unR_first`), which loses the link at `B`, so that the second cut only freezes, at `b`
  (`unR_second`); cutting at `B` first, and then at `A`, only freezes at `a`. So no two of the three
  are equivalent.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutCoherence

open SourceStellar
open TreeExecution
open FrozenCutStages

/-! ## An instance: two cuts, and a frozen ray that the second cut instantiates -/

section Example

variable {ℓ₀ ℓ ℓ' : StableSite}

/-- `[+ℓ₀(X)]`. -/
abbrev exΦ (ℓ₀ : StableSite) : RawConstellation signature := oneRay true ℓ₀ X

/-- `[−ℓ₀(X), +ℓ(X), +ℓ'(X)]`. -/
abbrev exΨ (ℓ₀ ℓ ℓ' : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [listStar [siteRay false ℓ₀ X, siteRay true ℓ X, siteRay true ℓ' X]]

/-- `[−ℓ'(l)]`, `l` a constant. -/
abbrev exΩ (ℓ' : StableSite) : RawConstellation signature := oneRay false ℓ' (branchTerm .left)

/-- The three, side by side. -/
abbrev exR (ℓ₀ ℓ ℓ' : StableSite) : RawConstellation signature :=
  ((exΦ ℓ₀).disjointUnion (exΨ ℓ₀ ℓ ℓ')).disjointUnion (exΩ ℓ')

/-- The interface of the first cut. -/
abbrev exA (ℓ₀ ℓ : StableSite) : StableSite → Prop := fun m => m = ℓ₀ ∨ m = ℓ

/-- The interface of the second cut. -/
abbrev exB (ℓ' : StableSite) : StableSite → Prop := fun m => m = ℓ'

theorem exR_rays {k p : Nat} {x : Term signature} (h : (exR ℓ₀ ℓ ℓ').rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = siteRay true ℓ₀ X) ∨ (k = 2 ∧ p = 0 ∧ x = siteRay false ℓ₀ X) ∨
      (k = 2 ∧ p = 1 ∧ x = siteRay true ℓ X) ∨ (k = 2 ∧ p = 2 ∧ x = siteRay true ℓ' X) ∨
      (k = 1 ∧ p = 0 ∧ x = siteRay false ℓ' (branchTerm .left)) := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [rayRef_union_of_even e] at h
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with e' | e'
    · rw [rayRef_union_of_even e'] at h
      obtain ⟨h0, rfl, rfl⟩ := oneRay_rayRef h
      exact .inl ⟨by omega, rfl, rfl⟩
    · rw [rayRef_union_of_odd e', rayRef_ofList_listStar] at h
      split at h
      · rename_i h0
        have hk : k = 2 := by omega
        rcases p with _ | _ | _ | p
        · exact .inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩)
        · exact .inr (.inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩))
        · exact .inr (.inr (.inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩)))
        · simp at h
      · cases h
  · rw [rayRef_union_of_odd e] at h
    obtain ⟨h0, rfl, rfl⟩ := oneRay_rayRef h
    exact .inr (.inr (.inr (.inr ⟨by omega, rfl, rfl⟩)))

/-- **The two links.** -/
theorem exR_links (h₁ : ℓ₀ ≠ ℓ) (h₂ : ℓ₀ ≠ ℓ') (h₃ : ℓ ≠ ℓ') {a b : Nat × Nat}
    {x y : Term signature} (ha : (exR ℓ₀ ℓ ℓ').rayRef a.1 a.2 = some x)
    (hb : (exR ℓ₀ ℓ ℓ').rayRef b.1 b.2 = some y) (hd : Dual selectStable x y) :
    (a = (0, 0) ∧ b = (2, 0)) ∨ (a = (2, 0) ∧ b = (0, 0)) ∨ (a = (2, 2) ∧ b = (1, 0)) ∨
      (a = (1, 0) ∧ b = (2, 2)) := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  have hc : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
  rcases exR_rays ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    rcases exR_rays hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    obtain ⟨hs, hℓ, -⟩ := (dual_siteRay_iff (by first | exact plainTerm_X | exact hc)
      (by first | exact plainTerm_X | exact hc)).mp hd <;>
    first
    | exact absurd hs (by decide)
    | exact absurd hℓ h₁
    | exact absurd hℓ h₂
    | exact absurd hℓ h₃
    | exact absurd hℓ.symm h₁
    | exact absurd hℓ.symm h₂
    | exact absurd hℓ.symm h₃
    | simp

theorem exR_rayRef :
    (exR ℓ₀ ℓ ℓ').rayRef 0 0 = some (siteRay true ℓ₀ X) ∧
      (exR ℓ₀ ℓ ℓ').rayRef 2 0 = some (siteRay false ℓ₀ X) ∧
      (exR ℓ₀ ℓ ℓ').rayRef 2 1 = some (siteRay true ℓ X) ∧
      (exR ℓ₀ ℓ ℓ').rayRef 2 2 = some (siteRay true ℓ' X) ∧
      (exR ℓ₀ ℓ ℓ').rayRef 1 0 = some (siteRay false ℓ' (branchTerm .left)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The three stars are a solvable forest**, a tree of two links. -/
theorem exR_forest (h₁ : ℓ₀ ≠ ℓ) (h₂ : ℓ₀ ≠ ℓ') (h₃ : ℓ ≠ ℓ') {S : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → selectStable p f) : SolvableForest (exR ℓ₀ ℓ ℓ') S 3 := by
  have links : ∀ {a b : Nat × Nat}, (exR ℓ₀ ℓ ℓ').LinkedRefs S a b →
      (a = (0, 0) ∧ b = (2, 0)) ∨ (a = (2, 0) ∧ b = (0, 0)) ∨ (a = (2, 2) ∧ b = (1, 0)) ∨
        (a = (1, 0) ∧ b = (2, 2)) := fun ⟨_, _, ha, hb, hd⟩ =>
    exR_links h₁ h₂ h₃ ha hb (Dual.mono hS hd)
  have hone : (exR ℓ₀ ℓ ℓ').AtMostOnePartner S := by
    rw [RawConstellation.atMostOnePartner_iff_linked]
    intro a b c hb hc
    rcases links hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases links hc with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
  refine ⟨fun i hi => ?_, hone, ?_, fun _ _ => branchTerm .left, LinksSolved.of_refs
    (κ := fun _ _ => branchTerm .left) fun a b x y ha hb hd => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one i with e | e
    · rw [isSome_union_of_even e] at hi
      rcases Nat.mod_two_eq_zero_or_one (i / 2) with e' | e'
      · rw [isSome_union_of_even e'] at hi
        have := RawConstellation.ofList_isSome_iff.mp hi
        simp at this
        omega
      · rw [isSome_union_of_odd e'] at hi
        have := RawConstellation.ofList_isSome_iff.mp hi
        simp at this
        omega
    · rw [isSome_union_of_odd e] at hi
      have := RawConstellation.ofList_isSome_iff.mp hi
      simp at this
      omega
  · refine DependencyAcyclic.of_rank hone (fun k => if k = 2 then 0 else 1) ?_ ?_
    · intro i p j q hl
      rcases links hl with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        · simp only [Prod.mk.injEq] at h h'
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨rfl, rfl⟩ := h'
          simp
    · intro i p q j p' k q' hl hl' hj hk
      rcases links hl with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        rcases links hl' with ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ <;>
        · simp only [Prod.mk.injEq] at h h' g g'
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨rfl, rfl⟩ := h'
          obtain ⟨g₁, rfl⟩ := g
          obtain ⟨rfl, rfl⟩ := g'
          first
          | rfl
          | exact absurd g₁ (by decide)
          | simp at hj hk
  · have hc : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
    have hX : Term.subst (fun _ => branchTerm .left) X = branchTerm .left := rfl
    have hcc : Term.subst (fun _ => branchTerm .left) (branchTerm .left) = branchTerm .left :=
      subst_branchTerm _ _
    obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := exR_rayRef (ℓ₀ := ℓ₀) (ℓ := ℓ) (ℓ' := ℓ')
    rcases exR_links h₁ h₂ h₃ ha hb (Dual.mono hS hd) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
    · cases r₁.symm.trans ha
      cases r₂.symm.trans hb
      rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ plainTerm_X]
    · cases r₂.symm.trans ha
      cases r₁.symm.trans hb
      rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ plainTerm_X]
    · cases r₄.symm.trans ha
      cases r₅.symm.trans hb
      rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ hc, hX, hcc]
    · cases r₅.symm.trans ha
      cases r₄.symm.trans hb
      rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ hc, hX, hcc]

theorem exR_located : Located (fun _ => True) (exR ℓ₀ ℓ ℓ') := by
  intro k p x hx
  have hc : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
  rcases exR_rays hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
  · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
  · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
  · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
  · exact .inl ⟨_, _, _, trivial, hc, rfl⟩

theorem noSelectedRay_oneRay {K : StableSite → Prop} {b : Bool} {m : StableSite}
    {t : Term signature} (ht : PlainTerm t) (hm : ¬ K m) :
    (oneRay b m t).NoSelectedRay (siteColours K) := by
  intro j s hs
  obtain ⟨-, -, he⟩ := oneRay_rayRef s.rayRef_eq
  rw [he] at hs
  exact hm ((hasSelectedColour_siteRay ht).mp hs)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The instance satisfies C7b's hypotheses.** -/
theorem ex_two_cuts (h₁ : ℓ₀ ≠ ℓ) (h₂ : ℓ₀ ≠ ℓ') (h₃ : ℓ ≠ ℓ') :
    (frozenCut hMGU (exB ℓ') (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀) (exΨ ℓ₀ ℓ ℓ'))
        (exΩ ℓ')).PresentationEquivalent
        (frozenContraction hMGU (siteOr (exA ℓ₀ ℓ) (exB ℓ')) (exR ℓ₀ ℓ ℓ')) ∧
      (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀)
        (frozenCut hMGU (exB ℓ') (exΨ ℓ₀ ℓ ℓ') (exΩ ℓ'))).PresentationEquivalent
        (frozenContraction hMGU (siteOr (exA ℓ₀ ℓ) (exB ℓ')) (exR ℓ₀ ℓ ℓ')) ∧
      (frozenCut hMGU (exB ℓ') (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀) (exΨ ℓ₀ ℓ ℓ'))
        (exΩ ℓ')).PresentationEquivalent
        (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀)
          (frozenCut hMGU (exB ℓ') (exΨ ℓ₀ ℓ ℓ') (exΩ ℓ'))) := by
  have hΦ : (exΦ ℓ₀).NoSelectedRay (siteColours (exB ℓ')) :=
    noSelectedRay_oneRay (K := exB ℓ') plainTerm_X h₂
  have hΩ : (exΩ ℓ').NoSelectedRay (siteColours (exA ℓ₀ ℓ)) :=
    noSelectedRay_oneRay (plainTerm_branchTerm _) fun h => h.elim (fun h => h₂ h.symm) fun h =>
      h₃ h.symm
  exact two_cuts_of_forest hMGU exR_located hΦ hΩ (exR_forest h₁ h₂ h₃ (siteColours_le _))

/-- **The first cut has the frozen ray `ℓ(X)`**, with a variable. -/
theorem ex_frozen_ray (h₁ : ℓ₀ ≠ ℓ) (h₂ : ℓ₀ ≠ ℓ') (h₃ : ℓ ≠ ℓ') :
    ∃ k p z, (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀) (exΨ ℓ₀ ℓ ℓ')).rayRef k p =
      some (Term.underlying (siteRay true ℓ (.var z))) := by
  have H : SolvableForest ((exΦ ℓ₀).disjointUnion (exΨ ℓ₀ ℓ ℓ')) (siteColours (exA ℓ₀ ℓ)) 3 :=
    SolvableForest.left (exR_forest h₁ h₂ h₃ (siteColours_le _))
  have hx : ((exΦ ℓ₀).disjointUnion (exΨ ℓ₀ ℓ ℓ')).rayRef 1 1 = some (siteRay true ℓ X) := rfl
  obtain ⟨d, q, -, -, hψ⟩ := contracted_ray_of_free hMGU H (a := (1, 1)) hx fun b z hz hd => by
    have hb : (exR ℓ₀ ℓ ℓ').rayRef (2 * b.1) b.2 = some z := by
      rw [rayRef_union_even]
      exact hz
    rcases exR_links h₁ h₂ h₃ (a := (2, 1)) (b := (2 * b.1, b.2)) rfl hb
      (Dual.mono (siteColours_le _) hd) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
  -- the principal substitution does not instantiate the variable
  have hsol : ((exΦ ℓ₀).disjointUnion (exΨ ℓ₀ ℓ ℓ')).LinksSolvedBySubstitutions
      (siteColours (exA ℓ₀ ℓ)) (fun _ => Term.var) := LinksSolved.of_refs
      (κ := fun _ => Term.var) fun a b x y ha hb hd => by
    have ha' : (exR ℓ₀ ℓ ℓ').rayRef (2 * a.1) a.2 = some x := by rw [rayRef_union_even]; exact ha
    have hb' : (exR ℓ₀ ℓ ℓ').rayRef (2 * b.1) b.2 = some y := by rw [rayRef_union_even]; exact hb
    obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := exR_rayRef (ℓ₀ := ℓ₀) (ℓ := ℓ) (ℓ' := ℓ')
    rcases exR_links h₁ h₂ h₃ (a := (2 * a.1, a.2)) (b := (2 * b.1, b.2)) ha' hb'
      (Dual.mono (siteColours_le _) hd) with ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩
    · simp only [Prod.mk.injEq] at h g
      rw [h.1, h.2] at ha'
      rw [g.1, g.2] at hb'
      cases r₁.symm.trans ha'
      cases r₂.symm.trans hb'
      rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ plainTerm_X]
    · simp only [Prod.mk.injEq] at h g
      rw [h.1, h.2] at ha'
      rw [g.1, g.2] at hb'
      cases r₂.symm.trans ha'
      cases r₁.symm.trans hb'
      rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ plainTerm_X]
    · simp only [Prod.mk.injEq] at g
      omega
    · simp only [Prod.mk.injEq] at h
      omega
  obtain ⟨τ, hτ⟩ := theta_factor hMGU H hsol ⟨1, RawConstellation.isSome_of_rayRef hx⟩
  have hv := hτ ⟨1, RawConstellation.isSome_of_rayRef hx⟩ rfl 0
  obtain ⟨z, hz⟩ : ∃ z, theta hMGU H 1 0 = .var z := by
    cases ht : theta hMGU H 1 0 with
    | var z => exact ⟨z, rfl⟩
    | app f args =>
        have : Term.subst τ (theta hMGU H 1 0) = .var 0 := hv
        rw [ht] at this
        cases this
  refine ⟨d.val.val.natCode, q.val, z, ?_⟩
  show ((contracted hMGU _ _).mapRays (freezeRay (exA ℓ₀ ℓ))).rayRef _ _ = _
  rw [rayRef_mapRays, hψ]
  have hs : Term.subst (theta hMGU H (1, 1).1) (siteRay true ℓ X) = siteRay true ℓ (.var z) := by
    show siteRay true ℓ (theta hMGU H 1 0) = _
    rw [hz]
  rw [hs]
  exact congrArg some
    (freezeRay_of_sel ((hasSelectedColour_siteRay (PlainTerm.var z)).mpr (.inr rfl)))

/-- **Links at a site of the selection.** -/
theorem dual_site {K : StableSite → Prop} {b : Bool} {m : StableSite} {t t' : Term signature}
    (hm : K m) (ht : PlainTerm t) (ht' : PlainTerm t') (hu : Unifiable t t') :
    Dual (siteColours K) (siteRay b m t) (siteRay (!b) m t') :=
  ⟨(hasSelectedColour_siteRay ht).mpr hm, (hasSelectedColour_siteRay ht').mpr hm,
    ((dual_siteRay_iff ht ht').mpr ⟨by simp, rfl, hu⟩).2.2⟩

/-- **The second cut instantiates it**: its result has the closed ray `ℓ(l)`, and no other. -/
theorem ex_instantiated (h₁ : ℓ₀ ≠ ℓ) (h₂ : ℓ₀ ≠ ℓ') (h₃ : ℓ ≠ ℓ') :
    (∀ k p y, (frozenCut hMGU (exB ℓ') (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀) (exΨ ℓ₀ ℓ ℓ'))
        (exΩ ℓ')).rayRef k p = some y →
        y = Term.underlying (siteRay true ℓ (branchTerm .left))) ∧
      ∃ k p, (frozenCut hMGU (exB ℓ') (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀) (exΨ ℓ₀ ℓ ℓ'))
        (exΩ ℓ')).rayRef k p = some (Term.underlying (siteRay true ℓ (branchTerm .left))) := by
  let K : StableSite → Prop := siteOr (exA ℓ₀ ℓ) (exB ℓ')
  have H : SolvableForest (exR ℓ₀ ℓ ℓ') (siteColours K) 3 := exR_forest h₁ h₂ h₃ (siteColours_le _)
  have hc : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
  have hXc : Unifiable X (branchTerm .left) := unifiable_X _
  obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := exR_rayRef (ℓ₀ := ℓ₀) (ℓ := ℓ) (ℓ' := ℓ')
  have hd₁ : Dual (siteColours K) (siteRay true ℓ₀ X) (siteRay false ℓ₀ X) :=
    dual_site (b := true) (.inl (.inl rfl)) plainTerm_X plainTerm_X (unifiable_X _)
  have hd₂ : Dual (siteColours K) (siteRay true ℓ' X) (siteRay false ℓ' (branchTerm .left)) :=
    dual_site (b := true) (.inr rfl) plainTerm_X hc hXc
  -- the principal substitution of the middle star sends the variable to `l`
  have hθ : theta hMGU H 2 0 = branchTerm .left := by
    have he := theta_solves hMGU H (a := (2, 2)) (b := (1, 0)) r₄ r₅ hd₂
    rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ hc,
      subst_branchTerm] at he
    injection he with _ hargs
    exact congrFun hargs ⟨0, arity_site ℓ'⟩
  have hfree : ∀ (b : Nat × Nat) (z : Term signature), (exR ℓ₀ ℓ ℓ').rayRef b.1 b.2 = some z →
      ¬ Dual (siteColours K) (siteRay true ℓ X) z := fun b z hz hd => by
    rcases exR_links h₁ h₂ h₃ (a := (2, 1)) r₃ hz (Dual.mono (siteColours_le _) hd) with
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
  have hinst : freezeRay K (Term.subst (theta hMGU H 2) (siteRay true ℓ X)) =
      Term.underlying (siteRay true ℓ (branchTerm .left)) := by
    have hs : Term.subst (theta hMGU H 2) (siteRay true ℓ X) =
        siteRay true ℓ (branchTerm .left) := by
      show siteRay true ℓ (theta hMGU H 2 0) = _
      rw [hθ]
    rw [hs]
    exact freezeRay_of_sel ((hasSelectedColour_siteRay hc).mpr (.inl (.inr rfl)))
  -- the rays of the simultaneous frozen contraction
  have hall : ∀ k p y, (frozenContraction hMGU K (exR ℓ₀ ℓ ℓ')).rayRef k p = some y →
      y = Term.underlying (siteRay true ℓ (branchTerm .left)) := by
    intro k p y hy
    have hy' : ((contracted hMGU (exR ℓ₀ ℓ ℓ') (siteColours K)).mapRays (freezeRay K)).rayRef k p =
      some y := hy
    rw [rayRef_mapRays] at hy'
    obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.mp hy'
    obtain ⟨d, q, x, -, -, hx, rfl, hno⟩ := contracted_ray_origin hMGU H hy₀
    rcases exR_rays hx with ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩
    · exact absurd hd₁ (hno (2, 0) _ r₂)
    · exact absurd hd₁.symm (hno (0, 0) _ r₁)
    · rw [h]
      exact hinst
    · exact absurd hd₂ (hno (1, 0) _ r₅)
    · exact absurd hd₂.symm (hno (2, 2) _ r₄)
  have hex : ∃ k p, (frozenContraction hMGU K (exR ℓ₀ ℓ ℓ')).rayRef k p =
      some (Term.underlying (siteRay true ℓ (branchTerm .left))) := by
    obtain ⟨d, q, -, -, hψ⟩ := contracted_ray_of_free hMGU H (a := (2, 1)) r₃ hfree
    refine ⟨d.val.val.natCode, q.val, ?_⟩
    show ((contracted hMGU _ _).mapRays (freezeRay K)).rayRef _ _ = _
    rw [rayRef_mapRays, hψ]
    exact congrArg some hinst
  -- carried back along the equivalence
  have hren : ∀ ρ : Nat → Nat, Term.rename ρ (Term.underlying (siteRay true ℓ (branchTerm .left))) =
      Term.underlying (siteRay true ℓ (branchTerm .left)) := fun ρ =>
    congrArg (Term.app (.plain ℓ.colour)) (funext fun _ =>
      congrArg (Term.app (.plain 2)) (funext fun j => Fin.elim0 j))
  obtain ⟨⟨e⟩, -, -⟩ := ex_two_cuts hMGU h₁ h₂ h₃
  constructor
  · intro k p y hy
    obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
    have h := hall _ _ _ (e.ray r).rayRef_eq
    rw [e.ray_value] at h
    have h' := congrArg (Term.rename (e.star r.occurrence).permutation.backward) h
    rwa [Term.rename_backward_forward, hren] at h'
  · obtain ⟨k, p, hy⟩ := hex
    obtain ⟨r, -, hr⟩ := RawConstellation.exists_ray_of_rayRef hy
    refine ⟨_, _, (e.symm.ray r).rayRef_eq.trans ?_⟩
    rw [e.symm.ray_value, hr, hren]

end Example

/-! ## No link across is not enough to keep a constellation as it is -/

section Needed

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- The empty constellation has no ray. -/
theorem noSelectedRay_empty {B : Bool → Nat → Prop} :
    (emptyConstellation signature).NoSelectedRay B := fun s => by
  have := s.found
  simp [emptyConstellation] at this

/-- **The hypothesis on `Ω` in `frozenCut_left` is needed**, and no link across is not enough: for
`Φ = Ψ = ∅` and `Ω = [+ℓ(X)]`, with `ℓ` in `L_A` and not in `L_B`, the configuration is located and
a solvable forest, with no link across (none at all), but cutting `A` first and then `B` keeps
`Ω`'s ray live, while the simultaneous frozen contraction freezes it. -/
theorem left_needs_noSelectedRay {ℓ : StableSite} {LA LB : StableSite → Prop} (hA : LA ℓ)
    (hB : ¬ LB ℓ) :
    let O := emptyConstellation signature
    let Ω := oneRay true ℓ X
    Located (fun _ => True) ((O.disjointUnion O).disjointUnion Ω) ∧
      (O.disjointUnion O).NoLinkAcross Ω (siteColours LA) ∧
      (∃ N, SolvableForest ((O.disjointUnion O).disjointUnion Ω) (siteColours (siteOr LA LB)) N) ∧
      ¬ (frozenCut hMGU LB (frozenCut hMGU LA O O) Ω).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) ((O.disjointUnion O).disjointUnion Ω)) := by
  intro O Ω
  have hO : ∀ B, (O.disjointUnion O).NoSelectedRay B := fun B =>
    RawConstellation.NoSelectedRay.disjointUnion noSelectedRay_empty noSelectedRay_empty
  have hrays : ∀ {k p : Nat} {x : Term signature},
      ((O.disjointUnion O).disjointUnion Ω).rayRef k p = some x → x = siteRay true ℓ X := by
    intro k p x hx
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · rw [rayRef_union_of_even e] at hx
      rcases Nat.mod_two_eq_zero_or_one (k / 2) with e' | e'
      · rw [rayRef_union_of_even e'] at hx
        simp [RawConstellation.rayRef, O, emptyConstellation] at hx
      · rw [rayRef_union_of_odd e'] at hx
        simp [RawConstellation.rayRef, O, emptyConstellation] at hx
    · rw [rayRef_union_of_odd e] at hx
      exact (oneRay_rayRef hx).2.2
  refine ⟨fun k p x hx => .inl ⟨true, ℓ, X, trivial, plainTerm_X, hrays hx⟩,
    fun r _ => ⟨fun hd => hO _ r hd.1, fun hd => hO _ r hd.2.1⟩, ⟨2, ?_⟩, fun h => ?_⟩
  · refine SolvableForest.of_noLink (fun i hi => ?_) fun r s hd => ?_
    · rcases Nat.mod_two_eq_zero_or_one i with e | e
      · rw [isSome_union_of_even e] at hi
        rcases Nat.mod_two_eq_zero_or_one (i / 2) with e' | e'
        · rw [isSome_union_of_even e'] at hi
          simp [O, emptyConstellation] at hi
        · rw [isSome_union_of_odd e'] at hi
          simp [O, emptyConstellation] at hi
      · rw [isSome_union_of_odd e] at hi
        have := RawConstellation.ofList_isSome_iff.mp hi
        simp at this
        omega
    · rw [hrays r.rayRef_eq, hrays s.rayRef_eq] at hd
      exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp
        (Dual.mono (siteColours_le _) hd)).1 (by decide)
  · -- the first side keeps the ray of `Ω`
    have hZ : ∀ B, (frozenCut hMGU LA O O).NoSelectedRay B := fun B =>
      noSelectedRay_freeze_of (noSelectedRay_contracted hMGU (hO B))
    obtain ⟨e₁⟩ := (frozenContraction_equivalent_self_iff hMGU (L := LB)
      (Y := (frozenCut hMGU LA O O).disjointUnion Ω)).mpr
        (RawConstellation.NoSelectedRay.disjointUnion (hZ _) (noSelectedRay_oneRay plainTerm_X hB))
    obtain ⟨e₂⟩ := h
    have hno : ((frozenCut hMGU LA O O).disjointUnion Ω).NoSelectedRay
        (siteColours (siteOr LA LB)) :=
      noSelectedRay_of_equivalent ⟨(e₁.symm.trans e₂).symm⟩ (noSelectedRay_freeze _ _)
    refine NoSelectedRay.rayRef hno (k := 1) (p := 0) (x := siteRay true ℓ X) rfl
      ((hasSelectedColour_siteRay plainTerm_X).mpr (.inl hA))

end Needed

/-! ## Joint solvability is needed -/

section Unsolvable

variable {a b : StableSite} {c c' : Term signature}

/-- `[−a(X), −b(X)]`. -/
abbrev unΨ (a b : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [listStar [siteRay false a X, siteRay false b X]]

/-- `[+a(c)]`, `[−a(X), −b(X)]` and `[+b(c')]`, side by side. -/
abbrev unR (a b : StableSite) (c c' : Term signature) : RawConstellation signature :=
  ((oneRay true a c).disjointUnion (unΨ a b)).disjointUnion (oneRay true b c')

theorem unR_rays {k p : Nat} {x : Term signature} (h : (unR a b c c').rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = siteRay true a c) ∨ (k = 2 ∧ p = 0 ∧ x = siteRay false a X) ∨
      (k = 2 ∧ p = 1 ∧ x = siteRay false b X) ∨ (k = 1 ∧ p = 0 ∧ x = siteRay true b c') := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [rayRef_union_of_even e] at h
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with e' | e'
    · rw [rayRef_union_of_even e'] at h
      obtain ⟨h0, rfl, rfl⟩ := oneRay_rayRef h
      exact .inl ⟨by omega, rfl, rfl⟩
    · rw [rayRef_union_of_odd e', rayRef_ofList_listStar] at h
      split at h
      · rename_i h0
        have hk : k = 2 := by omega
        rcases p with _ | _ | p
        · exact .inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩)
        · exact .inr (.inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩))
        · simp at h
      · cases h
  · rw [rayRef_union_of_odd e] at h
    obtain ⟨h0, rfl, rfl⟩ := oneRay_rayRef h
    exact .inr (.inr (.inr ⟨by omega, rfl, rfl⟩))

theorem unR_rayRef :
    (unR a b c c').rayRef 0 0 = some (siteRay true a c) ∧
      (unR a b c c').rayRef 2 0 = some (siteRay false a X) ∧
      (unR a b c c').rayRef 2 1 = some (siteRay false b X) ∧
      (unR a b c c').rayRef 1 0 = some (siteRay true b c') :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem unR_star {i : Nat} (hi : ((unR a b c c') i).isSome) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · rw [isSome_union_of_even e] at hi
    rcases Nat.mod_two_eq_zero_or_one (i / 2) with e' | e'
    · rw [isSome_union_of_even e'] at hi
      have := RawConstellation.ofList_isSome_iff.mp hi
      simp at this
      omega
    · rw [isSome_union_of_odd e'] at hi
      have := RawConstellation.ofList_isSome_iff.mp hi
      simp at this
      omega
  · rw [isSome_union_of_odd e] at hi
    have := RawConstellation.ofList_isSome_iff.mp hi
    simp at this
    omega

/-- **The two links.** -/
theorem unR_links (hab : a ≠ b) (hc : PlainTerm c) (hc' : PlainTerm c') {m n : Nat × Nat}
    {x y : Term signature} (hm : (unR a b c c').rayRef m.1 m.2 = some x)
    (hn : (unR a b c c').rayRef n.1 n.2 = some y) (hd : Dual selectStable x y) :
    (m = (0, 0) ∧ n = (2, 0)) ∨ (m = (2, 0) ∧ n = (0, 0)) ∨ (m = (2, 1) ∧ n = (1, 0)) ∨
      (m = (1, 0) ∧ n = (2, 1)) := by
  obtain ⟨i, p⟩ := m
  obtain ⟨j, q⟩ := n
  rcases unR_rays hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases unR_rays hn with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    obtain ⟨hs, hℓ, -⟩ := (dual_siteRay_iff
      (by first | exact plainTerm_X | exact hc | exact hc')
      (by first | exact plainTerm_X | exact hc | exact hc')).mp hd <;>
    first
    | exact absurd hs (by decide)
    | exact absurd hℓ hab
    | exact absurd hℓ.symm hab
    | simp

theorem unR_partner (hab : a ≠ b) (hc : PlainTerm c) (hc' : PlainTerm c') {S : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → selectStable p f) : (unR a b c c').AtMostOnePartner S := by
  have links : ∀ {m n : Nat × Nat}, (unR a b c c').LinkedRefs S m n →
      (m = (0, 0) ∧ n = (2, 0)) ∨ (m = (2, 0) ∧ n = (0, 0)) ∨ (m = (2, 1) ∧ n = (1, 0)) ∨
        (m = (1, 0) ∧ n = (2, 1)) := fun ⟨_, _, hm, hn, hd⟩ =>
    unR_links hab hc hc' hm hn (Dual.mono hS hd)
  rw [RawConstellation.atMostOnePartner_iff_linked]
  intro m n n' hn hn'
  rcases links hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases links hn' with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all

theorem unR_acyclic (hab : a ≠ b) (hc : PlainTerm c) (hc' : PlainTerm c') {S : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → selectStable p f) : DependencyAcyclic (unR a b c c') S := by
  have links : ∀ {m n : Nat × Nat}, (unR a b c c').LinkedRefs S m n →
      (m = (0, 0) ∧ n = (2, 0)) ∨ (m = (2, 0) ∧ n = (0, 0)) ∨ (m = (2, 1) ∧ n = (1, 0)) ∨
        (m = (1, 0) ∧ n = (2, 1)) := fun ⟨_, _, hm, hn, hd⟩ =>
    unR_links hab hc hc' hm hn (Dual.mono hS hd)
  refine DependencyAcyclic.of_rank (unR_partner hab hc hc' hS) (fun k => if k = 2 then 0 else 1)
    ?_ ?_
  · intro i p j q hl
    rcases links hl with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      · simp only [Prod.mk.injEq] at h h'
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := h'
        simp
  · intro i p q j p' k q' hl hl' hj hk
    rcases links hl with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      rcases links hl' with ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ <;>
      · simp only [Prod.mk.injEq] at h h' g g'
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := h'
        obtain ⟨g₁, rfl⟩ := g
        obtain ⟨rfl, rfl⟩ := g'
        first
        | rfl
        | exact absurd g₁ (by decide)
        | simp at hj hk

/-- **The links at `a` alone are a solvable forest.** -/
theorem unR_forest (hab : a ≠ b) (hc : PlainTerm c) (hc' : PlainTerm c')
    (hcl : ∀ θ, Term.subst θ c = c) :
    SolvableForest (unR a b c c') (siteColours (· = a)) 3 := by
  refine ⟨fun i hi => ?_, unR_partner hab hc hc' (siteColours_le _),
    unR_acyclic hab hc hc' (siteColours_le _), fun _ _ => c, LinksSolved.of_refs
    (κ := fun _ _ => c) fun m n x y hm hn hd => ?_⟩
  · rcases unR_star hi with rfl | rfl | rfl <;> omega
  · have hX : Term.subst (fun _ => c) X = c := rfl
    obtain ⟨r₁, r₂, r₃, r₄⟩ := unR_rayRef (a := a) (b := b) (c := c) (c' := c')
    rcases unR_links hab hc hc' hm hn (Dual.mono (siteColours_le _) hd) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases r₁.symm.trans hm
      cases r₂.symm.trans hn
      rw [subst_underlying_siteRay _ _ _ hc, subst_underlying_siteRay _ _ _ plainTerm_X, hX, hcl]
    · cases r₂.symm.trans hm
      cases r₁.symm.trans hn
      rw [subst_underlying_siteRay _ _ _ hc, subst_underlying_siteRay _ _ _ plainTerm_X, hX, hcl]
    · cases r₃.symm.trans hm
      exact absurd ((hasSelectedColour_siteRay plainTerm_X).mp hd.1) hab.symm
    · cases r₄.symm.trans hm
      exact absurd ((hasSelectedColour_siteRay hc').mp hd.1) hab.symm

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The first cut** has the ray `−b(c)`, and no other: the variable is sent to `c`. -/
theorem unR_first (hab : a ≠ b) (hc : PlainTerm c) (hcl : ∀ θ, Term.subst θ c = c) {k p : Nat}
    {y : Term signature}
    (hy : (frozenCut hMGU (· = a) (oneRay true a c) (unΨ a b)).rayRef k p = some y) :
    y = siteRay false b c := by
  have H : SolvableForest ((oneRay true a c).disjointUnion (unΨ a b)) (siteColours (· = a)) 3 :=
    SolvableForest.left (Y := oneRay true b c) (unR_forest hab hc hc hcl)
  have r₁ : ((oneRay true a c).disjointUnion (unΨ a b)).rayRef 0 0 = some (siteRay true a c) := rfl
  have r₂ : ((oneRay true a c).disjointUnion (unΨ a b)).rayRef 1 0 = some (siteRay false a X) := rfl
  have hd : Dual (siteColours (· = a)) (siteRay true a c) (siteRay false a X) :=
    dual_site (b := true) rfl hc plainTerm_X (unifiable_X c).symm
  have hθ : theta hMGU H 1 0 = c := by
    have he := theta_solves hMGU H (a := (0, 0)) (b := (1, 0)) r₁ r₂ hd
    rw [subst_underlying_siteRay _ _ _ hc, subst_underlying_siteRay _ _ _ plainTerm_X, hcl] at he
    injection he with _ hargs
    exact (congrFun hargs ⟨0, arity_site a⟩).symm
  obtain ⟨y₀, hy₀, rfl⟩ := freeze_ray hy
  obtain ⟨d, q, x, -, -, hx, rfl, hno⟩ := contracted_ray_origin hMGU H hy₀
  have hx' : (unR a b c c).rayRef (2 * (portRef d q).1) (portRef d q).2 = some x := by
    rw [rayRef_union_even]
    exact hx
  rcases unR_rays hx' with ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩
  · exact absurd hd (hno (1, 0) _ r₂)
  · exact absurd hd.symm (hno (0, 0) _ r₁)
  · have h1 : (portRef d q).1 = 1 := by omega
    have hs : Term.subst (theta hMGU H (portRef d q).1) (siteRay false b X) =
        siteRay false b c := by
      show siteRay false b (theta hMGU H (portRef d q).1 0) = _
      rw [h1, hθ]
    rw [hs]
    exact freezeRay_of_not fun h => hab ((hasSelectedColour_siteRay hc).mp h).symm
  · omega

/-- A ray moves along an equivalence of presentations, renamed. -/
theorem ray_of_equivalent {σ : Signature} {Φ Φ' : RawConstellation σ}
    (h : Φ.PresentationEquivalent Φ') {k p : Nat} {x : Term σ} (hx : Φ.rayRef k p = some x) :
    ∃ k' p' ρ, Φ'.rayRef k' p' = some (Term.rename ρ x) := by
  obtain ⟨e⟩ := h
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  exact ⟨_, _, _, (e.ray r).rayRef_eq.trans (congrArg some (e.ray_value r))⟩

/-- **The second cut**, after a first cut with no ray but `−b(c)`, beside `[+b(c')]`, with `c` and
`c'` not unifiable: no link, so the two sides are frozen. -/
theorem unR_second (hc : PlainTerm c) (hc' : PlainTerm c') (hu : ¬ Unifiable c c')
    {Z : RawConstellation signature}
    (hZ : ∀ {k p : Nat} {y : Term signature}, Z.rayRef k p = some y → y = siteRay false b c) :
    (frozenContraction hMGU (· = b) (Z.disjointUnion (oneRay true b c'))).PresentationEquivalent
      (freeze (· = b) (Z.disjointUnion (oneRay true b c'))) := by
  have hrays : ∀ {k p : Nat} {x : Term signature},
      (Z.disjointUnion (oneRay true b c')).rayRef k p = some x →
        x = siteRay false b c ∨ x = siteRay true b c' := by
    intro k p x hx
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · rw [rayRef_union_of_even e] at hx
      exact .inl (hZ hx)
    · rw [rayRef_union_of_odd e] at hx
      exact .inr (oneRay_rayRef hx).2.2
  have hno : DependencyEdge (Z.disjointUnion (oneRay true b c')) (siteColours (· = b)) → False := by
    intro d
    have hd := Dual.mono (siteColours_le _) d.dual
    rcases hrays d.left.rayRef_eq with hl | hl <;> rcases hrays d.right.rayRef_eq with hr | hr <;>
      rw [hl, hr] at hd
    · exact absurd ((dual_siteRay_iff hc hc).mp hd).1 (by decide)
    · exact hu ((dual_siteRay_iff hc hc').mp hd).2.2
    · exact hu ((dual_siteRay_iff hc' hc).mp hd).2.2.symm
    · exact absurd ((dual_siteRay_iff hc' hc').mp hd).1 (by decide)
  obtain ⟨e⟩ := contracted_of_unlinked hMGU hno
  exact ⟨FrozenCutChecks.freeze_equiv (· = b) e⟩

/-- **The links at `b` alone are a solvable forest.** -/
theorem unR_forest' (hab : a ≠ b) (hc : PlainTerm c) (hc' : PlainTerm c')
    (hcl : ∀ θ, Term.subst θ c' = c') :
    SolvableForest (unR a b c c') (siteColours (· = b)) 3 := by
  refine ⟨fun i hi => ?_, unR_partner hab hc hc' (siteColours_le _),
    unR_acyclic hab hc hc' (siteColours_le _), fun _ _ => c', LinksSolved.of_refs
    (κ := fun _ _ => c') fun m n x y hm hn hd => ?_⟩
  · rcases unR_star hi with rfl | rfl | rfl <;> omega
  · have hX : Term.subst (fun _ => c') X = c' := rfl
    obtain ⟨r₁, r₂, r₃, r₄⟩ := unR_rayRef (a := a) (b := b) (c := c) (c' := c')
    rcases unR_links hab hc hc' hm hn (Dual.mono (siteColours_le _) hd) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases r₁.symm.trans hm
      exact absurd ((hasSelectedColour_siteRay hc).mp hd.1) hab
    · cases r₂.symm.trans hm
      exact absurd ((hasSelectedColour_siteRay plainTerm_X).mp hd.1) hab
    · cases r₃.symm.trans hm
      cases r₄.symm.trans hn
      rw [subst_underlying_siteRay _ _ _ hc', subst_underlying_siteRay _ _ _ plainTerm_X, hX, hcl]
    · cases r₄.symm.trans hm
      cases r₃.symm.trans hn
      rw [subst_underlying_siteRay _ _ _ hc', subst_underlying_siteRay _ _ _ plainTerm_X, hX, hcl]

theorem branchTerm_left_ne_right : branchTerm .left ≠ branchTerm .right := by
  intro h
  unfold branchTerm at h
  injection h with hh
  injection hh with hf
  omega

include hMGU in
/-- **The joined links have no correct saturated class**: the variable of the middle star would be
`l` and `r`. -/
theorem unR_no_class (hab : a ≠ b)
    (d : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (unR a b (branchTerm .left) (branchTerm .right)))
      (siteColours (siteOr (· = a) (· = b)))) : False := by
  have hl : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
  have hr : PlainTerm (branchTerm .right) := plainTerm_branchTerm _
  have hone : (unR a b (branchTerm .left) (branchTerm .right)).AtMostOnePartner
      (siteColours (siteOr (· = a) (· = b))) := unR_partner hab hl hr (siteColours_le _)
  obtain ⟨r₁, r₂, r₃, r₄⟩ := unR_rayRef (a := a) (b := b) (c := branchTerm .left)
    (c' := branchTerm .right)
  have d₁ : Dual (siteColours (siteOr (· = a) (· = b))) (siteRay true a (branchTerm .left))
      (siteRay false a X) := dual_site (b := true) (.inl rfl) hl plainTerm_X (unifiable_X _).symm
  have d₂ : Dual (siteColours (siteOr (· = a) (· = b))) (siteRay true b (branchTerm .right))
      (siteRay false b X) := dual_site (b := true) (.inr rfl) hr plainTerm_X (unifiable_X _).symm
  let v₀ : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
  have hreach : (unR a b (branchTerm .left) (branchTerm .right)).LinkReach
      (siteColours (siteOr (· = a) (· = b))) (d.onRaw.presentation.map.vertex v₀) 2 := by
    rcases unR_star (d.onRaw.presentation.map.vertexDefined v₀) with h | h | h <;> rw [h]
    · exact RawConstellation.LinkReach.single (linked_of_refs (a := (0, 0)) (b := (2, 0)) r₁ r₂ d₁)
    · exact RawConstellation.LinkReach.single (linked_of_refs (a := (1, 0)) (b := (2, 1)) r₄ r₃ d₂)
    · exact .refl
  obtain ⟨v, hv⟩ := exists_vertex_of_reach hone d hreach
  have hx₁ : (unR a b (branchTerm .left) (branchTerm .right)).rayRef
      (d.onRaw.presentation.map.vertex v) 0 = some (siteRay false a X) := by rw [hv]; exact r₂
  have hx₂ : (unR a b (branchTerm .left) (branchTerm .right)).rayRef
      (d.onRaw.presentation.map.vertex v) 1 = some (siteRay false b X) := by rw [hv]; exact r₃
  obtain ⟨w₁, -, e₁⟩ := vertexSubst_solves hMGU hone d hx₁ r₁ d₁.symm
  obtain ⟨w₂, -, e₂⟩ := vertexSubst_solves hMGU hone d hx₂ r₄ d₂.symm
  rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ hl,
    subst_branchTerm] at e₁
  rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ hr,
    subst_branchTerm] at e₂
  injection e₁ with _ h₁
  injection e₂ with _ h₂
  exact branchTerm_left_ne_right
    ((congrFun h₁ ⟨0, arity_site a⟩).symm.trans (congrFun h₂ ⟨0, arity_site b⟩))

/-- Frozen rays at two sites are renamings of one another only at one site. -/
theorem site_eq_of_rename {ρ : Nat → Nat} {s s' : Bool} {t t' : Term signature}
    (h : Term.rename ρ (Term.underlying (siteRay s a t)) = Term.underlying (siteRay s' b t')) :
    a = b := by
  injection h with hh
  injection hh with hf
  exact StableSite.colour_injective hf

/-- **The second cut's rays** are frozen at its interface, and there is one. -/
theorem unR_second_rays (hc : PlainTerm c) (hc' : PlainTerm c') (hu : ¬ Unifiable c c')
    {Z : RawConstellation signature}
    (hZ : ∀ {k p : Nat} {y : Term signature}, Z.rayRef k p = some y → y = siteRay false b c) :
    (∀ {k p : Nat} {y : Term signature},
        (frozenContraction hMGU (· = b) (Z.disjointUnion (oneRay true b c'))).rayRef k p = some y →
        ∃ ρ s t, Term.rename ρ y = Term.underlying (siteRay s b t)) ∧
      ∃ k p ρ, (frozenContraction hMGU (· = b) (Z.disjointUnion (oneRay true b c'))).rayRef k p =
        some (Term.rename ρ (Term.underlying (siteRay true b c'))) := by
  have e := unR_second hMGU hc hc' hu hZ
  constructor
  · intro k p y hy
    obtain ⟨k', p', ρ, hy'⟩ := ray_of_equivalent e hy
    obtain ⟨x, hx, hxy⟩ := freeze_ray hy'
    refine ⟨ρ, ?_⟩
    rw [hxy]
    rcases Nat.mod_two_eq_zero_or_one k' with h | h
    · rw [rayRef_union_of_even h] at hx
      rw [hZ hx]
      exact ⟨_, _, freezeRay_of_sel ((hasSelectedColour_siteRay hc).mpr rfl)⟩
    · rw [rayRef_union_of_odd h] at hx
      rw [(oneRay_rayRef hx).2.2]
      exact ⟨_, _, freezeRay_of_sel ((hasSelectedColour_siteRay hc').mpr rfl)⟩
  · have hx : (Z.disjointUnion (oneRay true b c')).rayRef 1 0 = some (siteRay true b c') := rfl
    obtain ⟨e⟩ := e
    obtain ⟨k, p, ρ, hy⟩ := ray_of_equivalent ⟨e.symm⟩ (freeze_rayRef (L := (· = b)) hx)
    have hf : freezeRay (· = b) (siteRay true b c') = Term.underlying (siteRay true b c') :=
      freezeRay_of_sel ((hasSelectedColour_siteRay hc').mpr rfl)
    rw [hf] at hy
    exact ⟨k, p, ρ, hy⟩

/-- **Joint solvability is needed in C7b.** Let `Φ = [+a(l)]`, `Ψ = [−a(X), −b(X)]`, `Ω = [+b(r)]`,
`L_A = {a}` and `L_B = {b}`, with `a ≠ b`. All the hypotheses of `two_cuts_of_forest` hold but joint
solvability, and the links of each interface on their own are a solvable forest. The simultaneous
frozen contraction has no star, while the two cuts in turn, in each order, have one: the first cut
sends the variable to its own constant, which loses the second cut's link. And the two orders
differ: the frozen rays of one are at `b`, and those of the other at `a`. -/
theorem solvability_needed (hab : a ≠ b) :
    let Φ := oneRay true a (branchTerm .left)
    let Ψ := unΨ a b
    let Ω := oneRay true b (branchTerm .right)
    let R := (Φ.disjointUnion Ψ).disjointUnion Ω
    (Located (fun _ => True) R ∧ Φ.NoSelectedRay (siteColours (· = b)) ∧
        Ω.NoSelectedRay (siteColours (· = a)) ∧ R.AtMostOnePartner selectStable ∧
        DependencyAcyclic R selectStable ∧ (∃ N, SolvableForest R (siteColours (· = a)) N) ∧
        ∃ N, SolvableForest R (siteColours (· = b)) N) ∧
      ¬ (frozenCut hMGU (· = b) (frozenCut hMGU (· = a) Φ Ψ) Ω).PresentationEquivalent
        (frozenContraction hMGU (siteOr (· = a) (· = b)) R) ∧
      ¬ (frozenCut hMGU (· = a) Φ (frozenCut hMGU (· = b) Ψ Ω)).PresentationEquivalent
        (frozenContraction hMGU (siteOr (· = a) (· = b)) R) ∧
      ¬ (frozenCut hMGU (· = b) (frozenCut hMGU (· = a) Φ Ψ) Ω).PresentationEquivalent
        (frozenCut hMGU (· = a) Φ (frozenCut hMGU (· = b) Ψ Ω)) := by
  intro Φ Ψ Ω R
  have hl : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
  have hr : PlainTerm (branchTerm .right) := plainTerm_branchTerm _
  have hlr : ¬ Unifiable (branchTerm .left) (branchTerm .right) := by
    rintro ⟨α, β, e⟩
    rw [subst_branchTerm, subst_branchTerm] at e
    exact branchTerm_left_ne_right e
  have hrl : ¬ Unifiable (branchTerm .right) (branchTerm .left) := fun h => hlr h.symm
  -- the simultaneous contraction has no star
  have hnone : ∀ {k p : Nat} {y : Term signature},
      (frozenContraction hMGU (siteOr (· = a) (· = b)) R).rayRef k p = some y → False := by
    intro k p y hy
    obtain ⟨x, hx, -⟩ := freeze_ray hy
    obtain ⟨d, -⟩ := (contracted_rayRef_iff hMGU).mp hx
    exact unR_no_class hMGU hab d
  -- `A` first
  obtain ⟨-, kA, pA, ρA, hyA⟩ := unR_second_rays hMGU (b := b) hl hr hlr
    (fun hy => unR_first hMGU hab hl (fun θ => subst_branchTerm θ _) hy)
  -- `B` first, with the two sides exchanged
  have swap : (frozenCut hMGU (· = a) Φ (frozenCut hMGU (· = b) Ψ Ω)).PresentationEquivalent
      (frozenContraction hMGU (· = a) ((frozenCut hMGU (· = b) (oneRay true b (branchTerm .right))
        (unΨ b a)).disjointUnion (oneRay true a (branchTerm .left)))) := by
    have e₁ : (unΨ a b).PresentationEquiv (unΨ b a) := by
      show (RawConstellation.ofList [listStar [_, _]]).PresentationEquiv
        (RawConstellation.ofList [listStar [_, _]])
      rw [listStar_pair, listStar_pair]
      exact ofList_moveToEnd [] [] (binaryStar_swap _ _)
    obtain ⟨e₂⟩ := frozenContraction_equivalent hMGU (L := (· = b))
      ⟨(e₁.disjointUnion (RawConstellation.PresentationEquiv.refl Ω)).trans
        (RawConstellation.disjointUnion_comm (unΨ b a) Ω)⟩
    exact frozenContraction_equivalent hMGU
      ⟨((RawConstellation.PresentationEquiv.refl Φ).disjointUnion e₂).trans
        (RawConstellation.disjointUnion_comm Φ _)⟩
  obtain ⟨hB, kB, pB, ρB, hyB⟩ := unR_second_rays hMGU (b := a) hr hl hrl
    (fun hy => unR_first hMGU (Ne.symm hab) hr (fun θ => subst_branchTerm θ _) hy)
  refine ⟨⟨?_, noSelectedRay_oneRay (K := (· = b)) hl hab,
    noSelectedRay_oneRay (K := (· = a)) hr (Ne.symm hab), unR_partner hab hl hr fun _ _ h => h,
    unR_acyclic hab hl hr fun _ _ h => h, ⟨3, unR_forest hab hl hr fun θ => subst_branchTerm θ _⟩,
    ⟨3, unR_forest' hab hl hr fun θ => subst_branchTerm θ _⟩⟩, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · intro k p x hx
    rcases unR_rays hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact .inl ⟨_, _, _, trivial, hl, rfl⟩
    · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, trivial, hr, rfl⟩
  · obtain ⟨_, _, _, hy⟩ := ray_of_equivalent h hyA
    exact hnone hy
  · obtain ⟨s⟩ := swap
    obtain ⟨h⟩ := h
    obtain ⟨_, _, _, hy⟩ := ray_of_equivalent ⟨s.symm.trans h⟩ hyB
    exact hnone hy
  · obtain ⟨s⟩ := swap
    obtain ⟨h⟩ := h
    obtain ⟨k, p, ρ, hy⟩ := ray_of_equivalent ⟨h.trans s⟩ hyA
    obtain ⟨ρ', s', t', e'⟩ := hB hy
    rw [Term.rename_comp, Term.rename_comp] at e'
    exact hab (site_eq_of_rename e').symm

end Unsolvable

end TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutCoherence
