import Experiments.CaseTyped.ContextualCongruence
import Experiments.CaseTyped.ContextComposition
import Experiments.CaseTyped.Exactness

/-!
# R_c⁺: the contextual congruence of per-star arrows under the pole, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves statements of the contextual congruence
track, which `CaseTyped.ContextualCongruence` states first: what composition by execution respects
of per-star arrows between generated types, when the observation is `≃_c` alone. No statement of
that module is changed here, and no definition is added to it.

**What it proves,** in the brief's order.
- *T1, sorted anti-unification* (`sortedAntiUnification_holds`). The pattern is `antiUnify τ u v`,
  by recursion on the sort: constructors that the two values share are kept, and two values with
  different heads give the variable `disagreementVar s u v`, a number of the sort and of the two
  values (`natPairCode`, `genSortNat`, `genValueNat`), so that a variable stands for one
  disagreement pair at one sort (`disagreementVar_inj`). Its context and its two substitutions are
  built with it (`antiUnify_spec`), merged at products. Minimality is `antiUnify_subst_eq`: for a
  typed pattern `t` with the two values as instances `α t` and `β t`, sending each variable to the
  anti-unifier of its two images sends `t` to the anti-unifier, so every instance of the
  anti-unifier is an instance of `t` (`isAntiUnifier_antiUnify`, with `InTWith.subst_inv`).
- *The per-star toolkit.* A selected composite of per-star arrows, with or without stars, is a
  per-star arrow and a keyed join of its factors (`KeyedJoin`, `keyedJoin_of_selected`): the three
  facts of the brief in one form, on the stars' relations (`StarRelates`). `PointCover E E'` says
  that every pair a star of `E` relates is related by a star of `E'`, and two pairs of two distinct
  stars by two distinct stars. Two per-star arrows that cover each other are `≃_c`
  (`equivC_of_pointCover`: both empty, both ill-split, or both R_c-shaped with one relation);
  composition by the selected execution respects covering (`pointCover_composite`); so they are
  context-equivalent (`contextEquiv_of_pointCover`).
- *Existence, apart* (`contextCompositesExist_holds`): under `HMGU` with a star in each factor,
  with none with an empty factor; every selected composite is a per-star arrow with the composite
  relation.
- *T5, a third copy of a repeated star* (`contextRepeatedStar_holds`): the two arrows cover each
  other.
- *T3, separation by guards* (`guardSeparation_holds`). A star's relation does not depend on the
  context that types it (`starRelates_iff_of_typed`, `admitsInput_iff_of_typed`), so the two
  admissions of a covering star are instances of one guard under one context, and T1's minimality
  applies. Two R_c-shaped arrows with one relation and different guards have two inputs covered
  with one star by one and with two by the other (`exists_coversOneTwo_of_not_sameGuards`). The
  context `[+i(c), −o(ℓ)]`, `ℓ` their anti-unifier, then composes to one star with the first and to
  two stars relating `c` with the second (`guardSeparation_core`, from any type `U` and value `c`);
  at `U = 1` the first is a member (`guardSeparatedAt_of_covers`).
- *T2, soundness on R_c-shaped arrows* (`contextSoundnessShaped_holds`): two R_c-shaped arrows
  with one relation and the same guards cover each other (`pointCover_of_sameRel_sameGuards`), so
  they are context-equivalent (`contextEquiv_of_sameRel_sameGuards`).
- *T4, the characterisation* (`contextCharacterisationShaped_holds`): T2 with D1-b one way; the
  other way, under `HMGU`, by T3's context from `A` itself, an R_c-shaped arrow with a star being
  `≃_c` to no arrow with ill-shaped splits (`not_equivC_of_rcShaped_of_not_splitsWellShaped`).
- *For the fixtures*: two arrows that cover each other have the same capped hitting function
  (`sameHitting_of_pointCover`), and a split of typed patterns is a per-star arrow whose stars'
  relations are read under their contexts (`perStarArrow_groundSplit`,
  `starRelates_groundSplit_iff`). The fixtures themselves are proved in
  `CaseTyped.ContextualCongruenceCalibration`.
- *T8, bracketing* (`contextBracketing_holds`): each bracketing of a two-sided composite is a join
  of the three arrows keyed by flat triples of stars (`KeyedJoin₃`, `keyedJoin₃_left`,
  `keyedJoin₃_right`), so the two cover each other (`pointCover_of_keyedJoin₃`) and are `≃_c`.

**Source contract.** The statements are `CaseTyped.ContextualCongruence`'s, from the track's brief
(porter C1, wave 6); its source contract is theirs. The library facts used are named in each
docstring.

**What is not claimed.** Anything beyond the statements proved: no identity type, higher structure
or category, nothing about univalence, no new pole and no class count. T1 is at the generated
types only.

**Choices made here.**
- *The variables' names* are numbers of the sort and of the two values, by an injective pairing;
  the statement asks only that a variable determine its sort and its pair.
- *T1 belongs lower*: it is about terms, sorts and instance sets only, and could stand beside
  `unifiable_iff_exists_instanceSet` in `CaseTyped.PointBiorthogonals`, with the value inversions
  it reads from `CaseTyped.Exactness`. It is kept here until a second consumer asks for it.

**Choice.** T1 and everything it rests on use no `Classical.choice`: `propext` and `Quot.sound`
only. `omega` is used on arithmetic goals and on `False` alone, where it does not argue
classically. The statements about composites use `Classical.choice`, through
`composite_perStarArrows`, D1-b and the case distinctions on whether a factor has a star and
whether two stars relate one input: `keyedJoin_of_selected`, `equivC_of_pointCover`,
`pointCover_composite`, `contextEquiv_of_pointCover`, the three existence lemmas,
`contextCompositesExist_holds` and `contextRepeatedStar_holds`; and T3's `guardSeparation_core`,
`guardSeparatedAt_of_covers`, `exists_coversOneTwo_of_unmatched`,
`exists_coversOneTwo_of_not_sameGuards` and `guardSeparation_holds`, the last three also by
classical case distinctions on admission; and T2's and T4's `contextEquiv_of_sameRel_sameGuards`,
`contextSoundnessShaped_holds`, `not_equivC_of_rcShaped_of_not_splitsWellShaped` and
`contextCharacterisationShaped_holds`; and T8's `contextBracketing_holds`.
`pointCover_of_sameRel_sameGuards`, `sameHitting_of_pointCover`, `perStarArrow_groundSplit`,
`starRelates_groundSplit_iff` and the ternary joins' lemmas (`keyedJoin₃_left`,
`keyedJoin₃_right`, `pointCover_of_keyedJoin₃`) use none. The lemmas on
one arrow's stars (`StarRelates`' lemmas,
`not_splitsWellShaped_of_starRelates`, `rcShaped_of_no_overlap`, `perStarArrow_addCopy`,
`starRelates_iff_of_typed`, `admitsInput_iff_of_typed` and the one-star arrows') use none.

**Ledger** (plan §4). Scope: base. Generated here: `sortedAntiUnification_holds` (G1.rel, given
S0.*); `equivC_of_pointCover` (G1.eqc, given S0.*); `keyedJoin_of_selected`,
`pointCover_composite`, `contextEquiv_of_pointCover`, `exists_selected_of_not_occurs` and
`contextRepeatedStar_holds` (G1.comp, given S0.* and S1.wire); `exists_selected_of_occurs`,
`exists_selected_perStar` and `contextCompositesExist_holds` (G1.comp, with L.hMGU);
`guardSeparation_core` (G1.comp, given S0.* and S1.wire), `guardSeparatedAt_of_covers` and
`guardSeparation_holds` (G1.comp, with L.hMGU); `contextEquiv_of_sameRel_sameGuards` and
`contextSoundnessShaped_holds` (G1.comp, given S0.* and S1.wire) and
`contextCharacterisationShaped_holds` (G1.comp, with L.hMGU). Support, proved:
`pointCover_of_sameRel_sameGuards`, `sameHitting_of_pointCover`, `perStarArrow_groundSplit` and
`starRelates_groundSplit_iff` (S0.sequent) and
`not_equivC_of_rcShaped_of_not_splitsWellShaped` (S0.H3c). Support, proved: `ctx_eq_of_inT`
(S0.sorts), a
star's relation under one context, the one-star arrows, `CoversOneTwo` and its two existence
lemmas (S0.sequent), `rayTyped_patternStar` (S0.universe). Support,
proved: the numbers and their injectivity, `antiUnify` with its equations, `antiUnify_spec`,
`antiUnify_subst_eq` and `isAntiUnifier_antiUnify` (S0.pres; `genSortNat` and `genSortNat_inj`
S0.sorts); the stars' relations, the empty arrow, `PointCover` and `perStarArrow_addCopy`
(S0.sequent); `KeyedJoin` (S0.exec); `not_splitsWellShaped_of_starRelates` (S0.H3c). Supplied here:
nothing.

**Imports.** `CaseTyped.ContextualCongruence`, for the statements. `CaseTyped.ContextComposition`,
for admission along a cut. `CaseTyped.Exactness`, for the inversions of values by their head
(`isValue_sum_inv`, `isValue_prod_inv`, `inlTerm_ne_inrTerm`). No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## T1: sorted anti-unification -/

section AntiUnification

/-- **A pairing of natural numbers** (support; ledger S0.pres): `2^a (2b + 1)`, injective
(`natPairCode_inj`). It names the variables of an anti-unifier. -/
def natPairCode (a b : Nat) : Nat := 2 ^ a * (2 * b + 1)

/-- **The pairing is injective** (support; ledger S0.pres): the power of two and the odd part of a
positive number are unique. -/
theorem natPairCode_inj : ∀ {a a' b b' : Nat}, natPairCode a b = natPairCode a' b' → a = a' ∧ b = b'
  | 0, 0, b, b', h => by
      unfold natPairCode at h
      rw [Nat.pow_zero, Nat.one_mul, Nat.one_mul] at h
      exact ⟨rfl, by omega⟩
  | 0, a' + 1, b, b', h => by
      unfold natPairCode at h
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_right_comm] at h
      generalize 2 ^ a' * (2 * b' + 1) = m at h
      omega
  | a + 1, 0, b, b', h => by
      unfold natPairCode at h
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_right_comm] at h
      generalize 2 ^ a * (2 * b + 1) = m at h
      omega
  | a + 1, a' + 1, b, b', h => by
      have h' : natPairCode a b = natPairCode a' b' := by
        unfold natPairCode at h ⊢
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_right_comm (2 ^ a')] at h
        generalize 2 ^ a * (2 * b + 1) = m at h ⊢
        generalize 2 ^ a' * (2 * b' + 1) = m' at h ⊢
        omega
      obtain ⟨h₁, h₂⟩ := natPairCode_inj h'
      exact ⟨by omega, h₂⟩

/-- **A number for each generated type** (support; ledger S0.sorts), injective
(`genSortNat_inj`). -/
def genSortNat : CaseSort genSignature.Base → Nat
  | .one => 0
  | .sum a b => 2 * natPairCode (genSortNat a) (genSortNat b) + 1
  | .prod a b => 2 * natPairCode (genSortNat a) (genSortNat b) + 2
  | .base e => nomatch e

/-- **Distinct generated types have distinct numbers** (support; ledger S0.sorts). -/
theorem genSortNat_inj : ∀ {s s' : CaseSort genSignature.Base},
    genSortNat s = genSortNat s' → s = s'
  | .one, .one, _ => rfl
  | .one, .sum _ _, h => by unfold genSortNat at h; exfalso; omega
  | .one, .prod _ _, h => by unfold genSortNat at h; exfalso; omega
  | .sum _ _, .one, h => by unfold genSortNat at h; exfalso; omega
  | .prod _ _, .one, h => by unfold genSortNat at h; exfalso; omega
  | .sum _ _, .prod _ _, h => by unfold genSortNat at h; exfalso; omega
  | .prod _ _, .sum _ _, h => by unfold genSortNat at h; exfalso; omega
  | .sum a b, .sum a' b', h => by
      have h' : natPairCode (genSortNat a) (genSortNat b) =
          natPairCode (genSortNat a') (genSortNat b') := by
        unfold genSortNat at h
        omega
      obtain ⟨h₁, h₂⟩ := natPairCode_inj h'
      rw [genSortNat_inj h₁, genSortNat_inj h₂]
  | .prod a b, .prod a' b', h => by
      have h' : natPairCode (genSortNat a) (genSortNat b) =
          natPairCode (genSortNat a') (genSortNat b') := by
        unfold genSortNat at h
        omega
      obtain ⟨h₁, h₂⟩ := natPairCode_inj h'
      rw [genSortNat_inj h₁, genSortNat_inj h₂]
  | .base e, _, _ => nomatch e
  | _, .base e, _ => nomatch e

/-- **A number for each closed value of a generated type** (support; ledger S0.pres), read off
the term along the sort, injective on the values of one sort (`genValueNat_inj`). -/
def genValueNat : CaseSort genSignature.Base → Term signature → Nat
  | .one, _ => 0
  | .sum a b, t =>
      match t with
      | .app (.plain 8) args => 2 * genValueNat a (args ⟨0, by decide⟩)
      | .app (.plain 10) args => 2 * genValueNat b (args ⟨0, by decide⟩) + 1
      | _ => 0
  | .prod a b, t =>
      match t with
      | .app (.plain 12) args =>
          match args ⟨0, by decide⟩ with
          | .app (.plain 1) ps =>
              natPairCode (genValueNat a (ps ⟨0, by decide⟩)) (genValueNat b (ps ⟨1, by decide⟩))
          | _ => 0
      | _ => 0
  | .base e, _ => nomatch e

theorem genValueNat_inl (a b : CaseSort genSignature.Base) (u : Term signature) :
    genValueNat (.sum a b) (inlTerm u) = 2 * genValueNat a u := rfl

theorem genValueNat_inr (a b : CaseSort genSignature.Base) (u : Term signature) :
    genValueNat (.sum a b) (inrTerm u) = 2 * genValueNat b u + 1 := rfl

theorem genValueNat_pair (a b : CaseSort genSignature.Base) (u w : Term signature) :
    genValueNat (.prod a b) (pairTerm u w) = natPairCode (genValueNat a u) (genValueNat b w) := rfl

/-- **Distinct values of one generated type have distinct numbers** (support; ledger S0.pres):
by the sort, with the values' heads (`isValue_sum_inv`, `isValue_prod_inv`). -/
theorem genValueNat_inj : ∀ (s : CaseSort genSignature.Base) {u v : Term signature},
    IsValue genSignature s u → IsValue genSignature s v → genValueNat s u = genValueNat s v → u = v
  | .one, _, _, hu, hv, _ =>
      (eq_unitTerm_of_isValue_one hu).trans (eq_unitTerm_of_isValue_one hv).symm
  | .sum a b, _, _, hu, hv, h => by
      rcases isValue_sum_inv hu with ⟨u', rfl, hu'⟩ | ⟨u', rfl, hu'⟩ <;>
        rcases isValue_sum_inv hv with ⟨v', rfl, hv'⟩ | ⟨v', rfl, hv'⟩
      · rw [genValueNat_inl, genValueNat_inl] at h
        rw [genValueNat_inj a hu' hv' (by omega)]
      · rw [genValueNat_inl, genValueNat_inr] at h
        exfalso
        omega
      · rw [genValueNat_inr, genValueNat_inl] at h
        exfalso
        omega
      · rw [genValueNat_inr, genValueNat_inr] at h
        rw [genValueNat_inj b hu' hv' (by omega)]
  | .prod a b, _, _, hu, hv, h => by
      obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := isValue_prod_inv hu
      obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ := isValue_prod_inv hv
      rw [genValueNat_pair, genValueNat_pair] at h
      obtain ⟨h₁, h₂⟩ := natPairCode_inj h
      rw [genValueNat_inj a hu₁ hv₁ h₁, genValueNat_inj b hu₂ hv₂ h₂]
  | .base e, _, _, _, _, _ => nomatch e

/-- **The variable of a disagreement pair at a sort** (support; ledger S0.pres; the track's brief,
T1: "a variable of ℓ stands for one disagreement pair at one sort"): the name of the variable that
stands for the pair `(u, v)` of values of `s`, a number of the sort and of the two values. Two
positions of one sort where the pair is the same get one variable; the same pair at two sorts gets
two (`disagreementVar_inj`). -/
def disagreementVar (s : CaseSort genSignature.Base) (u v : Term signature) : Nat :=
  natPairCode (genSortNat s) (natPairCode (genValueNat s u) (genValueNat s v))

/-- **A variable stands for one disagreement pair at one sort** (support; ledger S0.pres): the name
determines the sort and the two values. -/
theorem disagreementVar_inj {s s' : CaseSort genSignature.Base} {u v u' v' : Term signature}
    (hu : IsValue genSignature s u) (hv : IsValue genSignature s v)
    (hu' : IsValue genSignature s' u') (hv' : IsValue genSignature s' v')
    (h : disagreementVar s u v = disagreementVar s' u' v') : s = s' ∧ u = u' ∧ v = v' := by
  obtain ⟨h₁, h₂⟩ := natPairCode_inj h
  obtain rfl := genSortNat_inj h₁
  obtain ⟨h₃, h₄⟩ := natPairCode_inj h₂
  exact ⟨rfl, genValueNat_inj s hu hu' h₃, genValueNat_inj s hv hv' h₄⟩

/-- **The anti-unifier of two values of a generated type** (support; ledger S0.pres; the track's
brief, T1): by recursion on the sort. At `1` it is `⋆`; at a sum, two left injections or two right
injections keep their constructor over the anti-unifier of their arguments, and any other two
terms give the variable of their disagreement pair at that sort (`disagreementVar`); at a product,
two pairs give the pair of the anti-unifiers of their components. Two equal values give
themselves. It is a term of the sort under a context that sorts its variables
(`antiUnify_spec`). -/
def antiUnify : CaseSort genSignature.Base → Term signature → Term signature → Term signature
  | .one, _, _ => unitTerm
  | .sum a b, u, v =>
      match u, v with
      | .app (.plain 8) us, .app (.plain 8) vs =>
          inlTerm (antiUnify a (us ⟨0, by decide⟩) (vs ⟨0, by decide⟩))
      | .app (.plain 10) us, .app (.plain 10) vs =>
          inrTerm (antiUnify b (us ⟨0, by decide⟩) (vs ⟨0, by decide⟩))
      | _, _ => .var (disagreementVar (.sum a b) u v)
  | .prod a b, u, v =>
      match u, v with
      | .app (.plain 12) us, .app (.plain 12) vs =>
          match us ⟨0, by decide⟩, vs ⟨0, by decide⟩ with
          | .app (.plain 1) ul, .app (.plain 1) vl =>
              pairTerm (antiUnify a (ul ⟨0, by decide⟩) (vl ⟨0, by decide⟩))
                (antiUnify b (ul ⟨1, by decide⟩) (vl ⟨1, by decide⟩))
          | _, _ => .var (disagreementVar (.prod a b) u v)
      | _, _ => .var (disagreementVar (.prod a b) u v)
  | .base e, _, _ => nomatch e

theorem antiUnify_inl (a b : CaseSort genSignature.Base) (u v : Term signature) :
    antiUnify (.sum a b) (inlTerm u) (inlTerm v) = inlTerm (antiUnify a u v) := rfl

theorem antiUnify_inr (a b : CaseSort genSignature.Base) (u v : Term signature) :
    antiUnify (.sum a b) (inrTerm u) (inrTerm v) = inrTerm (antiUnify b u v) := rfl

theorem antiUnify_inl_inr (a b : CaseSort genSignature.Base) (u v : Term signature) :
    antiUnify (.sum a b) (inlTerm u) (inrTerm v) =
      .var (disagreementVar (.sum a b) (inlTerm u) (inrTerm v)) := rfl

theorem antiUnify_inr_inl (a b : CaseSort genSignature.Base) (u v : Term signature) :
    antiUnify (.sum a b) (inrTerm u) (inlTerm v) =
      .var (disagreementVar (.sum a b) (inrTerm u) (inlTerm v)) := rfl

theorem antiUnify_pair (a b : CaseSort genSignature.Base) (u₁ u₂ v₁ v₂ : Term signature) :
    antiUnify (.prod a b) (pairTerm u₁ u₂) (pairTerm v₁ v₂) =
      pairTerm (antiUnify a u₁ v₁) (antiUnify b u₂ v₂) := rfl


/-- **One disagreement variable, sorted and substituted** (support; ledger S0.pres): the context
that sorts the variable of the pair `(u, v)` at `s` alone, with the two substitutions that send it
to `u` and to `v`. -/
theorem disagreementVar_spec {s : CaseSort genSignature.Base} {u v : Term signature}
    (hu : IsValue genSignature s u) (hv : IsValue genSignature s v) (hne : u ≠ v) :
    ∃ (Γ : SortCtx genSignature) (θ θ' : Nat → Term signature),
      InT genSignature Γ s (.var (disagreementVar s u v)) ∧
      Term.subst θ (.var (disagreementVar s u v)) = u ∧
      Term.subst θ' (.var (disagreementVar s u v)) = v ∧
      ∀ n s', Γ n = some s' → ∃ c d, IsValue genSignature s' c ∧ IsValue genSignature s' d ∧
        c ≠ d ∧ n = disagreementVar s' c d ∧ θ n = c ∧ θ' n = d := by
  refine ⟨fun n => if n = disagreementVar s u v then some s else none,
    fun n => if n = disagreementVar s u v then u else .var n,
    fun n => if n = disagreementVar s u v then v else .var n,
    InTWith.var ⟨ite_eq_left rfl, sortInhabited_gen s⟩, ite_eq_left rfl, ite_eq_left rfl,
    fun n s' hn => ?_⟩
  have hn' : (if n = disagreementVar s u v then some s else none) = some s' := hn
  by_cases h : n = disagreementVar s u v
  · rw [ite_eq_left h] at hn'
    cases hn'
    exact ⟨u, v, hu, hv, hne, h, ite_eq_left h, ite_eq_left h⟩
  · rw [ite_eq_right h] at hn'
    cases hn'

/-- **The anti-unifier, with its context and its two substitutions** (support; ledger S0.pres; the
track's brief, T1): for two values `u` and `v` of a generated type `τ`, a sort context `Γ` under
which `antiUnify τ u v` is a term of `T_τ`, and two substitutions that send it to `u` and to `v`,
such that every variable that `Γ` sorts is the variable of one disagreement pair at its sort
(`disagreementVar`), two distinct values of that sort, which the substitutions give. By recursion
on the sort; at a product the two components' contexts and substitutions are merged, and they
agree where both sort a variable, since a variable's name determines its sort and its pair
(`disagreementVar_inj`). No choice. -/
theorem antiUnify_spec : ∀ (τ : CaseSort genSignature.Base) {u v : Term signature},
    IsValue genSignature τ u → IsValue genSignature τ v →
    ∃ (Γ : SortCtx genSignature) (θ θ' : Nat → Term signature),
      InT genSignature Γ τ (antiUnify τ u v) ∧ Term.subst θ (antiUnify τ u v) = u ∧
      Term.subst θ' (antiUnify τ u v) = v ∧
      ∀ n s, Γ n = some s → ∃ c d, IsValue genSignature s c ∧ IsValue genSignature s d ∧ c ≠ d ∧
        n = disagreementVar s c d ∧ θ n = c ∧ θ' n = d
  | .one, u, v, hu, hv => by
      refine ⟨fun _ => none, fun n => .var n, fun n => .var n, InTWith.unit, ?_, ?_,
        fun n s hn => by cases hn⟩
      · rw [eq_unitTerm_of_isValue_one hu]
        exact subst_unitTerm _
      · rw [eq_unitTerm_of_isValue_one hv]
        exact subst_unitTerm _
  | .sum a b, u, v, hu, hv => by
      rcases isValue_sum_inv hu with ⟨u', rfl, hu'⟩ | ⟨u', rfl, hu'⟩ <;>
        rcases isValue_sum_inv hv with ⟨v', rfl, hv'⟩ | ⟨v', rfl, hv'⟩
      · obtain ⟨Γ, θ, θ', hT, h₁, h₂, hinv⟩ := antiUnify_spec a hu' hv'
        refine ⟨Γ, θ, θ', InTWith.inl hT, ?_, ?_, hinv⟩
        · show inlTerm (Term.subst θ (antiUnify a u' v')) = inlTerm u'
          rw [h₁]
        · show inlTerm (Term.subst θ' (antiUnify a u' v')) = inlTerm v'
          rw [h₂]
      · exact disagreementVar_spec hu hv inlTerm_ne_inrTerm
      · exact disagreementVar_spec hu hv fun e => inlTerm_ne_inrTerm e.symm
      · obtain ⟨Γ, θ, θ', hT, h₁, h₂, hinv⟩ := antiUnify_spec b hu' hv'
        refine ⟨Γ, θ, θ', InTWith.inr hT, ?_, ?_, hinv⟩
        · show inrTerm (Term.subst θ (antiUnify b u' v')) = inrTerm u'
          rw [h₁]
        · show inrTerm (Term.subst θ' (antiUnify b u' v')) = inrTerm v'
          rw [h₂]
  | .prod a b, u, v, hu, hv => by
      obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := isValue_prod_inv hu
      obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ := isValue_prod_inv hv
      obtain ⟨Γ₁, θ₁, θ₁', hT₁, e₁, e₁', hinv₁⟩ := antiUnify_spec a hu₁ hv₁
      obtain ⟨Γ₂, θ₂, θ₂', hT₂, e₂, e₂', hinv₂⟩ := antiUnify_spec b hu₂ hv₂
      -- the merged context and substitutions: the first component's where it sorts a variable
      have key₁ : ∀ n s, Γ₁ n = some s →
          (if (Γ₁ n).isSome then Γ₁ n else Γ₂ n) = some s ∧
          (if (Γ₁ n).isSome then θ₁ n else θ₂ n) = θ₁ n ∧
          (if (Γ₁ n).isSome then θ₁' n else θ₂' n) = θ₁' n := fun n s hn => by
        have hs : (Γ₁ n).isSome = true := by rw [hn]; rfl
        rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs]
        exact ⟨hn, rfl, rfl⟩
      have key₂ : ∀ n s, Γ₂ n = some s →
          (if (Γ₁ n).isSome then Γ₁ n else Γ₂ n) = some s ∧
          (if (Γ₁ n).isSome then θ₁ n else θ₂ n) = θ₂ n ∧
          (if (Γ₁ n).isSome then θ₁' n else θ₂' n) = θ₂' n := fun n s hn => by
        by_cases hs : (Γ₁ n).isSome = true
        · obtain ⟨s', h₁⟩ := Option.isSome_iff_exists.mp hs
          obtain ⟨c', d', hc', hd', -, en', hθ', hθ''⟩ := hinv₁ n s' h₁
          obtain ⟨c, d, hc, hd, -, en, hθ, hθ₂'⟩ := hinv₂ n s hn
          obtain ⟨rfl, rfl, rfl⟩ := disagreementVar_inj hc' hd' hc hd (en'.symm.trans en)
          obtain ⟨k₁, k₂, k₃⟩ := key₁ n s' h₁
          exact ⟨k₁, k₂.trans (hθ'.trans hθ.symm), k₃.trans (hθ''.trans hθ₂'.symm)⟩
        · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs]
          exact ⟨hn, rfl, rfl⟩
      refine ⟨fun n => if (Γ₁ n).isSome then Γ₁ n else Γ₂ n,
        fun n => if (Γ₁ n).isSome then θ₁ n else θ₂ n,
        fun n => if (Γ₁ n).isSome then θ₁' n else θ₂' n,
        InTWith.pair (hT₁.mono fun x s hx => ⟨(key₁ x s hx.1).1, hx.2⟩)
          (hT₂.mono fun x s hx => ⟨(key₂ x s hx.1).1, hx.2⟩), ?_, ?_, fun n s hn => ?_⟩
      · rw [antiUnify_pair, subst_pairTerm]
        have h₁ : Term.subst (fun n => if (Γ₁ n).isSome then θ₁ n else θ₂ n)
            (antiUnify a u₁ v₁) = u₁ :=
          (Term.subst_congr_hasVar _ _ fun x hx => by
            obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar hT₁ hx
            exact (key₁ x s hs.1).2.1).trans e₁
        have h₂ : Term.subst (fun n => if (Γ₁ n).isSome then θ₁ n else θ₂ n)
            (antiUnify b u₂ v₂) = u₂ :=
          (Term.subst_congr_hasVar _ _ fun x hx => by
            obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar hT₂ hx
            exact (key₂ x s hs.1).2.1).trans e₂
        rw [h₁, h₂]
      · rw [antiUnify_pair, subst_pairTerm]
        have h₁ : Term.subst (fun n => if (Γ₁ n).isSome then θ₁' n else θ₂' n)
            (antiUnify a u₁ v₁) = v₁ :=
          (Term.subst_congr_hasVar _ _ fun x hx => by
            obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar hT₁ hx
            exact (key₁ x s hs.1).2.2).trans e₁'
        have h₂ : Term.subst (fun n => if (Γ₁ n).isSome then θ₁' n else θ₂' n)
            (antiUnify b u₂ v₂) = v₂ :=
          (Term.subst_congr_hasVar _ _ fun x hx => by
            obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar hT₂ hx
            exact (key₂ x s hs.1).2.2).trans e₂'
        rw [h₁, h₂]
      · have hn' : (if (Γ₁ n).isSome then Γ₁ n else Γ₂ n) = some s := hn
        by_cases hs : (Γ₁ n).isSome = true
        · rw [ite_eq_left hs] at hn'
          obtain ⟨c, d, hc, hd, hne, en, hθ, hθ'⟩ := hinv₁ n s hn'
          obtain ⟨-, k₂, k₃⟩ := key₁ n s hn'
          exact ⟨c, d, hc, hd, hne, en, k₂.trans hθ, k₃.trans hθ'⟩
        · rw [ite_eq_right hs] at hn'
          obtain ⟨c, d, hc, hd, hne, en, hθ, hθ'⟩ := hinv₂ n s hn'
          obtain ⟨-, k₂, k₃⟩ := key₂ n s hn'
          exact ⟨c, d, hc, hd, hne, en, k₂.trans hθ, k₃.trans hθ'⟩
  | .base e, _, _, _, _ => nomatch e

/-- **The anti-unifier of the two instances of a typed pattern, instantiated** (support; ledger
S0.pres): for a term `t` of `T_τ` under `Δ` and any substitutions `α`, `β` and `γ`, sending each
variable `y` of sort `s` to the `γ`-instance of the anti-unifier, at `s`, of `α y` and `β y` sends
`t` to the `γ`-instance of the anti-unifier, at `τ`, of `α t` and `β t`. By the typing of `t`: the
anti-unifier follows the constructors that `α t` and `β t` share, which are `t`'s, and a variable
of `t` occurs at positions of its one sort, where the anti-unifier is the same term. So every
instance of the anti-unifier is an instance of `t`: this is its minimality. -/
theorem antiUnify_subst_eq {Δ : SortCtx genSignature} (α β γ : Nat → Term signature)
    {τ : CaseSort genSignature.Base} {t : Term signature} (h : InT genSignature Δ τ t) :
    Term.subst (fun y => match Δ y with
        | some s => Term.subst γ (antiUnify s (α y) (β y))
        | none => .var y) t =
      Term.subst γ (antiUnify τ (Term.subst α t) (Term.subst β t)) := by
  unfold InT at h
  induction h with
  | @var x s hv =>
      show (match Δ x with
        | some s => Term.subst γ (antiUnify s (α x) (β x))
        | none => .var x) = _
      rw [hv.1]
      rfl
  | unit =>
      rw [subst_unitTerm]
      exact (subst_unitTerm γ).symm
  | @inl a b t _ ih =>
      show inlTerm (Term.subst _ t) =
        inlTerm (Term.subst γ (antiUnify a (Term.subst α t) (Term.subst β t)))
      rw [ih]
  | @inr a b t _ ih =>
      show inrTerm (Term.subst _ t) =
        inrTerm (Term.subst γ (antiUnify b (Term.subst α t) (Term.subst β t)))
      rw [ih]
  | pair _ _ ih₁ ih₂ =>
      rw [subst_pairTerm, subst_pairTerm, subst_pairTerm, antiUnify_pair, subst_pairTerm, ih₁, ih₂]
  | @base c _ _ _ => exact nomatch c

/-- **`antiUnify τ u v` is an anti-unifier of `u` and `v`** (support; ledger S0.pres; the track's
brief, T1): under the context of `antiUnify_spec`, it is a term of `T_τ` with both values among
its instances, and every instance of it is an instance of every typed pattern `t` of `T_τ` that
has both. For such a `t`, with `u = α t` and `v = β t`, and an instance `γ ℓ` of the anti-unifier
`ℓ`: the substitution of `antiUnify_subst_eq` sends `t` to `γ ℓ`, a value of `τ`; so it sends each
variable of `t` to a value of its sort (`InTWith.subst_inv`), and off `t`'s variables `α` does. The
two substitutions and the facts about the sorted variables are `antiUnify_spec`'s. -/
theorem isAntiUnifier_antiUnify {τ : CaseSort genSignature.Base} {u v : Term signature}
    (hu : IsValue genSignature τ u) (hv : IsValue genSignature τ v) :
    ∃ Γ : SortCtx genSignature, IsAntiUnifier τ u v Γ (antiUnify τ u v) ∧
      ∃ θ θ' : Nat → Term signature, ClosedSorted genSignature Γ θ ∧
        ClosedSorted genSignature Γ θ' ∧ Term.subst θ (antiUnify τ u v) = u ∧
        Term.subst θ' (antiUnify τ u v) = v ∧ (∀ n s, Γ n = some s → θ n ≠ θ' n) ∧
        ∀ n m s, Γ n = some s → Γ m = some s → θ n = θ m → θ' n = θ' m → n = m := by
  obtain ⟨Γ, θ, θ', hT, h₁, h₂, hinv⟩ := antiUnify_spec τ hu hv
  have hθ : ClosedSorted genSignature Γ θ := fun n s hn => by
    obtain ⟨c, d, hc, -, -, -, e, -⟩ := hinv n s hn
    rw [e]
    exact hc
  have hθ' : ClosedSorted genSignature Γ θ' := fun n s hn => by
    obtain ⟨c, d, -, hd, -, -, -, e⟩ := hinv n s hn
    rw [e]
    exact hd
  refine ⟨Γ, ⟨hT, ⟨θ, hθ, h₁⟩, ⟨θ', hθ', h₂⟩, ?_⟩, θ, θ', hθ, hθ', h₁, h₂, fun n s hn => ?_,
    fun n m s hn hm e e' => ?_⟩
  · rintro Δ t ht ⟨α, hα, hαu⟩ ⟨β, hβ, hβv⟩ w ⟨γ, hγ, rfl⟩
    have e := antiUnify_subst_eq α β γ ht
    rw [hαu, hβv] at e
    have hval : ∀ {y : Nat} {s : CaseSort genSignature.Base}, t.HasVar y → Δ y = some s →
        IsValue genSignature s (match Δ y with
          | some s => Term.subst γ (antiUnify s (α y) (β y))
          | none => .var y) := fun {y s} hy hs =>
      InTWith.subst_inv (V := Z2Var genSignature Δ) (V' := fun _ _ => False)
        (fun x s₁ s₂ k₁ k₂ => Option.some.inj (k₁.1.symm.trans k₂.1)) ht
        (ζ := fun y => match Δ y with
          | some s => Term.subst γ (antiUnify s (α y) (β y))
          | none => .var y)
        (by rw [e]; exact isValue_subst_of_closedSorted hγ hT) hy ⟨hs, sortInhabited_gen s⟩
    refine ⟨fun y => if y ∈ t.varList then (match Δ y with
        | some s => Term.subst γ (antiUnify s (α y) (β y))
        | none => .var y) else α y, fun y s hy => ?_, ?_⟩
    · show IsValue genSignature s (if y ∈ t.varList then _ else α y)
      by_cases hm : y ∈ t.varList
      · rw [ite_eq_left hm]
        exact hval (Term.hasVar_of_mem_varList hm) hy
      · rw [ite_eq_right hm]
        exact hα y s hy
    · rw [← e]
      exact Term.subst_congr_hasVar _ _ fun y hy => ite_eq_left (Term.mem_varList hy)
  · obtain ⟨c, d, -, -, hne, -, e, e'⟩ := hinv n s hn
    rw [e, e']
    exact hne
  · obtain ⟨c, d, hc, hd, -, en, k, k'⟩ := hinv n s hn
    obtain ⟨c', d', hc', hd', -, em, l, l'⟩ := hinv m s hm
    rw [en, em, ← k, ← k', ← l, ← l', e, e']

/-- **T1, proved: sorted anti-unification** (generated; ledger G1.rel, given S0.*; the statement
`sortedAntiUnification`): the pattern is `antiUnify τ u v` (`isAntiUnifier_antiUnify`). No
`HMGU`, and no choice. -/
theorem sortedAntiUnification_holds : sortedAntiUnification := fun _ _ _ hu hv =>
  let ⟨Γ, h, hθ⟩ := isAntiUnifier_antiUnify hu hv
  ⟨Γ, _, h, hθ⟩

end AntiUnification

/-! ## Per-star arrows: their stars' relations, selected composites, and the pole

The three facts that the track starts from, in the form the proofs use. A star's relation is kept
with its index (`StarRelates`). A selected composite of per-star arrows is a keyed join
(`KeyedJoin`, `keyedJoin_of_selected`): its stars are the pairs of stars whose relations meet, each
once, with the joined relation, whether or not the factors have a star. And the pole sees of a
per-star arrow whether it has a star, whether two of its stars relate one input, and, when none
do, its relation (`equivC_of_pointCover`). -/

section PerStar

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
  {A B C : CaseSort genSignature.Base} {f f' g g' E E' F F' : RawConstellation signature}

/-- **A star that relates a pair occurs** (support; ledger S0.sequent). -/
theorem StarRelates.occurs {k : Nat} {x z : Term signature} (h : StarRelates κ a b F k x z) :
    Occurs F k := by
  obtain ⟨s, hs, -⟩ := h
  unfold Occurs
  rw [hs]
  rfl

/-- **Stars that are equal relate the same pairs** (support; ledger S0.sequent), whatever their
constellations and indices. -/
theorem starRelates_congr {k k' : Nat} (h : F k = F' k') (x z : Term signature) :
    StarRelates κ a b F k x z ↔ StarRelates κ a b F' k' x z :=
  ⟨fun ⟨s, hs, hr⟩ => ⟨s, h ▸ hs, hr⟩, fun ⟨s, hs, hr⟩ => ⟨s, h.symm ▸ hs, hr⟩⟩

/-- **The relation of an arrow is the union of its stars' relations** (support; ledger
S0.sequent): `jointRel_singleton_iff`, star by star. -/
theorem arrowRel_iff_exists_starRelates (hF : ArrowShape (rootSite 0) (rootSite 1) F)
    {x z : Term signature} :
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) F x z ↔
      ∃ k, StarRelates κ a b F k x z :=
  (jointRel_singleton_iff hF (pairValues x z)).symm.trans
    ⟨fun ⟨k, s, hs, h⟩ => ⟨k, s, hs, h⟩, fun ⟨k, s, hs, h⟩ => ⟨k, s, hs, h⟩⟩

/-- **A star that relates a pair admits its input** (support; ledger S0.sequent):
`admitsInput_of_starJointRel`. -/
theorem StarRelates.admitsInput (hF : ArrowShape (rootSite 0) (rootSite 1) F) {k : Nat}
    {x z : Term signature} (h : StarRelates κ a b F k x z) :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k :=
  let ⟨_, hs, hr⟩ := h
  admitsInput_of_starJointRel hF hs hr

/-- **A star that admits an input relates it to some output** (support; ledger S0.sequent):
`exists_starJointRel_of_admitsInput`. -/
theorem exists_starRelates_of_admitsInput (hF : ArrowShape (rootSite 0) (rootSite 1) F) {k : Nat}
    {x : Term signature}
    (h : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k) :
    ∃ z, StarRelates κ a b F k x z :=
  let ⟨s, z, hs, hr⟩ := exists_starJointRel_of_admitsInput hF h
  ⟨z, s, hs, hr⟩

/-- **A typed star of the arrow shape relates the images of its two payloads** (support; ledger
S0.sequent), under any closed sorted substitution for a context that types it. -/
theorem starRelates_of_closedSorted (hF : ArrowShape (rootSite 0) (rootSite 1) F) {k p q : Nat}
    {s : RawStar signature} {π t : Term signature} (hs : F k = some s)
    (hp : F.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (hq : F.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t))
    {Γ : SortCtx genSignature} (hΓ : ∀ j, RayTyped genSignature (arrowLocation κ a b) Γ (s.2 j))
    {σ : Nat → Term signature} (hσ : ClosedSorted genSignature Γ σ) :
    StarRelates κ a b F k (Term.subst σ π) (Term.subst σ t) := by
  refine ⟨s, hs, Γ, hΓ, σ, hσ, fun j π' hj => ?_, fun n hn j t' hj => ?_⟩
  · rw [hF.star_payload_eq hs hp j hj]
    rfl
  · have hn0 : n = 0 := by
      have h1 : n < 1 := hn
      exact Nat.lt_one_iff.mp h1
    subst hn0
    rw [hF.star_payload_eq hs hq j hj]
    rfl

/-- **Every star of a per-star arrow between generated types relates some pair** (support; ledger
S0.sequent): the sorts are inhabited, so the star's context has a closed sorted substitution, the
generated types' values `genValue` at every sorted variable, as `exists_arrowRel_of_rcShaped`
takes for an R_c-shaped arrow. -/
theorem exists_starRelates_of_occurs (hF : PerStarArrow κ a b F) {k : Nat} (hk : Occurs F k) :
    ∃ x z, StarRelates κ a b F k x z := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨Γ, hΓ⟩ := hF.typed k s hs
  obtain ⟨p, π, hp⟩ := hF.shape.input k hk
  obtain ⟨q, t, hq⟩ := hF.shape.output k hk
  have hσ : ClosedSorted genSignature Γ fun x => match Γ x with
      | some τ => genValue τ
      | none => .var x := fun x τ hx => by
    show IsValue genSignature τ (match Γ x with | some τ => genValue τ | none => .var x)
    rw [hx]
    exact isValue_genValue τ
  exact ⟨_, _, starRelates_of_closedSorted hF.shape hs hp hq hΓ hσ⟩

/-- **The empty constellation is a per-star arrow** (support; ledger S0.sequent): no star, so
nothing to type or to shape. The domain of the track includes it. -/
theorem perStarArrow_emptyConstellation : PerStarArrow κ a b (emptyConstellation signature) where
  support := ⟨0, fun _ h => by cases h⟩
  typed := typed_empty
  shape := plainArrowShape_empty.shape

/-- **A constellation with no star is the empty constellation** (support; ledger S0.sequent). -/
theorem eq_emptyConstellation_of_forall_not_occurs (h : ∀ k, ¬ Occurs E k) :
    E = emptyConstellation signature := by
  funext k
  cases hk : E k with
  | none => rfl
  | some s => exact absurd (show Occurs E k by unfold Occurs; rw [hk]; rfl) (h k)

/-- **`E` is the join of `f` and `g`, keyed by `key`** (support; ledger S0.exec; HD4e, #58 record
7327782545: "per-output-star joint relation is the existential join of its factor-star relations,
and each compatible pair occurs once"): each star `o` of `E` relates `x` to `z` exactly when the
star `(key o).1` of `f` relates `x` to some `y` that the star `(key o).2` of `g` relates to `z`;
distinct stars of `E` have distinct keys; and every pair of a star of `f` and a star of `g` whose
relations meet is the key of a star of `E`. It reads the stars' relations only, and it holds of the
empty constellation when no two stars meet. -/
def KeyedJoin (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (f g E : RawConstellation signature) (key : Nat → Nat × Nat) : Prop :=
  (∀ o, Occurs E o → ∀ x z, StarRelates κ a c E o x z ↔
      ∃ y, StarRelates κ a b f (key o).1 x y ∧ StarRelates κ b c g (key o).2 y z) ∧
    (∀ o o', Occurs E o → Occurs E o' → key o = key o' → o = o') ∧
    ∀ k j x y z, StarRelates κ a b f k x y → StarRelates κ b c g j y z →
      ∃ o, Occurs E o ∧ key o = (k, j)

/-- **A selected composite of per-star arrows is a per-star arrow and a keyed join** (generated;
ledger G1.comp, given S0.* and S1.wire; the three facts of the track's brief, for the selected
execution; HD4e, #58 record 7327782545; H3c.2, record 7327471280): for per-star
arrows `f : A → B` and `g : B → C` between generated types, with or without a star, every selected
composite `E` is a per-star arrow `A → C`, and the join of `f` and `g` under some key.
- With a star in each, the selected composites are the composites
  (`selectedConservativeNonempty_holds`, through `PlainArrowShape.of_perStarArrow`), whose
  occurrences are the solvable pairs with the joined relations (`composite_perStarArrows`); a pair
  of stars whose relations meet at `y` is solvable (`solvablePair_iff_intermediateValue`).
- With no star in one, the selected composite is the empty constellation
  (`selectedEmptyAbsorbs_holds`), and no two stars meet.
Which case holds is decided classically. -/
theorem keyedJoin_of_selected (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g)
    (hE : SelectedCompositeExecution b f g E) :
    PerStarArrow κ a c E ∧ ∃ key, KeyedJoin κ a b c f g E key := by
  by_cases hne : (∃ k, Occurs f k) ∧ ∃ j, Occurs g j
  · obtain ⟨hfne, hgne⟩ := hne
    have hE' : CompositeExecution b f g E :=
      ((selectedConservativeNonempty_holds b f g (PlainArrowShape.of_perStarArrow hf)
        (PlainArrowShape.of_perStarArrow hg) hfne hgne).2 E).mp hE
    obtain ⟨hEp, -, pair, hinj, hsolv, hrels⟩ :=
      (composite_perStarArrows ha hb hc hf hfne hg hgne).2 E hE'
    refine ⟨hEp, fun o => if h : (E o).isSome = true then pair ⟨o, h⟩ else (0, 0),
      fun o ho x z => ?_, fun o o' ho ho' h => ?_, fun k j x y z hxy hyz => ?_⟩
    · have hkey : (if h : (E o).isSome = true then pair ⟨o, h⟩ else (0, 0)) = pair ⟨o, ho⟩ :=
        dite_eq_left ho
      dsimp only
      rw [hkey]
      obtain ⟨sf, sg, hsf, hsg, hrel⟩ := hrels ⟨o, ho⟩
      have hEo : E o = some (E.starAt ⟨o, ho⟩) := (Option.some_get ho).symm
      constructor
      · rintro ⟨s, hs, h⟩
        obtain rfl : s = E.starAt ⟨o, ho⟩ := Option.some.inj (hs.symm.trans hEo)
        obtain ⟨y, hxy, hyz⟩ := (hrel _).mp h
        exact ⟨y, ⟨sf, hsf, hxy⟩, ⟨sg, hsg, hyz⟩⟩
      · rintro ⟨y, ⟨sf', hsf', hxy⟩, ⟨sg', hsg', hyz⟩⟩
        obtain rfl : sf' = sf := Option.some.inj (hsf'.symm.trans hsf)
        obtain rfl : sg' = sg := Option.some.inj (hsg'.symm.trans hsg)
        exact ⟨_, hEo, (hrel (pairValues x z)).mpr ⟨y, hxy, hyz⟩⟩
    · have h₁ : (if h : (E o).isSome = true then pair ⟨o, h⟩ else (0, 0)) = pair ⟨o, ho⟩ :=
        dite_eq_left ho
      have h₂ : (if h : (E o').isSome = true then pair ⟨o', h⟩ else (0, 0)) = pair ⟨o', ho'⟩ :=
        dite_eq_left ho'
      exact congrArg Subtype.val (hinj _ _ (h₁.symm.trans (h.trans h₂)))
    · obtain ⟨sf, hsf, hxy'⟩ := hxy
      obtain ⟨sg, hsg, hyz'⟩ := hyz
      have hy : IsValue genSignature B y :=
        (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
          (arrowLocation_sortAt_output.trans hb)
          ((jointRel_singleton_iff hf.shape (pairValues x y)).mp ⟨k, sf, hsf, hxy'⟩)).2
      obtain ⟨o, ho⟩ := (hsolv k j).mp ((solvablePair_iff_intermediateValue hb hf hg).mpr
        ⟨sf, sg, hsf, hsg, y, hy, ⟨x, hxy'⟩, ⟨z, hyz'⟩⟩)
      exact ⟨o.val, o.property, (dite_eq_left o.property).trans ho⟩
  · have hemp : (∀ k, ¬ Occurs f k) ∨ ∀ j, ¬ Occurs g j := by
      by_cases hf0 : ∃ k, Occurs f k
      · exact .inr fun j hj => hne ⟨hf0, j, hj⟩
      · exact .inl fun k hk => hf0 ⟨k, hk⟩
    have hEe : E = emptyConstellation signature :=
      ((selectedEmptyAbsorbs_holds b f g (PlainArrowShape.of_perStarArrow hf)
        (PlainArrowShape.of_perStarArrow hg) hemp).2 E).mp hE
    subst hEe
    refine ⟨perStarArrow_emptyConstellation, fun _ => (0, 0),
      fun o ho => absurd ho (not_occurs_empty _ o), fun o _ ho => absurd ho (not_occurs_empty _ o),
      fun k j x y z hxy hyz => ?_⟩
    rcases hemp with h | h
    · exact absurd hxy.occurs (h k)
    · exact absurd hyz.occurs (h j)

/-- **`E'` covers `E`, point by point and two stars at a time** (support; ledger S0.sequent): every
pair that a star of `E` relates is related by a star of `E'`; and two pairs that two distinct stars
of `E` relate are related by two distinct stars of `E'`. It compares the stars' relations pointwise,
with no equality of relations and no count: two stars with one relation, three with it, and a
family with a further star inside two others all cover one another. Two arrows that cover each
other are context-equivalent (`contextEquiv_of_pointCover`). -/
def PointCover (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (E E' : RawConstellation signature) : Prop :=
  (∀ k x z, StarRelates κ a b E k x z → ∃ k', StarRelates κ a b E' k' x z) ∧
    ∀ k₁ k₂ x₁ z₁ x₂ z₂, k₁ ≠ k₂ → StarRelates κ a b E k₁ x₁ z₁ → StarRelates κ a b E k₂ x₂ z₂ →
      ∃ k₁' k₂', k₁' ≠ k₂' ∧ StarRelates κ a b E' k₁' x₁ z₁ ∧ StarRelates κ a b E' k₂' x₂ z₂

/-- **A constellation covers itself** (support; ledger S0.sequent). -/
theorem PointCover.refl (E : RawConstellation signature) : PointCover κ a b E E :=
  ⟨fun k _ _ h => ⟨k, h⟩, fun k₁ k₂ _ _ _ _ hne h₁ h₂ => ⟨k₁, k₂, hne, h₁, h₂⟩⟩

/-- **Two stars that relate one input make the splits ill-shaped** (support; ledger S0.H3c; the
lemma the track's brief asks for: "whether a per-star arrow's splits are well-shaped depends only
on which closed inputs each star admits"): both stars admit the input, so their guards have a
common closed instance and unify (`unifiable_of_instanceSet_instanceSet`); both are alternatives of
the split at the input, whose guards `SplitsWellShaped.disjoint` asks not to unify. Such an arrow
fails every test (`not_psh_of_not_splitsWellShaped`). -/
theorem not_splitsWellShaped_of_starRelates (ha : κ a = some A) (hE : PerStarArrow κ a b E)
    {k₁ k₂ : Nat} {x z₁ z₂ : Term signature} (hne : k₁ ≠ k₂) (h₁ : StarRelates κ a b E k₁ x z₁)
    (h₂ : StarRelates κ a b E k₂ x z₂) : ¬ SplitsWellShaped (arrowLocation κ a b) E := by
  intro hsw
  obtain ⟨s₁, Γ₁, p₁, π₁, hs₁, -, hp₁, hx₁⟩ := h₁.admitsInput hE.shape
  obtain ⟨s₂, Γ₂, p₂, π₂, hs₂, -, hp₂, hx₂⟩ := h₂.admitsInput hE.shape
  have hr₁ : E.rayRef k₁ p₁.val = some (LocalisedStellar.siteRay true (rootSite 0) π₁) := by
    rw [rayRef_eq_rayAt hs₁, starRayAt_val, hp₁]
  have hr₂ : E.rayRef k₂ p₂.val = some (LocalisedStellar.siteRay true (rootSite 0) π₂) := by
    rw [rayRef_eq_rayAt hs₂, starRayAt_val, hp₂]
  have hct : (arrowLocation κ a b).IsCaseTyped (rootSite 0) :=
    ⟨A, arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  exact hsw.disjoint k₁ k₂ (rootSite 0) ⟨hct, ⟨_, _, hr₁⟩, k₂, hne.symm, ⟨_, _, hr₂⟩⟩
    ⟨hct, ⟨_, _, hr₂⟩, k₁, hne, ⟨_, _, hr₁⟩⟩ hne _ _ _ _ hr₁ hr₂
    (unifiable_of_instanceSet_instanceSet hx₁ hx₂)

/-- **A per-star arrow with a star, no two of whose stars relate one input, is R_c-shaped**
(support; ledger S0.sequent): two guards that unify share a closed value that both stars admit
(`exists_admitsInput_of_unifiable`), and each relates it to some output; so the guards are pairwise
non-unifiable, which is what `rcShaped_of_arrowShape` asks beyond the per-star arrow. -/
theorem rcShaped_of_no_overlap (ha : κ a = some A) (hb : κ b = some B)
    (hE : PerStarArrow κ a b E) (hne : ∃ k, Occurs E k)
    (hno : ∀ k₁ k₂ x z₁ z₂, k₁ ≠ k₂ → StarRelates κ a b E k₁ x z₁ →
      StarRelates κ a b E k₂ x z₂ → False) : RcShaped κ (arrowPlacement a b) E :=
  rcShaped_of_arrowShape ha hb hE.shape hE.typed hE.support hne
    fun {k k' _ _ _ _} hkk h h' hu => by
      obtain ⟨x, -, hx, hx'⟩ := exists_admitsInput_of_unifiable ha hE.typed h h' hu
      obtain ⟨z, hz⟩ := exists_starRelates_of_admitsInput hE.shape hx
      obtain ⟨z', hz'⟩ := exists_starRelates_of_admitsInput hE.shape hx'
      exact hno k k' x z z' hkk hz hz'

/-- **The pole on per-star arrows: two arrows that cover each other are `≃_c`** (generated; ledger
G1.eqc, given S0.*; the three facts of the track's brief, read together): for per-star arrows `E`
and `E'` from `A` to `B`, generated types, each covering the other (`PointCover`),
- if `E` has no star, neither has `E'`, a star relating some pair, and both are the empty
  constellation;
- if two stars of `E` relate one input, so do two stars of `E'`, and both fail every test
  (`not_splitsWellShaped_of_starRelates`, `equivC_of_not_splitsWellShaped`);
- otherwise both are R_c-shaped with a star (`rcShaped_of_no_overlap`), with one relation, the
  union of their stars', so D1-b applies (`equivC_iff_arrowRel`).
The cases are decided classically. The equality proved is `≃_c` at `⊢ A^⊥, B`. -/
theorem equivC_of_pointCover (ha : κ a = some A) (hb : κ b = some B) (hE : PerStarArrow κ a b E)
    (hE' : PerStarArrow κ a b E') (h : PointCover κ a b E E') (h' : PointCover κ a b E' E) :
    EquivC (arrowLocation κ a b) E E' := by
  by_cases hne : ∃ k, Occurs E k
  · obtain ⟨k₀, hk₀⟩ := hne
    obtain ⟨x₀, z₀, hr₀⟩ := exists_starRelates_of_occurs hE hk₀
    obtain ⟨k₀', hr₀'⟩ := h.1 k₀ x₀ z₀ hr₀
    by_cases hov : ∃ k₁ k₂ x z₁ z₂, k₁ ≠ k₂ ∧ StarRelates κ a b E k₁ x z₁ ∧
        StarRelates κ a b E k₂ x z₂
    · obtain ⟨k₁, k₂, x, z₁, z₂, hkk, h₁, h₂⟩ := hov
      obtain ⟨k₁', k₂', hkk', h₁', h₂'⟩ := h.2 k₁ k₂ x z₁ x z₂ hkk h₁ h₂
      exact equivC_of_not_splitsWellShaped (not_splitsWellShaped_of_starRelates ha hE hkk h₁ h₂)
        (not_splitsWellShaped_of_starRelates ha hE' hkk' h₁' h₂')
    · have hno : ∀ k₁ k₂ x z₁ z₂, k₁ ≠ k₂ → StarRelates κ a b E k₁ x z₁ →
          StarRelates κ a b E k₂ x z₂ → False :=
        fun k₁ k₂ x z₁ z₂ hkk h₁ h₂ => hov ⟨k₁, k₂, x, z₁, z₂, hkk, h₁, h₂⟩
      have hno' : ∀ k₁ k₂ x z₁ z₂, k₁ ≠ k₂ → StarRelates κ a b E' k₁ x z₁ →
          StarRelates κ a b E' k₂ x z₂ → False := fun k₁ k₂ x z₁ z₂ hkk h₁ h₂ => by
        obtain ⟨j₁, j₂, hjj, g₁, g₂⟩ := h'.2 k₁ k₂ x z₁ x z₂ hkk h₁ h₂
        exact hno j₁ j₂ x z₁ z₂ hjj g₁ g₂
      have hrc := rcShaped_of_no_overlap ha hb hE ⟨k₀, hk₀⟩ hno
      have hrc' := rcShaped_of_no_overlap ha hb hE' ⟨k₀', hr₀'.occurs⟩ hno'
      refine (equivC_iff_arrowRel SortOracle.gen ha hb hrc hrc' ⟨k₀, hk₀⟩
        ⟨k₀', hr₀'.occurs⟩).mpr fun x y => ?_
      rw [arrowRel_iff_exists_starRelates hE.shape, arrowRel_iff_exists_starRelates hE'.shape]
      exact ⟨fun ⟨k, hk⟩ => h.1 k x y hk, fun ⟨k, hk⟩ => h'.1 k x y hk⟩
  · have hE0 : E = emptyConstellation signature :=
      eq_emptyConstellation_of_forall_not_occurs fun k hk => hne ⟨k, hk⟩
    have hE0' : E' = emptyConstellation signature :=
      eq_emptyConstellation_of_forall_not_occurs fun k hk => by
        obtain ⟨x, z, hr⟩ := exists_starRelates_of_occurs hE' hk
        obtain ⟨k', hr'⟩ := h'.1 k x z hr
        exact hne ⟨k', hr'.occurs⟩
    rw [hE0, hE0']
    exact fun _ _ => Iff.rfl

/-- **Composition by the selected execution respects covering** (generated; ledger G1.comp, given
S0.* and S1.wire): for per-star arrows `f`, `f'` from `A` to `B` and `g`, `g'` from `B` to `C`,
generated types, with `f'` covering `f` and `g'` covering `g`, every selected composite of `f'`
then `g'` covers every selected composite of `f` then `g`. Both are keyed joins
(`keyedJoin_of_selected`): a pair that a star of the first relates is joined through a star of `f`
and a star of `g`, which the covers send to a star of `f'` and a star of `g'` that meet at the same
middle value, the key of a star of the second; and two distinct stars of the first have distinct
keys, so two distinct stars of `f` or of `g`, which a cover sends to two distinct stars, and those
key two distinct stars of the second. For every selected execution of each; no `HMGU`. -/
theorem pointCover_composite (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hf : PerStarArrow κ a b f) (hf' : PerStarArrow κ a b f') (hg : PerStarArrow κ b c g)
    (hg' : PerStarArrow κ b c g') (hff : PointCover κ a b f f') (hgg : PointCover κ b c g g')
    (hE : SelectedCompositeExecution b f g E) (hE' : SelectedCompositeExecution b f' g' E') :
    PointCover κ a c E E' := by
  obtain ⟨-, key, hrel, hinj, -⟩ := keyedJoin_of_selected ha hb hc hf hg hE
  obtain ⟨-, key', hrel', -, honto'⟩ := keyedJoin_of_selected ha hb hc hf' hg' hE'
  have one : ∀ {k' j' : Nat} {x y z : Term signature}, StarRelates κ a b f' k' x y →
      StarRelates κ b c g' j' y z → ∃ o', key' o' = (k', j') ∧ StarRelates κ a c E' o' x z := by
    intro k' j' x y z hxy hyz
    obtain ⟨o', ho', hk'⟩ := honto' k' j' x y z hxy hyz
    refine ⟨o', hk', (hrel' o' ho' x z).mpr ⟨y, ?_, ?_⟩⟩
    · rw [hk']
      exact hxy
    · rw [hk']
      exact hyz
  refine ⟨fun o x z ho => ?_, fun o₁ o₂ x₁ z₁ x₂ z₂ hoo h₁ h₂ => ?_⟩
  · obtain ⟨y, hxy, hyz⟩ := (hrel o ho.occurs x z).mp ho
    obtain ⟨k', hxy'⟩ := hff.1 _ x y hxy
    obtain ⟨j', hyz'⟩ := hgg.1 _ y z hyz
    obtain ⟨o', -, ho'⟩ := one hxy' hyz'
    exact ⟨o', ho'⟩
  · obtain ⟨y₁, hxy₁, hyz₁⟩ := (hrel o₁ h₁.occurs x₁ z₁).mp h₁
    obtain ⟨y₂, hxy₂, hyz₂⟩ := (hrel o₂ h₂.occurs x₂ z₂).mp h₂
    have hkey : key o₁ ≠ key o₂ := fun e => hoo (hinj o₁ o₂ h₁.occurs h₂.occurs e)
    by_cases hk : (key o₁).1 = (key o₂).1
    · have hj : (key o₁).2 ≠ (key o₂).2 := fun e => hkey (Prod.ext hk e)
      obtain ⟨j₁', j₂', hjj, g₁, g₂⟩ := hgg.2 _ _ y₁ z₁ y₂ z₂ hj hyz₁ hyz₂
      obtain ⟨k₁', f₁⟩ := hff.1 _ x₁ y₁ hxy₁
      obtain ⟨k₂', f₂⟩ := hff.1 _ x₂ y₂ hxy₂
      obtain ⟨o₁', e₁, r₁⟩ := one f₁ g₁
      obtain ⟨o₂', e₂, r₂⟩ := one f₂ g₂
      exact ⟨o₁', o₂', fun e => hjj (Prod.mk.inj (e₁.symm.trans ((congrArg key' e).trans e₂))).2,
        r₁, r₂⟩
    · obtain ⟨k₁', k₂', hkk, f₁, f₂⟩ := hff.2 _ _ x₁ y₁ x₂ y₂ hk hxy₁ hxy₂
      obtain ⟨j₁', g₁⟩ := hgg.1 _ y₁ z₁ hyz₁
      obtain ⟨j₂', g₂⟩ := hgg.1 _ y₂ z₂ hyz₂
      obtain ⟨o₁', e₁, r₁⟩ := one f₁ g₁
      obtain ⟨o₂', e₂, r₂⟩ := one f₂ g₂
      exact ⟨o₁', o₂', fun e => hkk (Prod.mk.inj (e₁.symm.trans ((congrArg key' e).trans e₂))).1,
        r₁, r₂⟩

/-- **Two per-star arrows that cover each other are context-equivalent** (generated; ledger
G1.comp, given S0.* and S1.wire): `≃_c` (`equivC_of_pointCover`), and in every left, right and
two-sided context, where the selected composites are per-star arrows that cover each other
(`keyedJoin_of_selected`, `pointCover_composite`, with the context covering itself). It is the
soundness that T2, T5 and the fixtures use; T6's hypothesis is weaker. For every selected
execution of each side; no `HMGU`. -/
theorem contextEquiv_of_pointCover (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F') (h : PointCover κ a b F F')
    (h' : PointCover κ a b F' F) : ContextEquiv κ a b F F' := by
  refine ⟨equivC_of_pointCover ha hb hF hF' h h', ?_, ?_, ?_⟩
  · intro x X hx p hp E E' hE hE'
    exact equivC_of_pointCover hx hb (keyedJoin_of_selected hx ha hb hp hF hE).1
      (keyedJoin_of_selected hx ha hb hp hF' hE').1
      (pointCover_composite hx ha hb hp hp hF hF' (PointCover.refl p) h hE hE')
      (pointCover_composite hx ha hb hp hp hF' hF (PointCover.refl p) h' hE' hE)
  · intro c C hc g hg E E' hE hE'
    exact equivC_of_pointCover ha hc (keyedJoin_of_selected ha hb hc hF hg hE).1
      (keyedJoin_of_selected ha hb hc hF' hg hE').1
      (pointCover_composite ha hb hc hF hF' hg hg h (PointCover.refl g) hE hE')
      (pointCover_composite ha hb hc hF' hF hg hg h' (PointCover.refl g) hE' hE)
  · intro x c X C hx hc p g hp hg E₁ E₁' E E' hE₁ hE₁' hE hE'
    have hp₁ := (keyedJoin_of_selected hx ha hb hp hF hE₁).1
    have hp₁' := (keyedJoin_of_selected hx ha hb hp hF' hE₁').1
    have c₁ := pointCover_composite hx ha hb hp hp hF hF' (PointCover.refl p) h hE₁ hE₁'
    have c₁' := pointCover_composite hx ha hb hp hp hF' hF (PointCover.refl p) h' hE₁' hE₁
    exact equivC_of_pointCover hx hc (keyedJoin_of_selected hx hb hc hp₁ hg hE).1
      (keyedJoin_of_selected hx hb hc hp₁' hg hE').1
      (pointCover_composite hx hb hc hp₁ hp₁' hg hg c₁ (PointCover.refl g) hE hE')
      (pointCover_composite hx hb hc hp₁' hp₁ hg hg c₁' (PointCover.refl g) hE' hE)

end PerStar

/-! ## Existence, apart -/

section Existence

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
  {A B C : CaseSort genSignature.Base} {f g : RawConstellation signature}

/-- **With a star in each factor and principal unifiers, a selected composite exists** (generated;
ledger G1.comp, given S0.*, S1.wire and L.hMGU): an execution of the wired cut exists at R00's root
relocations
(`composite_perStarArrows`), and it is a selected composite
(`selectedConservativeNonempty_holds`). -/
theorem exists_selected_of_occurs (hMGU : HMGU) (ha : κ a = some A) (hb : κ b = some B)
    (hc : κ c = some C) (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g)
    (hfne : ∃ k, Occurs f k) (hgne : ∃ j, Occurs g j) :
    ∃ E, SelectedCompositeExecution b f g E := by
  obtain ⟨E, hE⟩ := (composite_perStarArrows ha hb hc hf hfne hg hgne).1 hMGU _ _
    compositeRelocations_root
  exact ⟨E, ((selectedConservativeNonempty_holds b f g (PlainArrowShape.of_perStarArrow hf)
    (PlainArrowShape.of_perStarArrow hg) hfne hgne).2 E).mpr
    ⟨_, _, compositeRelocations_root, hE⟩⟩

/-- **With no star in one factor, a selected composite exists** (generated; ledger G1.comp, given
S0.* and S1.wire), the
empty constellation, with no `HMGU` (`selectedEmptyAbsorbs_holds`). -/
theorem exists_selected_of_not_occurs (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g)
    (hemp : (∀ k, ¬ Occurs f k) ∨ ∀ j, ¬ Occurs g j) :
    ∃ E, SelectedCompositeExecution b f g E :=
  ⟨_, ((selectedEmptyAbsorbs_holds b f g (PlainArrowShape.of_perStarArrow hf)
    (PlainArrowShape.of_perStarArrow hg) hemp).2 _).mpr rfl⟩

/-- **With principal unifiers, per-star arrows have a selected composite** (generated; ledger
G1.comp, given S0.*, S1.wire and L.hMGU), with or without stars. Which case holds is decided
classically. -/
theorem exists_selected_perStar (hMGU : HMGU) (ha : κ a = some A) (hb : κ b = some B)
    (hc : κ c = some C) (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g) :
    ∃ E, SelectedCompositeExecution b f g E := by
  by_cases hfne : ∃ k, Occurs f k
  · by_cases hgne : ∃ j, Occurs g j
    · exact exists_selected_of_occurs hMGU ha hb hc hf hg hfne hgne
    · exact exists_selected_of_not_occurs hf hg (.inr fun j hj => hgne ⟨j, hj⟩)
  · exact exists_selected_of_not_occurs hf hg (.inl fun k hk => hfne ⟨k, hk⟩)

/-- **Existence, proved** (generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement
`contextCompositesExist`): `exists_selected_of_occurs` and `exists_selected_of_not_occurs`; and
every selected composite is a per-star arrow and a keyed join (`keyedJoin_of_selected`), whose
relation is the composite of the factors' relations, each the union of its stars'
(`arrowRel_iff_exists_starRelates`). -/
theorem contextCompositesExist_holds : contextCompositesExist := by
  intro κ a b c A B C ha hb hc f g hf hg
  refine ⟨fun ⟨hfne, hgne⟩ hMGU => exists_selected_of_occurs hMGU ha hb hc hf hg hfne hgne,
    fun hemp => exists_selected_of_not_occurs hf hg hemp, fun E hE => ?_⟩
  obtain ⟨hEp, key, hrel, -, honto⟩ := keyedJoin_of_selected ha hb hc hf hg hE
  refine ⟨hEp, fun x z => ?_⟩
  rw [arrowRel_iff_exists_starRelates hEp.shape]
  constructor
  · rintro ⟨o, ho⟩
    obtain ⟨y, hxy, hyz⟩ := (hrel o ho.occurs x z).mp ho
    exact ⟨y, (arrowRel_iff_exists_starRelates hf.shape).mpr ⟨_, hxy⟩,
      (arrowRel_iff_exists_starRelates hg.shape).mpr ⟨_, hyz⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    obtain ⟨k, hk⟩ := (arrowRel_iff_exists_starRelates hf.shape).mp hxy
    obtain ⟨j, hj⟩ := (arrowRel_iff_exists_starRelates hg.shape).mp hyz
    obtain ⟨o, ho, hko⟩ := honto k j x y z hk hj
    refine ⟨o, (hrel o ho x z).mpr ⟨y, ?_, ?_⟩⟩
    · rw [hko]
      exact hk
    · rw [hko]
      exact hj

end Existence

/-! ## A star's relation under one typing context, and one-star arrows -/

section TypedStars

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F : RawConstellation signature}

/-- **Two sort contexts that type one term agree on its variables** (support; ledger S0.sorts):
`InTWith.subst_inv` with the identity substitution. -/
theorem ctx_eq_of_inT {Γ Γ' : SortCtx genSignature} {τ s : CaseSort genSignature.Base}
    {t : Term signature} (h : InT genSignature Γ τ t) (h' : InT genSignature Γ' τ t) {n : Nat}
    (hn : t.HasVar n) (hs : Γ n = some s) : Γ' n = some s := by
  have key := InTWith.subst_inv (V := Z2Var genSignature Γ) (V' := Z2Var genSignature Γ')
    (fun x s₁ s₂ k₁ k₂ => Option.some.inj (k₁.1.symm.trans k₂.1)) h (ζ := fun x => .var x)
    (by rw [Term.subst_var]; exact h') hn ⟨hs, sortInhabited_gen s⟩
  exact (InTWith.inv_var key).1

/-- **A star's relation does not depend on the context that types it** (support; ledger
S0.sequent): for a star of the arrow shape with the guard `π` and the output `t`, typed under `Γ`,
the star relates `x` to `z` exactly when some closed sorted substitution for `Γ` sends `π` to `x`
and `t` to `z`. `StarJointRel` asks for some typing context; another one agrees with `Γ` on the
variables of `π` and `t` (`ctx_eq_of_inT`), and off them the generated types' values `genValue`
complete the substitution. -/
theorem starRelates_iff_of_typed (ha : κ a = some A) (hb : κ b = some B)
    (hF : ArrowShape (rootSite 0) (rootSite 1) F) {k p q : Nat} {s : RawStar signature}
    {π t : Term signature} (hs : F k = some s)
    (hp : F.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (hq : F.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t))
    {Γ : SortCtx genSignature} (hΓ : ∀ j, RayTyped genSignature (arrowLocation κ a b) Γ (s.2 j))
    (x z : Term signature) :
    StarRelates κ a b F k x z ↔
      ∃ σ, ClosedSorted genSignature Γ σ ∧ Term.subst σ π = x ∧ Term.subst σ t = z := by
  obtain ⟨jp, hjp, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  obtain ⟨jq, hjq, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
  constructor
  · rintro ⟨s', hs', Γ₁, hΓ₁, σ₁, hσ₁, hin, hout⟩
    obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
    have hπ : InT genSignature Γ A π :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hjp ▸ hΓ jp)
    have hπ₁ : InT genSignature Γ₁ A π :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hjp ▸ hΓ₁ jp)
    have ht : InT genSignature Γ B t :=
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hb) (hjq ▸ hΓ jq)
    have ht₁ : InT genSignature Γ₁ B t :=
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hb) (hjq ▸ hΓ₁ jq)
    refine ⟨fun n => if n ∈ π.varList ++ t.varList then σ₁ n else
      match Γ n with
      | some τ => genValue τ
      | none => .var n, fun n s₀ hn => ?_, ?_, ?_⟩
    · show IsValue genSignature s₀ (if n ∈ π.varList ++ t.varList then σ₁ n else
        match Γ n with
        | some τ => genValue τ
        | none => .var n)
      by_cases hm : n ∈ π.varList ++ t.varList
      · rw [ite_eq_left hm]
        rcases List.mem_append.mp hm with h | h
        · exact hσ₁ n s₀ (ctx_eq_of_inT hπ hπ₁ (Term.hasVar_of_mem_varList h) hn)
        · exact hσ₁ n s₀ (ctx_eq_of_inT ht ht₁ (Term.hasVar_of_mem_varList h) hn)
      · rw [ite_eq_right hm, hn]
        exact isValue_genValue s₀
    · exact (Term.subst_congr_hasVar _ _ fun n hn =>
        ite_eq_left (List.mem_append.mpr (.inl (Term.mem_varList hn)))).trans (hin jp π hjp)
    · exact (Term.subst_congr_hasVar _ _ fun n hn =>
        ite_eq_left (List.mem_append.mpr (.inr (Term.mem_varList hn)))).trans
          (hout 0 Nat.one_pos jq t hjq)
  · rintro ⟨σ, hσ, rfl, rfl⟩
    exact starRelates_of_closedSorted hF hs hp hq hΓ hσ

/-- **Admission under one typing context** (support; ledger S0.sequent): a star of the arrow shape
with the guard `π`, typed under `Γ`, admits `x` exactly when `x` is a closed instance of `π` under
`Γ`, whichever context `AdmitsInput` takes (`starRelates_iff_of_typed`). -/
theorem admitsInput_iff_of_typed (ha : κ a = some A) (hb : κ b = some B)
    (hF : ArrowShape (rootSite 0) (rootSite 1) F) {k p : Nat} {s : RawStar signature}
    {π : Term signature} (hs : F k = some s)
    (hp : F.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    {Γ : SortCtx genSignature} (hΓ : ∀ j, RayTyped genSignature (arrowLocation κ a b) Γ (s.2 j))
    (x : Term signature) :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k ↔
      InstanceSet genSignature Γ π x := by
  have hk : Occurs F k := by
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨q, t, hq⟩ := hF.output k hk
  constructor
  · intro h
    obtain ⟨z, hz⟩ := exists_starRelates_of_admitsInput hF h
    obtain ⟨σ, hσ, hx, -⟩ := (starRelates_iff_of_typed ha hb hF hs hp hq hΓ x z).mp hz
    exact ⟨σ, hσ, hx⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact (starRelates_of_closedSorted hF hs hp hq hΓ hσ).admitsInput hF

end TypedStars

section OneStar

variable {κ : Nat → Option (CaseSort genSignature.Base)} {u a : Nat}
  {U A : CaseSort genSignature.Base} {π t : Term signature}

/-- **The star of a one-star arrow** (support; ledger S0.sequent), at index `0`. -/
theorem oneStarArrow_zero (π t : Term signature) :
    oneStarArrow π t 0 = some (groundStar π t) := rfl

/-- **A one-star arrow has its star at `0` alone** (support; ledger S0.sequent). -/
theorem occurs_oneStarArrow {k : Nat} : Occurs (oneStarArrow π t) k ↔ k = 0 := by
  unfold oneStarArrow
  rw [occurs_groundSplit]
  exact Nat.lt_one_iff

/-- **The rays of a one-star arrow** (support; ledger S0.sequent): its guard at `(0, 0)` and its
output at `(0, 1)`. -/
theorem rayRef_oneStarArrow (π t : Term signature) :
    (oneStarArrow π t).rayRef 0 0 = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
      (oneStarArrow π t).rayRef 0 1 = some (LocalisedStellar.siteRay false (rootSite 1) t) :=
  ⟨rayRef_groundSplit.mpr ⟨π, rfl, .inl ⟨rfl, rfl⟩⟩,
    rayRef_groundSplit.mpr ⟨π, rfl, .inr ⟨rfl, rfl⟩⟩⟩

/-- **The star `[+i(π), −o(t)]` is typed** (support; ledger S0.universe), at the arrows' location,
under a context that puts `π` in `T_U` and `t` in `T_A`: `rayTyped_groundStar` for a guard that
need not be closed. -/
theorem rayTyped_patternStar (hu : κ u = some U) (ha : κ a = some A) {Γ : SortCtx genSignature}
    (hπ : InT genSignature Γ U π) (ht : InT genSignature Γ A t) (j : Fin (groundStar π t).1) :
    RayTyped genSignature (arrowLocation κ u a) Γ ((groundStar π t).2 j) := by
  show RayTyped genSignature _ Γ (if j.val = 0 then _ else _)
  split
  · exact .inl ⟨true, rootSite 0, π, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨U, arrowLocation_sortAt_input.trans hu, hπ⟩⟩
  · exact .inl ⟨false, rootSite 1, t, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨A, arrowLocation_sortAt_output.trans ha, ht⟩⟩

/-- **A one-star arrow of typed patterns is a per-star arrow** (support; ledger S0.sequent): with
the guard in `T_U` and the output in `T_A` under one context. -/
theorem perStarArrow_oneStarArrow (hu : κ u = some U) (ha : κ a = some A)
    {Γ : SortCtx genSignature} (hπ : InT genSignature Γ U π) (ht : InT genSignature Γ A t) :
    PerStarArrow κ u a (oneStarArrow π t) where
  support := ⟨_, supportBelow_groundSplit⟩
  typed k s hs := by
    obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
    have hcπ : c = π := by
      have hmem := List.mem_of_getElem? hc
      exact List.mem_singleton.mp hmem
    subst hcπ
    exact ⟨Γ, rayTyped_patternStar hu ha hπ ht⟩
  shape := arrowShape_groundSplit

/-- **The relation of a one-star arrow of typed patterns** (support; ledger S0.sequent): its star,
at `0`, relates `x` to `z` exactly when a closed sorted substitution for its context sends the
guard to `x` and the output to `z` (`starRelates_iff_of_typed`). -/
theorem starRelates_oneStarArrow_iff (hu : κ u = some U) (ha : κ a = some A)
    {Γ : SortCtx genSignature} (hπ : InT genSignature Γ U π) (ht : InT genSignature Γ A t)
    {k : Nat} (x z : Term signature) :
    StarRelates κ u a (oneStarArrow π t) k x z ↔
      k = 0 ∧ ∃ σ, ClosedSorted genSignature Γ σ ∧ Term.subst σ π = x ∧ Term.subst σ t = z := by
  constructor
  · intro h
    obtain rfl := occurs_oneStarArrow.mp h.occurs
    exact ⟨rfl, (starRelates_iff_of_typed hu ha arrowShape_groundSplit (oneStarArrow_zero π t)
      (rayRef_oneStarArrow π t).1 (rayRef_oneStarArrow π t).2
      (rayTyped_patternStar hu ha hπ ht) x z).mp h⟩
  · rintro ⟨rfl, h⟩
    exact (starRelates_iff_of_typed hu ha arrowShape_groundSplit (oneStarArrow_zero π t)
      (rayRef_oneStarArrow π t).1 (rayRef_oneStarArrow π t).2
      (rayTyped_patternStar hu ha hπ ht) x z).mpr h

end OneStar

/-! ## T5: a third copy of a repeated star -/

section RepeatedStar

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {F F' : RawConstellation signature}

/-- **A per-star arrow with a further copy of one of its stars is a per-star arrow** (support;
ledger S0.sequent): every star of the new constellation is a star of the old one, at some index,
so it is typed and has the arrow shape, and the support grows by the one index. -/
theorem perStarArrow_addCopy {s : RawStar signature} {k₁ n : Nat} (hF : PerStarArrow κ a b F)
    (h₁ : F k₁ = some s) (hF' : ∀ m, F' m = if m = n then some s else F m) :
    PerStarArrow κ a b F' := by
  have hFn : F' n = F k₁ := by
    rw [hF' n, h₁]
    exact ite_eq_left rfl
  have hFm : ∀ m, m ≠ n → F' m = F m := fun m hm => by
    rw [hF' m]
    exact ite_eq_right hm
  have hidx : ∀ m, ∃ m', F' m = F m' := fun m => by
    by_cases hm : m = n
    · exact ⟨k₁, hm ▸ hFn⟩
    · exact ⟨m, hFm m hm⟩
  have hocc : ∀ {m m' : Nat}, F' m = F m' → Occurs F' m → Occurs F m' := fun {m m'} e hm => by
    unfold Occurs at hm ⊢
    rw [← e]
    exact hm
  obtain ⟨N, hN⟩ := hF.support
  refine ⟨⟨N + n + 1, fun m hm => ?_⟩, fun m s' hs' => ?_, ⟨fun {m p _ _ _} h => ?_,
    fun m hm => ?_, fun m hm => ?_, fun {m p p' _ _ _ _} h h' => ?_⟩⟩
  · by_cases hmn : m = n
    · omega
    · have := hN m (hocc (hFm m hmn) hm)
      omega
  · obtain ⟨m', e⟩ := hidx m
    exact hF.typed m' s' (e ▸ hs')
  · obtain ⟨m', e⟩ := hidx m
    exact hF.shape.sign ((rayRef_congr e p).symm.trans h)
  · obtain ⟨m', e⟩ := hidx m
    obtain ⟨p, π, hp⟩ := hF.shape.input m' (hocc e hm)
    exact ⟨p, π, (rayRef_congr e p).trans hp⟩
  · obtain ⟨m', e⟩ := hidx m
    obtain ⟨p, t, hp⟩ := hF.shape.output m' (hocc e hm)
    exact ⟨p, t, (rayRef_congr e p).trans hp⟩
  · obtain ⟨m', e⟩ := hidx m
    exact hF.shape.uniq ((rayRef_congr e p).symm.trans h) ((rayRef_congr e p').symm.trans h')

/-- **T5, proved: a third copy of a repeated star is not observable** (generated; ledger G1.comp,
given S0.* and S1.wire; the statement `contextRepeatedStar`): `F` and `F'` cover each other
(`PointCover`), so they are context-equivalent (`contextEquiv_of_pointCover`). `F'` covers `F` by
the same indices. `F` covers `F'` by sending the new index to the first copy, or to the second
when the other star of a pair is the first copy: the two copies are one star, so they relate the
same pairs. For every selected execution of each side; no `HMGU`. -/
theorem contextRepeatedStar_holds : contextRepeatedStar := by
  intro κ a b A B ha hb F F' s k₁ k₂ n hF hkk h₁ h₂ hn hF'
  have hP' := perStarArrow_addCopy hF h₁ hF'
  have hFn : F' n = F k₁ := by
    rw [hF' n, h₁]
    exact ite_eq_left rfl
  have hFm : ∀ m, m ≠ n → F' m = F m := fun m hm => by
    rw [hF' m]
    exact ite_eq_right hm
  have hne : ∀ {m : Nat} {x z : Term signature}, StarRelates κ a b F m x z → m ≠ n :=
    fun {m x z} h e => by
      obtain ⟨s', hs', -⟩ := h
      rw [e, hn] at hs'
      cases hs'
  have img : ∀ {m : Nat} {x z : Term signature}, m ≠ n → StarRelates κ a b F' m x z →
      StarRelates κ a b F m x z := fun hm h => (starRelates_congr (hFm _ hm) _ _).mp h
  have copy₁ : ∀ {x z : Term signature}, StarRelates κ a b F' n x z →
      StarRelates κ a b F k₁ x z := fun h => (starRelates_congr hFn _ _).mp h
  have copy₂ : ∀ {x z : Term signature}, StarRelates κ a b F' n x z →
      StarRelates κ a b F k₂ x z :=
    fun h => (starRelates_congr (hFn.trans (h₁.trans h₂.symm)) _ _).mp h
  refine ⟨hP', contextEquiv_of_pointCover ha hb hF hP'
    ⟨fun m x z h => ⟨m, (starRelates_congr (hFm m (hne h)) x z).mpr h⟩,
      fun m₁ m₂ x₁ z₁ x₂ z₂ hmm g₁ g₂ => ⟨m₁, m₂, hmm,
        (starRelates_congr (hFm m₁ (hne g₁)) x₁ z₁).mpr g₁,
        (starRelates_congr (hFm m₂ (hne g₂)) x₂ z₂).mpr g₂⟩⟩
    ⟨fun m x z h => ?_, fun m₁ m₂ x₁ z₁ x₂ z₂ hmm g₁ g₂ => ?_⟩⟩
  · by_cases hm : m = n
    · rw [hm] at h
      exact ⟨k₁, copy₁ h⟩
    · exact ⟨m, img hm h⟩
  · by_cases hm₁ : m₁ = n
    · have hm₂ : m₂ ≠ n := fun e => hmm (hm₁.trans e.symm)
      rw [hm₁] at g₁
      by_cases hk : m₂ = k₁
      · exact ⟨k₂, m₂, fun e => hkk (hk.symm.trans e.symm), copy₂ g₁, img hm₂ g₂⟩
      · exact ⟨k₁, m₂, fun e => hk e.symm, copy₁ g₁, img hm₂ g₂⟩
    · by_cases hm₂ : m₂ = n
      · rw [hm₂] at g₂
        by_cases hk : m₁ = k₁
        · exact ⟨m₁, k₂, fun e => hkk (hk.symm.trans e), img hm₁ g₁, copy₂ g₂⟩
        · exact ⟨m₁, k₁, hk, img hm₁ g₁, copy₁ g₂⟩
      · exact ⟨m₁, m₂, hmm, img hm₁ g₁, img hm₂ g₂⟩

end RepeatedStar

/-! ## T3: separation by guards -/

section GuardSeparation

variable {κ : Nat → Option (CaseSort genSignature.Base)} {u a b : Nat}
  {U A B : CaseSort genSignature.Base} {G G' F F' : RawConstellation signature}

/-- **`G` covers `x` and `x'` with one star, and `G'` with two** (support; ledger S0.sequent; the
track's brief, T3: "two inputs that one of them covers with one star and the other with two"): one
star of `G` admits both inputs, and two distinct stars of `G'` admit them, one each. -/
def CoversOneTwo (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (G G' : RawConstellation signature) (x x' : Term signature) : Prop :=
  (∃ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G x k ∧
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G x' k) ∧
    ∃ k k', k ≠ k' ∧ AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G' x k ∧
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G' x' k'

/-- **The separating context, from any type** (generated; ledger G1.comp, given S0.* and S1.wire;
the track's brief, T3, with the context's source and guard left free): let `G`, R_c-shaped, cover
`x` and `x'` with one star, `G'`, a per-star arrow, cover them with two, `ℓ` be an anti-unifier of
`x` and `x'`, and `c` be a closed value of a generated type `U`. Then `p = [+i(c), −o(ℓ)]` is a
per-star arrow `U → A`, and
- every selected composite of `p` then `G` is R_c-shaped with exactly one star, which relates `c`
  to some output: the instances of `ℓ` are instances of the guard of `G`'s covering star
  (minimality, under one typing context: `admitsInput_iff_of_typed`), which no other star of `G`
  admits (`admitsInput_unique_of_rcShaped`), so the composite's stars all have the key of that one
  star (`keyedJoin_of_selected`);
- every selected composite of `p` then `G'` has two distinct stars that relate `c`, one through
  each of the two covering stars of `G'`, so its splits are ill-shaped
  (`not_splitsWellShaped_of_starRelates`).
For every selected execution; existence is apart (`exists_selected_perStar`). -/
theorem guardSeparation_core (hu : κ u = some U) (ha : κ a = some A) (hb : κ b = some B)
    {c : Term signature} (hc : IsValue genSignature U c)
    (hG : RcShaped κ (arrowPlacement a b) G) (hG' : PerStarArrow κ a b G')
    {x x' : Term signature} {Γ : SortCtx genSignature} {ℓ : Term signature}
    (hℓ : IsAntiUnifier A x x' Γ ℓ) {k : Nat}
    (hk : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G x k)
    (hk' : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G x' k)
    {k₁ k₂ : Nat} (hkk : k₁ ≠ k₂)
    (h₁ : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G' x k₁)
    (h₂ : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G' x' k₂) :
    PerStarArrow κ u a (oneStarArrow c ℓ) ∧
      (∀ E, SelectedCompositeExecution a (oneStarArrow c ℓ) G E →
        RcShaped κ (arrowPlacement u b) E ∧
          ∃ o z, StarRelates κ u b E o c z ∧ ∀ o', Occurs E o' → o' = o) ∧
      ∀ E', SelectedCompositeExecution a (oneStarArrow c ℓ) G' E' →
        ¬ SplitsWellShaped (arrowLocation κ u b) E' := by
  obtain ⟨hℓT, hℓx, hℓx', hmin⟩ := hℓ
  have hcT : InT genSignature Γ U c := InTWith.mono (fun _ _ h => h.elim) hc
  have hp : PerStarArrow κ u a (oneStarArrow c ℓ) := perStarArrow_oneStarArrow hu ha hcT hℓT
  have hGp := perStarArrow_of_rcShaped ha hG
  -- the context's star relates `c`, and nothing else, to exactly the instances of `ℓ`
  have hprel : ∀ {j : Nat} {x₀ y : Term signature},
      StarRelates κ u a (oneStarArrow c ℓ) j x₀ y ↔
        j = 0 ∧ x₀ = c ∧ InstanceSet genSignature Γ ℓ y := by
    intro j x₀ y
    rw [starRelates_oneStarArrow_iff hu ha hcT hℓT]
    constructor
    · rintro ⟨rfl, σ, hσ, rfl, rfl⟩
      exact ⟨rfl, LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc) σ, σ, hσ, rfl⟩
    · rintro ⟨rfl, hx₀, σ, hσ, rfl⟩
      exact ⟨rfl, σ, hσ,
        (LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc) σ).trans hx₀.symm, rfl⟩
  refine ⟨hp, fun E hE => ?_, fun E' hE' => ?_⟩
  · obtain ⟨hEp, key, hrel, hinj, honto⟩ := keyedJoin_of_selected hu ha hb hp hGp hE
    -- every instance of `ℓ` is admitted by the star `k` of `G`
    obtain ⟨s, Γk, pk, π, hs, hΓk, hpk, hxk⟩ := id hk
    have hrk : G.rayRef k pk.val = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
      rw [rayRef_eq_rayAt hs, starRayAt_val, hpk]
    have hπ : InT genSignature Γk A π :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hpk ▸ hΓk pk)
    have hxk' : InstanceSet genSignature Γk π x' :=
      (admitsInput_iff_of_typed ha hb hGp.shape hs hrk hΓk x').mp hk'
    have hadm : ∀ {y : Term signature}, InstanceSet genSignature Γ ℓ y →
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G y k :=
      fun {y} hy => ⟨s, Γk, pk, π, hs, hΓk, hpk, hmin Γk π hπ hxk hxk' y hy⟩
    -- so the key of every star of the composite is `(0, k)`
    have hkey : ∀ o, Occurs E o → key o = (0, k) := fun o ho => by
      obtain ⟨x₀, z, hr⟩ := exists_starRelates_of_occurs hEp ho
      obtain ⟨y, hxy, hyz⟩ := (hrel o ho x₀ z).mp hr
      obtain ⟨h0, -, hy⟩ := hprel.mp hxy
      exact Prod.ext h0
        (admitsInput_unique_of_rcShaped ha hG (hyz.admitsInput hGp.shape) (hadm hy))
    obtain ⟨z₀, hz₀⟩ := exists_starRelates_of_admitsInput hGp.shape hk
    obtain ⟨o, ho, hko⟩ := honto 0 k c x z₀ (hprel.mpr ⟨rfl, rfl, hℓx⟩) hz₀
    have huniq : ∀ o', Occurs E o' → o' = o := fun o' ho' =>
      hinj o' o ho' ho ((hkey o' ho').trans hko.symm)
    refine ⟨rcShaped_of_no_overlap hu hb hEp ⟨o, ho⟩ fun k₁ k₂ _ _ _ hne h₁ h₂ =>
      hne ((huniq k₁ h₁.occurs).trans (huniq k₂ h₂.occurs).symm), o, z₀, ?_, huniq⟩
    refine (hrel o ho c z₀).mpr ⟨x, ?_, ?_⟩
    · rw [hko]
      exact hprel.mpr ⟨rfl, rfl, hℓx⟩
    · rw [hko]
      exact hz₀
  · obtain ⟨hEp, key, hrel, -, honto⟩ := keyedJoin_of_selected hu ha hb hp hG' hE'
    obtain ⟨z₁, hz₁⟩ := exists_starRelates_of_admitsInput hG'.shape h₁
    obtain ⟨z₂, hz₂⟩ := exists_starRelates_of_admitsInput hG'.shape h₂
    obtain ⟨o₁, ho₁, hk₁⟩ := honto 0 k₁ c x z₁ (hprel.mpr ⟨rfl, rfl, hℓx⟩) hz₁
    obtain ⟨o₂, ho₂, hk₂⟩ := honto 0 k₂ c x' z₂ (hprel.mpr ⟨rfl, rfl, hℓx'⟩) hz₂
    have hoo : o₁ ≠ o₂ := fun e =>
      hkk (Prod.mk.inj (hk₁.symm.trans ((congrArg key e).trans hk₂))).2
    have r₁ : StarRelates κ u b E' o₁ c z₁ := by
      refine (hrel o₁ ho₁ c z₁).mpr ⟨x, ?_, ?_⟩
      · rw [hk₁]
        exact hprel.mpr ⟨rfl, rfl, hℓx⟩
      · rw [hk₁]
        exact hz₁
    have r₂ : StarRelates κ u b E' o₂ c z₂ := by
      refine (hrel o₂ ho₂ c z₂).mpr ⟨x', ?_, ?_⟩
      · rw [hk₂]
        exact hprel.mpr ⟨rfl, rfl, hℓx'⟩
      · rw [hk₂]
        exact hz₂
    exact not_splitsWellShaped_of_starRelates hu hEp hoo r₁ r₂

/-- **The separation at two inputs, from the cover** (generated; ledger G1.comp, given S0.*,
S1.wire and L.hMGU; `GuardSeparatedAt`, from `guardSeparation_core` at `U = 1` and `c = ⋆`): if
`G`, R_c-shaped, covers the values `x` and `x'` of `A` with one star and the per-star arrow `G'`
covers them with two, then, with `ℓ = antiUnify A x x'` (T1) and `p = [+i(⋆), −o(ℓ)]`, every
selected composite of `p` then `G` is a member of `⊢ 1^⊥, B`, being R_c-shaped with a star that
admits `⋆`, the one value of `1` (`arrowSequent_iff_rcShaped_exhaustiveAt`); every selected
composite of `p` then `G'` fails every test (`not_psh_of_not_splitsWellShaped`); and both exist
under `HMGU`. The fixture `fixtureCollapseGuards` is an instance. -/
theorem guardSeparatedAt_of_covers (hu : κ u = some .one) (ha : κ a = some A)
    (hb : κ b = some B) (hG : RcShaped κ (arrowPlacement a b) G) (hG' : PerStarArrow κ a b G')
    {x x' : Term signature} (hx : IsValue genSignature A x) (hx' : IsValue genSignature A x')
    (h : CoversOneTwo κ a b G G' x x') : GuardSeparatedAt κ u a b A G G' x x' := by
  obtain ⟨⟨k, hk, hk'⟩, k₁, k₂, hkk, h₁, h₂⟩ := id h
  obtain ⟨Γ, hℓ, -⟩ := isAntiUnifier_antiUnify hx hx'
  obtain ⟨hp, hmem, hfail⟩ := guardSeparation_core hu ha hb
    (InTWith.unit : IsValue genSignature .one unitTerm) hG hG' hℓ hk hk' hkk h₁ h₂
  refine ⟨h.1, h.2, Γ, _, hℓ, hp, fun E hE => ?_,
    fun E' hE' T => not_psh_of_not_splitsWellShaped (hfail E' hE'),
    fun hMGU => ⟨exists_selected_perStar hMGU hu ha hb hp (perStarArrow_of_rcShaped ha hG),
      exists_selected_perStar hMGU hu ha hb hp hG'⟩⟩
  obtain ⟨hrc, o, z, hr, -⟩ := hmem E hE
  refine (arrowSequent_iff_rcShaped_exhaustiveAt hu hb).mpr
    ⟨hrc, exhaustiveAt_iff_admitsInput.mpr fun v hv => ⟨o, ?_⟩⟩
  rw [eq_unitTerm_of_isValue_one hv]
  exact hr.admitsInput (perStarArrow_of_rcShaped hu hrc).shape

/-- **An unmatched star gives two inputs covered with one star and with two** (support; ledger
S0.sequent): for R_c-shaped arrows `F` and `F'` with `R_F ⊆ R_{F'}` and `R_{F'} ⊆ R_F`, if no star
of `F'` admits exactly the inputs that the star `k` of `F` admits, there are two closed inputs
that one of the two arrows covers with one star and the other with two. The star `k` admits some
`x`, which a star `j` of `F'` admits too, the relations being equal; `j` and `k` differ at some
`x'`; and whichever of them does not admit `x'`, another star of its arrow does. Classical. -/
theorem exists_coversOneTwo_of_unmatched (ha : κ a = some A) (hb : κ b = some B)
    (hF : RcShaped κ (arrowPlacement a b) F) (hF' : RcShaped κ (arrowPlacement a b) F')
    (hrel : SameRel κ a b F F') {k : Nat} (hk : Occurs F k)
    (hno : ∀ k', Occurs F' k' → ¬ ∀ x,
      (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k ↔
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F' x k')) :
    ∃ x x', IsValue genSignature A x ∧ IsValue genSignature A x' ∧
      (CoversOneTwo κ a b F F' x x' ∨ CoversOneTwo κ a b F' F x x') := by
  have hFp := perStarArrow_of_rcShaped ha hF
  have hFp' := perStarArrow_of_rcShaped ha hF'
  -- an input that a star of one admits is a value, and a star of the other admits it
  have move : ∀ {G G' : RawConstellation signature}, PerStarArrow κ a b G →
      PerStarArrow κ a b G' →
      (∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) G x y →
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) G' x y) →
      ∀ {x : Term signature} {j : Nat},
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G x j →
        IsValue genSignature A x ∧
          ∃ j', AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) G' x j' := by
    intro G G' hG hG' h x j hx
    obtain ⟨z, hz⟩ := exists_starRelates_of_admitsInput hG.shape hx
    have har := (arrowRel_iff_exists_starRelates hG.shape).mpr ⟨_, hz⟩
    obtain ⟨j', hj'⟩ := (arrowRel_iff_exists_starRelates hG'.shape).mp (h _ _ har)
    exact ⟨(isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb) har).1, j', hj'.admitsInput hG'.shape⟩
  obtain ⟨x, z, hxz⟩ := exists_starRelates_of_occurs hFp hk
  have hxk := hxz.admitsInput hFp.shape
  obtain ⟨hxv, j, hxj⟩ := move hFp hFp' (fun x y => (hrel x y).mp) hxk
  have hj : Occurs F' j := by
    obtain ⟨s, _, _, _, hs, _⟩ := hxj
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨x', hx'⟩ := Classical.not_forall.mp (hno j hj)
  by_cases hA : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x' k
  · have hnB : ¬ AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F' x' j :=
      fun hB => hx' ⟨fun _ => hB, fun _ => hA⟩
    obtain ⟨hx'v, j', hx'j'⟩ := move hFp hFp' (fun x y => (hrel x y).mp) hA
    refine ⟨x, x', hxv, hx'v, .inl ⟨⟨k, hxk, hA⟩, j, j', fun e => hnB ?_, hxj, hx'j'⟩⟩
    rw [e]
    exact hx'j'
  · have hB : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F' x' j :=
      Classical.byContradiction fun hnB => hx' ⟨fun h => absurd h hA, fun h => absurd h hnB⟩
    obtain ⟨hx'v, k', hx'k'⟩ := move hFp' hFp (fun x y => (hrel x y).mpr) hB
    refine ⟨x, x', hxv, hx'v, .inr ⟨⟨j, hxj, hB⟩, k, k', fun e => hA ?_, hxk, hx'k'⟩⟩
    rw [e]
    exact hx'k'

/-- **Not the same guards: two inputs covered with one star and with two** (support; ledger
S0.sequent): for R_c-shaped arrows with the same relation and not the same guards, a star of one
has no star of the other admitting the same inputs, so `exists_coversOneTwo_of_unmatched` applies,
one way round or the other. Classical. -/
theorem exists_coversOneTwo_of_not_sameGuards (ha : κ a = some A) (hb : κ b = some B)
    (hF : RcShaped κ (arrowPlacement a b) F) (hF' : RcShaped κ (arrowPlacement a b) F')
    (hrel : SameRel κ a b F F') (hng : ¬ SameGuards κ a b F F') :
    ∃ x x', IsValue genSignature A x ∧ IsValue genSignature A x' ∧
      (CoversOneTwo κ a b F F' x x' ∨ CoversOneTwo κ a b F' F x x') := by
  by_cases hP : ∀ k, Occurs F k → ∃ k', Occurs F' k' ∧ ∀ x,
      (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k ↔
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F' x k')
  · obtain ⟨k', hk'⟩ := Classical.not_forall.mp fun hQ => hng ⟨hP, hQ⟩
    obtain ⟨hocc, hno⟩ := Classical.not_imp.mp hk'
    obtain ⟨x, x', hx, hx', h⟩ := exists_coversOneTwo_of_unmatched ha hb hF' hF
      (fun x y => (hrel x y).symm) hocc fun k hk hall => hno ⟨k, hk, fun x => (hall x).symm⟩
    exact ⟨x, x', hx, hx', h.symm⟩
  · obtain ⟨k, hk⟩ := Classical.not_forall.mp hP
    obtain ⟨hocc, hno⟩ := Classical.not_imp.mp hk
    exact exists_coversOneTwo_of_unmatched ha hb hF hF' hrel hocc
      fun k' hk' hall => hno ⟨k', hk', hall⟩

/-- **T3, proved: separation by guards** (generated; ledger G1.comp, given S0.*, S1.wire and
L.hMGU; the statement `guardSeparation`): the two inputs are
`exists_coversOneTwo_of_not_sameGuards`', and the separation is `guardSeparatedAt_of_covers`, with
T1's pattern. For every selected execution; existence under `HMGU`, in `GuardSeparatedAt`. -/
theorem guardSeparation_holds : guardSeparation := by
  intro κ u a b A B hu ha hb F F' hF hF' hrel hng
  obtain ⟨x, x', hx, hx', h | h⟩ := exists_coversOneTwo_of_not_sameGuards ha hb hF hF' hrel hng
  · exact ⟨x, x', hx, hx', .inl (guardSeparatedAt_of_covers hu ha hb hF
      (perStarArrow_of_rcShaped ha hF') hx hx' h)⟩
  · exact ⟨x, x', hx, hx', .inr (guardSeparatedAt_of_covers hu ha hb hF'
      (perStarArrow_of_rcShaped ha hF) hx hx' h)⟩

end GuardSeparation

/-! ## T2 and T4: R_c-shaped arrows -/

section Shaped

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {E E' F F' : RawConstellation signature}

/-- **An R_c-shaped arrow is covered by an arrow with its relation and its guards** (support;
ledger S0.sequent): for `F` R_c-shaped and `F'` a per-star arrow with `R_F ⊆ R_{F'}`, such that
every star of `F'` has a star of `F` admitting the same inputs, `F'` covers `F` (`PointCover`). A
pair that a star of `F` relates is in `R_F`, so a star of `F'` relates it. And two pairs of two
distinct stars of `F` are not related by one star `j` of `F'`: the star of `F` that admits what `j`
admits would admit both inputs, so it would be both stars, an R_c-shaped arrow having one star
that admits each input (`admitsInput_unique_of_rcShaped`). -/
theorem pointCover_of_sameRel_sameGuards (ha : κ a = some A)
    (hF : RcShaped κ (arrowPlacement a b) F) (hF' : PerStarArrow κ a b F')
    (hrel : ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) F x y →
      ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) F' x y)
    (hg : ∀ k', Occurs F' k' → ∃ k, Occurs F k ∧ ∀ x,
      (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x k ↔
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F' x k')) :
    PointCover κ a b F F' := by
  have hFp := perStarArrow_of_rcShaped ha hF
  have one : ∀ {k : Nat} {x z : Term signature}, StarRelates κ a b F k x z →
      ∃ k', StarRelates κ a b F' k' x z := fun h =>
    (arrowRel_iff_exists_starRelates hF'.shape).mp
      (hrel _ _ ((arrowRel_iff_exists_starRelates hFp.shape).mpr ⟨_, h⟩))
  refine ⟨fun k x z h => one h, fun k₁ k₂ x₁ z₁ x₂ z₂ hkk h₁ h₂ => ?_⟩
  obtain ⟨j₁, g₁⟩ := one h₁
  obtain ⟨j₂, g₂⟩ := one h₂
  refine ⟨j₁, j₂, fun e => hkk ?_, g₁, g₂⟩
  obtain ⟨k, -, hk⟩ := hg j₁ g₁.occurs
  have a₁ : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x₁ k :=
    (hk x₁).mpr (g₁.admitsInput hF'.shape)
  have a₂ : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) F x₂ k := by
    refine (hk x₂).mpr ?_
    rw [e]
    exact g₂.admitsInput hF'.shape
  exact (admitsInput_unique_of_rcShaped ha hF (h₁.admitsInput hFp.shape) a₁).trans
    (admitsInput_unique_of_rcShaped ha hF (h₂.admitsInput hFp.shape) a₂).symm

/-- **R_c-shaped arrows with the same relation and the same guards are context-equivalent**
(generated; ledger G1.comp, given S0.* and S1.wire): they cover each other
(`pointCover_of_sameRel_sameGuards`, both ways), so `contextEquiv_of_pointCover` applies. For
every selected execution of each side; no `HMGU`. -/
theorem contextEquiv_of_sameRel_sameGuards (ha : κ a = some A) (hb : κ b = some B)
    (hF : RcShaped κ (arrowPlacement a b) F) (hF' : RcShaped κ (arrowPlacement a b) F')
    (hrel : SameRel κ a b F F') (hg : SameGuards κ a b F F') : ContextEquiv κ a b F F' :=
  contextEquiv_of_pointCover ha hb (perStarArrow_of_rcShaped ha hF)
    (perStarArrow_of_rcShaped ha hF')
    (pointCover_of_sameRel_sameGuards ha hF (perStarArrow_of_rcShaped ha hF')
      (fun x y => (hrel x y).mp) hg.2)
    (pointCover_of_sameRel_sameGuards ha hF' (perStarArrow_of_rcShaped ha hF)
      (fun x y => (hrel x y).mpr) fun k hk =>
        let ⟨k', hk', h⟩ := hg.1 k hk
        ⟨k', hk', fun x => (h x).symm⟩)

/-- **T2, proved: soundness on R_c-shaped arrows** (generated; ledger G1.comp, given S0.* and
S1.wire; the statement `contextSoundnessShaped`): the three context equivalences of
`contextEquiv_of_sameRel_sameGuards`. -/
theorem contextSoundnessShaped_holds : contextSoundnessShaped :=
  fun _ _ _ _ _ ha hb _ _ hF hF' hrel hg =>
    (contextEquiv_of_sameRel_sameGuards ha hb hF hF' hrel hg).2

/-- **An R_c-shaped arrow with a star is not `≃_c` to an arrow with ill-shaped splits** (support;
ledger S0.H3c): the first has a pair in its relation (`exists_arrowRel_of_rcShaped`), whose graph
probe it passes (`psh_graphProbe_iff`), and the second fails every test
(`not_psh_of_not_splitsWellShaped`). -/
theorem not_equivC_of_rcShaped_of_not_splitsWellShaped (ha : κ a = some A) (hb : κ b = some B)
    (hE : RcShaped κ (arrowPlacement a b) E) (hne : ∃ k, Occurs E k)
    (hE' : ¬ SplitsWellShaped (arrowLocation κ a b) E') :
    ¬ EquivC (arrowLocation κ a b) E E' := by
  obtain ⟨x, y, hxy⟩ := exists_arrowRel_of_rcShaped ha hb hE hne
  obtain ⟨hx, hy⟩ := isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
    (arrowLocation_sortAt_output.trans hb) hxy
  intro heq
  exact not_psh_of_not_splitsWellShaped hE' ((heq _ (testUniverse_graphProbe ha hb hx hy)).mp
    ((psh_graphProbe_iff SortOracle.gen ha hb hE hne hx hy).mpr hxy))

/-- **T4, proved: the characterisation on R_c-shaped arrows** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU; the statement `contextCharacterisationShaped`).
- (⇐) `contextEquiv_of_sameRel_sameGuards`, with no `HMGU`.
- (⇒) `≃_c` gives the same relation (D1-b, `equivC_iff_arrowRel`). If the guards were not the
  same, two inputs would be covered with one star by one arrow and with two by the other
  (`exists_coversOneTwo_of_not_sameGuards`); the context `[+i(c), −o(ℓ)] : A → A`, with `c` a value
  of `A` and `ℓ` their anti-unifier, would have, under `HMGU`, a selected composite with each
  (`exists_selected_perStar`), one R_c-shaped with a star and the other with ill-shaped splits
  (`guardSeparation_core`), which are not `≃_c`
  (`not_equivC_of_rcShaped_of_not_splitsWellShaped`), against the left context equivalence. -/
theorem contextCharacterisationShaped_holds : contextCharacterisationShaped := by
  intro κ a b A B ha hb F F' hF hF' hFne hFne'
  refine ⟨fun ⟨hrel, hg⟩ => contextEquiv_of_sameRel_sameGuards ha hb hF hF' hrel hg,
    fun hMGU hce => ?_⟩
  have hrel : SameRel κ a b F F' :=
    (equivC_iff_arrowRel SortOracle.gen ha hb hF hF' hFne hFne').mp hce.1
  refine ⟨hrel, Classical.byContradiction fun hng => ?_⟩
  have hFp := perStarArrow_of_rcShaped ha hF
  have hFp' := perStarArrow_of_rcShaped ha hF'
  obtain ⟨x, x', hx, hx', h | h⟩ := exists_coversOneTwo_of_not_sameGuards ha hb hF hF' hrel hng
  · obtain ⟨⟨k, hk, hk'⟩, k₁, k₂, hkk, h₁, h₂⟩ := h
    obtain ⟨Γ, hℓ, -⟩ := isAntiUnifier_antiUnify hx hx'
    obtain ⟨hp, hone, hill⟩ := guardSeparation_core ha ha hb (isValue_genValue A) hF hFp' hℓ
      hk hk' hkk h₁ h₂
    obtain ⟨E, hE⟩ := exists_selected_perStar hMGU ha ha hb hp hFp
    obtain ⟨E', hE'⟩ := exists_selected_perStar hMGU ha ha hb hp hFp'
    obtain ⟨hrc, o, z, hr, -⟩ := hone E hE
    exact not_equivC_of_rcShaped_of_not_splitsWellShaped ha hb hrc ⟨o, hr.occurs⟩ (hill E' hE')
      (hce.2.1 a A ha _ hp E E' hE hE')
  · obtain ⟨⟨k, hk, hk'⟩, k₁, k₂, hkk, h₁, h₂⟩ := h
    obtain ⟨Γ, hℓ, -⟩ := isAntiUnifier_antiUnify hx hx'
    obtain ⟨hp, hone, hill⟩ := guardSeparation_core ha ha hb (isValue_genValue A) hF' hFp hℓ
      hk hk' hkk h₁ h₂
    obtain ⟨E, hE⟩ := exists_selected_perStar hMGU ha ha hb hp hFp
    obtain ⟨E', hE'⟩ := exists_selected_perStar hMGU ha ha hb hp hFp'
    obtain ⟨hrc, o, z, hr, -⟩ := hone E' hE'
    exact not_equivC_of_rcShaped_of_not_splitsWellShaped ha hb hrc ⟨o, hr.occurs⟩ (hill E hE)
      (hce.2.1 a A ha _ hp E E' hE hE').symm

end Shaped

/-! ## Covering gives the same hitting function; splits of typed patterns -/

section CoverHitting

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F F' : RawConstellation signature}

/-- **Two arrows that cover each other have the same capped hitting function** (support; ledger
S0.sequent): a star that hits a window does so at a pair, which a star of the other relates; and
two distinct stars that hit it do so at two pairs, which two distinct stars of the other relate.
The converse fails: the hitting function reads product windows only, covering every pair of
points. -/
theorem sameHitting_of_pointCover (h : PointCover κ a b F F') (h' : PointCover κ a b F' F) :
    SameHitting κ a b F F' := by
  intro A B _ _ ΓP P ΓQ Q _ _
  have one : ∀ {G G' : RawConstellation signature}, PointCover κ a b G G' →
      WindowHit κ a b G ΓP P ΓQ Q → WindowHit κ a b G' ΓP P ΓQ Q :=
    fun hc ⟨k, x, z, hx, hz, hr⟩ =>
      let ⟨k', hr'⟩ := hc.1 k x z hr
      ⟨k', x, z, hx, hz, hr'⟩
  have two : ∀ {G G' : RawConstellation signature}, PointCover κ a b G G' →
      WindowHitTwice κ a b G ΓP P ΓQ Q → WindowHitTwice κ a b G' ΓP P ΓQ Q :=
    fun hc ⟨k₁, k₂, hkk, ⟨x₁, z₁, hx₁, hz₁, hr₁⟩, ⟨x₂, z₂, hx₂, hz₂, hr₂⟩⟩ =>
      let ⟨j₁, j₂, hjj, g₁, g₂⟩ := hc.2 k₁ k₂ x₁ z₁ x₂ z₂ hkk hr₁ hr₂
      ⟨j₁, j₂, hjj, ⟨x₁, z₁, hx₁, hz₁, g₁⟩, ⟨x₂, z₂, hx₂, hz₂, g₂⟩⟩
  exact ⟨⟨one h, one h'⟩, ⟨two h, two h'⟩⟩

/-- **A split of typed patterns is a per-star arrow** (support; ledger S0.sequent): a list of
guards, each with its output, each pair typed under a context of its own, as a ground split
(`groundSplit`) whose guards need not be closed nor disjoint. -/
theorem perStarArrow_groundSplit (ha : κ a = some A) (hb : κ b = some B)
    {dom : List (Term signature)} {u : Term signature → Term signature}
    (h : ∀ c ∈ dom, ∃ Γ : SortCtx genSignature, InT genSignature Γ A c ∧
      InT genSignature Γ B (u c)) : PerStarArrow κ a b (groundSplit dom u) where
  support := ⟨_, supportBelow_groundSplit⟩
  typed k s hs := by
    obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
    obtain ⟨Γ, hπ, ht⟩ := h c (List.mem_of_getElem? hc)
    exact ⟨Γ, rayTyped_patternStar ha hb hπ ht⟩
  shape := arrowShape_groundSplit

/-- **The relation of a star of a split of typed patterns** (support; ledger S0.sequent): the star
at `k`, with the guard `c = dom[k]` and the output `u c`, typed under `Γ`, relates `x` to `z`
exactly when a closed sorted substitution for `Γ` sends `c` to `x` and `u c` to `z`
(`starRelates_iff_of_typed`). -/
theorem starRelates_groundSplit_iff (ha : κ a = some A) (hb : κ b = some B)
    {dom : List (Term signature)} {u : Term signature → Term signature} {k : Nat}
    {c : Term signature} (hc : dom[k]? = some c) {Γ : SortCtx genSignature}
    (hπ : InT genSignature Γ A c) (ht : InT genSignature Γ B (u c)) (x z : Term signature) :
    StarRelates κ a b (groundSplit dom u) k x z ↔
      ∃ σ, ClosedSorted genSignature Γ σ ∧ Term.subst σ c = x ∧ Term.subst σ (u c) = z :=
  starRelates_iff_of_typed ha hb arrowShape_groundSplit (groundSplit_eq_some.mpr ⟨c, hc, rfl⟩)
    (rayRef_groundSplit.mpr ⟨c, hc, .inl ⟨rfl, rfl⟩⟩)
    (rayRef_groundSplit.mpr ⟨c, hc, .inr ⟨rfl, rfl⟩⟩) (rayTyped_patternStar ha hb hπ ht) x z

end CoverHitting

/-! ## T8: bracketing -/

section Bracketing

variable {κ : Nat → Option (CaseSort genSignature.Base)} {x a b c : Nat}
  {X A B C : CaseSort genSignature.Base} {p F h E E' E₁ E₂ : RawConstellation signature}

/-- **`E` is the join of `p`, `F` and `h`, keyed by `trip`** (support; ledger S0.exec; HD3a, #58
record 7327598315, the compatible key at `n = 3`): each star `o` of `E` relates `x₀` to `z` exactly
when the stars `(trip o).1` of `p`, `(trip o).2.1` of `F` and `(trip o).2.2` of `h` relate `x₀` to
some `y`, `y` to some `y'`, and `y'` to `z`; distinct stars of `E` have distinct triples; and every
triple of stars whose relations meet is the triple of a star of `E`. Both bracketings of a
two-sided composite have it (`keyedJoin₃_left`, `keyedJoin₃_right`), with flat triples for keys. -/
def KeyedJoin₃ (κ : Nat → Option (CaseSort genSignature.Base)) (x a b c : Nat)
    (p F h E : RawConstellation signature) (trip : Nat → Nat × Nat × Nat) : Prop :=
  (∀ o, Occurs E o → ∀ x₀ z, StarRelates κ x c E o x₀ z ↔
      ∃ y y', StarRelates κ x a p (trip o).1 x₀ y ∧ StarRelates κ a b F (trip o).2.1 y y' ∧
        StarRelates κ b c h (trip o).2.2 y' z) ∧
    (∀ o o', Occurs E o → Occurs E o' → trip o = trip o' → o = o') ∧
    ∀ i k j x₀ y y' z, StarRelates κ x a p i x₀ y → StarRelates κ a b F k y y' →
      StarRelates κ b c h j y' z → ∃ o, Occurs E o ∧ trip o = (i, k, j)

/-- **The left bracketing is a ternary join** (support; ledger S0.exec): if `E₁` is the join of `p`
and `F` under `key₁`, and `E`, a per-star arrow, the join of `E₁` and `h` under `key`, then `E` is
the join of `p`, `F` and `h` under the flattened key. -/
theorem keyedJoin₃_left {key₁ key : Nat → Nat × Nat} (hE : PerStarArrow κ x c E)
    (h₁ : KeyedJoin κ x a b p F E₁ key₁) (h₂ : KeyedJoin κ x b c E₁ h E key) :
    KeyedJoin₃ κ x a b c p F h E
      fun o => ((key₁ (key o).1).1, (key₁ (key o).1).2, (key o).2) := by
  obtain ⟨hrel₁, hinj₁, honto₁⟩ := h₁
  obtain ⟨hrel, hinj, honto⟩ := h₂
  have hocc : ∀ o, Occurs E o → Occurs E₁ (key o).1 := fun o ho => by
    obtain ⟨x₀, z, hr⟩ := exists_starRelates_of_occurs hE ho
    obtain ⟨y', hy', -⟩ := (hrel o ho x₀ z).mp hr
    exact hy'.occurs
  refine ⟨fun o ho x₀ z => ?_, fun o o' ho ho' e => ?_, fun i k j x₀ y y' z hp hF hh => ?_⟩
  · rw [hrel o ho x₀ z]
    constructor
    · rintro ⟨y', h₁', hh⟩
      obtain ⟨y, hp, hF⟩ := (hrel₁ _ (hocc o ho) x₀ y').mp h₁'
      exact ⟨y, y', hp, hF, hh⟩
    · rintro ⟨y, y', hp, hF, hh⟩
      exact ⟨y', (hrel₁ _ (hocc o ho) x₀ y').mpr ⟨y, hp, hF⟩, hh⟩
  · have e' : ((key₁ (key o).1).1, (key₁ (key o).1).2, (key o).2) =
        ((key₁ (key o').1).1, (key₁ (key o').1).2, (key o').2) := e
    obtain ⟨k₁, k₂₃⟩ := Prod.mk.inj e'
    obtain ⟨k₂, k₃⟩ := Prod.mk.inj k₂₃
    exact hinj o o' ho ho'
      (Prod.ext (hinj₁ _ _ (hocc o ho) (hocc o' ho') (Prod.ext k₁ k₂)) k₃)
  · obtain ⟨o₁, ho₁, hk₁⟩ := honto₁ i k x₀ y y' hp hF
    have hr₁ : StarRelates κ x b E₁ o₁ x₀ y' := by
      refine (hrel₁ o₁ ho₁ x₀ y').mpr ⟨y, ?_, ?_⟩
      · rw [hk₁]
        exact hp
      · rw [hk₁]
        exact hF
    obtain ⟨o, ho, hk⟩ := honto o₁ j x₀ y' z hr₁ hh
    refine ⟨o, ho, ?_⟩
    show ((key₁ (key o).1).1, (key₁ (key o).1).2, (key o).2) = (i, k, j)
    rw [hk, hk₁]

/-- **The right bracketing is a ternary join** (support; ledger S0.exec): if `E₂` is the join of
`F` and `h` under `key₂`, and `E`, a per-star arrow, the join of `p` and `E₂` under `key`, then `E`
is the join of `p`, `F` and `h` under the flattened key. -/
theorem keyedJoin₃_right {key₂ key : Nat → Nat × Nat} (hE : PerStarArrow κ x c E)
    (h₂ : KeyedJoin κ a b c F h E₂ key₂) (h₁ : KeyedJoin κ x a c p E₂ E key) :
    KeyedJoin₃ κ x a b c p F h E
      fun o => ((key o).1, (key₂ (key o).2).1, (key₂ (key o).2).2) := by
  obtain ⟨hrel₂, hinj₂, honto₂⟩ := h₂
  obtain ⟨hrel, hinj, honto⟩ := h₁
  have hocc : ∀ o, Occurs E o → Occurs E₂ (key o).2 := fun o ho => by
    obtain ⟨x₀, z, hr⟩ := exists_starRelates_of_occurs hE ho
    obtain ⟨y, -, hy⟩ := (hrel o ho x₀ z).mp hr
    exact hy.occurs
  refine ⟨fun o ho x₀ z => ?_, fun o o' ho ho' e => ?_, fun i k j x₀ y y' z hp hF hh => ?_⟩
  · rw [hrel o ho x₀ z]
    constructor
    · rintro ⟨y, hp, h₂'⟩
      obtain ⟨y', hF, hh⟩ := (hrel₂ _ (hocc o ho) y z).mp h₂'
      exact ⟨y, y', hp, hF, hh⟩
    · rintro ⟨y, y', hp, hF, hh⟩
      exact ⟨y, hp, (hrel₂ _ (hocc o ho) y z).mpr ⟨y', hF, hh⟩⟩
  · have e' : ((key o).1, (key₂ (key o).2).1, (key₂ (key o).2).2) =
        ((key o').1, (key₂ (key o').2).1, (key₂ (key o').2).2) := e
    obtain ⟨k₁, k₂₃⟩ := Prod.mk.inj e'
    obtain ⟨k₂, k₃⟩ := Prod.mk.inj k₂₃
    exact hinj o o' ho ho'
      (Prod.ext k₁ (hinj₂ _ _ (hocc o ho) (hocc o' ho') (Prod.ext k₂ k₃)))
  · obtain ⟨o₂, ho₂, hk₂⟩ := honto₂ k j y y' z hF hh
    have hr₂ : StarRelates κ a c E₂ o₂ y z := by
      refine (hrel₂ o₂ ho₂ y z).mpr ⟨y', ?_, ?_⟩
      · rw [hk₂]
        exact hF
      · rw [hk₂]
        exact hh
    obtain ⟨o, ho, hk⟩ := honto i o₂ x₀ y z hp hr₂
    refine ⟨o, ho, ?_⟩
    show ((key o).1, (key₂ (key o).2).1, (key₂ (key o).2).2) = (i, k, j)
    rw [hk, hk₂]

/-- **Two ternary joins of the same three arrows cover each other** (support; ledger S0.exec): a
pair that a star of the first relates is joined through a triple of stars, which is the triple of
a star of the second, relating the same pair; and two distinct stars of the first have distinct
triples, so their two stars of the second are distinct. -/
theorem pointCover_of_keyedJoin₃ {trip trip' : Nat → Nat × Nat × Nat}
    (hE : KeyedJoin₃ κ x a b c p F h E trip) (hE' : KeyedJoin₃ κ x a b c p F h E' trip') :
    PointCover κ x c E E' := by
  obtain ⟨hrel, hinj, -⟩ := hE
  obtain ⟨hrel', -, honto'⟩ := hE'
  have one : ∀ {o : Nat} {x₀ z : Term signature}, StarRelates κ x c E o x₀ z →
      ∃ o', trip' o' = trip o ∧ StarRelates κ x c E' o' x₀ z := by
    intro o x₀ z hr
    obtain ⟨y, y', hp, hF, hh⟩ := (hrel o hr.occurs x₀ z).mp hr
    obtain ⟨o', ho', hk'⟩ := honto' _ _ _ x₀ y y' z hp hF hh
    refine ⟨o', hk', (hrel' o' ho' x₀ z).mpr ⟨y, y', ?_, ?_, ?_⟩⟩
    · rw [hk']
      exact hp
    · rw [hk']
      exact hF
    · rw [hk']
      exact hh
  refine ⟨fun o x₀ z hr => ?_, fun o₁ o₂ x₁ z₁ x₂ z₂ hoo g₁ g₂ => ?_⟩
  · obtain ⟨o', -, hr'⟩ := one hr
    exact ⟨o', hr'⟩
  · obtain ⟨o₁', e₁, r₁⟩ := one g₁
    obtain ⟨o₂', e₂, r₂⟩ := one g₂
    exact ⟨o₁', o₂', fun e => hoo (hinj o₁ o₂ g₁.occurs g₂.occurs
      (e₁.symm.trans ((congrArg trip' e).trans e₂))), r₁, r₂⟩

/-- **T8, proved: the two bracketings of a two-sided composite are `≃_c`** (generated; ledger
G1.comp, given S0.*, S1.wire and L.hMGU; the statement `contextBracketing`): each bracketing's
composite is a per-star arrow and a ternary join of `p`, `F` and `h` (`keyedJoin_of_selected`
twice, `keyedJoin₃_left`, `keyedJoin₃_right`), so the two cover each other
(`pointCover_of_keyedJoin₃`) and are `≃_c` (`equivC_of_pointCover`), for every selected execution
of each of the four cuts. Under `HMGU` the four exist (`exists_selected_perStar`). The equality
proved is `≃_c` at `⊢ X^⊥, C`; the flattened keys correspond, and nothing is said of the
constellations themselves. -/
theorem contextBracketing_holds : contextBracketing := by
  intro κ x a b c X A B C hx ha hb hc p F h hp hF hh
  refine ⟨fun E₁ E E₂ E' hE₁ hE hE₂ hE' => ?_, fun hMGU => ?_⟩
  · obtain ⟨hp₁, key₁, hk₁⟩ := keyedJoin_of_selected hx ha hb hp hF hE₁
    obtain ⟨hpE, key, hk⟩ := keyedJoin_of_selected hx hb hc hp₁ hh hE
    obtain ⟨hp₂, key₂, hk₂⟩ := keyedJoin_of_selected ha hb hc hF hh hE₂
    obtain ⟨hpE', key', hk'⟩ := keyedJoin_of_selected hx ha hc hp hp₂ hE'
    have hL := keyedJoin₃_left hpE hk₁ hk
    have hR := keyedJoin₃_right hpE' hk₂ hk'
    exact equivC_of_pointCover hx hc hpE hpE' (pointCover_of_keyedJoin₃ hL hR)
      (pointCover_of_keyedJoin₃ hR hL)
  · obtain ⟨E₁, hE₁⟩ := exists_selected_perStar hMGU hx ha hb hp hF
    have hp₁ := (keyedJoin_of_selected hx ha hb hp hF hE₁).1
    obtain ⟨E, hE⟩ := exists_selected_perStar hMGU hx hb hc hp₁ hh
    obtain ⟨E₂, hE₂⟩ := exists_selected_perStar hMGU ha hb hc hF hh
    have hp₂ := (keyedJoin_of_selected ha hb hc hF hh hE₂).1
    obtain ⟨E', hE'⟩ := exists_selected_perStar hMGU hx ha hc hp hp₂
    exact ⟨E₁, E, E₂, E', hE₁, hE, hE₂, hE'⟩

end Bracketing

end TranscendentalSyntax.MLL.CaseTyped
