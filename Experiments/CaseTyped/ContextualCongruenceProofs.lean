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
`contextCompositesExist_holds` and `contextRepeatedStar_holds`. The lemmas on one arrow's stars
(`StarRelates`' lemmas, `not_splitsWellShaped_of_starRelates`, `rcShaped_of_no_overlap`,
`perStarArrow_addCopy`) use none.

**Ledger** (plan §4). Scope: base. Generated here: `sortedAntiUnification_holds` (G1.rel, given
S0.*); `equivC_of_pointCover` (G1.eqc, given S0.*); `keyedJoin_of_selected`,
`pointCover_composite`, `contextEquiv_of_pointCover`, `exists_selected_of_not_occurs` and
`contextRepeatedStar_holds` (G1.comp, given S0.* and S1.wire); `exists_selected_of_occurs`,
`exists_selected_perStar` and `contextCompositesExist_holds` (G1.comp, with L.hMGU). Support,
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

end TranscendentalSyntax.MLL.CaseTyped
