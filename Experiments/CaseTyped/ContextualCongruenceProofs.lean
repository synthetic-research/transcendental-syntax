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
classically.

**Ledger** (plan §4). Scope: base. Generated here: `sortedAntiUnification_holds` (G1.rel, given
S0.*). Support, proved: the numbers and their injectivity, `antiUnify` with its equations,
`antiUnify_spec`, `antiUnify_subst_eq` and `isAntiUnifier_antiUnify` (S0.pres; `genSortNat` and
`genSortNat_inj` S0.sorts). Supplied here: nothing.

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

end TranscendentalSyntax.MLL.CaseTyped
