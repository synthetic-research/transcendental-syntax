import Experiments.CaseTyped.NegativeGuards
import Experiments.CaseTyped.PointBiorthogonals
import Experiments.CaseTyped.InternalCompleteness
import Experiments.CaseTyped.ErasureInvariance

/-!
# R_c⁺: the negative-guard calibration, proved (H8-14, H8-15a)

Draft header: replaced before the last commit.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## 1. The negative-guard lemma (H8-14a) -/

section NegativeGuard

variable {τ : CaseSort genSignature.Base} {o : StableSite}

/-- **1. The negative-guard lemma, proved** (generated; ledger G1.rel, given S0.*; #58 record
7341973333, H8-14a, ll. 7–15; record 7342327667, H8-15a, l. 7): `negativeGuard_pSh_iff`, by H8-14a's
route.
- `N_g` is in the universe with the point (`Fixtures.pairUniverseCore_consumerBlank`) and has no
  internal link (`noInternalLinks_consumerBlank`): an interface test (l. 12).
- It has no `−` ray at `o` (`Fixtures.rayRef_consumerBlank`), its one guard is `g`, at `(0, 0)`
  (`guardAt_consumerBlank`), and its lists are the consumer `[0]` and the blank star `[1]`
  (`Fixtures.testLists_consumerBlank`; ll. 13–14).
- Lemma B's verdict (`pSh_point_iff_of_testLists`) is then: pass iff the point does not unify with
  `g`, the one blank star being the one class that the pole asks for; and over the generated types
  two terms of one sort unify iff they share a closed instance
  (`unifiable_iff_exists_instanceSet`; l. 15).

No `HMGU`, and no new pole, count or execution rule. Lemma B's verdict decides classically whether
the point unifies with the guard, so this uses `Classical.choice`. -/
theorem negativeGuard_pSh_iff_holds : negativeGuard_pSh_iff := by
  intro τ o Γ Γg t g ht hg
  have hU := Fixtures.pairUniverseCore_consumerBlank (o := o) (g := (Γg, g)) ht hg
  have hT : TestUniverse (Location.single o τ) (guardTest o (Γg, g)) :=
    ⟨hU.test, noInternalLinks_consumerBlank⟩
  refine ⟨hT, ?_⟩
  have hm : NoMinusRayAt o (guardTest o (Γg, g)) := by
    rintro ⟨j, p, u, h⟩
    exact Bool.noConfusion (LocalisedStellar.siteRay_inj (Fixtures.rayRef_consumerBlank h).2.2).1
  refine (pSh_point_iff_of_testLists hT hm hU Fixtures.testLists_consumerBlank ht).trans ?_
  refine Iff.trans ?_ (not_congr (unifiable_iff_exists_instanceSet ht hg))
  constructor
  · rintro (⟨-, h⟩ | ⟨⟨-, hno⟩, -⟩)
    · exact absurd h (by decide)
    · exact hno 0 0 g guardAt_consumerBlank
  · intro hnu
    refine .inr ⟨⟨List.cons_ne_nil _ _, fun j q g' hg' hu => ?_⟩, rfl⟩
    have he : g' = g := (LocalisedStellar.siteRay_inj (Fixtures.rayRef_consumerBlank hg').2.2).2.2
    subst he
    exact hnu hu

/-- **`N_g` is an interface test at `{o : τ}`, for a guard of `T_τ`** (support; ledger
S0.interface; H8-14a, l. 12): the first clause of the negative-guard lemma, which does not depend on
the point. -/
theorem testUniverse_guardTest {g : SortCtx genSignature × Term signature}
    (hg : InT genSignature g.1 τ g.2) : TestUniverse (Location.single o τ) (guardTest o g) :=
  (negativeGuard_pSh_iff_holds τ o g.1 g.1 g.2 g.2 hg hg).1

/-- **A typed point passes `N_g` iff it shares no closed instance with the guard** (support; ledger
G1.rel; H8-14a, ll. 7–10): the second clause of the negative-guard lemma, at a guard with its sort
context. -/
theorem pSh_point_guardTest_iff {Γ : SortCtx genSignature} {t : Term signature}
    {g : SortCtx genSignature × Term signature} (ht : InT genSignature Γ τ t)
    (hg : InT genSignature g.1 τ g.2) :
    PSh (Location.single o τ) (point o t) (guardTest o g) ↔
      ¬ ∃ v, InstanceSet genSignature Γ t v ∧ InstanceSet genSignature g.1 g.2 v :=
  (negativeGuard_pSh_iff_holds τ o Γ g.1 t g.2 ht hg).2

end NegativeGuard

/-! ## 2. Cylinders, at an arbitrary starting offset (H8-14a, l. 19; H8-15a, l. 9)

The induction is on the cylinder, for the pattern and the context numbered from any `n`: the
context sorts only the variables `n, …, n + width − 1` (the support interval); a product's context
agrees with each side's on that side's interval (context agreement); the pattern's variables are
those of the interval, each once and in order (linearity); the pattern is a term of the cylinder's
sort under any context that extends the cylinder's (typing); and under such a context its closed
instances are exactly the cylinder's values (the exact instance set). The guard is the case
`n = 0` under the cylinder's own context. -/

section Substitutions

/-- **Every sort context of generated types has a closed sorted substitution** (support; ledger
S0.pres; H8-14a, l. 19, "extend unused context vars using sortInhabited_gen"): the value `genValue`
of its sort for each sorted variable. -/
theorem exists_closedSorted_gen (Γ : SortCtx genSignature) :
    ∃ θ, ClosedSorted genSignature Γ θ := by
  refine ⟨fun y => match Γ y with
    | some s => genValue s
    | none => .var y, fun y s hy => ?_⟩
  show IsValue genSignature s (match Γ y with | some s => genValue s | none => .var y)
  rw [hy]
  exact isValue_genValue s

/-- **Instance sets over the generated types are never empty** (support; ledger S0.pres; H8-14b,
l. 28, "inhabitation ensures nonempty"; H8-15a, l. 11): every term has a closed instance under
every sort context. -/
theorem exists_instanceSet_gen (Γ : SortCtx genSignature) (t : Term signature) :
    ∃ v, InstanceSet genSignature Γ t v :=
  let ⟨θ, hθ⟩ := exists_closedSorted_gen Γ
  ⟨_, θ, hθ, rfl⟩

/-- **A sorted variable has every value of its sort as an instance** (support; ledger S0.pres;
H8-14b, l. 28: "Variable D has all three values as instances … At product sort a variable has all
product values"): the variable takes the value, and every other sorted variable keeps a value of
its sort. -/
theorem instanceSet_var_of_isValue {Γ : SortCtx genSignature} {x : Nat}
    {s : CaseSort genSignature.Base} (hx : Γ x = some s) {v : Term signature}
    (hv : IsValue genSignature s v) : InstanceSet genSignature Γ (.var x) v := by
  obtain ⟨θ, hθ⟩ := exists_closedSorted_gen Γ
  refine ⟨fun y => if y = x then v else θ y, fun y s' hy => ?_, ite_eq_left rfl⟩
  show IsValue genSignature s' (if y = x then v else θ y)
  by_cases hyx : y = x
  · subst hyx
    cases Option.some.inj (hx.symm.trans hy)
    rw [ite_eq_left rfl]
    exact hv
  · rw [ite_eq_right hyx]
    exact hθ y s' hy

/-- The numbers `n, …, n + w − 1` are distinct. The library's `List.nodup_range'` uses
`Classical.choice`; this proof does not. -/
private theorem nodup_range'_from : ∀ (w n : Nat), (List.range' n w).Nodup
  | 0, _ => List.nodup_nil
  | w + 1, n => List.nodup_cons.mpr
      ⟨fun h => absurd (List.mem_range'_1.mp h).1 (Nat.not_succ_le_self n),
        nodup_range'_from w (n + 1)⟩

/-- **The variable occurrences of a pair** (support; ledger S0.pres): the left component's, then
the right one's. -/
theorem varOccurrences_pairTerm (u v : Term signature) :
    varOccurrences (pairTerm u v) = varOccurrences u ++ varOccurrences v := by
  show (List.ofFn fun (_ : Fin 1) =>
    (List.ofFn fun (i : Fin 2) => varOccurrences (if i.val = 0 then u else v)).flatten).flatten = _
  simp [List.ofFn_succ]

end Substitutions

namespace Cylinder

/-- **The support interval of a cylinder's context** (support; ledger S0.sorts; H8-14a, l. 19):
numbered from `n`, it sorts only the variables `n, …, n + width − 1`. -/
theorem le_and_lt_of_ctxFrom : ∀ {c : Cylinder} {n x : Nat} {s : CaseSort genSignature.Base},
    c.ctxFrom n x = some s → n ≤ x ∧ x < n + c.width
  | .fixed _ _, _, _, _, h => nomatch h
  | .wild σ, n, x, _, h => by
      have h' : (if x = n then some σ else none) = some _ := h
      by_cases hx : x = n
      · subst hx
        exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      · rw [ite_eq_right hx] at h'
        cases h'
  | .prod l r, n, x, s, h => by
      have h' : (l.ctxFrom n x).or (r.ctxFrom (n + l.width) x) = some s := h
      have hw : (Cylinder.prod l r).width = l.width + r.width := rfl
      rcases Option.or_eq_some_iff.mp h' with hl | ⟨-, hr⟩
      · have := le_and_lt_of_ctxFrom hl
        exact ⟨by omega, by omega⟩
      · have := le_and_lt_of_ctxFrom hr
        exact ⟨by omega, by omega⟩

/-- **Context agreement, on the left** (support; ledger S0.sorts): a product's context extends its
left side's. -/
theorem ctxFrom_prod_of_left {l r : Cylinder} {n x : Nat} {s : CaseSort genSignature.Base}
    (h : l.ctxFrom n x = some s) : (Cylinder.prod l r).ctxFrom n x = some s := by
  show (l.ctxFrom n x).or (r.ctxFrom (n + l.width) x) = some s
  rw [h]
  rfl

/-- **Context agreement, on the right** (support; ledger S0.sorts): a product's context extends its
right side's, numbered after the left side's variables, since the two intervals are apart
(`le_and_lt_of_ctxFrom`). -/
theorem ctxFrom_prod_of_right {l r : Cylinder} {n x : Nat} {s : CaseSort genSignature.Base}
    (h : r.ctxFrom (n + l.width) x = some s) : (Cylinder.prod l r).ctxFrom n x = some s := by
  show (l.ctxFrom n x).or (r.ctxFrom (n + l.width) x) = some s
  have hl : l.ctxFrom n x = none := by
    cases hl : l.ctxFrom n x with
    | none => rfl
    | some s' =>
        have h₁ := le_and_lt_of_ctxFrom hl
        have h₂ := le_and_lt_of_ctxFrom h
        omega
  rw [hl]
  exact h

/-- **The variables of a cylinder's pattern** (support; ledger S0.pres; H8-14a, l. 19, "distinct
fresh sorted variables at all unspecified coordinates"): numbered from `n`, they are
`n, …, n + width − 1`, each once, left to right; a fixed coordinate holds a closed value, which has
none. The support interval of the pattern, and its linearity. -/
theorem varOccurrences_patternFrom : ∀ {c : Cylinder}, c.WellFormed → ∀ n : Nat,
    varOccurrences (c.patternFrom n) = List.range' n c.width
  | .fixed _ v, hc, _ =>
      eq_nil_of_forall_not_mem fun _ hx =>
        Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue hc) _ (mem_varOccurrences_iff.mp hx)
  | .wild _, _, _ => rfl
  | .prod l r, hc, n => by
      show varOccurrences (pairTerm (l.patternFrom n) (r.patternFrom (n + l.width))) =
        List.range' n (l.width + r.width)
      rw [varOccurrences_pairTerm, varOccurrences_patternFrom hc.1, varOccurrences_patternFrom hc.2,
        List.range'_append_1]

/-- **A cylinder's pattern is linear** (support; ledger S0.pres; H8-14a, l. 19), from any offset.
-/
theorem linearTerm_patternFrom {c : Cylinder} (hc : c.WellFormed) (n : Nat) :
    LinearTerm (c.patternFrom n) := by
  show (varOccurrences (c.patternFrom n)).Nodup
  rw [varOccurrences_patternFrom hc]
  exact nodup_range'_from c.width n

/-- **The variables of a cylinder's pattern lie in its interval** (support; ledger S0.pres). -/
theorem le_and_lt_of_hasVar_patternFrom {c : Cylinder} (hc : c.WellFormed) {n x : Nat}
    (hx : (c.patternFrom n).HasVar x) : n ≤ x ∧ x < n + c.width := by
  have h := mem_varOccurrences_iff.mpr hx
  rw [varOccurrences_patternFrom hc] at h
  exact List.mem_range'_1.mp h

/-- **A cylinder's pattern is a term of the cylinder's sort** (support; ledger S0.sorts; H8-14a,
l. 19), numbered from any `n`, under any sort context that extends the cylinder's: a fixed
coordinate holds a closed value of its sort, and a free one a variable of its sort, which is
inhabited (`sortInhabited_gen`, for Z2). -/
theorem inT_patternFrom : ∀ {c : Cylinder}, c.WellFormed → ∀ {n : Nat}
    {Γ : SortCtx genSignature}, (∀ x s, c.ctxFrom n x = some s → Γ x = some s) →
    InT genSignature Γ c.sort (c.patternFrom n)
  | .fixed _ _, hc, _, _, _ => InTWith.mono (fun _ _ h => h.elim) hc
  | .wild σ, _, n, _, hΓ =>
      InTWith.var ⟨hΓ n σ (ite_eq_left rfl), sortInhabited_gen σ⟩
  | .prod _ _, hc, _, _, hΓ =>
      InTWith.pair (inT_patternFrom hc.1 fun x s h => hΓ x s (ctxFrom_prod_of_left h))
        (inT_patternFrom hc.2 fun x s h => hΓ x s (ctxFrom_prod_of_right h))

/-- **Every instance of a cylinder's pattern is a value of the cylinder** (support; ledger S0.pres;
H8-14a, l. 19: "By constructor inversion/injectivity and sorted substitution, every instance
satisfies the assignment"), for any substitution that sends the cylinder's variables to values of
their sorts. -/
theorem mem_subst_patternFrom : ∀ {c : Cylinder}, c.WellFormed → ∀ {n : Nat}
    {θ : Nat → Term signature}, (∀ x s, c.ctxFrom n x = some s → IsValue genSignature s (θ x)) →
    c.Mem (Term.subst θ (c.patternFrom n))
  | .fixed _ _, hc, _, θ, _ => LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc) θ
  | .wild σ, _, n, _, hθ => hθ n σ (ite_eq_left rfl)
  | .prod _ _, hc, _, θ, hθ =>
      ⟨_, _, subst_pairTerm θ _ _,
        mem_subst_patternFrom hc.1 fun x s h => hθ x s (ctxFrom_prod_of_left h),
        mem_subst_patternFrom hc.2 fun x s h => hθ x s (ctxFrom_prod_of_right h)⟩

/-- **Every value of a cylinder is an instance of its pattern** (support; ledger S0.pres; H8-14a,
l. 19: "any completion is a sorted instance (assign wildcard variables, extend unused context vars
using sortInhabited_gen)"), numbered from any `n`, under any sort context that extends the
cylinder's: the free coordinates' variables take the value's components, the two sides of a product
on their own intervals, and every other sorted variable keeps a value of its sort. -/
theorem instanceSet_patternFrom_of_mem : ∀ {c : Cylinder}, c.WellFormed → ∀ {n : Nat}
    {Γ : SortCtx genSignature}, (∀ x s, c.ctxFrom n x = some s → Γ x = some s) →
    ∀ {w : Term signature}, c.Mem w → InstanceSet genSignature Γ (c.patternFrom n) w
  | .fixed _ _, hc, _, Γ, _, _, hw => by
      obtain ⟨θ, hθ⟩ := exists_closedSorted_gen Γ
      have hw' : _ = _ := hw
      exact ⟨θ, hθ, (LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc) θ).trans
        hw'.symm⟩
  | .wild σ, _, n, _, hΓ, _, hw => instanceSet_var_of_isValue (hΓ n σ (ite_eq_left rfl)) hw
  | .prod l r, hc, n, Γ, hΓ, _, ⟨a, b, hab, ha, hb⟩ => by
      obtain ⟨θl, hθl, hl⟩ :=
        instanceSet_patternFrom_of_mem hc.1 (fun x s h => hΓ x s (ctxFrom_prod_of_left h)) ha
      obtain ⟨θr, hθr, hr⟩ :=
        instanceSet_patternFrom_of_mem hc.2 (fun x s h => hΓ x s (ctxFrom_prod_of_right h)) hb
      refine ⟨fun x => if x < n + l.width then θl x else θr x, fun x s hx => ?_, ?_⟩
      · show IsValue genSignature s (if x < n + l.width then θl x else θr x)
        by_cases hxl : x < n + l.width
        · rw [ite_eq_left hxl]
          exact hθl x s hx
        · rw [ite_eq_right hxl]
          exact hθr x s hx
      · show Term.subst _ (pairTerm (l.patternFrom n) (r.patternFrom (n + l.width))) = _
        rw [subst_pairTerm, hab, ← hl, ← hr,
          Term.subst_congr_hasVar _ θl (t := l.patternFrom n) fun x hx =>
            ite_eq_left (le_and_lt_of_hasVar_patternFrom hc.1 hx).2,
          Term.subst_congr_hasVar _ θr (t := r.patternFrom (n + l.width)) fun x hx =>
            ite_eq_right (Nat.not_lt.mpr (le_and_lt_of_hasVar_patternFrom hc.2 hx).1)]

/-- **The exact instance set of a cylinder's pattern** (support; ledger S0.pres; H8-14a, l. 19;
H8-15a, l. 9: "Inst(g) exactly its cylinder"), numbered from any `n`, under any sort context that
extends the cylinder's: the closed instances are exactly the cylinder's values. -/
theorem instanceSet_patternFrom_iff {c : Cylinder} (hc : c.WellFormed) {n : Nat}
    {Γ : SortCtx genSignature} (hΓ : ∀ x s, c.ctxFrom n x = some s → Γ x = some s)
    (w : Term signature) : InstanceSet genSignature Γ (c.patternFrom n) w ↔ c.Mem w := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact mem_subst_patternFrom hc fun x s h => hθ x s (hΓ x s h)
  · exact instanceSet_patternFrom_of_mem hc hΓ

end Cylinder

/-- **2. A cylinder's instance set is the cylinder, proved** (generated; ledger G1.rel, given S0.*;
#58 record 7341973333, H8-14a, l. 19; record 7342327667, H8-15a, l. 9): `cylinder_instanceSet`,
the case `n = 0` of the induction at an arbitrary offset, under the cylinder's own context:
typing (`Cylinder.inT_patternFrom`), linearity (`Cylinder.linearTerm_patternFrom`) and the exact
instance set (`Cylinder.instanceSet_patternFrom_iff`). No axiom beyond `propext`. -/
theorem cylinder_instanceSet_holds : cylinder_instanceSet := fun _ hc =>
  ⟨Cylinder.inT_patternFrom hc fun _ _ h => h, Cylinder.linearTerm_patternFrom hc 0,
    Cylinder.instanceSet_patternFrom_iff hc fun _ _ h => h⟩

/-! ## 3. Reserved-value rigidity (H8-14b, l. 28; H8-15a, l. 11)

At a right comb, a typed term with two distinct instances has the reserved leaf as an instance: a
variable at a sum spans every leaf, the left branch is unit, with one instance, and the right
branch recurses. At a product, the instances of a pair are the pairs of its components' instances
*under one sorted substitution*, so each projection of the pair's instance set is the component's
instance set, and a reserved instance of a component is the component of an instance of the pair.
No step makes a term ground: at `combSort 0` every value is reserved, and a term with one instance
may hold variables at unit positions. -/

section InstanceSets

variable {S : SortSignature} {Γ : SortCtx S}

/-- **The instances of `inl(a)`** (support; ledger S0.pres; H8-14b, l. 28, "by InTWith inversion"):
`inl` of the instances of `a`. -/
theorem instanceSet_inlTerm_iff {a w : Term signature} :
    InstanceSet S Γ (inlTerm a) w ↔ ∃ u, w = inlTerm u ∧ InstanceSet S Γ a u := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨_, rfl, θ, hθ, rfl⟩
  · rintro ⟨u, rfl, θ, hθ, rfl⟩
    exact ⟨θ, hθ, rfl⟩

/-- **The instances of `inr(a)`** (support; ledger S0.pres; H8-14b, l. 28): `inr` of the instances
of `a`. -/
theorem instanceSet_inrTerm_iff {a w : Term signature} :
    InstanceSet S Γ (inrTerm a) w ↔ ∃ u, w = inrTerm u ∧ InstanceSet S Γ a u := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨_, rfl, θ, hθ, rfl⟩
  · rintro ⟨u, rfl, θ, hθ, rfl⟩
    exact ⟨θ, hθ, rfl⟩

/-- **The instances of `pair(a, b)`** (support; ledger S0.pres; H8-15a, l. 11, "shared variables
are NOT independently reassigned"): the pairs of an instance of `a` and an instance of `b` under
one closed sorted substitution. A variable shared by `a` and `b` takes one value in both. -/
theorem instanceSet_pairTerm_iff {a b w : Term signature} :
    InstanceSet S Γ (pairTerm a b) w ↔
      ∃ θ, ClosedSorted S Γ θ ∧ w = pairTerm (Term.subst θ a) (Term.subst θ b) := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, subst_pairTerm θ a b⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, subst_pairTerm θ a b⟩

/-- **The left projection of a pair's instance set is the left component's instance set** (support;
ledger S0.pres; H8-15a, l. 11: "for pair, each projection of the full instance set is the child's
instance set"): the substitution that witnesses an instance of `a` on the common context also
instantiates `b`, and `pair` is injective (`pairTerm_inj`). -/
theorem instanceSet_pairTerm_left_iff {a b u : Term signature} :
    (∃ v, InstanceSet S Γ (pairTerm a b) (pairTerm u v)) ↔ InstanceSet S Γ a u := by
  constructor
  · rintro ⟨v, θ, hθ, he⟩
    rw [subst_pairTerm] at he
    exact ⟨θ, hθ, (pairTerm_inj he).1⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨Term.subst θ b, θ, hθ, subst_pairTerm θ a b⟩

/-- **The right projection of a pair's instance set is the right component's instance set**
(support; ledger S0.pres; H8-15a, l. 11), as on the left. -/
theorem instanceSet_pairTerm_right_iff {a b v : Term signature} :
    (∃ u, InstanceSet S Γ (pairTerm a b) (pairTerm u v)) ↔ InstanceSet S Γ b v := by
  constructor
  · rintro ⟨u, θ, hθ, he⟩
    rw [subst_pairTerm] at he
    exact ⟨θ, hθ, (pairTerm_inj he).2⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨Term.subst θ a, θ, hθ, subst_pairTerm θ a b⟩

/-- **Two closed values of a generated type are equal or distinct** (support; ledger S0.pres),
without the axiom of choice: by their constructors, which are injective (`ctorTerm_inj`,
`pairTerm_inj`) and have distinct heads. The rigidity proof decides with it which component of two
distinct pairs differs. -/
theorem isValue_gen_eq_or_ne {τ : CaseSort genSignature.Base} {v w : Term signature}
    (hv : IsValue genSignature τ v) (hw : IsValue genSignature τ w) : v = w ∨ v ≠ w := by
  induction hv generalizing w with
  | var h => exact h.elim
  | unit => exact .inl (eq_unitTerm_of_isValue_one hw).symm
  | inl _ ih =>
      cases hw with
      | var h => exact h.elim
      | inl hw' =>
          rcases ih hw' with h | h
          · exact .inl (congrArg inlTerm h)
          · exact .inr fun e => h (ctorTerm_inj (GenCtor.six_le_symbol .inl) e).2
      | inr _ =>
          exact .inr fun e => absurd (ctorTerm_inj (GenCtor.six_le_symbol .inr) e).1 (by decide)
  | inr _ ih =>
      cases hw with
      | var h => exact h.elim
      | inl _ =>
          exact .inr fun e => absurd (ctorTerm_inj (GenCtor.six_le_symbol .inl) e).1 (by decide)
      | inr hw' =>
          rcases ih hw' with h | h
          · exact .inl (congrArg inrTerm h)
          · exact .inr fun e => h (ctorTerm_inj (GenCtor.six_le_symbol .inr) e).2
  | pair _ _ ih₁ ih₂ =>
      cases hw with
      | var h => exact h.elim
      | pair hw₁ hw₂ =>
          rcases ih₁ hw₁ with h₁ | h₁
          · rcases ih₂ hw₂ with h₂ | h₂
            · exact .inl (by rw [h₁, h₂])
            · exact .inr fun e => h₂ (pairTerm_inj e).2
          · exact .inr fun e => h₁ (pairTerm_inj e).1
  | @base c => exact nomatch (c : Empty)

end InstanceSets

/-- **The reserved leaf is a value of its comb** (support; ledger S0.pres; H8-15a, l. 7). -/
theorem isValue_combReserved : ∀ n : Nat, IsValue genSignature (combSort n) (combReserved n)
  | 0 => InTWith.unit
  | n + 1 => InTWith.inr (isValue_combReserved n)

/-- **At a right comb, a nonsingleton instance set contains the reserved leaf** (support; ledger
G1.rel; #58 record 7342327667, H8-15a, l. 11: "a nonsingleton instance set in a right-comb D_i
contains its reserve, by inversion: variable at a sum node spans all leaves, left branch is unit,
right branch repeats inductively"; record 7341973333, H8-14b, l. 28): a term of `combSort n` with
two distinct closed instances has `combReserved n` as an instance. By induction on `n`: at `0` the
one value `⋆` is the reserved leaf, so any instance is it; at `n + 1` a variable takes the reserved
leaf, `inl(a)` has the one instance `inl(⋆)`, and `inr(a)` recurses on `a`. -/
theorem instanceSet_combReserved_of_ne : ∀ (n : Nat) {Γ : SortCtx genSignature}
    {t : Term signature}, InT genSignature Γ (combSort n) t → ∀ {w w' : Term signature},
    InstanceSet genSignature Γ t w → InstanceSet genSignature Γ t w' → w ≠ w' →
    InstanceSet genSignature Γ t (combReserved n)
  | 0, _, _, ht, _, _, hw, _, _ => by
      have e := eq_unitTerm_of_isValue_one (isValue_of_instanceSet ht hw)
      rw [e] at hw
      exact hw
  | n + 1, Γ, t, ht, w, w', hw, hw', hne => by
      have ht' : InTWith genSignature (Z2Var genSignature Γ) (.sum .one (combSort n)) t := ht
      cases ht' with
      | var hv => exact instanceSet_var_of_isValue hv.1 (isValue_combReserved (n + 1))
      | inl hu =>
          obtain ⟨u₁, rfl, hu₁⟩ := instanceSet_inlTerm_iff.mp hw
          obtain ⟨u₂, rfl, hu₂⟩ := instanceSet_inlTerm_iff.mp hw'
          have e₁ := eq_unitTerm_of_isValue_one (isValue_of_instanceSet hu hu₁)
          have e₂ := eq_unitTerm_of_isValue_one (isValue_of_instanceSet hu hu₂)
          exact absurd (by rw [e₁, e₂]) hne
      | inr hu =>
          obtain ⟨u₁, rfl, hu₁⟩ := instanceSet_inrTerm_iff.mp hw
          obtain ⟨u₂, rfl, hu₂⟩ := instanceSet_inrTerm_iff.mp hw'
          exact instanceSet_inrTerm_iff.mpr ⟨_, rfl,
            instanceSet_combReserved_of_ne n hu hu₁ hu₂ fun e => hne (congrArg inrTerm e)⟩

namespace CombProduct

/-- **Every product of right combs has a value with a reserved leaf** (support; ledger S0.pres):
the reserved leaf at every coordinate. -/
theorem exists_isValue_hasReservedLeaf : ∀ P : CombProduct,
    ∃ u, IsValue genSignature P.sort u ∧ P.HasReservedLeaf u
  | .comb n => ⟨combReserved n, isValue_combReserved n, rfl⟩
  | .prod l r =>
      let ⟨u, hu, hres⟩ := exists_isValue_hasReservedLeaf l
      let ⟨v, hv, _⟩ := exists_isValue_hasReservedLeaf r
      ⟨pairTerm u v, InTWith.pair hu hv, u, v, rfl, .inl hres⟩

/-- **At a product of right combs, a nonsingleton instance set has a value with a reserved leaf**
(support; ledger G1.rel; #58 record 7341973333, H8-14b, l. 28: "Any nonsingleton instance set
contains j … At product sort a variable has all product values; a pair's instance-set projection
is the child's full instance set … Apply recursively at both product nodes"; record 7342327667,
H8-15a, l. 11): the first clause of `reservedRigidity`. By induction on the bracketing:
- at a comb, `instanceSet_combReserved_of_ne`;
- a variable at a product node has every value of the product as an instance
  (`instanceSet_var_of_isValue`), one with a reserved leaf among them;
- a pair `pair(a, b)` has two distinct instances under substitutions `θ` and `θ'`; the two values
  of `a` are equal or distinct (`isValue_gen_eq_or_ne`), and when they are equal those of `b` are
  distinct; the component with two instances has, by induction, an instance with a reserved leaf,
  which is the component of an instance of the pair *under the same substitution*
  (`instanceSet_pairTerm_left_iff`, `instanceSet_pairTerm_right_iff`).
Shared variables, variables at product nodes and open unit subterms are all covered; no axiom of
choice is used. -/
theorem exists_instanceSet_hasReservedLeaf : ∀ (P : CombProduct) {Γ : SortCtx genSignature}
    {t : Term signature}, InT genSignature Γ P.sort t → ∀ {w w' : Term signature},
    InstanceSet genSignature Γ t w → InstanceSet genSignature Γ t w' → w ≠ w' →
    ∃ u, InstanceSet genSignature Γ t u ∧ P.HasReservedLeaf u
  | .comb n, _, _, ht, _, _, hw, hw', hne =>
      ⟨_, instanceSet_combReserved_of_ne n ht hw hw' hne, rfl⟩
  | .prod l r, Γ, t, ht, w, w', hw, hw', hne => by
      have ht' : InTWith genSignature (Z2Var genSignature Γ) (.prod l.sort r.sort) t := ht
      cases ht' with
      | var hv =>
          obtain ⟨u, hu, hres⟩ := (CombProduct.prod l r).exists_isValue_hasReservedLeaf
          exact ⟨u, instanceSet_var_of_isValue hv.1 hu, hres⟩
      | @pair _ _ a b ha hb =>
          obtain ⟨θ, hθ, rfl⟩ := instanceSet_pairTerm_iff.mp hw
          obtain ⟨θ', hθ', rfl⟩ := instanceSet_pairTerm_iff.mp hw'
          have hi : InstanceSet genSignature Γ a (Term.subst θ a) := ⟨θ, hθ, rfl⟩
          have hi' : InstanceSet genSignature Γ a (Term.subst θ' a) := ⟨θ', hθ', rfl⟩
          rcases isValue_gen_eq_or_ne (isValue_of_instanceSet ha hi)
            (isValue_of_instanceSet ha hi') with he | hne_a
          · obtain ⟨v, hv, hres⟩ := exists_instanceSet_hasReservedLeaf r hb ⟨θ, hθ, rfl⟩
              ⟨θ', hθ', rfl⟩ fun e => hne (by rw [he, e])
            obtain ⟨u, hu⟩ := instanceSet_pairTerm_right_iff.mpr hv
            exact ⟨_, hu, u, v, rfl, .inr hres⟩
          · obtain ⟨u, hu, hres⟩ := exists_instanceSet_hasReservedLeaf l ha hi hi' hne_a
            obtain ⟨v, hv⟩ := instanceSet_pairTerm_left_iff.mpr hu
            exact ⟨_, hv, u, v, rfl, .inl hres⟩

/-- **The all-wildcard cylinder is over the product's sort** (support; ledger S0.sorts). -/
theorem wildCylinder_sort : ∀ P : CombProduct, P.wildCylinder.sort = P.sort
  | .comb _ => rfl
  | .prod l r => by
      show CaseSort.prod l.wildCylinder.sort r.wildCylinder.sort = CaseSort.prod l.sort r.sort
      rw [wildCylinder_sort l, wildCylinder_sort r]

/-- **The all-wildcard cylinder is well-formed** (support; ledger S0.pres): it fixes nothing. -/
theorem wildCylinder_wellFormed : ∀ P : CombProduct, P.wildCylinder.WellFormed
  | .comb _ => trivial
  | .prod l r => ⟨wildCylinder_wellFormed l, wildCylinder_wellFormed r⟩

/-- **The all-wildcard cylinder holds every value of the product's sort, and only them** (support;
ledger S0.pres). -/
theorem mem_wildCylinder_iff : ∀ (P : CombProduct) {w : Term signature},
    P.wildCylinder.Mem w ↔ IsValue genSignature P.sort w
  | .comb _, _ => Iff.rfl
  | .prod l r, w => by
      constructor
      · rintro ⟨a, b, rfl, ha, hb⟩
        exact InTWith.pair ((mem_wildCylinder_iff l).mp ha) ((mem_wildCylinder_iff r).mp hb)
      · intro hw
        have hw' : InTWith genSignature (fun _ _ => False) (.prod l.sort r.sort) w := hw
        cases hw' with
        | var h => exact h.elim
        | pair ha hb =>
            exact ⟨_, _, rfl, (mem_wildCylinder_iff l).mpr ha, (mem_wildCylinder_iff r).mpr hb⟩

/-- **The reserve cylinders are well-formed** (support; ledger S0.pres; H8-15a, l. 7, "(i) one
reserve cylinder fixing j_i for each i"): each fixes one coordinate, to its comb's reserved leaf, a
value of the comb (`isValue_combReserved`). -/
theorem reserveCylinders_wellFormed : ∀ (P : CombProduct), ∀ c ∈ P.reserveCylinders, c.WellFormed
  | .comb n, c, hc => by
      rw [List.mem_singleton.mp hc]
      exact isValue_combReserved n
  | .prod l r, c, hc => by
      have hmem : c ∈ l.reserveCylinders.map (fun c => Cylinder.prod c r.wildCylinder) ++
          r.reserveCylinders.map (fun c => Cylinder.prod l.wildCylinder c) := hc
      rcases List.mem_append.mp hmem with h | h
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
        exact ⟨reserveCylinders_wellFormed l c' hc', wildCylinder_wellFormed r⟩
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
        exact ⟨wildCylinder_wellFormed l, reserveCylinders_wellFormed r c' hc'⟩

/-- **The reserve cylinders are over the product's sort** (support; ledger S0.sorts; H8-15a,
l. 7). -/
theorem reserveCylinders_sort : ∀ (P : CombProduct), ∀ c ∈ P.reserveCylinders, c.sort = P.sort
  | .comb n, c, hc => by
      rw [List.mem_singleton.mp hc]
      rfl
  | .prod l r, c, hc => by
      have hmem : c ∈ l.reserveCylinders.map (fun c => Cylinder.prod c r.wildCylinder) ++
          r.reserveCylinders.map (fun c => Cylinder.prod l.wildCylinder c) := hc
      rcases List.mem_append.mp hmem with h | h
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
        show CaseSort.prod c'.sort r.wildCylinder.sort = CaseSort.prod l.sort r.sort
        rw [reserveCylinders_sort l c' hc', wildCylinder_sort r]
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
        show CaseSort.prod l.wildCylinder.sort c'.sort = CaseSort.prod l.sort r.sort
        rw [reserveCylinders_sort r c' hc', wildCylinder_sort l]

/-- **The reserve cylinders' exact union** (support; ledger S0.pres; H8-15a, l. 7; H8-14b,
ll. 24–25): a value of the product's sort has a reserved leaf in some coordinate iff it is a value
of some reserve cylinder. That it is a value of the sort matters: the other coordinates of a
reserve cylinder are free over the values of their sorts, and `HasReservedLeaf` asks nothing of
them. -/
theorem hasReservedLeaf_iff_mem_reserveCylinders : ∀ (P : CombProduct) {w : Term signature},
    IsValue genSignature P.sort w → (P.HasReservedLeaf w ↔ ∃ c ∈ P.reserveCylinders, c.Mem w)
  | .comb n, w, _ => by
      show w = combReserved n ↔ ∃ c ∈ [Cylinder.fixed (combSort n) (combReserved n)], c.Mem w
      constructor
      · intro h
        exact ⟨_, List.mem_singleton.mpr rfl, h⟩
      · rintro ⟨c, hc, hw⟩
        rw [List.mem_singleton.mp hc] at hw
        exact hw
  | .prod l r, w, hw => by
      have hw' : InTWith genSignature (fun _ _ => False) (.prod l.sort r.sort) w := hw
      cases hw' with
      | var h => exact h.elim
      | @pair _ _ a b ha hb =>
          constructor
          · rintro ⟨u, v, he, hres⟩
            obtain ⟨rfl, rfl⟩ := pairTerm_inj he
            rcases hres with hres | hres
            · obtain ⟨c, hc, hm⟩ := (hasReservedLeaf_iff_mem_reserveCylinders l ha).mp hres
              exact ⟨.prod c r.wildCylinder,
                List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c, hc, rfl⟩)), _, _, rfl, hm,
                (mem_wildCylinder_iff r).mpr hb⟩
            · obtain ⟨c, hc, hm⟩ := (hasReservedLeaf_iff_mem_reserveCylinders r hb).mp hres
              exact ⟨.prod l.wildCylinder c,
                List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c, hc, rfl⟩)), _, _, rfl,
                (mem_wildCylinder_iff l).mpr ha, hm⟩
          · rintro ⟨c, hc, hm⟩
            have hmem : c ∈ l.reserveCylinders.map (fun c => Cylinder.prod c r.wildCylinder) ++
                r.reserveCylinders.map (fun c => Cylinder.prod l.wildCylinder c) := hc
            rcases List.mem_append.mp hmem with h | h
            · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
              obtain ⟨a', b', he, ha', -⟩ := hm
              obtain ⟨rfl, rfl⟩ := pairTerm_inj he
              exact ⟨_, _, rfl,
                .inl ((hasReservedLeaf_iff_mem_reserveCylinders l ha).mpr ⟨c', hc', ha'⟩)⟩
            · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
              obtain ⟨a', b', he, -, hb'⟩ := hm
              obtain ⟨rfl, rfl⟩ := pairTerm_inj he
              exact ⟨_, _, rfl,
                .inr ((hasReservedLeaf_iff_mem_reserveCylinders r hb).mpr ⟨c', hc', hb'⟩)⟩

end CombProduct

/-- **The values that a family of cylinders' guards covers are the cylinders' values** (support;
ledger S0.pres; H8-14a, l. 19): `cylinder_instanceSet`, for each guard of the family. -/
theorem familyCovers_guards_iff {cs : List Cylinder} (hcs : ∀ c ∈ cs, c.WellFormed)
    (w : Term signature) :
    FamilyCovers genSignature (cs.map Cylinder.guard) w ↔ ∃ c ∈ cs, c.Mem w := by
  constructor
  · rintro ⟨g, hg, hw⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact ⟨c, hc, ((cylinder_instanceSet_holds c (hcs c hc)).2.2 w).mp hw⟩
  · rintro ⟨c, hc, hw⟩
    exact ⟨c.guard, List.mem_map.mpr ⟨c, hc, rfl⟩,
      ((cylinder_instanceSet_holds c (hcs c hc)).2.2 w).mpr hw⟩

/-- **The guards of well-formed cylinders over `τ` are a well-sorted family** (support; ledger
S0.sorts; H8-14a, l. 19): `cylinder_instanceSet`'s typing, for each guard. -/
theorem wellSortedFamily_guards {τ : CaseSort genSignature.Base} {cs : List Cylinder}
    (hcs : ∀ c ∈ cs, c.WellFormed ∧ c.sort = τ) :
    WellSortedFamily genSignature τ (cs.map Cylinder.guard) := by
  intro g hg
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  have h := (cylinder_instanceSet_holds c (hcs c hc).1).1
  rw [(hcs c hc).2] at h
  exact h

/-- **3. Reserved-value rigidity, proved** (generated; ledger G1.rel, given S0.*; #58 record
7341973333, H8-14b, l. 28; record 7342327667, H8-15a, ll. 7 and 11): `reservedRigidity`. Its three
clauses are `CombProduct.exists_instanceSet_hasReservedLeaf`, the induction on the bracketing over
the right-comb induction; `CombProduct.reserveCylinders_wellFormed` with
`CombProduct.reserveCylinders_sort`; and `CombProduct.hasReservedLeaf_iff_mem_reserveCylinders`,
the exact union, read through the guards' instance sets (`familyCovers_guards_iff`). No axiom of
choice. [computed] The blind reproduction (record 7343331874) found no counterexample among 552
bounded patterns; this proof does not use it. -/
theorem reservedRigidity_holds : reservedRigidity := fun P =>
  ⟨fun _ _ ht _ _ hw hw' hne => P.exists_instanceSet_hasReservedLeaf ht hw hw' hne,
    fun c hc => ⟨P.reserveCylinders_wellFormed c hc, P.reserveCylinders_sort c hc⟩,
    fun w hw => (P.hasReservedLeaf_iff_mem_reserveCylinders hw).trans
      (familyCovers_guards_iff P.reserveCylinders_wellFormed w).symm⟩

/-- **A family that holds the reserve cylinders' guards covers the reserved values** (support;
ledger S0.pres; H8-15a, l. 7; the review of #513, answer 1: "Semantic CoversReserves, with the
literal reserveCylinders corollary"): the literal reading of "with reserve guards" gives the
semantic one, `CoversReserves`. -/
theorem coversReserves_of_reserveCylinders {P : CombProduct} {G : GuardFamily genSignature}
    (h : ∀ c ∈ P.reserveCylinders, c.guard ∈ G) : CoversReserves P G := by
  intro w hw hres
  obtain ⟨c, hc, hm⟩ := (P.hasReservedLeaf_iff_mem_reserveCylinders hw).mp hres
  exact ⟨c.guard, h c hc,
    ((cylinder_instanceSet_holds c (P.reserveCylinders_wellFormed c hc)).2.2 w).mpr hm⟩

/-! ## 4. Typed points (H8-14a, ll. 16–17; H8-14b, l. 28; H8-15a, ll. 9 and 11) -/

section Points

variable {τ : CaseSort genSignature.Base} {o : StableSite} {G : GuardFamily genSignature}

/-- **4a. Point-level exactness for a finite guard family, proved** (generated; ledger G1.rel, given
S0.*; #58 record 7341973333, H8-14a, ll. 16–17; record 7342327667, H8-15a, l. 9):
`guardedPoints_members_iff`. A typed point is in the universe (`universeOne_point`) and passes
every co-point (`psh_point_coPoint`), so membership is passing each `N_g` on its own, which is the
negative-guard lemma at each guard of the well-sorted family (`pSh_point_guardTest_iff`). The
guards are never concatenated, so they may overlap. -/
theorem guardedPoints_members_iff_holds : guardedPoints_members_iff := by
  intro τ o G hws Γ t ht
  constructor
  · rintro ⟨-, hpass⟩ v hv ⟨g, hg, hgv⟩
    exact (pSh_point_guardTest_iff ht (hws g hg)).mp (hpass _ (.inr ⟨g, hg, rfl⟩)) ⟨v, hv, hgv⟩
  · intro h
    refine ⟨universeOne_point ht, ?_⟩
    rintro T (hT | ⟨g, hg, rfl⟩)
    · exact psh_point_coPoint ht hT
    · exact (pSh_point_guardTest_iff ht (hws g hg)).mpr fun ⟨v, hv, hgv⟩ => h v hv ⟨g, hg, hgv⟩

/-- **A closed point is a member iff no guard covers its value** (support; ledger G1.rel; H8-14a,
ll. 16–17, at a closed value): `guardedPoints_members_iff` at a value, whose one instance is
itself. -/
theorem guardedBehaviour_closedPoint_iff (hws : WellSortedFamily genSignature τ G)
    {v : Term signature} (hv : IsValue genSignature τ v) :
    guardedBehaviour τ o G (point o v) ↔ ¬ FamilyCovers genSignature G v := by
  refine (guardedPoints_members_iff_holds τ o G hws _ v (isValue_iff_inT_none.mp hv)).trans
    ⟨fun h => h v ((instanceSet_value_iff hv).mpr rfl), fun h u hu => ?_⟩
  rw [(instanceSet_value_iff hv).mp hu]
  exact h

/-- **4b. With reserve guards, the point members are closed points, proved** (generated; ledger
G1.rel, given S0.*; #58 record 7341973333, H8-14b, l. 28; record 7342327667, H8-15a, l. 11):
`guardedPoints_closed`. No instance of a point member is covered (`guardedPoints_members_iff`); the
instance set is not empty (`exists_instanceSet_gen`, by the inhabitation of the generated sorts);
and two distinct instances would give one with a reserved leaf (`reservedRigidity`), which the
guards cover. Whether two instances are equal is decided without choice
(`isValue_gen_eq_or_ne`). Nothing says that the term is closed: it has one instance. -/
theorem guardedPoints_closed_holds : guardedPoints_closed := by
  intro P o G hws hcov Γ t ht hmem
  have hno := (guardedPoints_members_iff_holds P.sort o G hws Γ t ht).mp hmem
  obtain ⟨v, hv⟩ := exists_instanceSet_gen Γ t
  refine ⟨v, ⟨isValue_of_instanceSet ht hv, hno v hv⟩, fun w => ⟨fun hw => ?_, fun h => h ▸ hv⟩⟩
  rcases isValue_gen_eq_or_ne (isValue_of_instanceSet ht hw) (isValue_of_instanceSet ht hv) with
    h | h
  · exact h
  · obtain ⟨u, hu, hres⟩ := (reservedRigidity_holds P).1 Γ t ht w v hw hv h
    exact absurd (hcov u (isValue_of_instanceSet ht hu) hres) (hno u hu)

end Points

/-! ## 5. Raw members and the classification (H8-14a, l. 18; H8-14b, l. 28; H8-15a, ll. 9, 11)

Both directions are lifted from typed points to arbitrary raw members:
- a member of the guarded behaviour passes every co-point, and the co-points are the tests of the
  closed points (the polar Galois law, `coPoints_iff_testsOf_basis`), so it is a member of the type
  (`caseType_of_guardedBehaviour`), hence in the universe and `~E` to a typed point
  (`typeMembers_holds`);
- `~E` keeps the verdict against every typed test (`psh_iff_of_erasedEquivalent`), so it keeps
  membership in any set of typed tests (`membersOf_iff_of_erasedEquivalent`).
For the biorthogonal of the admitted closed points, the reverse inclusion goes through the type
too: the admitted closed points are members of the type, so every co-point is one of their tests,
and their biorthogonal lies in the type (`caseType_of_membersOf_testsOf_values`), with no admitted
value as well. A raw member is `~E` to a typed point; it is `≃_c`, not `~E`, to a closed point. -/

section RawMembers

variable {τ : CaseSort genSignature.Base} {o : StableSite} {G : GuardFamily genSignature}

/-- **`~E` keeps membership in the members of a set of typed tests** (support; ledger S0.psh; VH's
repair 6, through F2's `psh_iff_of_erasedEquivalent`), at any location and over any signature: two
constellations of the universe whose erasures are presentation-equivalent are members together. -/
theorem membersOf_iff_of_erasedEquivalent {S : SortSignature} {L : Location S}
    {B : PreBehaviour signature} (hB : ∀ T, B T → Typed S L T)
    {Φ Ψ : RawConstellation signature} (hΦ : UniverseOne L Φ) (hΨ : UniverseOne L Ψ)
    (hE : LocalisedStellar.ErasedEquivalent Φ Ψ) : membersOf L B Φ ↔ membersOf L B Ψ :=
  ⟨fun h => ⟨hΨ, fun T hT => (psh_iff_of_erasedEquivalent hΦ.1 (hB T hT) hΨ.1 (hB T hT) hE
      (LocalisedStellar.ErasedEquivalent.refl T)).mp (h.2 T hT)⟩,
    fun h => ⟨hΦ, fun T hT => (psh_iff_of_erasedEquivalent hΦ.1 (hB T hT) hΨ.1 (hB T hT) hE
      (LocalisedStellar.ErasedEquivalent.refl T)).mpr (h.2 T hT)⟩⟩

/-- **The tests of the guarded behaviour are interface tests** (support; ledger S0.interface;
H8-14a, ll. 12 and 16), for a well-sorted family: the co-points by definition, and each `N_g` by
the negative-guard lemma (`testUniverse_guardTest`). -/
theorem testUniverse_of_guardedTests (hws : WellSortedFamily genSignature τ G)
    {T : RawConstellation signature} (hT : guardedTests τ o G T) :
    TestUniverse (Location.single o τ) T := by
  rcases hT with hT | ⟨g, hg, rfl⟩
  · exact hT.1
  · exact testUniverse_guardTest (hws g hg)

/-- **A member of the guarded behaviour is a member of the type** (support; ledger G1.rel; H8-14a,
l. 18: "inclusion of coPoints gives UniverseOne and erased-equivalent typed point via
typeMembers_holds"; H8-15a, l. 9: "restricting to coPoints gives caseType by polar Galois"): it
passes every co-point, and the co-points are the tests of the closed points
(`coPoints_iff_testsOf_basis`, the triple-polar identity). -/
theorem caseType_of_guardedBehaviour {Φ : RawConstellation signature}
    (hΦ : guardedBehaviour τ o G Φ) : caseType τ o Φ :=
  ⟨hΦ.1, fun T hT => hΦ.2 T (.inl ((coPoints_iff_testsOf_basis T).mpr hT))⟩

/-- **The biorthogonal of a set of closed points of `τ` lies in the type** (support; ledger G1.rel;
the review of #513, point 3: "first show admitted closed points are caseType members, hence their
biorthogonal lies in caseType, including the empty admitted set"): the closed points are members of
the type (`caseType_of_basisPoints`), so every test of the closed points of `τ` is a test of the
set, and a member of the set's biorthogonal passes it. With an empty set the tests are all the
interface tests, and the inclusion still holds. -/
theorem caseType_of_membersOf_testsOf_values {X : SortCtx genSignature → Term signature → Prop}
    (hX : ∀ Δ x, X Δ x → IsValue genSignature τ x) {Φ : RawConstellation signature}
    (hΦ : membersOf (Location.single o τ) (testsOf (Location.single o τ) (pointsOf o X)) Φ) :
    caseType τ o Φ :=
  ⟨hΦ.1, fun T hT => hΦ.2 T ⟨hT.1, by
    rintro _ ⟨Δ, v, hv, rfl⟩
    exact (caseType_of_basisPoints ⟨v, hX Δ v hv, rfl⟩).2 T hT⟩⟩

/-- **5a. The raw members, by erasure to typed points, proved** (generated; ledger G1.rel, given
S0.*; #58 record 7341973333, H8-14a, l. 18; record 7342327667, H8-15a, l. 9):
`guardedBehaviour_members_iff`.
- *The raw members.* (⇒) A member is a member of the type (`caseType_of_guardedBehaviour`), so in
  the universe and `~E` to a typed point (`typeMembers_holds`); the point is then a member
  (`membersOf_iff_of_erasedEquivalent`, the tests being typed, `testUniverse_of_guardedTests`), and
  its instances are admitted (`guardedPoints_members_iff`). (⇐) The same two steps, backwards.
- *The biorthogonal.* (⇒) By the first clause and `membersOf_testsOf_closedPoints_iff` at the
  typed point, transferred along `~E`. (⇐) A member of the biorthogonal is a member of the type
  (`caseType_of_membersOf_testsOf_values`), so `~E` to a typed point, which is in the biorthogonal
  too; its instances are admitted (`membersOf_testsOf_closedPoints_iff`), and the first clause
  applies. With no admitted value both sides are empty.
- *Existence.* A member is `~E` to a typed point, which has an instance (`exists_instanceSet_gen`,
  by the inhabitation of the generated sorts), and that instance is admitted; conversely an
  admitted value's closed point is a member (`guardedBehaviour_closedPoint_iff`).

`typeMembers_holds`, Theorem 2's corollary and `~E` use `Classical.choice`. -/
theorem guardedBehaviour_members_iff_holds : guardedBehaviour_members_iff := by
  intro τ o G hws
  have hX : ∀ (Δ : SortCtx genSignature) x, (fun (_ : SortCtx genSignature) v =>
      GuardAdmitted τ G v) Δ x → IsValue genSignature τ x := fun _ _ h => h.1
  have hmem : ∀ Φ, guardedBehaviour τ o G Φ ↔ UniverseOne (Location.single o τ) Φ ∧
      ∃ (Γ : SortCtx genSignature) (t : Term signature), InT genSignature Γ τ t ∧
        LocalisedStellar.ErasedEquivalent Φ (point o t) ∧
          ∀ v, InstanceSet genSignature Γ t v → GuardAdmitted τ G v := by
    intro Φ
    constructor
    · intro hΦ
      obtain ⟨hU, Γ, t, ht, hE⟩ := (typeMembers_holds τ o Φ).mp (caseType_of_guardedBehaviour hΦ)
      have hpt := (membersOf_iff_of_erasedEquivalent
        (fun T hT => (testUniverse_of_guardedTests hws hT).1.1) hU (universeOne_point ht) hE).mp hΦ
      exact ⟨hU, Γ, t, ht, hE, fun v hv => ⟨isValue_of_instanceSet ht hv,
        (guardedPoints_members_iff_holds τ o G hws Γ t ht).mp hpt v hv⟩⟩
    · rintro ⟨hU, Γ, t, ht, hE, hadm⟩
      exact (membersOf_iff_of_erasedEquivalent
        (fun T hT => (testUniverse_of_guardedTests hws hT).1.1) hU (universeOne_point ht) hE).mpr
        ((guardedPoints_members_iff_holds τ o G hws Γ t ht).mpr fun v hv => (hadm v hv).2)
  refine ⟨hmem, fun Φ => ⟨fun hΦ => ?_, fun hΦ => ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨hU, Γ, t, ht, hE, hadm⟩ := (hmem Φ).mp hΦ
    exact (membersOf_iff_of_erasedEquivalent (fun T hT => hT.1.1.1) hU (universeOne_point ht)
      hE).mpr ((membersOf_testsOf_closedPoints_iff hX ht).mpr fun v hv => ⟨Γ, hadm v hv⟩)
  · obtain ⟨hU, Γ, t, ht, hE⟩ :=
      (typeMembers_holds τ o Φ).mp (caseType_of_membersOf_testsOf_values hX hΦ)
    have hpt := (membersOf_iff_of_erasedEquivalent (fun T hT => hT.1.1.1) hU
      (universeOne_point ht) hE).mp hΦ
    exact (hmem Φ).mpr ⟨hU, Γ, t, ht, hE, fun v hv =>
      ((membersOf_testsOf_closedPoints_iff hX ht).mp hpt v hv).elim fun _ h => h⟩
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨-, Γ, t, -, -, hadm⟩ := (hmem Φ).mp hΦ
    obtain ⟨v, hv⟩ := exists_instanceSet_gen Γ t
    exact ⟨v, hadm v hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨point o v, (guardedBehaviour_closedPoint_iff hws hv.1).mpr hv.2⟩

/-- **5b. The classification up to `≃_c`, proved** (generated; ledger G1.rel, given S0.*; #58
record 7341973333, H8-14b, l. 28; record 7342327667, H8-15a, l. 11):
`guardedBehaviour_classification`.
- An admitted value's closed point is a member (`guardedBehaviour_closedPoint_iff`).
- A member is `~E` to a typed point whose instances are admitted (`guardedBehaviour_members_iff`);
  that point is a member with one instance `v`, admitted (`guardedPoints_closed`); so the member is
  `≃_c` to the point (`equivC_of_erasedEquivalent`), and the point to `[−o(v)]`, their instance
  sets being equal (`equivC_point_iff`). The member need not be `~E` to `[−o(v)]`.
- Two closed points are `≃_c` iff their values are equal (`equivC_point_iff`). -/
theorem guardedBehaviour_classification_holds : guardedBehaviour_classification := by
  intro P o G hws hcov
  refine ⟨fun v hv => (guardedBehaviour_closedPoint_iff hws hv.1).mpr hv.2, fun Φ hΦ => ?_,
    fun v v' hv hv' => ?_⟩
  · obtain ⟨hU, Γ, t, ht, hE, hadm⟩ :=
      ((guardedBehaviour_members_iff_holds P.sort o G hws).1 Φ).mp hΦ
    have hpt : guardedBehaviour P.sort o G (point o t) :=
      (guardedPoints_members_iff_holds P.sort o G hws Γ t ht).mpr fun u hu => (hadm u hu).2
    obtain ⟨v, hv, hiff⟩ := guardedPoints_closed_holds P o G hws hcov Γ t ht hpt
    refine ⟨v, hv, (equivC_of_erasedEquivalent hU.1 (typed_point ht) hE).trans ?_⟩
    exact (equivC_point_iff ht (isValue_iff_inT_none.mp hv.1)).mpr fun u =>
      (hiff u).trans (instanceSet_value_iff hv.1).symm
  · refine (equivC_point_iff (isValue_iff_inT_none.mp hv.1) (isValue_iff_inT_none.mp hv'.1)).trans
      ⟨fun h => ?_, fun h u => ?_⟩
    · exact (instanceSet_value_iff hv'.1).mp ((h v).mp ((instanceSet_value_iff hv.1).mpr rfl))
    · rw [h]

end RawMembers

end TranscendentalSyntax.MLL.CaseTyped
