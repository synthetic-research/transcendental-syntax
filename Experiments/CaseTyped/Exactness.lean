import Experiments.CaseTyped.PointBiorthogonals
import Experiments.CaseTyped.Ramsey

/-!
# R_c⁺: IF's exactness theorem (IC7)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is IC7 of the R_c⁺ Lean plan
(issuecomment-7284732686, §3, "Internal completeness": "IC7: IF's exactness theorem, over any sort
signature, with its Ramsey step"). It proves the target `exactness` of `CaseTyped.Targets`.

(Draft header; completed with the proofs.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Values at every sort, and the generic point -/

section Values

/-- **A value of each sort, chosen** (support; ledger S0.pres): with inhabited base sorts every sort
has a value (`sortInhabited_of_bases`), and one is picked by choice. A general signature gives no
way to name one: its base sorts and constructors are arbitrary types. -/
noncomputable def valueOf (hB : BasesInhabited S) (τ : CaseSort S.Base) : Term signature :=
  Classical.choose (sortInhabited_of_bases hB τ)

theorem isValue_valueOf (hB : BasesInhabited S) (τ : CaseSort S.Base) :
    IsValue S τ (valueOf hB τ) :=
  Classical.choose_spec (sortInhabited_of_bases hB τ)

/-- **A closed sorted substitution for any context** (support; ledger S0.pres): the chosen values at
the sorted variables. -/
noncomputable def valueSubst (hB : BasesInhabited S) (Γ : SortCtx S) : Nat → Term signature :=
  fun x => match Γ x with
    | some s => valueOf hB s
    | none => .var x

theorem closedSorted_valueSubst (hB : BasesInhabited S) (Γ : SortCtx S) :
    ClosedSorted S Γ (valueSubst hB Γ) := fun x s hx => by
  show IsValue S s (match Γ x with | some s => valueOf hB s | none => .var x)
  rw [hx]
  exact isValue_valueOf hB s

/-- **Every term has an instance** (support; ledger S0.pres), at inhabited bases: the chosen values
at the sorted variables. For a term of `T_τ` it is a value of `τ` (`isValue_of_instanceSet`). -/
theorem exists_instanceSet (hB : BasesInhabited S) (Γ : SortCtx S) (t : Term signature) :
    ∃ v, InstanceSet S Γ t v :=
  ⟨_, valueSubst hB Γ, closedSorted_valueSubst hB Γ, rfl⟩

/-- **The generic point's context** (support; ledger S0.sorts): the variable `0` at `τ`. -/
def genericCtx (τ : CaseSort S.Base) : SortCtx S := fun y => if y = 0 then some τ else none

/-- **The generic point is in `T_τ`** (support; ledger S0.sorts), at an inhabited sort. -/
theorem inT_genericPoint {τ : CaseSort S.Base} (h : SortInhabited S τ) :
    InT S (genericCtx τ) τ (.var 0) :=
  InTWith.var ⟨ite_eq_left rfl, h⟩

/-- **The generic point's instances are the values** (support; ledger S0.pres). -/
theorem instanceSet_genericPoint_iff {τ : CaseSort S.Base} (h : SortInhabited S τ)
    (v : Term signature) : InstanceSet S (genericCtx τ) (.var 0) v ↔ IsValue S τ v := by
  refine ⟨isValue_of_instanceSet (inT_genericPoint h), fun hv =>
    ⟨fun y => if y = 0 then v else .var y, fun y s hy => ?_, ite_eq_left rfl⟩⟩
  by_cases hy0 : y = 0
  · subst hy0
    have : s = τ := Option.some.inj (hy.symm.trans (ite_eq_left rfl))
    subst this
    show IsValue S s (if (0 : Nat) = 0 then v else .var 0)
    rw [ite_eq_left rfl]
    exact hv
  · have : genericCtx τ y = none := ite_eq_right hy0
    rw [this] at hy
    cases hy

/-- **Over inhabited bases, two terms of one sort unify iff they share a closed instance**
(support; ledger S0.pres), the general form of `unifiable_iff_exists_instanceSet`, through the
classical sort oracle. -/
theorem unifiable_iff_exists_instanceSet_of_bases (hB : BasesInhabited S) {Γ Γ' : SortCtx S}
    {τ : CaseSort S.Base} {t g : Term signature} (ht : InT S Γ τ t) (hg : InT S Γ' τ g) :
    LocalisedStellar.Unifiable t g ↔ ∃ v, InstanceSet S Γ t v ∧ InstanceSet S Γ' g v :=
  ⟨exists_instanceSet_of_unifiable (SortOracle.classical S) (sortInhabited_of_bases hB) ht hg,
    fun ⟨_, h, h'⟩ => unifiable_of_instanceSet_instanceSet h h'⟩

end Values

/-! ## (ii) ⇒ (i): Theorem 2 from realisable complements -/

section Formula

variable {τ : CaseSort S.Base}

open Classical in
/-- **Theorem 2's formula from realisable complements** (generated; ledger G3.exact, given S0.*;
IF report §1.3, l. 172, "(ii) ⇒ (i) is the proof for N"; VIF report §1.1, ll. 41–46): over any sort
signature with inhabited bases, if every `V_τ ∖ ⟦t⟧` is empty or realisable then
`theorem2Formula S τ o` holds. The proof is `biorthogonalFormula_holds`'s, with the generated types'
lemmas replaced by their general forms (`exists_instanceSet`,
`unifiable_iff_exists_instanceSet_of_bases`, `instanceSet_of_unifiable` with chosen values), and
its one step that is not general, the consumers of the closed values outside `⟦t⟧` listed by
`genValues`, replaced by (ii): the complement is not empty, since some `⟦x⟧` leaves `⟦t⟧`, so it is
`⟦G⟧` for a family `G`, whose consumers every point of `X` passes and `t` fails. -/
theorem theorem2Formula_of_complements (hB : BasesInhabited S) (o : StableSite)
    (hc : ∀ Γ t, InT S Γ τ t → ComplementEmptyOrRealisable S Γ τ t) : theorem2Formula S τ o := by
  intro X hX Γ t ht
  have hinh := sortInhabited_of_bases hB
  have hd := isValue_valueOf hB
  have hinT : ∀ {Γ' x}, X Γ' x → InT S Γ' τ x := fun h => hX _ _ h
  constructor
  · intro hmem
    -- Coverage: a value of `⟦t⟧` outside every `⟦x⟧` is caught by `[+o(v)] ⊎ []`.
    have hcov : ∀ v, InstanceSet S Γ t v → ∃ Γ' x, X Γ' x ∧ InstanceSet S Γ' x v := by
      intro v hv
      apply Classical.byContradiction
      intro hno
      have hval := isValue_of_instanceSet ht hv
      have hg : InT S (fun _ => none) τ v := isValue_iff_inT_none.mp hval
      let g : SortCtx S × Term signature := (fun _ => none, v)
      have hT₁ : testsOf (Location.single o τ) (pointsOf o X)
          ((familyConsumers o [g]).disjointUnion (blanks 1)) := by
        refine ⟨⟨(Fixtures.pairUniverseCore_consumerBlank (o := o) (g := g) hg hg).test,
          noInternalLinks_consumerBlank⟩, ?_⟩
        rintro _ ⟨Γ', x, hx, rfl⟩
        have hU := Fixtures.pairUniverseCore_consumerBlank (o := o) (g := g) (hinT hx) hg
        refine (pSh_iff_of_count hU ((shadowClassCount_of_testLists hU ?_
          Fixtures.testLists_consumerBlank).2 ⟨List.cons_ne_nil _ _, fun j q g' hg' hu => ?_⟩)).mpr
          rfl
        · rintro ⟨j, p, u, h⟩
          exact Bool.noConfusion (LocalisedStellar.siteRay_inj
            (Fixtures.rayRef_consumerBlank h).2.2).1
        · have hg'v : g' = v := (LocalisedStellar.siteRay_inj
            (Fixtures.rayRef_consumerBlank hg').2.2).2.2
          subst hg'v
          exact hno ⟨Γ', x, hx, instanceSet_of_unifiable hd (hinT hx) hval hu.symm⟩
      have hU := Fixtures.pairUniverseCore_consumerBlank (o := o) (g := g) ht hg
      have hc := (shadowClassCount_of_testLists hU (fun ⟨j, p, u, h⟩ => Bool.noConfusion
        (LocalisedStellar.siteRay_inj (Fixtures.rayRef_consumerBlank h).2.2).1)
        Fixtures.testLists_consumerBlank).1
        (.inr ⟨0, 0, v, guardAt_consumerBlank, (unifiable_of_instanceSet hv).symm⟩)
      exact absurd ((pSh_iff_of_count hU hc).mp (hmem.2 _ hT₁)) (by decide)
    refine ⟨?_, hcov⟩
    -- Containment: else the complement of `⟦t⟧`, realisable by (ii), makes a test `t` fails.
    apply Classical.byContradiction
    intro hno
    have hout : ∀ Γ' x, X Γ' x → ∃ u, InstanceSet S Γ' x u ∧ ¬ InstanceSet S Γ t u :=
      fun Γ' x hx => Classical.byContradiction fun h => hno ⟨Γ', x, hx, fun u hu =>
        Classical.byContradiction fun hu' => h ⟨u, hu, hu'⟩⟩
    -- `X` is not empty: a closed instance of `t` is covered.
    obtain ⟨v₀, hv₀t⟩ := exists_instanceSet hB Γ t
    obtain ⟨Γ₀, x₀, hx₀, -⟩ := hcov v₀ hv₀t
    obtain ⟨u₀, hu₀x, hu₀t⟩ := hout Γ₀ x₀ hx₀
    rcases hc Γ t ht with hall | ⟨G, hG, hws, hdisj, hGiff⟩
    · exact hu₀t (hall u₀ (isValue_of_instanceSet (hinT hx₀) hu₀x))
    · have hT₂ : testsOf (Location.single o τ) (pointsOf o X) (familyConsumers o G) := by
        refine ⟨⟨universeOne_familyConsumers hws, noInternalLinks_familyConsumers⟩, ?_⟩
        rintro _ ⟨Γ', x, hx, rfl⟩
        obtain ⟨u, hu, hut⟩ := hout Γ' x hx
        obtain ⟨-, g, hgG, hug⟩ := (hGiff u).mp ⟨isValue_of_instanceSet (hinT hx) hu, hut⟩
        exact psh_point_familyConsumers (hinT hx) hws hdisj hgG
          (unifiable_of_instanceSet_instanceSet hu hug)
      have hU := pairUniverseCore_familyConsumers (o := o) ht hws hdisj
      have hc' := (shadowClassCount_of_testLists hU noMinusRayAt_familyConsumers
        testLists_familyConsumers).2 ⟨fun h => hG (List.eq_nil_of_length_eq_zero
          (by have := congrArg List.length h; simpa using this)), fun j q g hg hu => ?_⟩
      · exact absurd ((pSh_iff_of_count hU hc').mp (hmem.2 _ hT₂)) (by decide)
      · obtain ⟨-, hj, he⟩ := rayRef_familyConsumers hg
        have hge : g = (G[j]'hj).2 := (LocalisedStellar.siteRay_inj he).2.2
        subst hge
        obtain ⟨w, hwt, hwg⟩ := (unifiable_iff_exists_instanceSet_of_bases hB ht
          (hws _ (List.getElem_mem hj))).mp hu
        exact ((hGiff w).mpr ⟨isValue_of_instanceSet ht hwt, _, List.getElem_mem hj, hwg⟩).2 hwt
  · rintro ⟨⟨Γ₁, x₁, hx₁, hsub⟩, hcov⟩
    refine ⟨universeOne_point ht, fun T hT => ?_⟩
    obtain ⟨hm, hU₁, cs, bl, hl⟩ := lists_of_testsOf_points hX hT hx₁
    have hver := fun {Δ : SortCtx S} {y : Term signature} (hy : InT S Δ τ y) =>
      pSh_point_iff_of_testLists hT.1 hm hU₁ hl hy
    have h₁ := (hver (hinT hx₁)).mp (hT.2 _ ⟨Γ₁, x₁, hx₁, rfl⟩)
    refine (hver ht).mpr ?_
    rcases h₁ with ⟨hc | ⟨j, q, g, hg, hu⟩, hbl⟩ | ⟨⟨hne, -⟩, hbl⟩
    · exact .inl ⟨.inl hc, hbl⟩
    · obtain ⟨-, Γg, hgT⟩ := siteRay_of_typed_single hT.1.1.1 hg
      obtain ⟨v, hv₁, hvg⟩ := (unifiable_iff_exists_instanceSet_of_bases hB (hinT hx₁) hgT).mp hu
      exact .inl ⟨.inr ⟨j, q, g, hg, unifiable_of_instanceSet_instanceSet (hsub v hv₁) hvg⟩, hbl⟩
    · refine .inr ⟨⟨hne, fun j q g hg hu => ?_⟩, hbl⟩
      obtain ⟨-, Γg, hgT⟩ := siteRay_of_typed_single hT.1.1.1 hg
      obtain ⟨v, hvt, hvg⟩ := (unifiable_iff_exists_instanceSet_of_bases hB ht hgT).mp hu
      obtain ⟨Γ', x, hx, hvx⟩ := hcov v hvt
      rcases (hver (hinT hx)).mp (hT.2 _ ⟨Γ', x, hx, rfl⟩) with ⟨-, h0⟩ | ⟨⟨-, hno'⟩, -⟩
      · omega
      · exact hno' j q g hg (unifiable_of_instanceSet_instanceSet hvx hvg)

/-! ## (i) ⇒ (ii): realisable complements from Theorem 2 -/

open Classical in
/-- **Realisable complements from Theorem 2's formula** (generated; ledger G3.exact, given S0.*; IF
report §1.3, ll. 173–174; VIF report §1.1, ll. 48–50): over any sort signature with inhabited
bases, if `theorem2Formula S τ o` holds then every `V_τ ∖ ⟦t⟧` is empty or realisable. IF's
construction: were the complement neither, take `X` = the closed points outside `⟦t⟧` and the
generic point. No `⟦x⟧` lies in `⟦t⟧`, so the formula excludes `t`; but `t` passes every test of
`X`. Such a test passes the generic point, so it has no blank star; every closed point outside
`⟦t⟧` passes it, so its guards cover the complement; and if no guard met `⟦t⟧`, its guards
(`exists_normalForm`) would realise the complement exactly. So a guard meets `⟦t⟧`, and `t`
passes. -/
theorem complements_of_theorem2Formula (hB : BasesInhabited S) (o : StableSite)
    (h2 : theorem2Formula S τ o) :
    ∀ Γ t, InT S Γ τ t → ComplementEmptyOrRealisable S Γ τ t := by
  intro Γ t ht
  have hinh := sortInhabited_of_bases hB
  have hd := isValue_valueOf hB
  apply Classical.byContradiction
  intro hne
  have hnreal : ¬ Realisable S τ fun v => IsValue S τ v ∧ ¬ InstanceSet S Γ t v :=
    fun h => hne (.inr h)
  obtain ⟨v₀, hv₀, hv₀t⟩ : ∃ v, IsValue S τ v ∧ ¬ InstanceSet S Γ t v :=
    Classical.byContradiction fun h => hne (.inl fun v hv =>
      Classical.byContradiction fun h' => h ⟨v, hv, h'⟩)
  -- `X`: the closed points outside `⟦t⟧`, and the generic point.
  let X : SortCtx S → Term signature → Prop := fun Δ x =>
    (Δ = (fun _ => none) ∧ IsValue S τ x ∧ ¬ InstanceSet S Γ t x) ∨
      (Δ = genericCtx τ ∧ x = .var 0)
  have hX : ∀ Δ x, X Δ x → InT S Δ τ x := by
    rintro Δ x (⟨rfl, hx, -⟩ | ⟨rfl, rfl⟩)
    · exact isValue_iff_inT_none.mp hx
    · exact inT_genericPoint (hinh τ)
  -- No `⟦x⟧` lies in `⟦t⟧`.
  have hrhs : ¬ ∃ Γ' x, X Γ' x ∧ ∀ v, InstanceSet S Γ' x v → InstanceSet S Γ t v := by
    rintro ⟨Γ', x, (⟨rfl, hx, hxt⟩ | ⟨rfl, rfl⟩), hsub⟩
    · exact hxt (hsub x ((instanceSet_value_iff hx).mpr rfl))
    · exact hv₀t (hsub v₀ ((instanceSet_genericPoint_iff (hinh τ) v₀).mpr hv₀))
  apply hrhs
  refine ((h2 X hX Γ t ht).mp ⟨universeOne_point ht, fun T hT => ?_⟩).1
  have hw : X (genericCtx τ) (.var 0) := .inr ⟨rfl, rfl⟩
  obtain ⟨hm, hU₁, cs, bl, hl⟩ := lists_of_testsOf_points hX hT hw
  have hver := fun {Δ : SortCtx S} {y : Term signature} (hy : InT S Δ τ y) =>
    pSh_point_iff_of_testLists hT.1 hm hU₁ hl hy
  -- The test has no blank star: the generic point unifies with every guard.
  have hbl : bl.length = 0 := by
    rcases (hver (hX _ _ hw)).mp (hT.2 _ ⟨_, .var 0, hw, rfl⟩) with ⟨-, h⟩ | ⟨⟨hcs, hno⟩, -⟩
    · exact h
    · exfalso
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil cs hcs
      obtain ⟨p, u, hu⟩ := (hl.consumers j).mp hj
      exact hno j p u hu ⟨fun _ => u, fun y => .var y, (Term.subst_var u).symm⟩
  refine (hver ht).mpr (.inl ⟨?_, hbl⟩)
  by_cases hcs : cs = []
  · exact .inl hcs
  · right
    apply Classical.byContradiction
    intro hnog
    apply hnreal
    obtain ⟨cs', bl', G, hl', hws, hdisj, -, hGe, hGu⟩ :=
      exists_normalForm hT.1.1 hm hU₁.h3c.splitsTest (guard_unique_of_universe hU₁)
    refine ⟨G, fun hG0 => ?_, hws, hdisj, fun v => ⟨fun ⟨hv, hvt⟩ => ⟨hv, ?_⟩,
      fun ⟨hv, g', hg'G, hvg'⟩ => ⟨hv, fun hvt => hnog ?_⟩⟩⟩
    · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil cs hcs
      have hj' := (hl'.consumers j).mpr ((hl.consumers j).mp hj)
      rw [hGe.mp hG0] at hj'
      cases hj'
    · have hxv : X (fun _ => none) v := .inl ⟨rfl, hv, hvt⟩
      rcases (hver (hX _ _ hxv)).mp (hT.2 _ ⟨_, v, hxv, rfl⟩) with ⟨hc', -⟩ | ⟨-, h1⟩
      · rcases hc' with h0 | ⟨j, q, g, hg, hu⟩
        · exact absurd h0 hcs
        · obtain ⟨g', hg'G, hug'⟩ := (hGu v).mpr ⟨j, q, g, hg, hu⟩
          exact ⟨g', hg'G, instanceSet_of_unifiable hd (hws _ hg'G) hv hug'⟩
      · omega
    · exact (hGu t).mp ⟨g', hg'G, unifiable_of_instanceSet_instanceSet hvt hvg'⟩

/-- **(i) ⟺ (ii) of IF's exactness theorem** (generated; ledger G3.exact, given S0.*; IF report
§1.3, ll. 168–174): over a sort signature with inhabited bases, Theorem 2's formula holds at `τ`
iff every complement `V_τ ∖ ⟦t⟧` is empty or realisable. A finite signature is not needed for this
half. -/
theorem theorem2Formula_iff_complements (hB : BasesInhabited S) (o : StableSite) :
    theorem2Formula S τ o ↔ ∀ Γ t, InT S Γ τ t → ComplementEmptyOrRealisable S Γ τ t :=
  ⟨complements_of_theorem2Formula hB o, theorem2Formula_of_complements hB o⟩

end Formula

end TranscendentalSyntax.MLL.CaseTyped
