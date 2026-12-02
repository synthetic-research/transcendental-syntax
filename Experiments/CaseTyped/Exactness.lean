import Experiments.CaseTyped.PointBiorthogonals
import Experiments.CaseTyped.Ramsey

/-!
# R_c⁺: IF's exactness theorem (IC7)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is IC7 of the R_c⁺ Lean plan
(issuecomment-7284732686, §3, "Internal completeness": "IC7: IF's exactness theorem, over any sort
signature, with its Ramsey step"). It proves the target `exactness` of `CaseTyped.Targets`.

**What it proves.**
- *IF's exactness theorem* (`exactness_holds`, the target `exactness`): over a sort signature with
  finitely many constructors (`FiniteCtors`) and every base sort inhabited (`BasesInhabited`), with
  Z2 built into `InT`, at every sort `τ` and site `o`, these are equivalent: (i) Theorem 2's formula
  `theorem2Formula S τ o`; (ii) for every `t ∈ T_τ`, `V_τ ∖ ⟦t⟧` is empty or realisable; (iii) no
  `t ∈ T_τ` repeats a variable of an infinite sort.
- *(i) ⟺ (ii)* (`theorem2Formula_iff_complements`), at inhabited bases, with no finiteness of the
  signature. (ii) ⇒ (i) (`theorem2Formula_of_complements`) is `biorthogonalFormula_holds`'s proof
  over any signature, its one step that is not general, the consumers of the closed values outside
  `⟦t⟧` listed by `genValues`, replaced by (ii); the proof reads (ii) at the tested term only, and
  is stated so (`theorem2Formula_at_of_complement`). (i) ⇒ (ii) (`complements_of_theorem2Formula`)
  is IF's construction: the closed points outside `⟦t⟧` and the generic point; a test of them has no
  blank star, its guards cover the complement, and unless one of them meets `⟦t⟧` they realise it.
- *(ii) ⇒ (iii), the Ramsey step* (`not_repeatsInfiniteVar_of_complements`): one occurrence of the
  repeated variable renamed (`ReplaceOne`, which keeps the sort) gives the plane `w(c, d)`, off
  `⟦t⟧` exactly off the diagonal; over `ramseyBound |G|` distinct values a monochromatic triangle of
  guards (`Ramsey.ramsey_triangle`) glues into a guard covering a diagonal point
  (`glue_matchings`). The proof reads (ii) at the tested term only, and is stated so
  (`not_repeatsInfiniteVar_at_of_complement`).
- *(iii) ⇒ (ii), linear complements* (`complements_of_not_repeatsInfiniteVar`): a term whose
  repeated variables have finite sorts is a finite union of linear patterns (`exists_lpats`); the
  complement of such a union is a finite list of pairwise disjoint linear patterns
  (`LPat.compList`, through `LPat.comp` and `LPat.meet`), whose nonempty ones have guards in `T_τ`
  with the right instances (`LPat.toGuard`), pairwise non-unifiable. The proof reads (iii) at the
  tested term only, and is stated so (`complement_at_of_not_repeatsInfiniteVar`, through
  `exists_lpats_at`, whose induction carries the hypothesis from a term to its substituted terms).
- *IC7's proofs at one term* (the review of #509, issuecomment-7342955052, item 6 (ii):
  "Generalize … pointwise complement helpers from this wave too"):
  `theorem2Formula_at_of_complement` and `complement_at_of_not_repeatsInfiniteVar` are the general
  forms, `theorem2Formula_of_complements` and `complements_of_not_repeatsInfiniteVar` their forms
  for every term of the sort, unchanged. At
  `N × N` the hypotheses fail for some terms but hold at a closed value. P3's first proof wave
  restated the first at one term in `CaseTyped.Naturals.ClosedPoints`, where its name is now the
  alias of this module's, and `complement_of_isValue` there is the second at a closed value. The
  third, the Ramsey step, is stated at one term too (`not_repeatsInfiniteVar_at_of_complement`,
  P3's second proof wave, for the regression that the reviews of #509 and #518 ask, item 4 of
  each), with `not_repeatsInfiniteVar_of_complements` its form for every term of the sort,
  unchanged: at `N × N` it shows that the complement of the diagonal `pair(x, x)` is not
  realisable (`CaseTyped.Naturals.ClosedPointsCalibration`).
- *General forms of the generated types' lemmas*: a value of every sort (`valueOf`,
  `exists_instanceSet`), the generic point (`instanceSet_genericPoint_iff`), and unification as a
  common closed instance at inhabited bases (`unifiable_iff_exists_instanceSet_of_bases`).

**Which lemmas of Theorem 2's proof at `genSignature` generalise, and which do not.** Stated for
any signature already, and reused: `pSh_point_iff_of_testLists`, `lists_of_testsOf_points`,
`isValue_of_instanceSet`, `instanceSet_value_iff`, `unifiable_of_instanceSet_instanceSet`,
`exists_instanceSet_of_unifiable` (with the classical sort oracle), `instanceSet_of_unifiable` (with
the chosen values), the families of consumers (`psh_point_familyConsumers`,
`pairUniverseCore_familyConsumers`, `testLists_familyConsumers`), and the consumer beside a blank
star. Bound to the generated types, and replaced: `genValues` with `mem_genValues_iff` and
`genValues_nodup` (an infinite sort has no list of values; (ii) takes their place, as the review of
#487 foresaw), `unifiable_iff_exists_instanceSet` (by
`unifiable_iff_exists_instanceSet_of_bases`), and `exists_value_of_inT`, `genValue` and
`sortInhabited_gen` (by `exists_instanceSet`, `valueOf` and `sortInhabited_of_bases`).

**Source contract.** The IF and VIF reports, as read in the Gate 0 notes
(reports/IF-final-report.md, reports/VIF-final-report.md; evidence branch
`research/c3-judgment-evidence` at 934b2761), and the records 7238256438 (IF) and 7238905935 (VIF):
- the theorem: IF report §1.3, ll. 168–171, "(ii) for every t, V_τ ∖ ⟦t⟧ is empty or realisable";
  VIF report l. 13 (item 1, confirmed) and l. 17 (item 5: §0's "every V ∖ ⟦t⟧ is realisable" is
  refuted as worded, "§1.3's 'empty or realisable' is right");
- (ii) ⇒ (i): IF l. 176; VIF §1.1, ll. 52–56. (i) ⇒ (ii): IF l. 177; VIF ll. 58–60;
- (iii) ⇒ (ii): IF ll. 178–181; VIF ll. 62–68 (item 3, l. 15);
- (ii) ⇒ (iii), by Ramsey: IF ll. 182–188; VIF ll. 73–82 (item 2, l. 14: "Disjointness is not
  needed");
- realisable sets: IF report §1 ("A set is realisable if it is ⟦G⟧ for some finite such G") and
  the `Realisable` of `CaseTyped.Patterns`, with its nonempty family (VIF l. 17).

**Choices made here, where the sources leave them open.**
- *No most general unifier in the Ramsey step.* IF meets each covering piece with the plane by an
  mgu, reducing it to a pair term (IF l. 185). Here the piece is matched against the plane's points
  directly: three matchings at the corners of a monochromatic triangle give a fourth, by one
  function of the three (`mixFourth`), so a variable shared between positions gets one value. The
  same three corners are IF's `(i₀, h)`, `(i₀, j₀)` and `(h, j₀)`.
- *Ramsey for triangles, finite* (`CaseTyped.Ramsey`, its choice): three members of the
  homogeneous set are all the gluing uses.
- *Linear patterns are a datatype* (`LPat`), with anonymous variables and an empty pattern, so that
  a meet is a pattern; their guards name the variables apart by tuple renamings (`ctxTuple`,
  `renTuple`: the variable `y` of the `i`-th of `n` arguments becomes `n·y + i`).
- *Repeated variables are expanded one at a time*, each of finite sort by (iii), by induction on the
  number of variable occurrences (`exists_lpats`); a variable that occurs once stays anonymous.
- *A sort's other constructors* come from a duplicate-free list of all constructors
  (`exists_nodup_mem`), the data of `FiniteCtors`, and are told apart classically
  (`LPat.otherCtor`).

**What is not claimed.**
- Anything at a signature with an uninhabited base sort: the target asks `BasesInhabited`, and the
  empty-sort convention stays open until P2 (`ClosedSorted` and `InstanceSet` are unchanged).
- The classification of particular sorts (IF report l. 190: exact at N, N + N, 1 + N, 2 × N, lists
  over 2 and the finite sorts; not at N × N, lists over N or trees): those sorts are signatures
  still to be instantiated (P3). Only the criterion is proved.
- Ramsey's theorem for infinite sets, and the plane's mgu.
- Theorem 2's formula at other locations than the type's own site `{o : τ}`, where the target
  states it.

**Choice.** `Classical.choice` is used: for a value of each sort (`valueOf`), the classical sort
oracle (in `unifiable_iff_exists_instanceSet_of_bases`), Lemma B's normal form
(`exists_normalForm`), equality of terms (`mixFourth`), the constructor test (`LPat.otherCtor`),
void-freeness (`LPat.voidFreeB`), an infinite sort's fresh values (`exists_injective_values`), and
case splits on undecided properties. The declarations that depend on it: `valueOf`,
`isValue_valueOf`, `valueSubst`, `closedSorted_valueSubst`, `exists_instanceSet`,
`unifiable_iff_exists_instanceSet_of_bases`, `theorem2Formula_at_of_complement`,
`theorem2Formula_of_complements`, `complements_of_theorem2Formula`,
`theorem2Formula_iff_complements`, `mixFourth`,
`mixFourth_left`, `mixFourth_right`, `mixFourth_coh`, `subst_mixFourth`, `glue_matchings`,
`exists_injective_values`, `not_repeatsInfiniteVar_at_of_complement`,
`not_repeatsInfiniteVar_of_complements`, `LPat.meet`,
`LPat.meet_base_self`, `LPat.meet_base_ne`, `LPat.sem_meet`, `LPat.hasSort_meet`,
`LPat.sem_tupleComp`, `LPat.otherCtor`, `LPat.otherCtor_iff`, `LPat.comp`, `LPat.hasSort_comp`,
`LPat.sem_comp`, `LPat.disj_of_mem_comp`, `LPat.disj_comp`, `LPat.compList`,
`LPat.hasSort_compList`, `LPat.sem_compList`, `LPat.disj_compList`,
`LPat.not_sem_of_not_voidFree`, `LPat.voidFreeB`, `LPat.voidFreeB_iff`, `exists_lpat_of_linear`,
`varOccurrences_subst_closed`, `exists_lpats_at`, `exists_lpats`, `exists_nodup_mem`,
`complement_at_of_not_repeatsInfiniteVar`, `complements_of_not_repeatsInfiniteVar` and
`exactness_holds`. The rest, the plane (`ReplaceOne`
and its lemmas), the guards of patterns (`LPat.toGuard`, `LPat.inT_toGuard`,
`LPat.instanceSet_toGuard_iff`), the values by their head and the linearity lemmas, use none.

**Ledger** (plan §4). Scope: base. Generated here: `theorem2Formula_at_of_complement`,
`theorem2Formula_of_complements`, `complements_of_theorem2Formula`,
`theorem2Formula_iff_complements`, `not_repeatsInfiniteVar_at_of_complement`,
`not_repeatsInfiniteVar_of_complements`, `complement_at_of_not_repeatsInfiniteVar`,
`complements_of_not_repeatsInfiniteVar` and `exactness_holds` (G3.exact, given S0.*; IF
7238256438, VIF 7238905935). Support: values and
instances (S0.pres, S0.sorts), the injectivity of the encoded constructors (L.encoding), and the
gluing, the plane, the linear patterns and their guards, `exists_lpats_at` among them (G3.exact).
Supplied here: nothing.

**Imports.** `CaseTyped.PointBiorthogonals`, for Theorem 2's lemmas (the verdicts of a point against
a test of points, the lists of such a test, the consumer beside a blank star, `pairTerm_inj`,
`eq_unitTerm_of_isValue_one`), and through it `CaseTyped.CoPoints` (the families of consumers,
`instanceSet_of_unifiable`), `CaseTyped.ConsumerTests` (Lemma B's normal form and count),
`CaseTyped.Grounding` (sort oracles, and `InTWith.subst`, moved there from
`CaseTyped.RelationalInvariance` in the layering follow-up after D4) and
`CaseTyped.RelationalInvariance` (`eq_of_subst_eq_of_hasVar`); and `CaseTyped.Ramsey`, for Ramsey's
theorem for triangles. It needs
nothing of `CaseTyped.InternalCompleteness`, so it imports `CaseTyped.PointBiorthogonals` instead,
as the brief allows.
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
/-- **Theorem 2's formula at one term, from its complement** (generated; ledger G3.exact, given
S0.*; IF report §1.3, l. 176, "(ii) ⇒ (i) is the proof for N"; VIF report §1.1, ll. 52–56): over
any sort signature with inhabited bases, for a set `X` of points of `τ` and a term `t ∈ T_τ` whose
complement `V_τ ∖ ⟦t⟧` is empty or realisable, `[−o(t)]` is a member of `X^⊥⊥` iff `⟦t⟧` contains
some `⟦x⟧`, `x ∈ X`, and lies in their union: Theorem 2's formula at `t`. The proof is
`biorthogonalFormula_holds`'s, with the generated types' lemmas replaced by their general forms
(`exists_instanceSet`, `unifiable_iff_exists_instanceSet_of_bases`, `instanceSet_of_unifiable` with
chosen values), and its one step that is not general, the consumers of the closed values outside
`⟦t⟧` listed by `genValues`, replaced by (ii) at `t`: the complement is not empty, since some `⟦x⟧`
leaves `⟦t⟧`, so it is `⟦G⟧` for a family `G`, whose consumers every point of `X` passes and `t`
fails. It reads (ii) at the tested term only; `theorem2Formula_of_complements` is its form for every
term of the sort. Moved here, as the signature generalisation asks (the review of #509, item 6
(ii)), from `CaseTyped.Naturals.ClosedPoints`, where its name is now its alias. -/
theorem theorem2Formula_at_of_complement (hB : BasesInhabited S) (o : StableSite)
    (X : SortCtx S → Term signature → Prop) (hX : ∀ Γ x, X Γ x → InT S Γ τ x)
    {Γ : SortCtx S} {t : Term signature} (ht : InT S Γ τ t)
    (hc : ComplementEmptyOrRealisable S Γ τ t) :
    membersOf (Location.single o τ) (testsOf (Location.single o τ) (pointsOf o X)) (point o t) ↔
      (∃ Γ' x, X Γ' x ∧ ∀ v, InstanceSet S Γ' x v → InstanceSet S Γ t v) ∧
        ∀ v, InstanceSet S Γ t v → ∃ Γ' x, X Γ' x ∧ InstanceSet S Γ' x v := by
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
    rcases hc with hall | ⟨G, hG, hws, hdisj, hGiff⟩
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

/-- **Theorem 2's formula from realisable complements** (generated; ledger G3.exact, given S0.*;
IF report §1.3, l. 176, "(ii) ⇒ (i) is the proof for N"; VIF report §1.1, ll. 52–56): over any sort
signature with inhabited bases, if every `V_τ ∖ ⟦t⟧` is empty or realisable then
`theorem2Formula S τ o` holds: `theorem2Formula_at_of_complement` at each term, which reads (ii)
at that term only. -/
theorem theorem2Formula_of_complements (hB : BasesInhabited S) (o : StableSite)
    (hc : ∀ Γ t, InT S Γ τ t → ComplementEmptyOrRealisable S Γ τ t) : theorem2Formula S τ o :=
  fun X hX _ _ ht => theorem2Formula_at_of_complement hB o X hX ht (hc _ _ ht)

/-! ## (i) ⇒ (ii): realisable complements from Theorem 2 -/

open Classical in
/-- **Realisable complements from Theorem 2's formula** (generated; ledger G3.exact, given S0.*; IF
report §1.3, l. 177; VIF report §1.1, ll. 58–60): over any sort signature with inhabited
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
§1.3, ll. 168–177): over a sort signature with inhabited bases, Theorem 2's formula holds at `τ`
iff every complement `V_τ ∖ ⟦t⟧` is empty or realisable. A finite signature is not needed for this
half. -/
theorem theorem2Formula_iff_complements (hB : BasesInhabited S) (o : StableSite) :
    theorem2Formula S τ o ↔ ∀ Γ t, InT S Γ τ t → ComplementEmptyOrRealisable S Γ τ t :=
  ⟨complements_of_theorem2Formula hB o, theorem2Formula_of_complements hB o⟩

end Formula

/-! ## Three matchings glue into a fourth (IF's Ramsey step, its gluing)

IF report §1.3, ll. 186–188, and VIF report §1.1, ll. 77–80: on a homogeneous set, "the two
matchings glue to a θ with (a₁θ, a₂θ) = (c_h, c_h)". Here without the plane's most general
unifier: `s` is a term with two marked variables `x` and `x'`, `s[a, b]` puts `a` at `x` and `b` at
`x'`, and a term `g` that matches `s[c₀, c₁]`, `s[c₀, c₂]` and `s[c₁, c₂]`, with `c₀ ≠ c₁ ≠ c₂`,
matches `s[c₁, c₁]`. The matching is `z ↦ mixFourth (θ₀ z) (θ₁ z) (θ₂ z)`, one function of the three
given matchings, so a variable shared between positions of `g` gets one value. -/

section Gluing

/-- **The argument at a position, of any term** (support; ledger G3.exact): `argAt` at an
application, a variable otherwise. -/
def childAt : Term signature → Nat → Term signature
  | .var _, _ => .var 0
  | .app h args, i => argAt h args i

theorem childAt_app {h : Head signature} {args : Fin h.arity → Term signature} (i : Fin h.arity) :
    childAt (.app h args) i.val = args i :=
  dite_eq_left i.isLt

/-- **The arguments of two applications of one head that are equal** (support; ledger G3.exact). -/
theorem app_args_eq {h : Head signature} {f g : Fin h.arity → Term signature}
    (e : Term.app h f = Term.app h g) : f = g := by
  cases e
  rfl

open Classical in
/-- **The fourth corner from three** (support; ledger G3.exact): `b`'s value if the first two
agree, the first if the last two agree, and otherwise the same head with the corners of the
arguments. On the corners of a square `s[c₀, c₁]`, `s[c₀, c₂]`, `s[c₁, c₂]` it gives `s[c₁, c₁]`
(`mixFourth_coh`). Equality of terms is decided classically. -/
noncomputable def mixFourth : Term signature → Term signature → Term signature → Term signature
  | .var y, b, c => if Term.var y = b then c else .var y
  | .app h args, b, c =>
      if Term.app h args = b then c else if b = c then .app h args
      else .app h fun i => mixFourth (args i) (childAt b i.val) (childAt c i.val)

theorem mixFourth_left (u v : Term signature) : mixFourth u u v = v := by
  cases u <;> (unfold mixFourth; exact ite_eq_left rfl)

theorem mixFourth_right (u v : Term signature) : mixFourth u v v = u := by
  cases u with
  | var y =>
      unfold mixFourth
      by_cases e : Term.var y = v
      · rw [ite_eq_left e]
        exact e.symm
      · exact ite_eq_right e
  | app h args =>
      unfold mixFourth
      by_cases e : Term.app h args = v
      · rw [ite_eq_left e]
        exact e.symm
      · rw [ite_eq_right e, ite_eq_left rfl]

/-- **`x ↦ a`, `x' ↦ b`, and `ρ` elsewhere** (support; ledger G3.exact): `s[a, b]` is
`Term.subst (twoSubst x x' ρ a b) s`. -/
def twoSubst (x x' : Nat) (ρ : Nat → Term signature) (a b : Term signature) :
    Nat → Term signature :=
  fun y => if y = x then a else if y = x' then b else ρ y

variable {x x' : Nat} {ρ : Nat → Term signature}

/-- **If `s[a, b] = s[a, b']` for `b ≠ b'`, then `s` does not depend on its second hole**
(support; ledger G3.exact). -/
theorem subst_twoSubst_right {a b b' : Term signature} (hb : b ≠ b') (a'' : Term signature)
    (s : Term signature) :
    Term.subst (twoSubst x x' ρ a b) s = Term.subst (twoSubst x x' ρ a b') s →
      Term.subst (twoSubst x x' ρ a'' b) s = Term.subst (twoSubst x x' ρ a'' b') s := by
  induction s with
  | var y =>
      intro h
      change twoSubst x x' ρ a b y = twoSubst x x' ρ a b' y at h
      show twoSubst x x' ρ a'' b y = twoSubst x x' ρ a'' b' y
      unfold twoSubst at h ⊢
      by_cases hy : y = x
      · rw [ite_eq_left hy, ite_eq_left hy]
      · rw [ite_eq_right hy, ite_eq_right hy] at h ⊢
        by_cases hy' : y = x'
        · rw [ite_eq_left hy', ite_eq_left hy'] at h
          exact absurd h hb
        · rw [ite_eq_right hy', ite_eq_right hy']
  | app f args ih =>
      intro h
      change Term.app f (fun i => Term.subst _ (args i)) =
        Term.app f (fun i => Term.subst _ (args i)) at h
      show Term.app f (fun i => Term.subst _ (args i)) = Term.app f (fun i => Term.subst _ (args i))
      exact congrArg (Term.app f) (funext fun i => ih i (congrFun (app_args_eq h) i))

/-- **If `s[a, b] = s[a', b]` for `a ≠ a'`, then `s` does not depend on its first hole** (support;
ledger G3.exact). -/
theorem subst_twoSubst_left {a a' b : Term signature} (ha : a ≠ a') (b'' : Term signature)
    (s : Term signature) :
    Term.subst (twoSubst x x' ρ a b) s = Term.subst (twoSubst x x' ρ a' b) s →
      Term.subst (twoSubst x x' ρ a b'') s = Term.subst (twoSubst x x' ρ a' b'') s := by
  induction s with
  | var y =>
      intro h
      change twoSubst x x' ρ a b y = twoSubst x x' ρ a' b y at h
      show twoSubst x x' ρ a b'' y = twoSubst x x' ρ a' b'' y
      unfold twoSubst at h ⊢
      by_cases hy : y = x
      · rw [ite_eq_left hy, ite_eq_left hy] at h
        exact absurd h ha
      · rw [ite_eq_right hy, ite_eq_right hy]
  | app f args ih =>
      intro h
      change Term.app f (fun i => Term.subst _ (args i)) =
        Term.app f (fun i => Term.subst _ (args i)) at h
      show Term.app f (fun i => Term.subst _ (args i)) = Term.app f (fun i => Term.subst _ (args i))
      exact congrArg (Term.app f) (funext fun i => ih i (congrFun (app_args_eq h) i))

/-- **Four terms in the position of the corners of a square** (support; ledger G3.exact): the first
two equal and the last two equal (a position that reads the first hole only), the middle two equal
and the outer two equal (the second hole only), or the corners `s[c₀, c₁]`, `s[c₀, c₂]`,
`s[c₁, c₂]`, `s[c₁, c₁]` of a subterm `s`. -/
def SquareCorners (x x' : Nat) (ρ : Nat → Term signature) (c₀ c₁ c₂ : Term signature)
    (U₀ U₁ U₂ U₃ : Term signature) : Prop :=
  (U₀ = U₁ ∧ U₂ = U₃) ∨ (U₁ = U₂ ∧ U₀ = U₃) ∨
    ∃ s, U₀ = Term.subst (twoSubst x x' ρ c₀ c₁) s ∧ U₁ = Term.subst (twoSubst x x' ρ c₀ c₂) s ∧
      U₂ = Term.subst (twoSubst x x' ρ c₁ c₂) s ∧ U₃ = Term.subst (twoSubst x x' ρ c₁ c₁) s

variable {c₀ c₁ c₂ : Term signature}

/-- **The corners of a square at a variable** (support; ledger G3.exact): a position that reads the
first hole, the second, or neither. -/
theorem squareCorners_var (y : Nat) :
    (twoSubst x x' ρ c₀ c₁ y = twoSubst x x' ρ c₀ c₂ y ∧
        twoSubst x x' ρ c₁ c₂ y = twoSubst x x' ρ c₁ c₁ y) ∨
      (twoSubst x x' ρ c₀ c₂ y = twoSubst x x' ρ c₁ c₂ y ∧
        twoSubst x x' ρ c₀ c₁ y = twoSubst x x' ρ c₁ c₁ y) := by
  by_cases hy : y = x
  · have e : ∀ a b, twoSubst x x' ρ a b y = a := fun a b => ite_eq_left hy
    exact .inl ⟨(e _ _).trans (e _ _).symm, (e _ _).trans (e _ _).symm⟩
  · by_cases hy' : y = x'
    · have e : ∀ a b, twoSubst x x' ρ a b y = b := fun a b =>
        (ite_eq_right hy).trans (ite_eq_left hy')
      exact .inr ⟨(e _ _).trans (e _ _).symm, (e _ _).trans (e _ _).symm⟩
    · have e : ∀ a b, twoSubst x x' ρ a b y = ρ y := fun a b =>
        (ite_eq_right hy).trans (ite_eq_right hy')
      exact .inl ⟨(e _ _).trans (e _ _).symm, (e _ _).trans (e _ _).symm⟩

/-- **`mixFourth` gives the fourth corner of a square** (support; ledger G3.exact), for
`c₀ ≠ c₁` and `c₁ ≠ c₂`. -/
theorem mixFourth_coh (h01 : c₀ ≠ c₁) (h12 : c₁ ≠ c₂) {U₀ U₁ U₂ U₃ : Term signature}
    (hC : SquareCorners x x' ρ c₀ c₁ c₂ U₀ U₁ U₂ U₃) : mixFourth U₀ U₁ U₂ = U₃ := by
  rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨s, rfl, rfl, rfl, rfl⟩
  · exact mixFourth_left _ _
  · exact mixFourth_right _ _
  · induction s with
    | var y =>
        rcases squareCorners_var (x := x) (x' := x') (ρ := ρ) (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) y
          with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · show mixFourth (twoSubst x x' ρ c₀ c₁ y) (twoSubst x x' ρ c₀ c₂ y)
            (twoSubst x x' ρ c₁ c₂ y) = twoSubst x x' ρ c₁ c₁ y
          rw [e₁, mixFourth_left, e₂]
        · show mixFourth (twoSubst x x' ρ c₀ c₁ y) (twoSubst x x' ρ c₀ c₂ y)
            (twoSubst x x' ρ c₁ c₂ y) = twoSubst x x' ρ c₁ c₁ y
          rw [e₁, mixFourth_right, e₂]
    | app f args ih =>
        show mixFourth (Term.app f fun i => Term.subst (twoSubst x x' ρ c₀ c₁) (args i))
          (Term.app f fun i => Term.subst (twoSubst x x' ρ c₀ c₂) (args i))
          (Term.app f fun i => Term.subst (twoSubst x x' ρ c₁ c₂) (args i)) =
            Term.app f fun i => Term.subst (twoSubst x x' ρ c₁ c₁) (args i)
        unfold mixFourth
        by_cases e01 : (Term.app f fun i => Term.subst (twoSubst x x' ρ c₀ c₁) (args i)) =
            Term.app f fun i => Term.subst (twoSubst x x' ρ c₀ c₂) (args i)
        · rw [ite_eq_left e01]
          exact (subst_twoSubst_right h12 c₁ (.app f args) e01).symm
        · rw [ite_eq_right e01]
          by_cases e12 : (Term.app f fun i => Term.subst (twoSubst x x' ρ c₀ c₂) (args i)) =
              Term.app f fun i => Term.subst (twoSubst x x' ρ c₁ c₂) (args i)
          · rw [ite_eq_left e12]
            exact subst_twoSubst_left h01 c₁ (.app f args) e12
          · rw [ite_eq_right e12]
            exact congrArg (Term.app f) (funext fun i => by
              rw [childAt_app, childAt_app]
              exact ih i)

/-- **The corners of a square, argument by argument** (support; ledger G3.exact). -/
theorem squareCorners_args {f : Head signature} {a₀ a₁ a₂ : Fin f.arity → Term signature}
    {U₃ : Term signature}
    (hC : SquareCorners x x' ρ c₀ c₁ c₂ (.app f a₀) (.app f a₁) (.app f a₂) U₃) :
    ∃ a₃ : Fin f.arity → Term signature, U₃ = .app f a₃ ∧
      ∀ i, SquareCorners x x' ρ c₀ c₁ c₂ (a₀ i) (a₁ i) (a₂ i) (a₃ i) := by
  rcases hC with ⟨e01, e23⟩ | ⟨e12, e03⟩ | ⟨s, h0, h1, h2, h3⟩
  · cases app_args_eq e01
    exact ⟨a₂, e23.symm, fun i => .inl ⟨rfl, rfl⟩⟩
  · cases app_args_eq e12
    exact ⟨a₀, e03.symm, fun i => .inr (.inl ⟨rfl, rfl⟩)⟩
  · cases s with
    | var y =>
        rcases squareCorners_var (x := x) (x' := x') (ρ := ρ) (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) y
          with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · have e01 : Term.app f a₀ = Term.app f a₁ := h0.trans (e₁.trans h1.symm)
          cases app_args_eq e01
          exact ⟨a₂, h3.trans (e₂.symm.trans h2.symm), fun i => .inl ⟨rfl, rfl⟩⟩
        · have e12 : Term.app f a₁ = Term.app f a₂ := h1.trans (e₁.trans h2.symm)
          cases app_args_eq e12
          exact ⟨a₀, h3.trans (e₂.symm.trans h0.symm), fun i => .inr (.inl ⟨rfl, rfl⟩)⟩
    | app g args =>
        injection h0 with hfg ha₀
        subst hfg
        cases eq_of_heq ha₀
        cases app_args_eq h1
        cases app_args_eq h2
        exact ⟨fun i => Term.subst (twoSubst x x' ρ c₁ c₁) (args i), h3,
          fun i => .inr (.inr ⟨args i, rfl, rfl, rfl, rfl⟩)⟩

/-- **The fourth matching** (support; ledger G3.exact): if `θ₀`, `θ₁`, `θ₂` match `g` with three
corners of a square, `z ↦ mixFourth (θ₀ z) (θ₁ z) (θ₂ z)` matches it with the fourth. -/
theorem subst_mixFourth (h01 : c₀ ≠ c₁) (h12 : c₁ ≠ c₂) (g : Term signature) :
    ∀ {θ₀ θ₁ θ₂ : Nat → Term signature} {U₀ U₁ U₂ U₃ : Term signature},
      SquareCorners x x' ρ c₀ c₁ c₂ U₀ U₁ U₂ U₃ → Term.subst θ₀ g = U₀ →
        Term.subst θ₁ g = U₁ → Term.subst θ₂ g = U₂ →
          Term.subst (fun z => mixFourth (θ₀ z) (θ₁ z) (θ₂ z)) g = U₃ := by
  induction g with
  | var z =>
      intro θ₀ θ₁ θ₂ U₀ U₁ U₂ U₃ hC h0 h1 h2
      subst h0 h1 h2
      exact mixFourth_coh h01 h12 hC
  | app f gs ih =>
      intro θ₀ θ₁ θ₂ U₀ U₁ U₂ U₃ hC h0 h1 h2
      subst h0 h1 h2
      obtain ⟨a₃, rfl, ha⟩ := squareCorners_args (f := f) (a₀ := fun i => Term.subst θ₀ (gs i))
        (a₁ := fun i => Term.subst θ₁ (gs i)) (a₂ := fun i => Term.subst θ₂ (gs i)) hC
      exact congrArg (Term.app f) (funext fun i => ih i (ha i) rfl rfl rfl)

/-- **Three matchings glue into a fourth** (support; ledger G3.exact; IF report §1.3, ll. 187–188;
VIF report §1.1, ll. 77–80): if `g` matches `s[c₀, c₁]`, `s[c₀, c₂]` and `s[c₁, c₂]`, with
`c₀ ≠ c₁` and `c₁ ≠ c₂`, it matches `s[c₁, c₁]`. -/
theorem glue_matchings (h01 : c₀ ≠ c₁) (h12 : c₁ ≠ c₂) {g s : Term signature}
    (h₀ : ∃ θ, Term.subst θ g = Term.subst (twoSubst x x' ρ c₀ c₁) s)
    (h₁ : ∃ θ, Term.subst θ g = Term.subst (twoSubst x x' ρ c₀ c₂) s)
    (h₂ : ∃ θ, Term.subst θ g = Term.subst (twoSubst x x' ρ c₁ c₂) s) :
    ∃ θ, Term.subst θ g = Term.subst (twoSubst x x' ρ c₁ c₁) s := by
  obtain ⟨θ₀, e₀⟩ := h₀
  obtain ⟨θ₁, e₁⟩ := h₁
  obtain ⟨θ₂, e₂⟩ := h₂
  exact ⟨_, subst_mixFourth h01 h12 g (.inr (.inr ⟨s, rfl, rfl, rfl, rfl⟩)) e₀ e₁ e₂⟩

end Gluing

/-! ## One occurrence renamed: the plane of IF's Ramsey step

IF report §1.3, l. 184: "Ground t's other variables, and rename the occurrence at p₂ to x′. The
instances w(c, d) with c ≠ d avoid ⟦t⟧, and the w(c, c) lie in it." Here `ReplaceOne x x' t s`
says that `s` is `t` with one occurrence of `x` renamed `x'`; a repeated `x` leaves `s` with
another occurrence of `x` (`exists_replaceOne_hasVar`). -/

section Plane

/-- **`s` is `t` with one occurrence of `x` renamed `x'`** (support; ledger G3.exact; IF report
§1.3, l. 184). -/
inductive ReplaceOne (x x' : Nat) : Term signature → Term signature → Prop
  /-- The occurrence itself. -/
  | here : ReplaceOne x x' (.var x) (.var x')
  /-- Below the `i`-th argument, the others kept. -/
  | arg {h : Head signature} {args args' : Fin h.arity → Term signature} (i : Fin h.arity) :
      ReplaceOne x x' (args i) (args' i) → (∀ j, j ≠ i → args' j = args j) →
      ReplaceOne x x' (.app h args) (.app h args')

variable {x x' : Nat}

/-- **Equal images at `x` and `x'` undo the renaming** (support; ledger G3.exact). -/
theorem ReplaceOne.subst_eq {t s : Term signature} (hr : ReplaceOne x x' t s)
    {σ : Nat → Term signature} (hσ : σ x = σ x') : Term.subst σ s = Term.subst σ t := by
  induction hr with
  | here => exact hσ.symm
  | @arg h args args' i _ hrest ih =>
      show Term.app h (fun j => Term.subst σ (args' j)) =
        Term.app h (fun j => Term.subst σ (args j))
      refine congrArg (Term.app h) (funext fun j => ?_)
      by_cases hj : j = i
      · subst hj
        exact ih
      · rw [hrest j hj]

/-- **A matching of `t` with an instance of `s` sends `x` to the image of `x'`** (support; ledger
G3.exact): at the renamed occurrence. -/
theorem ReplaceOne.eq_renamed {t s : Term signature} (hr : ReplaceOne x x' t s) :
    ∀ {θ σ : Nat → Term signature}, Term.subst θ t = Term.subst σ s → θ x = σ x' := by
  induction hr with
  | here => exact fun h => h
  | @arg hd args args' i _ _ ih =>
      intro θ σ h
      have h' : Term.app hd (fun j => Term.subst θ (args j)) =
          Term.app hd (fun j => Term.subst σ (args' j)) := h
      exact ih (congrFun (app_args_eq h') i)

/-- **A matching of `t` with an instance of `s` sends `x` to the image of `x`** (support; ledger
G3.exact): at an occurrence of `x` that `s` keeps. -/
theorem ReplaceOne.eq_kept {t s : Term signature} (hr : ReplaceOne x x' t s) (hxx : x ≠ x') :
    s.HasVar x → ∀ {θ σ : Nat → Term signature}, Term.subst θ t = Term.subst σ s → θ x = σ x := by
  induction hr with
  | here => exact fun hxs => absurd hxs.symm hxx
  | @arg hd args args' i _ hrest ih =>
      intro hxs θ σ h
      have h' : Term.app hd (fun j => Term.subst θ (args j)) =
          Term.app hd (fun j => Term.subst σ (args' j)) := h
      obtain ⟨j, hj⟩ := hxs
      by_cases hji : j = i
      · subst hji
        exact ih hj (congrFun (app_args_eq h') j)
      · have hjj := congrFun (app_args_eq h') j
        rw [hrest j hji] at hj hjj
        exact eq_of_subst_eq_of_hasVar hjj hj

theorem ReplaceOne.var_inv {y : Nat} {s : Term signature} (hr : ReplaceOne x x' (.var y) s) :
    y = x ∧ s = .var x' := by
  cases hr
  exact ⟨rfl, rfl⟩

theorem ReplaceOne.not_branch {b : Branch} {s : Term signature} :
    ¬ ReplaceOne x x' (branchTerm b) s := by
  intro hr
  cases b with
  | left =>
      unfold branchTerm at hr
      cases hr with
      | arg i =>
          have h0 : (Head.plain 2 : Head signature).arity = 0 := by decide
          exact absurd (Nat.lt_of_lt_of_eq i.isLt h0) (Nat.not_lt_zero _)
  | right =>
      unfold branchTerm at hr
      cases hr with
      | arg i =>
          have h0 : (Head.plain 3 : Head signature).arity = 0 := by decide
          exact absurd (Nat.lt_of_lt_of_eq i.isLt h0) (Nat.not_lt_zero _)

theorem ReplaceOne.ctor_inv {f : Nat} (hf : 6 ≤ f) {u s : Term signature}
    (hr : ReplaceOne x x' (ctorTerm f u) s) : ∃ u', s = ctorTerm f u' ∧ ReplaceOne x x' u u' := by
  unfold ctorTerm at hr
  cases hr with
  | @arg _ _ args' i hi _ =>
      refine ⟨args' i, congrArg (Term.app (.plain f)) (funext fun j => ?_), hi⟩
      rw [fin_eq_zero_of_six_le hf j (lt_arity_of_six_le hf),
        fin_eq_zero_of_six_le hf i (lt_arity_of_six_le hf)]

theorem ReplaceOne.dot_inv {u v s : Term signature} (hr : ReplaceOne x x' (dot u v) s) :
    (∃ u', s = dot u' v ∧ ReplaceOne x x' u u') ∨ (∃ v', s = dot u v' ∧ ReplaceOne x x' v v') := by
  unfold dot at hr
  cases hr with
  | @arg _ _ args' i hi hrest =>
      have h2 : (Head.plain 1 : Head signature).arity = 2 := by decide
      have hi2 : i.val < 2 := h2 ▸ i.isLt
      by_cases hi0 : i.val = 0
      · refine .inl ⟨args' i, congrArg (Term.app (.plain 1)) (funext fun j => ?_), ?_⟩
        · by_cases hj0 : j.val = 0
          · rw [show j = i from Fin.ext (hj0.trans hi0.symm)]
            exact (ite_eq_left hi0).symm
          · rw [hrest j fun e => hj0 (e ▸ hi0)]
            exact (ite_eq_right hj0).trans (ite_eq_right hj0).symm
        · have hi' : ReplaceOne x x' (if i.val = 0 then u else v) (args' i) := hi
          rwa [ite_eq_left hi0] at hi'
      · refine .inr ⟨args' i, congrArg (Term.app (.plain 1)) (funext fun j => ?_), ?_⟩
        · by_cases hj0 : j.val = 0
          · rw [hrest j fun e => hi0 (e ▸ hj0)]
            exact (ite_eq_left hj0).trans (ite_eq_left hj0).symm
          · have hj2 : j.val < 2 := h2 ▸ j.isLt
            rw [show j = i from Fin.ext (by omega)]
            exact (ite_eq_right hi0).symm
        · have hi' : ReplaceOne x x' (if i.val = 0 then u else v) (args' i) := hi
          rwa [ite_eq_right hi0] at hi'

theorem ReplaceOne.argsTerm_inv : ∀ (n : Nat) {us : Fin n → Term signature} {s : Term signature},
    ReplaceOne x x' (argsTerm n us) s → ∃ (i : Fin n) (us' : Fin n → Term signature),
      s = argsTerm n us' ∧ ReplaceOne x x' (us i) (us' i) ∧ ∀ j, j ≠ i → us' j = us j
  | 0, _, _, hr => absurd hr ReplaceOne.not_branch
  | 1, _, s, hr => ⟨0, fun _ => s, rfl, hr, fun j hj => absurd (Fin.ext (by omega)) hj⟩
  | n + 2, us, _, hr => by
      rcases ReplaceOne.dot_inv hr with ⟨u', rfl, hu⟩ | ⟨v', rfl, hv⟩
      · refine ⟨0, Fin.cases (motive := fun _ => Term signature) u' fun j => us j.succ, rfl, hu,
          fun j hj => ?_⟩
        induction j using Fin.cases with
        | zero => exact absurd rfl hj
        | succ k => rfl
      · obtain ⟨i, us', rfl, hi, hrest⟩ := ReplaceOne.argsTerm_inv (n + 1) hv
        refine ⟨i.succ, Fin.cases (motive := fun _ => Term signature) (us 0) us', rfl, hi,
          fun j hj => ?_⟩
        induction j using Fin.cases with
        | zero => rfl
        | succ k => exact hrest k fun e => hj (congrArg Fin.succ e)

/-- **Renaming one occurrence keeps the sort** (support; ledger G3.exact): if `x` may stand where
`x'` stands, and the other variables of `t` keep their condition, the renamed term is in `T_τ`. -/
theorem ReplaceOne.inTWith {V V' : Nat → CaseSort S.Base → Prop}
    (hxV : ∀ τ, V x τ → V' x' τ) {τ : CaseSort S.Base} {t : Term signature}
    (ht : InTWith S V τ t) :
    ∀ {s : Term signature}, ReplaceOne x x' t s →
      (∀ y τ', t.HasVar y → V y τ' → V' y τ') → InTWith S V' τ s := by
  induction ht with
  | var hv =>
      intro s hr _
      obtain ⟨rfl, rfl⟩ := hr.var_inv
      exact .var (hxV _ hv)
  | unit =>
      intro s hr _
      obtain ⟨_, -, hu⟩ := hr.ctor_inv (GenCtor.six_le_symbol .unit)
      exact absurd hu ReplaceOne.not_branch
  | inl _ ih =>
      intro s hr hV
      obtain ⟨u', rfl, hu⟩ := hr.ctor_inv (GenCtor.six_le_symbol .inl)
      exact .inl (ih hu fun y τ' hy => hV y τ' ⟨⟨0, by decide⟩, hy⟩)
  | inr _ ih =>
      intro s hr hV
      obtain ⟨u', rfl, hu⟩ := hr.ctor_inv (GenCtor.six_le_symbol .inr)
      exact .inr (ih hu fun y τ' hy => hV y τ' ⟨⟨0, by decide⟩, hy⟩)
  | pair hu hv ih₁ ih₂ =>
      intro s hr hV
      obtain ⟨w, rfl, hw⟩ := hr.ctor_inv (GenCtor.six_le_symbol .pair)
      rcases hw.dot_inv with ⟨u', rfl, hu'⟩ | ⟨v', rfl, hv'⟩
      · exact .pair (ih₁ hu' fun y τ' hy => hV y τ' ⟨⟨0, by decide⟩, ⟨0, by decide⟩, hy⟩)
          (hv.congr_vars fun y τ' hy => hV y τ' ⟨⟨0, by decide⟩, ⟨1, by decide⟩, hy⟩)
      · exact .pair (hu.congr_vars fun y τ' hy => hV y τ' ⟨⟨0, by decide⟩, ⟨0, by decide⟩, hy⟩)
          (ih₂ hv' fun y τ' hy => hV y τ' ⟨⟨0, by decide⟩, ⟨1, by decide⟩, hy⟩)
  | @base c us hus ih =>
      intro s hr hV
      obtain ⟨w, rfl, hw⟩ := hr.ctor_inv (six_le_baseSymbol _)
      obtain ⟨i, us', rfl, hi, hrest⟩ := ReplaceOne.argsTerm_inv _ hw
      have hV' : ∀ j y τ', (us j).HasVar y → V y τ' → V' y τ' := fun j y τ' hy =>
        hV y τ' ⟨⟨0, lt_arity_of_six_le (six_le_baseSymbol _)⟩, hasVar_argsTerm _ us j hy⟩
      refine InTWith.base fun j => ?_
      by_cases hji : j = i
      · subst hji
        exact ih j hi (hV' j)
      · rw [hrest j hji]
        exact (hus j).congr_vars (hV' j)

/-- **A variable that occurs has an occurrence to rename** (support; ledger G3.exact). -/
theorem exists_replaceOne {t : Term signature} (h : t.HasVar x) : ∃ s, ReplaceOne x x' t s := by
  induction t with
  | var y =>
      cases h
      exact ⟨_, .here⟩
  | app f args ih =>
      obtain ⟨i, hi⟩ := h
      obtain ⟨s, hs⟩ := ih i hi
      refine ⟨.app f fun j => if j = i then s else args j, .arg i ?_ fun j hj => ite_eq_right hj⟩
      show ReplaceOne x x' (args i) (if i = i then s else args i)
      rw [ite_eq_left rfl]
      exact hs

/-- **Two occurrences in a flattened family: in one member, or in two** (support; ledger G3.exact).
-/
theorem count_flatten_ofFn_two {y : Nat} : ∀ {n : Nat} (f : Fin n → List Nat),
    2 ≤ (List.ofFn f).flatten.count y →
      (∃ i, 2 ≤ (f i).count y) ∨ ∃ i j, i ≠ j ∧ y ∈ f i ∧ y ∈ f j
  | 0, f, h => by
      rw [List.ofFn_zero] at h
      simp at h
  | n + 1, f, h => by
      rw [List.ofFn_succ, List.flatten_cons, List.count_append] at h
      by_cases h0 : 2 ≤ (f 0).count y
      · exact .inl ⟨0, h0⟩
      · by_cases h1 : 1 ≤ (f 0).count y
        · have hrest : 0 < ((List.ofFn fun i => f i.succ).flatten).count y := by omega
          obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp (List.count_pos_iff.mp hrest)
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
          exact .inr ⟨0, j.succ, (Fin.succ_ne_zero j).symm, List.count_pos_iff.mp h1, hyl⟩
        · have hrest : 2 ≤ ((List.ofFn fun i => f i.succ).flatten).count y := by omega
          rcases count_flatten_ofFn_two (fun i => f i.succ) hrest with ⟨i, hi⟩ |
              ⟨i, j, hij, hi, hj⟩
          · exact .inl ⟨i.succ, hi⟩
          · exact .inr ⟨i.succ, j.succ, fun e => hij (Fin.succ_inj.mp e), hi, hj⟩

/-- **A repeated variable has an occurrence to rename and another to keep** (support; ledger
G3.exact). -/
theorem exists_replaceOne_hasVar {t : Term signature} (h : 2 ≤ (varOccurrences t).count x) :
    ∃ s, ReplaceOne x x' t s ∧ s.HasVar x := by
  induction t with
  | var y =>
      exfalso
      change 2 ≤ [y].count x at h
      rw [List.count_singleton] at h
      split at h <;> omega
  | app f args ih =>
      change 2 ≤ (List.ofFn fun i => varOccurrences (args i)).flatten.count x at h
      rcases count_flatten_ofFn_two _ h with ⟨i, hi⟩ | ⟨i, j, hij, hi, hj⟩
      · obtain ⟨s, hs, hxs⟩ := ih i hi
        refine ⟨.app f fun k => if k = i then s else args k, .arg i ?_ fun k hk => ite_eq_right hk,
          ⟨i, ?_⟩⟩
        · show ReplaceOne x x' (args i) (if i = i then s else args i)
          rw [ite_eq_left rfl]
          exact hs
        · show (if i = i then s else args i).HasVar x
          rw [ite_eq_left rfl]
          exact hxs
      · obtain ⟨s, hs⟩ := exists_replaceOne (x' := x') (mem_varOccurrences_iff.mp hi)
        refine ⟨.app f fun k => if k = i then s else args k, .arg i ?_ fun k hk => ite_eq_right hk,
          ⟨j, ?_⟩⟩
        · show ReplaceOne x x' (args i) (if i = i then s else args i)
          rw [ite_eq_left rfl]
          exact hs
        · show (if j = i then s else args j).HasVar x
          rw [ite_eq_right fun e => hij e.symm]
          exact mem_varOccurrences_iff.mp hj

/-- **A variable above every variable of `t`** (support; ledger G3.exact). -/
def freshVar (t : Term signature) : Nat := (varOccurrences t).foldr max 0 + 1

theorem le_foldr_max {y : Nat} : ∀ {l : List Nat}, y ∈ l → y ≤ l.foldr max 0
  | a :: l, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

theorem not_hasVar_freshVar (t : Term signature) : ¬ t.HasVar (freshVar t) := fun h => by
  have := le_foldr_max (mem_varOccurrences_iff.mpr h)
  unfold freshVar at this
  omega

end Plane

/-! ## (ii) ⇒ (iii): a repeated variable of an infinite sort leaves a complement that is not
realisable (IF's Ramsey step) -/

section RepeatedVariable

/-- **An infinite sort has any number of distinct values** (support; ledger S0.pres): `cv` is
injective below `n`. Classical: `¬ FiniteSort` gives no value outside a list without choice. -/
theorem exists_injective_values {σ : CaseSort S.Base} (hinf : ¬ FiniteSort S σ) :
    ∀ n, ∃ cv : Nat → Term signature, (∀ i, i < n → IsValue S σ (cv i)) ∧
      ∀ i j, i < n → j < n → cv i = cv j → i = j
  | 0 => ⟨fun _ => .var 0, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
      obtain ⟨cv, hv, hinj⟩ := exists_injective_values hinf n
      obtain ⟨v, hv', hvn⟩ : ∃ v, IsValue S σ v ∧ ∀ i, i < n → cv i ≠ v :=
        Classical.byContradiction fun hno => hinf ⟨(List.range n).map cv, fun v hvv =>
          Classical.byContradiction fun hnot => hno ⟨v, hvv, fun i hi e =>
            hnot (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e⟩)⟩⟩
      refine ⟨fun i => if i = n then v else cv i, fun i hi => ?_, fun i j hi hj e => ?_⟩
      · show IsValue S σ (if i = n then v else cv i)
        by_cases hin : i = n
        · rw [ite_eq_left hin]
          exact hv'
        · rw [ite_eq_right hin]
          exact hv i (by omega)
      · change (if i = n then v else cv i) = (if j = n then v else cv j) at e
        by_cases hin : i = n <;> by_cases hjn : j = n
        · exact hin.trans hjn.symm
        · rw [ite_eq_left hin, ite_eq_right hjn] at e
          exact absurd e.symm (hvn j (by omega))
        · rw [ite_eq_right hin, ite_eq_left hjn] at e
          exact absurd e (hvn i (by omega))
        · rw [ite_eq_right hin, ite_eq_right hjn] at e
          exact hinj i j (by omega) (by omega) e

variable {τ : CaseSort S.Base}

open Classical in
/-- **(ii) ⇒ (iii) at one term: a term that repeats a variable of an infinite sort has a complement
that is neither empty nor realisable** (generated; ledger G3.exact, given S0.*; IF report §1.3,
ll. 182–188; VIF report §1.1, ll. 73–82; the reviews of #509, issuecomment-7342955052, item 4, and
of #518, item 4: "the diagonal pair(x,x) has nonrealizable complement"): over a sort signature with
inhabited bases, a term of `T_τ` whose complement `V_τ ∖ ⟦t⟧` is empty or realisable repeats no
variable of an infinite sort. IF's argument: let `x : σ` repeat in `t`, `σ` infinite. Rename one
occurrence `x'` (`ReplaceOne`) and ground the other variables: the plane `w(c, d)` has
`w(c, c) ∈ ⟦t⟧` and `w(c, d) ∉ ⟦t⟧` for `c ≠ d`, so the complement is not empty. Were it `⟦G⟧`,
colour each pair `i < j` of `ramseyBound |G|` distinct values of `σ` by a guard covering
`w(c_i, c_j)`. A monochromatic triangle `a < b < d` (`Ramsey.ramsey_triangle`) gives one guard
matching `w(c_a, c_b)`, `w(c_a, c_d)` and `w(c_b, c_d)`; the matchings glue (`glue_matchings`), so
the guard covers `w(c_b, c_b) ∈ ⟦t⟧`: a contradiction. Disjointness of the guards is not used (VIF
report l. 82). It reads (ii) at the tested term only; `not_repeatsInfiniteVar_of_complements` is its
form for every term of the sort. At `N × N` it applies to the diagonal `pair(x, x)`
(`CaseTyped.Naturals.ClosedPointsCalibration`). -/
theorem not_repeatsInfiniteVar_at_of_complement (hB : BasesInhabited S) {Γ : SortCtx S}
    {t : Term signature} (ht : InT S Γ τ t) (hc : ComplementEmptyOrRealisable S Γ τ t) :
    ¬ RepeatsInfiniteVar S Γ t := by
  rintro ⟨x, σ, hxσ, hinf, hcount⟩
  have hd := isValue_valueOf hB
  -- The plane: one occurrence of `x` renamed `x'`, fresh.
  have hx't : ¬ t.HasVar (freshVar t) := not_hasVar_freshVar t
  have hxt : t.HasVar x := mem_varOccurrences_iff.mp (List.count_pos_iff.mp (by omega))
  have hxx : x ≠ freshVar t := fun (e : x = freshVar t) => hx't (e ▸ hxt)
  obtain ⟨s, hr, hxs⟩ := exists_replaceOne_hasVar (x' := freshVar t) hcount
  let Γ' : SortCtx S := fun y => if y = freshVar t then some σ else Γ y
  have hΓ'x : Γ' x = some σ := (ite_eq_right hxx).trans hxσ
  have hs : InT S Γ' τ s := ReplaceOne.inTWith (V := Z2Var S Γ) (V' := Z2Var S Γ')
    (fun τ' hτ' => ⟨(ite_eq_left rfl).trans (congrArg some
      (Option.some.inj (hxσ.symm.trans hτ'.1))), hτ'.2⟩) ht hr
    (fun y τ' hy hτ' => ⟨(ite_eq_right fun (e : y = freshVar t) => hx't (e ▸ hy)).trans hτ'.1,
      hτ'.2⟩)
  let ρ := valueSubst hB Γ
  let w : Term signature → Term signature → Term signature := fun c d =>
    Term.subst (twoSubst x (freshVar t) ρ c d) s
  have hval : ∀ c d, IsValue S σ c → IsValue S σ d → IsValue S τ (w c d) := by
    intro c d hc' hd'
    refine InTWith.subst hs fun y τ' hy => ?_
    show IsValue S τ' (if y = x then c else if y = freshVar t then d else ρ y)
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl]
      cases Option.some.inj (hΓ'x.symm.trans hy.1)
      exact hc'
    · rw [ite_eq_right hyx]
      by_cases hyx' : y = freshVar t
      · rw [ite_eq_left hyx']
        have hσ' : Γ' y = some σ := ite_eq_left hyx'
        cases Option.some.inj (hσ'.symm.trans hy.1)
        exact hd'
      · rw [ite_eq_right hyx']
        exact closedSorted_valueSubst hB Γ y τ' ((ite_eq_right hyx').symm.trans hy.1)
  have hdiag : ∀ c, IsValue S σ c → InstanceSet S Γ t (w c c) := by
    intro c hc'
    refine ⟨fun y => if y = x then c else ρ y, fun y τ' hy => ?_, ?_⟩
    · show IsValue S τ' (if y = x then c else ρ y)
      by_cases hyx : y = x
      · subst hyx
        rw [ite_eq_left rfl]
        cases Option.some.inj (hxσ.symm.trans hy)
        exact hc'
      · rw [ite_eq_right hyx]
        exact closedSorted_valueSubst hB Γ y τ' hy
    · show Term.subst _ t = Term.subst _ s
      rw [hr.subst_eq (show twoSubst x (freshVar t) ρ c c x = twoSubst x (freshVar t) ρ c c
        (freshVar t) from (ite_eq_left rfl).trans ((ite_eq_right fun e => hxx e.symm).trans
          (ite_eq_left rfl)).symm)]
      refine Term.subst_congr_hasVar _ _ fun y hy => ?_
      show (if y = x then c else ρ y) =
        (if y = x then c else if y = freshVar t then c else ρ y)
      by_cases hyx : y = x
      · rw [ite_eq_left hyx, ite_eq_left hyx]
      · rw [ite_eq_right hyx, ite_eq_right hyx,
          ite_eq_right fun (e : y = freshVar t) => hx't (e ▸ hy)]
  have hoff : ∀ c d, InstanceSet S Γ t (w c d) → c = d := by
    rintro c d ⟨θ, -, he⟩
    have h₁ := hr.eq_renamed he
    have h₂ := hr.eq_kept hxx hxs he
    have e₁ : twoSubst x (freshVar t) ρ c d (freshVar t) = d :=
      (ite_eq_right fun e => hxx e.symm).trans (ite_eq_left rfl)
    have e₂ : twoSubst x (freshVar t) ρ c d x = c := ite_eq_left rfl
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact h₂.symm.trans h₁
  rcases hc with hall | ⟨G, -, hws, -, hGiff⟩
  · -- The complement is not empty: two distinct values give a point of the plane outside `⟦t⟧`.
    obtain ⟨cv, hcv, hinj⟩ := exists_injective_values hinf 2
    have h01 := hoff _ _ (hall _ (hval _ _ (hcv 0 (by decide)) (hcv 1 (by decide))))
    exact absurd (hinj 0 1 (by decide) (by decide) h01) (by decide)
  · -- Ramsey: a monochromatic triangle of guards glues into a guard covering the diagonal.
    let N := Ramsey.ramseyBound G.length
    obtain ⟨cv, hcv, hinj⟩ := exists_injective_values hinf N
    have hcov : ∀ i j, i < j → j < N → ∃ m, ∃ hm : m < G.length,
        InstanceSet S (G[m]'hm).1 (G[m]'hm).2 (w (cv i) (cv j)) := by
      intro i j hij hj
      have hv := hval _ _ (hcv i (by omega)) (hcv j hj)
      have hout : ¬ InstanceSet S Γ t (w (cv i) (cv j)) := fun h =>
        absurd (hinj i j (by omega) hj (hoff _ _ h)) (by omega)
      obtain ⟨-, g, hgG, hg⟩ := (hGiff _).mp ⟨hv, hout⟩
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hgG
      exact ⟨m, hm, hg⟩
    let col : Nat → Nat → Nat := fun i j =>
      if h : i < j ∧ j < N then Classical.choose (hcov i j h.1 h.2) else 0
    have hcol : ∀ i j (h : i < j ∧ j < N), ∃ hm : col i j < G.length,
        InstanceSet S (G[col i j]'hm).1 (G[col i j]'hm).2 (w (cv i) (cv j)) := fun i j h => by
      have := Classical.choose_spec (hcov i j h.1 h.2)
      simp only [col, dite_eq_left h]
      exact this
    obtain ⟨a, b, d, hab, hbd, hdN, e₁, e₂⟩ := Ramsey.ramsey_triangle G.length col
      fun i j hij hj => (hcol i j ⟨hij, hj⟩).1
    obtain ⟨hm, hab'⟩ := hcol a b ⟨hab, by omega⟩
    obtain ⟨hm₁, had'⟩ := hcol a d ⟨by omega, hdN⟩
    obtain ⟨hm₂, hbd'⟩ := hcol b d ⟨hbd, hdN⟩
    have ga : G[col a d]'hm₁ = G[col a b]'hm := by simp only [← e₁]
    have gb : G[col b d]'hm₂ = G[col a b]'hm := by simp only [← e₂]
    rw [ga] at had'
    rw [gb] at hbd'
    obtain ⟨θ₀, -, h₀⟩ := hab'
    obtain ⟨θ₁, -, h₁⟩ := had'
    obtain ⟨θ₂, -, h₂⟩ := hbd'
    obtain ⟨θ, hθ⟩ := glue_matchings (x := x) (x' := freshVar t) (ρ := ρ)
      (fun e => absurd (hinj a b (by omega) (by omega) e) (by omega))
      (fun e => absurd (hinj b d (by omega) hdN e) (by omega)) ⟨θ₀, h₀⟩ ⟨θ₁, h₁⟩ ⟨θ₂, h₂⟩
    have hvb := hval _ _ (hcv b (by omega)) (hcv b (by omega))
    have hinst := instanceSet_of_unifiable hd (hws _ (List.getElem_mem hm)) hvb
      ⟨fun y => .var y, θ, (Term.subst_var _).trans hθ.symm⟩
    exact ((hGiff _).mpr ⟨hvb, _, List.getElem_mem hm, hinst⟩).2 (hdiag _ (hcv b (by omega)))

/-- **(ii) ⇒ (iii): a repeated variable of an infinite sort leaves a complement that is neither
empty nor realisable** (generated; ledger G3.exact, given S0.*; IF report §1.3, ll. 182–188; VIF
report §1.1, ll. 73–82): over a sort signature with inhabited bases, if every complement at `τ` is
empty or realisable, no term of `T_τ` repeats a variable of an infinite sort:
`not_repeatsInfiniteVar_at_of_complement` at each term of the sort, where IF's argument, by
Ramsey, is. -/
theorem not_repeatsInfiniteVar_of_complements (hB : BasesInhabited S)
    (hc : ∀ Γ t, InT S Γ τ t → ComplementEmptyOrRealisable S Γ τ t) :
    ∀ Γ t, InT S Γ τ t → ¬ RepeatsInfiniteVar S Γ t :=
  fun Γ t ht => not_repeatsInfiniteVar_at_of_complement hB ht (hc Γ t ht)

end RepeatedVariable

/-! ## Linear patterns, their meets and their complements ((iii) ⇒ (ii))

VIF report §1.1, ll. 63–67: "Complement of a linear term c(p₁,…,p_k): the other constructors with
fresh arguments, together with, for each i, c(p₁,…,p_{i−1}, q, fresh…) for q in the complement of
p_i. The pieces are linear, disjoint and finitely many. […] Intersections: the mgu of two linear
terms renamed apart binds each variable to a subterm of the other term, whose variables occur once,
so the result is linear. Distributing intersections over disjoint unions preserves disjointness."
Here a linear pattern is a term whose variables are anonymous (`LPat.wild σ`, any value of `σ`),
with a pattern for the empty set (`LPat.void`), so that the meet of two patterns is again one. -/

/-- **A linear pattern** (support; ledger G3.exact): a term of the sources whose variables are
anonymous, each standing for any value of its sort, and the empty pattern. -/
inductive LPat (S : SortSignature) : Type where
  /-- Any value of `σ`. -/
  | wild (σ : CaseSort S.Base)
  /-- No value. -/
  | void
  /-- `⋆`. -/
  | unit
  /-- `inl(p)`. -/
  | inl (p : LPat S)
  /-- `inr(p)`. -/
  | inr (p : LPat S)
  /-- `pair(p, q)`. -/
  | pair (p q : LPat S)
  /-- A base constructor applied to patterns. -/
  | base (c : S.Ctor) (ps : Fin (S.args c).length → LPat S)

namespace LPat

/-- **The values a pattern stands for** (support; ledger G3.exact). -/
def Sem : LPat S → Term signature → Prop
  | .wild σ, v => IsValue S σ v
  | .void, _ => False
  | .unit, v => v = unitTerm
  | .inl p, v => ∃ a, v = inlTerm a ∧ p.Sem a
  | .inr p, v => ∃ a, v = inrTerm a ∧ p.Sem a
  | .pair p q, v => ∃ a b, v = pairTerm a b ∧ p.Sem a ∧ q.Sem b
  | .base c ps, v => ∃ as : Fin (S.args c).length → Term signature,
      v = baseTerm S c as ∧ ∀ i, (ps i).Sem (as i)

/-- **A pattern of sort `σ`** (support; ledger G3.exact). -/
inductive HasSort : LPat S → CaseSort S.Base → Prop where
  /-- Any value of `σ`. -/
  | wild (σ : CaseSort S.Base) : HasSort (.wild σ) σ
  /-- The empty pattern, at every sort. -/
  | void (σ : CaseSort S.Base) : HasSort .void σ
  /-- `⋆ : 1`. -/
  | unit : HasSort .unit .one
  /-- `inl(p) : a + b`. -/
  | inl {p : LPat S} {a b : CaseSort S.Base} : HasSort p a → HasSort (.inl p) (.sum a b)
  /-- `inr(p) : a + b`. -/
  | inr {p : LPat S} {a b : CaseSort S.Base} : HasSort p b → HasSort (.inr p) (.sum a b)
  /-- `pair(p, q) : a × b`. -/
  | pair {p q : LPat S} {a b : CaseSort S.Base} :
      HasSort p a → HasSort q b → HasSort (.pair p q) (.prod a b)
  /-- A base constructor at its arguments' sorts. -/
  | base {c : S.Ctor} {ps : Fin (S.args c).length → LPat S} :
      (∀ i, HasSort (ps i) ((S.args c).get i)) → HasSort (.base c ps) (.base (S.result c))

/-- **Disjoint patterns** (support; ledger G3.exact): no value of both. -/
def Disj (P Q : LPat S) : Prop := ∀ v, ¬ (P.Sem v ∧ Q.Sem v)

/-- **A pattern of sort `σ` stands for values of `σ`** (support; ledger G3.exact). -/
theorem HasSort.isValue {p : LPat S} {σ : CaseSort S.Base} (hp : p.HasSort σ) :
    ∀ {v}, p.Sem v → IsValue S σ v := by
  induction hp with
  | wild σ => exact fun h => h
  | void σ => exact fun h => h.elim
  | unit => intro v h; subst h; exact .unit
  | inl _ ih => rintro v ⟨a, rfl, h⟩; exact .inl (ih h)
  | inr _ ih => rintro v ⟨a, rfl, h⟩; exact .inr (ih h)
  | pair _ _ ih₁ ih₂ => rintro v ⟨a, b, rfl, h₁, h₂⟩; exact .pair (ih₁ h₁) (ih₂ h₂)
  | base _ ih => rintro v ⟨as, rfl, h⟩; exact .base fun i => ih i (h i)

end LPat

/-! ### Values by their head -/

section ValueInversion

theorem isValue_sum_inv {a b : CaseSort S.Base} {v : Term signature}
    (h : IsValue S (.sum a b) v) :
    (∃ u, v = inlTerm u ∧ IsValue S a u) ∨ (∃ u, v = inrTerm u ∧ IsValue S b u) := by
  cases h with
  | var hv => exact hv.elim
  | inl hu => exact .inl ⟨_, rfl, hu⟩
  | inr hu => exact .inr ⟨_, rfl, hu⟩

theorem isValue_prod_inv {a b : CaseSort S.Base} {v : Term signature}
    (h : IsValue S (.prod a b) v) : ∃ u w, v = pairTerm u w ∧ IsValue S a u ∧ IsValue S b w := by
  cases h with
  | var hv => exact hv.elim
  | pair hu hw => exact ⟨_, _, rfl, hu, hw⟩

theorem isValue_base_inv {β : S.Base} {v : Term signature} (h : IsValue S (.base β) v) :
    ∃ (c : S.Ctor) (us : Fin (S.args c).length → Term signature), S.result c = β ∧
      v = baseTerm S c us ∧ ∀ i, IsValue S ((S.args c).get i) (us i) := by
  cases h with
  | var hv => exact hv.elim
  | base hus => exact ⟨_, _, rfl, rfl, hus⟩

theorem inlTerm_inj {u u' : Term signature} (h : inlTerm u = inlTerm u') : u = u' :=
  (ctorTerm_inj (GenCtor.six_le_symbol .inl) h).2

theorem inrTerm_inj {u u' : Term signature} (h : inrTerm u = inrTerm u') : u = u' :=
  (ctorTerm_inj (GenCtor.six_le_symbol .inr) h).2

theorem inlTerm_ne_inrTerm {u u' : Term signature} : inlTerm u ≠ inrTerm u' := fun h =>
  absurd (ctorTerm_inj (GenCtor.six_le_symbol .inr) h).1 (by decide)

theorem baseTerm_ctor_eq {c c' : S.Ctor} {as : Fin (S.args c).length → Term signature}
    {bs : Fin (S.args c').length → Term signature} (h : baseTerm S c as = baseTerm S c' bs) :
    c = c' :=
  S.code_injective (baseSymbol_injective (ctorTerm_inj (six_le_baseSymbol _) h).1)

theorem baseTerm_args_eq {c : S.Ctor} {as bs : Fin (S.args c).length → Term signature}
    (h : baseTerm S c as = baseTerm S c bs) : as = bs :=
  argsTerm_injective _ (ctorTerm_inj (six_le_baseSymbol _) h).2

theorem isValue_inl_inv {a b : CaseSort S.Base} {u : Term signature}
    (h : IsValue S (.sum a b) (inlTerm u)) : IsValue S a u := by
  rcases isValue_sum_inv h with ⟨u', e, h'⟩ | ⟨u', e, _⟩
  · rwa [inlTerm_inj e]
  · exact absurd e inlTerm_ne_inrTerm

theorem isValue_inr_inv {a b : CaseSort S.Base} {u : Term signature}
    (h : IsValue S (.sum a b) (inrTerm u)) : IsValue S b u := by
  rcases isValue_sum_inv h with ⟨u', e, _⟩ | ⟨u', e, h'⟩
  · exact absurd e.symm inlTerm_ne_inrTerm
  · rwa [inrTerm_inj e]

theorem isValue_pair_inv {a b : CaseSort S.Base} {u w : Term signature}
    (h : IsValue S (.prod a b) (pairTerm u w)) : IsValue S a u ∧ IsValue S b w := by
  obtain ⟨u', w', e, hu, hw⟩ := isValue_prod_inv h
  obtain ⟨rfl, rfl⟩ := pairTerm_inj e
  exact ⟨hu, hw⟩

theorem isValue_baseTerm_inv {c : S.Ctor} {us : Fin (S.args c).length → Term signature}
    (h : IsValue S (.base (S.result c)) (baseTerm S c us)) :
    ∀ i, IsValue S ((S.args c).get i) (us i) := by
  obtain ⟨c', us', -, e, hus⟩ := isValue_base_inv h
  cases baseTerm_ctor_eq e
  cases baseTerm_args_eq e
  exact hus

end ValueInversion

namespace LPat

/-! ### The meet of two patterns -/

open Classical in
/-- **The meet of two patterns** (support; ledger G3.exact): the pattern of their common values
(`LPat.sem_meet`), `void` where their heads clash. -/
noncomputable def meet : LPat S → LPat S → LPat S
  | .wild _, q => q
  | .void, _ => .void
  | .unit, q => match q with
      | .wild _ => .unit
      | .unit => .unit
      | _ => .void
  | .inl p, q => match q with
      | .wild _ => .inl p
      | .inl q' => .inl (meet p q')
      | _ => .void
  | .inr p, q => match q with
      | .wild _ => .inr p
      | .inr q' => .inr (meet p q')
      | _ => .void
  | .pair p₁ p₂, q => match q with
      | .wild _ => .pair p₁ p₂
      | .pair q₁ q₂ => .pair (meet p₁ q₁) (meet p₂ q₂)
      | _ => .void
  | .base c ps, q => match q with
      | .wild _ => .base c ps
      | .base c' qs => if h : c = c' then
          .base c fun i => meet (ps i) (qs (Fin.cast (by rw [h]) i)) else .void
      | _ => .void

theorem meet_base_self (c : S.Ctor) (ps qs : Fin (S.args c).length → LPat S) :
    (LPat.base c ps).meet (.base c qs) = .base c fun i => (ps i).meet (qs i) :=
  dite_eq_left rfl

theorem meet_base_ne {c c' : S.Ctor} (h : c ≠ c') (ps : Fin (S.args c).length → LPat S)
    (qs : Fin (S.args c').length → LPat S) : (LPat.base c ps).meet (.base c' qs) = .void :=
  dite_eq_right h

/-- **The meet stands for the common values** (support; ledger G3.exact), on values of the sort. -/
theorem sem_meet {σ : CaseSort S.Base} {p : LPat S} (hp : p.HasSort σ) :
    ∀ {q : LPat S}, q.HasSort σ → ∀ {v : Term signature}, IsValue S σ v →
      ((p.meet q).Sem v ↔ p.Sem v ∧ q.Sem v) := by
  induction hp with
  | wild σ => exact fun _ v hv => ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
  | void σ => exact fun _ _ _ => ⟨False.elim, fun h => h.1⟩
  | unit =>
      intro q hq v hv
      cases q with
      | wild σ' => cases hq; exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
      | void => exact ⟨False.elim, fun h => h.2⟩
      | unit => exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
      | inl _ => cases hq
      | inr _ => cases hq
      | pair _ _ => cases hq
      | base _ _ => cases hq
  | @inl p a b _ ih =>
      intro q hq v hv
      cases q with
      | wild σ' => cases hq; exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
      | void => exact ⟨False.elim, fun h => h.2⟩
      | inl q' =>
          cases hq with
          | inl hq' =>
              refine ⟨fun ⟨u, e, hu⟩ => ?_, fun ⟨⟨u, e, hu⟩, ⟨u', e', hu'⟩⟩ => ?_⟩
              · subst e
                have h := (ih hq' (isValue_inl_inv hv)).mp hu
                exact ⟨⟨u, rfl, h.1⟩, ⟨u, rfl, h.2⟩⟩
              · subst e
                cases inlTerm_inj e'
                exact ⟨u, rfl, (ih hq' (isValue_inl_inv hv)).mpr ⟨hu, hu'⟩⟩
      | inr _ =>
          exact ⟨False.elim, fun ⟨⟨_, e, _⟩, ⟨_, e', _⟩⟩ => inlTerm_ne_inrTerm (e.symm.trans e')⟩
      | unit => cases hq
      | pair _ _ => cases hq
      | base _ _ => cases hq
  | @inr p a b _ ih =>
      intro q hq v hv
      cases q with
      | wild σ' => cases hq; exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
      | void => exact ⟨False.elim, fun h => h.2⟩
      | inr q' =>
          cases hq with
          | inr hq' =>
              refine ⟨fun ⟨u, e, hu⟩ => ?_, fun ⟨⟨u, e, hu⟩, ⟨u', e', hu'⟩⟩ => ?_⟩
              · subst e
                have h := (ih hq' (isValue_inr_inv hv)).mp hu
                exact ⟨⟨u, rfl, h.1⟩, ⟨u, rfl, h.2⟩⟩
              · subst e
                cases inrTerm_inj e'
                exact ⟨u, rfl, (ih hq' (isValue_inr_inv hv)).mpr ⟨hu, hu'⟩⟩
      | inl _ =>
          exact ⟨False.elim, fun ⟨⟨_, e, _⟩, ⟨_, e', _⟩⟩ => inlTerm_ne_inrTerm (e'.symm.trans e)⟩
      | unit => cases hq
      | pair _ _ => cases hq
      | base _ _ => cases hq
  | @pair p₁ p₂ a b _ _ ih₁ ih₂ =>
      intro q hq v hv
      cases q with
      | wild σ' => cases hq; exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
      | void => exact ⟨False.elim, fun h => h.2⟩
      | pair q₁ q₂ =>
          cases hq with
          | pair hq₁ hq₂ =>
              refine ⟨fun ⟨u, w, e, hu, hw⟩ => ?_,
                fun ⟨⟨u, w, e, hu, hw⟩, ⟨u', w', e', hu', hw'⟩⟩ => ?_⟩
              · subst e
                have hv' := isValue_pair_inv hv
                have h₁ := (ih₁ hq₁ hv'.1).mp hu
                have h₂ := (ih₂ hq₂ hv'.2).mp hw
                exact ⟨⟨u, w, rfl, h₁.1, h₂.1⟩, ⟨u, w, rfl, h₁.2, h₂.2⟩⟩
              · subst e
                obtain ⟨rfl, rfl⟩ := pairTerm_inj e'
                have hv' := isValue_pair_inv hv
                exact ⟨u, w, rfl, (ih₁ hq₁ hv'.1).mpr ⟨hu, hu'⟩, (ih₂ hq₂ hv'.2).mpr ⟨hw, hw'⟩⟩
      | unit => cases hq
      | inl _ => cases hq
      | inr _ => cases hq
      | base _ _ => cases hq
  | @base c ps _ ih =>
      intro q hq v hv
      cases q with
      | wild σ' => cases hq; exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
      | void => exact ⟨False.elim, fun h => h.2⟩
      | base c' qs =>
          by_cases hcc : c = c'
          · subst hcc
            cases hq with
            | base hqs =>
                rw [meet_base_self]
                refine ⟨fun ⟨as, e, has⟩ => ?_, fun ⟨⟨as, e, h₁⟩, ⟨bs, e', h₂⟩⟩ => ?_⟩
                · subst e
                  have hv' := isValue_baseTerm_inv hv
                  exact ⟨⟨as, rfl, fun i => ((ih i (hqs i) (hv' i)).mp (has i)).1⟩,
                    ⟨as, rfl, fun i => ((ih i (hqs i) (hv' i)).mp (has i)).2⟩⟩
                · subst e
                  cases baseTerm_args_eq e'
                  have hv' := isValue_baseTerm_inv hv
                  exact ⟨as, rfl, fun i => (ih i (hqs i) (hv' i)).mpr ⟨h₁ i, h₂ i⟩⟩
          · rw [meet_base_ne hcc]
            exact ⟨False.elim, fun ⟨⟨_, e, _⟩, ⟨_, e', _⟩⟩ =>
              hcc (baseTerm_ctor_eq (e.symm.trans e'))⟩
      | unit => cases hq
      | inl _ => cases hq
      | inr _ => cases hq
      | pair _ _ => cases hq

/-- **The meet keeps the sort** (support; ledger G3.exact). -/
theorem hasSort_meet {σ : CaseSort S.Base} {p : LPat S} (hp : p.HasSort σ) :
    ∀ {q : LPat S}, q.HasSort σ → (p.meet q).HasSort σ := by
  induction hp with
  | wild σ => exact fun hq => hq
  | void σ => exact fun _ => .void σ
  | unit =>
      intro q hq
      cases q with
      | wild _ => cases hq; exact .unit
      | void => exact .void _
      | unit => exact .unit
      | inl _ => cases hq
      | inr _ => cases hq
      | pair _ _ => cases hq
      | base _ _ => cases hq
  | @inl p a b hp' ih =>
      intro q hq
      cases q with
      | wild _ => cases hq; exact .inl hp'
      | void => exact .void _
      | inl q' => cases hq with | inl hq' => exact .inl (ih hq')
      | inr _ => exact .void _
      | unit => cases hq
      | pair _ _ => cases hq
      | base _ _ => cases hq
  | @inr p a b hp' ih =>
      intro q hq
      cases q with
      | wild _ => cases hq; exact .inr hp'
      | void => exact .void _
      | inr q' => cases hq with | inr hq' => exact .inr (ih hq')
      | inl _ => exact .void _
      | unit => cases hq
      | pair _ _ => cases hq
      | base _ _ => cases hq
  | @pair p₁ p₂ a b hp₁ hp₂ ih₁ ih₂ =>
      intro q hq
      cases q with
      | wild _ => cases hq; exact .pair hp₁ hp₂
      | void => exact .void _
      | pair q₁ q₂ => cases hq with | pair hq₁ hq₂ => exact .pair (ih₁ hq₁) (ih₂ hq₂)
      | unit => cases hq
      | inl _ => cases hq
      | inr _ => cases hq
      | base _ _ => cases hq
  | @base c ps hps ih =>
      intro q hq
      cases q with
      | wild _ => cases hq; exact .base hps
      | void => exact .void _
      | base c' qs =>
          by_cases hcc : c = c'
          · subst hcc
            cases hq with
            | base hqs =>
                rw [meet_base_self]
                exact .base fun i => ih i (hqs i)
          · rw [meet_base_ne hcc]
            exact .void _
      | unit => cases hq
      | inl _ => cases hq
      | inr _ => cases hq
      | pair _ _ => cases hq

/-! ### Patterns at their constructor's terms -/

theorem sem_inl_iff {p : LPat S} {u : Term signature} : (LPat.inl p).Sem (inlTerm u) ↔ p.Sem u :=
  ⟨fun ⟨_, e, h⟩ => (inlTerm_inj e) ▸ h, fun h => ⟨u, rfl, h⟩⟩

theorem not_sem_inl_inr {p : LPat S} {u : Term signature} : ¬ (LPat.inl p).Sem (inrTerm u) :=
  fun ⟨_, e, _⟩ => inlTerm_ne_inrTerm e.symm

theorem sem_inr_iff {p : LPat S} {u : Term signature} : (LPat.inr p).Sem (inrTerm u) ↔ p.Sem u :=
  ⟨fun ⟨_, e, h⟩ => (inrTerm_inj e) ▸ h, fun h => ⟨u, rfl, h⟩⟩

theorem not_sem_inr_inl {p : LPat S} {u : Term signature} : ¬ (LPat.inr p).Sem (inlTerm u) :=
  fun ⟨_, e, _⟩ => inlTerm_ne_inrTerm e

theorem sem_pair_iff {p q : LPat S} {u w : Term signature} :
    (LPat.pair p q).Sem (pairTerm u w) ↔ p.Sem u ∧ q.Sem w :=
  ⟨fun ⟨_, _, e, h₁, h₂⟩ => by
    obtain ⟨rfl, rfl⟩ := pairTerm_inj e
    exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨u, w, rfl, h₁, h₂⟩⟩

theorem sem_base_iff {c : S.Ctor} {ps : Fin (S.args c).length → LPat S}
    {us : Fin (S.args c).length → Term signature} :
    (LPat.base c ps).Sem (baseTerm S c us) ↔ ∀ i, (ps i).Sem (us i) :=
  ⟨fun ⟨_, e, h⟩ => by
    cases baseTerm_args_eq e
    exact h, fun h => ⟨us, rfl, h⟩⟩

theorem not_sem_base_ne {c c' : S.Ctor} (hcc : c ≠ c') {ps : Fin (S.args c).length → LPat S}
    {us : Fin (S.args c').length → Term signature} : ¬ (LPat.base c ps).Sem (baseTerm S c' us) :=
  fun ⟨_, e, _⟩ => hcc (baseTerm_ctor_eq e.symm)

/-! ### Complements -/

/-- **The complement of a tuple of patterns** (support; ledger G3.exact; VIF report §1.1, l. 63):
the tuples whose first failing component is the `i`-th, for each `i`, with `rs i` the complement of
`ps i` and `ws i` any value. -/
def tupleComp : (n : Nat) → (Fin n → LPat S) → (Fin n → List (LPat S)) → (Fin n → LPat S) →
    List (Fin n → LPat S)
  | 0, _, _, _ => []
  | n + 1, ps, rs, ws =>
      (rs 0).map (fun r => Fin.cases (motive := fun _ => LPat S) r fun i => ws i.succ) ++
        (tupleComp n (fun i => ps i.succ) (fun i => rs i.succ) (fun i => ws i.succ)).map
          fun qs => Fin.cases (motive := fun _ => LPat S) (ps 0) qs

theorem sem_tupleComp : ∀ (n : Nat) (sorts : Fin n → CaseSort S.Base) (ps : Fin n → LPat S)
    (rs : Fin n → List (LPat S)) (ws : Fin n → LPat S),
    (∀ i v, IsValue S (sorts i) v → ((∃ r ∈ rs i, r.Sem v) ↔ ¬ (ps i).Sem v)) →
    (∀ i v, IsValue S (sorts i) v → (ws i).Sem v) →
    ∀ as : Fin n → Term signature, (∀ i, IsValue S (sorts i) (as i)) →
      ((∃ qs ∈ tupleComp n ps rs ws, ∀ i, (qs i).Sem (as i)) ↔ ¬ ∀ i, (ps i).Sem (as i))
  | 0, _, _, _, _, _, _, _, _ =>
      ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun h => absurd (fun i => i.elim0) h⟩
  | n + 1, sorts, ps, rs, ws, hrs, hws, as, has => by
      have ih := sem_tupleComp n (fun i => sorts i.succ) (fun i => ps i.succ) (fun i => rs i.succ)
        (fun i => ws i.succ) (fun i => hrs i.succ) (fun i => hws i.succ) (fun i => as i.succ)
        (fun i => has i.succ)
      constructor
      · rintro ⟨qs, hqs, hsem⟩ hall
        rcases List.mem_append.mp hqs with h | h
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
          exact ((hrs 0 (as 0) (has 0)).mp ⟨r, hr, hsem 0⟩) (hall 0)
        · obtain ⟨qs', hqs', rfl⟩ := List.mem_map.mp h
          exact (ih.mp ⟨qs', hqs', fun i => hsem i.succ⟩) fun i => hall i.succ
      · intro hnot
        by_cases h0 : (ps 0).Sem (as 0)
        · have hrest : ¬ ∀ i : Fin n, (ps i.succ).Sem (as i.succ) := fun h => hnot fun i => by
            induction i using Fin.cases with
            | zero => exact h0
            | succ k => exact h k
          obtain ⟨qs', hqs', hsem⟩ := ih.mpr hrest
          refine ⟨Fin.cases (motive := fun _ => LPat S) (ps 0) qs',
            List.mem_append.mpr (.inr (List.mem_map.mpr ⟨qs', hqs', rfl⟩)), fun i => ?_⟩
          induction i using Fin.cases with
          | zero => exact h0
          | succ k => exact hsem k
        · obtain ⟨r, hr, hsr⟩ := (hrs 0 (as 0) (has 0)).mpr h0
          refine ⟨Fin.cases (motive := fun _ => LPat S) r fun i => ws i.succ,
            List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, hr, rfl⟩)), fun i => ?_⟩
          induction i using Fin.cases with
          | zero => exact hsr
          | succ k => exact hws k.succ (as k.succ) (has k.succ)

theorem hasSort_tupleComp : ∀ (n : Nat) (sorts : Fin n → CaseSort S.Base) (ps : Fin n → LPat S)
    (rs : Fin n → List (LPat S)) (ws : Fin n → LPat S), (∀ i, (ps i).HasSort (sorts i)) →
    (∀ i, ∀ r ∈ rs i, r.HasSort (sorts i)) → (∀ i, (ws i).HasSort (sorts i)) →
    ∀ qs ∈ tupleComp n ps rs ws, ∀ i, (qs i).HasSort (sorts i)
  | 0, _, _, _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | n + 1, sorts, ps, rs, ws, hps, hrs, hws, qs, hqs => by
      rcases List.mem_append.mp hqs with h | h
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        intro i
        induction i using Fin.cases with
        | zero => exact hrs 0 r hr
        | succ k => exact hws k.succ
      · obtain ⟨qs', hqs', rfl⟩ := List.mem_map.mp h
        intro i
        induction i using Fin.cases with
        | zero => exact hps 0
        | succ k =>
            exact hasSort_tupleComp n (fun i => sorts i.succ) (fun i => ps i.succ)
              (fun i => rs i.succ) (fun i => ws i.succ) (fun i => hps i.succ)
              (fun i => hrs i.succ) (fun i => hws i.succ) qs' hqs' k

theorem disj_tupleComp : ∀ (n : Nat) (ps : Fin n → LPat S) (rs : Fin n → List (LPat S))
    (ws : Fin n → LPat S), (∀ i, (rs i).Pairwise Disj) → (∀ i, ∀ r ∈ rs i, Disj r (ps i)) →
    (tupleComp n ps rs ws).Pairwise fun A B => ∀ as : Fin n → Term signature,
      ¬ ((∀ i, (A i).Sem (as i)) ∧ ∀ i, (B i).Sem (as i))
  | 0, _, _, _, _, _ => List.Pairwise.nil
  | n + 1, ps, rs, ws, hrs, hdis => by
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · exact List.Pairwise.map _ (fun _ _ hrr' as ⟨h₁, h₂⟩ => hrr' (as 0) ⟨h₁ 0, h₂ 0⟩) (hrs 0)
      · exact List.Pairwise.map _ (fun _ _ hAB as ⟨h₁, h₂⟩ =>
          hAB (fun i => as i.succ) ⟨fun i => h₁ i.succ, fun i => h₂ i.succ⟩)
          (disj_tupleComp n (fun i => ps i.succ) (fun i => rs i.succ) (fun i => ws i.succ)
            (fun i => hrs i.succ) fun i => hdis i.succ)
      · intro A hA B hB as ⟨h₁, h₂⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hB
        exact hdis 0 r hr (as 0) ⟨h₁ 0, h₂ 0⟩

/-- **`c'` is another constructor of `c`'s sort** (support; ledger G3.exact), decided classically:
a general signature has no decidable equality of sorts or constructors. -/
noncomputable def otherCtor (c c' : S.Ctor) : Bool :=
  @decide (S.result c' = S.result c ∧ c' ≠ c) (Classical.propDecidable _)

theorem otherCtor_iff {c c' : S.Ctor} : otherCtor c c' = true ↔ S.result c' = S.result c ∧ c' ≠ c :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- **The complement of a pattern** (support; ledger G3.exact; VIF report §1.1, ll. 63–65): at a
sum, the other side and the complement under this one; at a product, the first factor's complement
beside any value, and the first factor beside the second's complement; at a base sort, the other
constructors of the sort with any arguments (`cs` lists the constructors), and the tuple
complement. -/
noncomputable def comp (cs : List S.Ctor) : LPat S → CaseSort S.Base → List (LPat S)
  | .wild _, _ => []
  | .void, σ => [.wild σ]
  | .unit, _ => []
  | .inl p, .sum a b => (comp cs p a).map .inl ++ [.inr (.wild b)]
  | .inr p, .sum a b => .inl (.wild a) :: (comp cs p b).map .inr
  | .pair p q, .prod a b =>
      (comp cs p a).map (fun r => .pair r (.wild b)) ++ (comp cs q b).map (.pair p)
  | .base c ps, _ =>
      ((cs.filter (otherCtor c)).map fun c' => .base c' fun i => .wild ((S.args c').get i)) ++
        (tupleComp _ ps (fun i => comp cs (ps i) ((S.args c).get i))
          fun i => .wild ((S.args c).get i)).map (.base c)
  | _, σ => [.wild σ]

variable {cs : List S.Ctor}

theorem hasSort_comp {σ : CaseSort S.Base} {p : LPat S} (hp : p.HasSort σ) :
    ∀ r ∈ comp cs p σ, r.HasSort σ := by
  induction hp with
  | wild σ => exact fun _ h => absurd h List.not_mem_nil
  | void σ => intro r hr; rw [List.mem_singleton.mp hr]; exact .wild σ
  | unit => exact fun _ h => absurd h List.not_mem_nil
  | @inl p a b _ ih =>
      intro r hr
      rcases List.mem_append.mp hr with h | h
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
        exact .inl (ih r' hr')
      · rw [List.mem_singleton.mp h]
        exact .inr (.wild b)
  | @inr p a b _ ih =>
      intro r hr
      rcases List.mem_cons.mp hr with h | h
      · rw [h]
        exact .inl (.wild a)
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
        exact .inr (ih r' hr')
  | @pair p q a b hp _ ih₁ ih₂ =>
      intro r hr
      rcases List.mem_append.mp hr with h | h
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
        exact .pair (ih₁ r' hr') (.wild b)
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
        exact .pair hp (ih₂ r' hr')
  | @base c ps hps ih =>
      intro r hr
      rcases List.mem_append.mp hr with h | h
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
        have hres := (otherCtor_iff.mp (List.mem_filter.mp hc').2).1
        rw [← hres]
        exact .base fun i => .wild _
      · obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp h
        exact .base (hasSort_tupleComp _ _ ps _ _ hps ih (fun i => .wild _) qs hqs)

theorem sem_comp (hcs : ∀ c, c ∈ cs) {σ : CaseSort S.Base} {p : LPat S} (hp : p.HasSort σ) :
    ∀ {v : Term signature}, IsValue S σ v → ((∃ r ∈ comp cs p σ, r.Sem v) ↔ ¬ p.Sem v) := by
  induction hp with
  | wild σ => exact fun hv => ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun h => absurd hv h⟩
  | void σ => exact fun hv => ⟨fun _ h => h, fun _ => ⟨.wild σ, List.mem_singleton_self _, hv⟩⟩
  | unit =>
      exact fun hv => ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil,
        fun h => absurd (eq_unitTerm_of_isValue_one hv) h⟩
  | @inl p a b _ ih =>
      intro v hv
      rcases isValue_sum_inv hv with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
      · rw [sem_inl_iff]
        refine ⟨fun ⟨r, hr, hs⟩ => ?_, fun h => ?_⟩
        · rcases List.mem_append.mp hr with h | h
          · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
            exact (ih hu).mp ⟨r', hr', sem_inl_iff.mp hs⟩
          · rw [List.mem_singleton.mp h] at hs
            exact absurd hs not_sem_inr_inl
        · obtain ⟨r', hr', hs⟩ := (ih hu).mpr h
          exact ⟨.inl r', List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r', hr', rfl⟩)),
            sem_inl_iff.mpr hs⟩
      · exact ⟨fun _ => not_sem_inl_inr, fun _ => ⟨.inr (.wild b),
          List.mem_append.mpr (.inr (List.mem_singleton_self _)), sem_inr_iff.mpr hu⟩⟩
  | @inr p a b _ ih =>
      intro v hv
      rcases isValue_sum_inv hv with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
      · exact ⟨fun _ => not_sem_inr_inl, fun _ => ⟨.inl (.wild a), List.mem_cons_self,
          sem_inl_iff.mpr hu⟩⟩
      · rw [sem_inr_iff]
        refine ⟨fun ⟨r, hr, hs⟩ => ?_, fun h => ?_⟩
        · rcases List.mem_cons.mp hr with h | h
          · rw [h] at hs
            exact absurd hs not_sem_inl_inr
          · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
            exact (ih hu).mp ⟨r', hr', sem_inr_iff.mp hs⟩
        · obtain ⟨r', hr', hs⟩ := (ih hu).mpr h
          exact ⟨.inr r', List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r', hr', rfl⟩),
            sem_inr_iff.mpr hs⟩
  | @pair p q a b _ _ ih₁ ih₂ =>
      intro v hv
      obtain ⟨u, w, rfl, hu, hw⟩ := isValue_prod_inv hv
      rw [sem_pair_iff]
      refine ⟨fun ⟨r, hr, hs⟩ ⟨h₁, h₂⟩ => ?_, fun h => ?_⟩
      · rcases List.mem_append.mp hr with h | h
        · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
          exact (ih₁ hu).mp ⟨r', hr', (sem_pair_iff.mp hs).1⟩ h₁
        · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
          exact (ih₂ hw).mp ⟨r', hr', (sem_pair_iff.mp hs).2⟩ h₂
      · by_cases h₁ : p.Sem u
        · obtain ⟨r', hr', hs⟩ := (ih₂ hw).mpr fun h₂ => h ⟨h₁, h₂⟩
          exact ⟨.pair p r', List.mem_append.mpr (.inr (List.mem_map.mpr ⟨r', hr', rfl⟩)),
            sem_pair_iff.mpr ⟨h₁, hs⟩⟩
        · obtain ⟨r', hr', hs⟩ := (ih₁ hu).mpr h₁
          exact ⟨.pair r' (.wild b), List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r', hr', rfl⟩)),
            sem_pair_iff.mpr ⟨hs, hw⟩⟩
  | @base c ps hps ih =>
      intro v hv
      obtain ⟨c', us, hres, rfl, hus⟩ := isValue_base_inv hv
      by_cases hcc : c' = c
      · subst hcc
        rw [sem_base_iff]
        have ht := sem_tupleComp _ (fun i => (S.args c').get i) ps
          (fun i => comp cs (ps i) ((S.args c').get i)) (fun i => .wild ((S.args c').get i))
          (fun i v hv => ih i hv) (fun _ _ hv => hv) us hus
        refine ⟨fun ⟨r, hr, hs⟩ => ?_, fun h => ?_⟩
        · rcases List.mem_append.mp hr with h | h
          · obtain ⟨c'', hc'', rfl⟩ := List.mem_map.mp h
            exact absurd hs (not_sem_base_ne (otherCtor_iff.mp (List.mem_filter.mp hc'').2).2)
          · obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp h
            exact ht.mp ⟨qs, hqs, sem_base_iff.mp hs⟩
        · obtain ⟨qs, hqs, hs⟩ := ht.mpr h
          exact ⟨.base c' qs, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨qs, hqs, rfl⟩)),
            sem_base_iff.mpr hs⟩
      · refine ⟨fun _ => not_sem_base_ne (Ne.symm hcc), fun _ => ⟨.base c' fun i => .wild _,
          List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c', List.mem_filter.mpr
            ⟨hcs c', otherCtor_iff.mpr ⟨hres, hcc⟩⟩, rfl⟩)), sem_base_iff.mpr hus⟩⟩

/-- **A piece of the complement misses the pattern** (support; ledger G3.exact). -/
theorem disj_of_mem_comp (hcs : ∀ c, c ∈ cs) {σ : CaseSort S.Base} {p : LPat S}
    (hp : p.HasSort σ) {r : LPat S} (hr : r ∈ comp cs p σ) : Disj r p := fun _ ⟨h₁, h₂⟩ =>
  (sem_comp hcs hp ((hasSort_comp hp r hr).isValue h₁)).mp ⟨r, hr, h₁⟩ h₂

theorem disj_comp (hcs : ∀ c, c ∈ cs) (hnd : cs.Nodup) {σ : CaseSort S.Base} {p : LPat S}
    (hp : p.HasSort σ) : (comp cs p σ).Pairwise Disj := by
  induction hp with
  | wild σ => exact List.Pairwise.nil
  | void σ => exact List.pairwise_singleton _ _
  | unit => exact List.Pairwise.nil
  | @inl p a b hp' ih =>
      refine List.pairwise_append.mpr ⟨List.Pairwise.map _ (fun r r' h v ⟨h₁, h₂⟩ => ?_) ih,
        List.pairwise_singleton _ _, fun r hr r' hr' v ⟨h₁, h₂⟩ => ?_⟩
      · obtain ⟨u, rfl, h₁⟩ := h₁
        exact h u ⟨h₁, sem_inl_iff.mp h₂⟩
      · obtain ⟨r'', -, rfl⟩ := List.mem_map.mp hr
        rw [List.mem_singleton.mp hr'] at h₂
        obtain ⟨u, rfl, -⟩ := h₁
        exact not_sem_inr_inl h₂
  | @inr p a b hp' ih =>
      refine List.pairwise_cons.mpr ⟨fun r hr v ⟨h₁, h₂⟩ => ?_,
        List.Pairwise.map _ (fun r r' h v ⟨h₁, h₂⟩ => ?_) ih⟩
      · obtain ⟨r'', -, rfl⟩ := List.mem_map.mp hr
        obtain ⟨u, rfl, -⟩ := h₂
        exact not_sem_inl_inr h₁
      · obtain ⟨u, rfl, h₁⟩ := h₁
        exact h u ⟨h₁, sem_inr_iff.mp h₂⟩
  | @pair p q a b hp hq ih₁ ih₂ =>
      refine List.pairwise_append.mpr ⟨List.Pairwise.map _ (fun r r' h v ⟨h₁, h₂⟩ => ?_) ih₁,
        List.Pairwise.map _ (fun r r' h v ⟨h₁, h₂⟩ => ?_) ih₂,
        fun r hr r' hr' v ⟨h₁, h₂⟩ => ?_⟩
      · obtain ⟨u, w, rfl, h₁, -⟩ := h₁
        exact h u ⟨h₁, (sem_pair_iff.mp h₂).1⟩
      · obtain ⟨u, w, rfl, -, h₁⟩ := h₁
        exact h w ⟨h₁, (sem_pair_iff.mp h₂).2⟩
      · obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr
        obtain ⟨r₂, -, rfl⟩ := List.mem_map.mp hr'
        obtain ⟨u, w, rfl, h₁, -⟩ := h₁
        exact disj_of_mem_comp hcs hp hr₁ u ⟨h₁, (sem_pair_iff.mp h₂).1⟩
  | @base c ps hps ih =>
      have hoth : (cs.filter (otherCtor c)).Pairwise
          (· ≠ ·) := List.Pairwise.filter _ hnd
      refine List.pairwise_append.mpr ⟨List.Pairwise.map _ (fun c₁ c₂ hne v ⟨h₁, h₂⟩ => ?_) hoth,
        List.Pairwise.map _ (fun A B hAB v ⟨h₁, h₂⟩ => ?_)
          (disj_tupleComp _ ps _ _ ih fun i r hr => disj_of_mem_comp hcs (hps i) hr),
        fun r hr r' hr' v ⟨h₁, h₂⟩ => ?_⟩
      · obtain ⟨_, rfl, -⟩ := h₁
        exact not_sem_base_ne hne.symm h₂
      · obtain ⟨as, rfl, h₁⟩ := h₁
        exact hAB as ⟨h₁, sem_base_iff.mp h₂⟩
      · obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hr
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr'
        obtain ⟨_, rfl, -⟩ := h₁
        exact not_sem_base_ne (otherCtor_iff.mp (List.mem_filter.mp hc₁).2).2.symm h₂

/-- **The complement of a finite union of patterns** (support; ledger G3.exact; VIF report §1.1,
l. 67: "Distributing intersections over disjoint unions preserves disjointness"): the meets of
the pieces of each complement. -/
noncomputable def compList (cs : List S.Ctor) (σ : CaseSort S.Base) :
    List (LPat S) → List (LPat S)
  | [] => [.wild σ]
  | P :: Ps => (compList cs σ Ps).flatMap fun D => (comp cs P σ).map D.meet

theorem hasSort_compList {σ : CaseSort S.Base} :
    ∀ {Ps : List (LPat S)}, (∀ P ∈ Ps, P.HasSort σ) → ∀ D ∈ compList cs σ Ps, D.HasSort σ
  | [], _, D, hD => by rw [List.mem_singleton.mp hD]; exact .wild σ
  | P :: Ps, hPs, D, hD => by
      obtain ⟨D', hD', hD⟩ := List.mem_flatMap.mp hD
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hD
      exact hasSort_meet (hasSort_compList (fun P hP => hPs P (List.mem_cons_of_mem _ hP)) D' hD')
        (hasSort_comp (hPs P List.mem_cons_self) r hr)

theorem sem_compList (hcs : ∀ c, c ∈ cs) {σ : CaseSort S.Base} :
    ∀ {Ps : List (LPat S)}, (∀ P ∈ Ps, P.HasSort σ) → ∀ {v : Term signature}, IsValue S σ v →
      ((∃ D ∈ compList cs σ Ps, D.Sem v) ↔ ∀ P ∈ Ps, ¬ P.Sem v)
  | [], _, _, hv => ⟨fun _ _ h => absurd h List.not_mem_nil,
      fun _ => ⟨.wild σ, List.mem_singleton_self _, hv⟩⟩
  | P :: Ps, hPs, v, hv => by
      have hPs' : ∀ P ∈ Ps, P.HasSort σ := fun P hP => hPs P (List.mem_cons_of_mem _ hP)
      have hP := hPs P List.mem_cons_self
      have ih := sem_compList hcs hPs' hv
      refine ⟨fun ⟨D, hD, hs⟩ => ?_, fun h => ?_⟩
      · obtain ⟨D', hD', hD⟩ := List.mem_flatMap.mp hD
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hD
        have hm := (sem_meet (hasSort_compList hPs' D' hD') (hasSort_comp hP r hr) hv).mp hs
        intro P' hP'
        rcases List.mem_cons.mp hP' with rfl | hP'
        · exact (sem_comp hcs hP hv).mp ⟨r, hr, hm.2⟩
        · exact ih.mp ⟨D', hD', hm.1⟩ P' hP'
      · obtain ⟨D', hD', hs'⟩ := ih.mpr fun P' hP' => h P' (List.mem_cons_of_mem _ hP')
        obtain ⟨r, hr, hs⟩ := (sem_comp hcs hP hv).mpr (h P List.mem_cons_self)
        exact ⟨D'.meet r, List.mem_flatMap.mpr ⟨D', hD', List.mem_map.mpr ⟨r, hr, rfl⟩⟩,
          (sem_meet (hasSort_compList hPs' D' hD') (hasSort_comp hP r hr) hv).mpr ⟨hs', hs⟩⟩

theorem disj_compList (hcs : ∀ c, c ∈ cs) (hnd : cs.Nodup) {σ : CaseSort S.Base} :
    ∀ {Ps : List (LPat S)}, (∀ P ∈ Ps, P.HasSort σ) → (compList cs σ Ps).Pairwise Disj
  | [], _ => List.pairwise_singleton _ _
  | P :: Ps, hPs => by
      have hPs' : ∀ P ∈ Ps, P.HasSort σ := fun P hP => hPs P (List.mem_cons_of_mem _ hP)
      have hP := hPs P List.mem_cons_self
      have hmeet : ∀ D ∈ compList cs σ Ps, ∀ r ∈ comp cs P σ, ∀ v, (D.meet r).Sem v →
          D.Sem v ∧ r.Sem v := fun D hD r hr v hs =>
        (sem_meet (hasSort_compList hPs' D hD) (hasSort_comp hP r hr)
          ((hasSort_meet (hasSort_compList hPs' D hD) (hasSort_comp hP r hr)).isValue hs)).mp hs
      refine List.pairwise_flatMap.mpr ⟨fun D hD => ?_, ?_⟩
      · refine List.pairwise_map.mpr ((disj_comp hcs hnd hP).imp_of_mem fun hr hr' h v ⟨h₁, h₂⟩ =>
          h v ⟨(hmeet D hD _ hr v h₁).2, (hmeet D hD _ hr' v h₂).2⟩)
      · refine (disj_compList hcs hnd hPs').imp_of_mem fun hD hD' h E hE E' hE' v ⟨h₁, h₂⟩ => ?_
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hE
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hE'
        exact h v ⟨(hmeet _ hD r hr v h₁).1, (hmeet _ hD' r' hr' v h₂).1⟩

/-! ### Guards of patterns -/

/-- **A pattern with no empty part** (support; ledger G3.exact). -/
def VoidFree : LPat S → Prop
  | .wild _ => True
  | .void => False
  | .unit => True
  | .inl p => p.VoidFree
  | .inr p => p.VoidFree
  | .pair p q => p.VoidFree ∧ q.VoidFree
  | .base _ ps => ∀ i, (ps i).VoidFree

/-- **A pattern with an empty part stands for no value** (support; ledger G3.exact). -/
theorem not_sem_of_not_voidFree : ∀ {p : LPat S}, ¬ p.VoidFree → ∀ v, ¬ p.Sem v
  | .wild _, h, _, _ => h trivial
  | .void, _, _, hs => hs
  | .unit, h, _, _ => h trivial
  | .inl p, h, _, ⟨a, _, hs⟩ => not_sem_of_not_voidFree (p := p) h a hs
  | .inr p, h, _, ⟨a, _, hs⟩ => not_sem_of_not_voidFree (p := p) h a hs
  | .pair p _, h, _, ⟨a, b, _, h₁, h₂⟩ => by
      by_cases hp : p.VoidFree
      · exact not_sem_of_not_voidFree (fun hq => h ⟨hp, hq⟩) b h₂
      · exact not_sem_of_not_voidFree hp a h₁
  | .base _ ps, h, _, ⟨as, _, hs⟩ =>
      h fun i => Classical.byContradiction fun hi => not_sem_of_not_voidFree hi (as i) (hs i)

end LPat

/-- **The sort context of a tuple of guards** (support; ledger G3.exact): the variable `n·y + i`
of the tuple is the variable `y` of its `i`-th guard. -/
def ctxTuple (n : Nat) (Γs : Fin n → SortCtx S) : SortCtx S :=
  fun y => if h : y % n < n then Γs ⟨y % n, h⟩ (y / n) else none

/-- **The `i`-th guard of a tuple, its variable `y` renamed `n·y + i`** (support; ledger G3.exact).
-/
def renTuple (n i : Nat) (g : Term signature) : Term signature :=
  Term.subst (fun y => .var (n * y + i)) g

theorem tuple_index {n i y : Nat} (hi : i < n) : (n * y + i) % n = i ∧ (n * y + i) / n = y :=
  ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi],
    by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]⟩

theorem ctxTuple_apply {n : Nat} (Γs : Fin n → SortCtx S) (i : Fin n) (y : Nat) :
    ctxTuple n Γs (n * y + i) = Γs i y := by
  obtain ⟨h₁, h₂⟩ := tuple_index (y := y) i.isLt
  have hlt : (n * y + i) % n < n := by rw [h₁]; exact i.isLt
  have hi : (⟨(n * y + i) % n, hlt⟩ : Fin n) = i := Fin.ext h₁
  unfold ctxTuple
  rw [dite_eq_left hlt, hi, h₂]

/-- **A renamed guard keeps its sort** (support; ledger G3.exact). -/
theorem inT_renTuple {n : Nat} {Γs : Fin n → SortCtx S} {i : Fin n} {σ : CaseSort S.Base}
    {g : Term signature} (hg : InT S (Γs i) σ g) : InT S (ctxTuple n Γs) σ (renTuple n i g) :=
  InTWith.subst hg fun y _ hy => .var ⟨(ctxTuple_apply Γs i y).trans hy.1, hy.2⟩

/-- **The instances of a tuple of renamed guards are the tuples of their instances** (support;
ledger G3.exact): the renamings keep the guards' variables apart, so one substitution is a family
of substitutions. -/
theorem instanceSet_tuple_iff {n : Nat} (Γs : Fin n → SortCtx S) (gs us : Fin n → Term signature) :
    (∃ θ, ClosedSorted S (ctxTuple n Γs) θ ∧
        ∀ i : Fin n, Term.subst θ (renTuple n i (gs i)) = us i) ↔
      ∀ i, InstanceSet S (Γs i) (gs i) (us i) := by
  constructor
  · rintro ⟨θ, hθ, he⟩ i
    refine ⟨fun y => θ (n * y + i), fun y s hy => hθ _ s ((ctxTuple_apply Γs i y).trans hy), ?_⟩
    rw [← he i]
    unfold renTuple
    rw [SourceDualDescent.subst_subst]
    rfl
  · intro h
    obtain ⟨θs, hθs⟩ := exists_fin_family h
    refine ⟨fun y => if hy : y % n < n then θs ⟨y % n, hy⟩ (y / n) else .var y, fun y s hy => ?_,
      fun i => ?_⟩
    · unfold ctxTuple at hy
      by_cases hn : y % n < n
      · rw [dite_eq_left hn] at hy
        show IsValue S s (if hy : y % n < n then θs ⟨y % n, hy⟩ (y / n) else .var y)
        rw [dite_eq_left hn]
        exact (hθs ⟨y % n, hn⟩).1 _ s hy
      · rw [dite_eq_right hn] at hy
        cases hy
    · rw [← (hθs i).2]
      unfold renTuple
      rw [SourceDualDescent.subst_subst]
      refine Term.subst_congr_hasVar _ _ fun y _ => ?_
      obtain ⟨h₁, h₂⟩ := tuple_index (y := y) i.isLt
      have hlt : (n * y + i) % n < n := by rw [h₁]; exact i.isLt
      have hi : (⟨(n * y + i) % n, hlt⟩ : Fin n) = i := Fin.ext h₁
      show (if hy : (n * y + i) % n < n then θs ⟨(n * y + i) % n, hy⟩ ((n * y + i) / n)
        else .var (n * y + i)) = θs i y
      rw [dite_eq_left hlt, hi, h₂]

namespace LPat

/-- **The guard of a pattern** (support; ledger G3.exact): its anonymous variables named apart, by
the tuple renamings, with their sorts. A guard of `T_σ` whose instances are the pattern's values,
for a pattern of sort `σ` with no empty part (`inT_toGuard`, `instanceSet_toGuard_iff`). -/
noncomputable def toGuard : LPat S → SortCtx S × Term signature
  | .wild σ => (genericCtx σ, .var 0)
  | .void => (fun _ => none, .var 0)
  | .unit => (fun _ => none, unitTerm)
  | .inl p => ((toGuard p).1, inlTerm (toGuard p).2)
  | .inr p => ((toGuard p).1, inrTerm (toGuard p).2)
  | .pair p q => (ctxTuple 2 fun i => if i.val = 0 then (toGuard p).1 else (toGuard q).1,
      pairTerm (renTuple 2 0 (toGuard p).2) (renTuple 2 1 (toGuard q).2))
  | .base c ps => (ctxTuple (S.args c).length fun i => (toGuard (ps i)).1,
      baseTerm S c fun i => renTuple (S.args c).length i (toGuard (ps i)).2)

/-- **The guard is in `T_σ`** (support; ledger G3.exact), at inhabited bases. -/
theorem inT_toGuard (hB : BasesInhabited S) {σ : CaseSort S.Base} {p : LPat S}
    (hp : p.HasSort σ) : p.VoidFree → InT S p.toGuard.1 σ p.toGuard.2 := by
  induction hp with
  | wild σ => exact fun _ => inT_genericPoint (sortInhabited_of_bases hB σ)
  | void σ => exact fun h => h.elim
  | unit => exact fun _ => InTWith.unit
  | inl _ ih => exact fun h => InTWith.inl (ih h)
  | inr _ ih => exact fun h => InTWith.inr (ih h)
  | @pair p q a b _ _ ih₁ ih₂ =>
      intro h
      exact InTWith.pair
        (inT_renTuple (Γs := fun i : Fin 2 => if i.val = 0 then p.toGuard.1 else q.toGuard.1)
          (i := 0) (ih₁ h.1))
        (inT_renTuple (Γs := fun i : Fin 2 => if i.val = 0 then p.toGuard.1 else q.toGuard.1)
          (i := 1) (ih₂ h.2))
  | @base c ps _ ih =>
      intro h
      exact InTWith.base fun i =>
        inT_renTuple (Γs := fun i => (ps i).toGuard.1) (ih i (h i))

/-- **The guard's instances are the pattern's values** (support; ledger G3.exact). -/
theorem instanceSet_toGuard_iff (hB : BasesInhabited S) {σ : CaseSort S.Base} {p : LPat S}
    (hp : p.HasSort σ) : p.VoidFree → ∀ v, InstanceSet S p.toGuard.1 p.toGuard.2 v ↔ p.Sem v := by
  induction hp with
  | wild σ => exact fun _ v => instanceSet_genericPoint_iff (sortInhabited_of_bases hB σ) v
  | void σ => exact fun h => h.elim
  | unit =>
      intro _ v
      constructor
      · rintro ⟨θ, -, rfl⟩
        exact subst_unitTerm θ
      · rintro rfl
        refine ⟨fun y => .var y, fun y s h => ?_, subst_unitTerm _⟩
        have h' : (none : Option (CaseSort S.Base)) = some s := h
        cases h'
  | @inl p a b _ ih =>
      intro h v
      constructor
      · rintro ⟨θ, hθ, rfl⟩
        exact ⟨_, rfl, (ih h _).mp ⟨θ, hθ, rfl⟩⟩
      · rintro ⟨u, rfl, hu⟩
        obtain ⟨θ, hθ, rfl⟩ := (ih h u).mpr hu
        exact ⟨θ, hθ, rfl⟩
  | @inr p a b _ ih =>
      intro h v
      constructor
      · rintro ⟨θ, hθ, rfl⟩
        exact ⟨_, rfl, (ih h _).mp ⟨θ, hθ, rfl⟩⟩
      · rintro ⟨u, rfl, hu⟩
        obtain ⟨θ, hθ, rfl⟩ := (ih h u).mpr hu
        exact ⟨θ, hθ, rfl⟩
  | @pair p q a b _ _ ih₁ ih₂ =>
      intro h v
      let Γs : Fin 2 → SortCtx S := fun i => if i.val = 0 then p.toGuard.1 else q.toGuard.1
      let gs : Fin 2 → Term signature := fun i => if i.val = 0 then p.toGuard.2 else q.toGuard.2
      have key := fun us : Fin 2 → Term signature => instanceSet_tuple_iff Γs gs us
      constructor
      · rintro ⟨θ, hθ, rfl⟩
        have := (key fun i => Term.subst θ (renTuple 2 i (gs i))).mp ⟨θ, hθ, fun _ => rfl⟩
        refine ⟨_, _, subst_pairTerm θ _ _, (ih₁ h.1 _).mp (this 0), (ih₂ h.2 _).mp (this 1)⟩
      · rintro ⟨u, w, rfl, hu, hw⟩
        obtain ⟨θ, hθ, he⟩ := (key fun i => if i.val = 0 then u else w).mpr fun i => by
          match i with
          | ⟨0, _⟩ => exact (ih₁ h.1 u).mpr hu
          | ⟨1, _⟩ => exact (ih₂ h.2 w).mpr hw
        have e₀ : Term.subst θ (renTuple 2 0 p.toGuard.2) = u := he 0
        have e₁ : Term.subst θ (renTuple 2 1 q.toGuard.2) = w := he 1
        exact ⟨θ, hθ, (subst_pairTerm θ _ _).trans (by rw [e₀, e₁])⟩
  | @base c ps _ ih =>
      intro h v
      have key := instanceSet_tuple_iff (fun i => (ps i).toGuard.1) (fun i => (ps i).toGuard.2)
      constructor
      · rintro ⟨θ, hθ, rfl⟩
        have := (key fun i => Term.subst θ (renTuple _ i (ps i).toGuard.2)).mp ⟨θ, hθ, fun _ => rfl⟩
        exact ⟨_, subst_baseTerm θ c _, fun i => (ih i (h i) _).mp (this i)⟩
      · rintro ⟨us, rfl, hus⟩
        obtain ⟨θ, hθ, he⟩ := (key us).mpr fun i => (ih i (h i) (us i)).mpr (hus i)
        exact ⟨θ, hθ, (subst_baseTerm θ c _).trans (congrArg (baseTerm S c) (funext he))⟩

/-- **`p` has no empty part, decided** (support; ledger G3.exact), classically. -/
noncomputable def voidFreeB (p : LPat S) : Bool := @decide p.VoidFree (Classical.propDecidable _)

theorem voidFreeB_iff {p : LPat S} : p.voidFreeB = true ↔ p.VoidFree :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

end LPat

/-! ### A term whose repeated variables have finite sorts is a finite union of patterns -/

section LinearTerms

/-- **At most one occurrence in a flattened family: at most one in each member, and in one member
only** (support; ledger G3.exact). -/
theorem count_flatten_ofFn_le_one {y : Nat} : ∀ {n : Nat} (f : Fin n → List Nat),
    (List.ofFn f).flatten.count y ≤ 1 →
      (∀ i, (f i).count y ≤ 1) ∧ ∀ i j, i ≠ j → y ∈ f i → y ∈ f j → False
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, f, h => by
      rw [List.ofFn_succ, List.flatten_cons, List.count_append] at h
      obtain ⟨ih₁, ih₂⟩ := count_flatten_ofFn_le_one (y := y) (fun i => f i.succ) (by omega)
      have hrest : ∀ j : Fin n, y ∈ f j.succ →
          1 ≤ ((List.ofFn fun i => f i.succ).flatten).count y := fun j hj =>
        List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩)
      refine ⟨fun i => ?_, fun i j hij hi hj => ?_⟩
      · induction i using Fin.cases with
        | zero => omega
        | succ k => exact ih₁ k
      · induction i using Fin.cases with
        | zero =>
            induction j using Fin.cases with
            | zero => exact hij rfl
            | succ k =>
                have h₁ := List.count_pos_iff.mpr hi
                have h₂ := hrest k hj
                omega
        | succ k =>
            induction j using Fin.cases with
            | zero =>
                have h₁ := List.count_pos_iff.mpr hj
                have h₂ := hrest k hi
                omega
            | succ l => exact ih₂ k l (fun e => hij (congrArg Fin.succ e)) hi hj

/-- **A linear application has linear arguments, with no variable in two of them** (support;
ledger G3.exact). -/
theorem linear_app {h : Head signature} {args : Fin h.arity → Term signature}
    (hl : ∀ y, (varOccurrences (.app h args)).count y ≤ 1) :
    (∀ i y, (varOccurrences (args i)).count y ≤ 1) ∧
      ∀ i j y, i ≠ j → (args i).HasVar y → (args j).HasVar y → False :=
  ⟨fun i y => (count_flatten_ofFn_le_one (fun i => varOccurrences (args i)) (hl y)).1 i,
    fun i j y hij hi hj => (count_flatten_ofFn_le_one (fun i => varOccurrences (args i))
      (hl y)).2 i j hij (mem_varOccurrences_iff.mpr hi) (mem_varOccurrences_iff.mpr hj)⟩

/-- **A linear tuple has linear components, with no variable in two of them** (support; ledger
G3.exact). -/
theorem linear_argsTerm : ∀ (n : Nat) {us : Fin n → Term signature},
    (∀ y, (varOccurrences (argsTerm n us)).count y ≤ 1) →
      (∀ i y, (varOccurrences (us i)).count y ≤ 1) ∧
        ∀ i j y, i ≠ j → (us i).HasVar y → (us j).HasVar y → False
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | 1, us, h => ⟨fun i y => by
        have : i = 0 := Fin.ext (by omega)
        subst this
        exact h y,
      fun i j _ hij _ _ => hij (Fin.ext (by omega))⟩
  | n + 2, us, h => by
      obtain ⟨h₁, h₂⟩ := linear_app (h := .plain 1)
        (args := fun i => if i.val = 0 then us 0 else argsTerm (n + 1) fun i => us i.succ) h
      have hu0 : ∀ y, (varOccurrences (us 0)).count y ≤ 1 := h₁ ⟨0, by decide⟩
      have hrest : ∀ y, (varOccurrences (argsTerm (n + 1) fun i => us i.succ)).count y ≤ 1 :=
        h₁ ⟨1, by decide⟩
      obtain ⟨ih₁, ih₂⟩ := linear_argsTerm (n + 1) hrest
      have hdisj : ∀ y (k : Fin (n + 1)), (us 0).HasVar y → (us k.succ).HasVar y → False :=
        fun y k h0 hk => h₂ ⟨0, by decide⟩ ⟨1, by decide⟩ y (by decide) h0
          (hasVar_argsTerm _ (fun i => us i.succ) k hk)
      refine ⟨fun i => ?_, fun i j y hij hi hj => ?_⟩
      · induction i using Fin.cases with
        | zero => exact hu0
        | succ k => exact ih₁ k
      · induction i using Fin.cases with
        | zero =>
            induction j using Fin.cases with
            | zero => exact hij rfl
            | succ k => exact hdisj y k hi hj
        | succ k =>
            induction j using Fin.cases with
            | zero => exact hdisj y k hj hi
            | succ l => exact ih₂ k l y (fun e => hij (congrArg Fin.succ e)) hi hj

/-- **A linear term of `T_σ` is a pattern** (support; ledger G3.exact; VIF report §1.1, l. 63):
its instances are the values of one linear pattern of sort `σ`, its variables made anonymous. -/
theorem exists_lpat_of_linear (hB : BasesInhabited S) {Γ : SortCtx S} {σ : CaseSort S.Base}
    {t : Term signature} (ht : InT S Γ σ t) :
    (∀ y, (varOccurrences t).count y ≤ 1) →
      ∃ P : LPat S, P.HasSort σ ∧ ∀ v, InstanceSet S Γ t v ↔ P.Sem v := by
  induction ht with
  | @var x s hv =>
      intro _
      refine ⟨.wild s, .wild s, fun v => ⟨isValue_of_instanceSet (.var hv), fun h => ?_⟩⟩
      refine ⟨fun y => if y = x then v else valueSubst hB Γ y, fun y s' hy => ?_, ite_eq_left rfl⟩
      show IsValue S s' (if y = x then v else valueSubst hB Γ y)
      by_cases hyx : y = x
      · subst hyx
        rw [ite_eq_left rfl]
        cases Option.some.inj (hv.1.symm.trans hy)
        exact h
      · rw [ite_eq_right hyx]
        exact closedSorted_valueSubst hB Γ y s' hy
  | unit =>
      intro _
      exact ⟨.unit, .unit, fun v => ⟨fun ⟨θ, _, e⟩ => e.symm.trans (subst_unitTerm θ),
        fun h => ⟨valueSubst hB Γ, closedSorted_valueSubst hB Γ, (subst_unitTerm _).trans h.symm⟩⟩⟩
  | @inl a b u _ ih =>
      intro hl
      obtain ⟨P, hP, hPs⟩ := ih ((linear_app hl).1 ⟨0, lt_arity_of_six_le
        (GenCtor.six_le_symbol .inl)⟩)
      refine ⟨.inl P, .inl hP, fun v => ⟨fun ⟨θ, hθ, e⟩ => ⟨_, e.symm, (hPs _).mp ⟨θ, hθ, rfl⟩⟩,
        fun ⟨w, e, hw⟩ => ?_⟩⟩
      obtain ⟨θ, hθ, rfl⟩ := (hPs w).mpr hw
      exact ⟨θ, hθ, e.symm⟩
  | @inr a b u _ ih =>
      intro hl
      obtain ⟨P, hP, hPs⟩ := ih ((linear_app hl).1 ⟨0, lt_arity_of_six_le
        (GenCtor.six_le_symbol .inr)⟩)
      refine ⟨.inr P, .inr hP, fun v => ⟨fun ⟨θ, hθ, e⟩ => ⟨_, e.symm, (hPs _).mp ⟨θ, hθ, rfl⟩⟩,
        fun ⟨w, e, hw⟩ => ?_⟩⟩
      obtain ⟨θ, hθ, rfl⟩ := (hPs w).mpr hw
      exact ⟨θ, hθ, e.symm⟩
  | @pair a b u w _ _ ih₁ ih₂ =>
      intro hl
      have hl' := (linear_app hl).1 ⟨0, lt_arity_of_six_le (GenCtor.six_le_symbol .pair)⟩
      obtain ⟨hd₁, hd₂⟩ := linear_app (h := .plain 1)
        (args := fun i => if i.val = 0 then u else w) hl'
      have hdisj : ∀ y, u.HasVar y → w.HasVar y → False := fun y h₁ h₂ =>
        hd₂ ⟨0, by decide⟩ ⟨1, by decide⟩ y (by decide) h₁ h₂
      obtain ⟨P, hP, hPs⟩ := ih₁ (hd₁ ⟨0, by decide⟩)
      obtain ⟨Q, hQ, hQs⟩ := ih₂ (hd₁ ⟨1, by decide⟩)
      refine ⟨.pair P Q, .pair hP hQ, fun v => ⟨?_, ?_⟩⟩
      · rintro ⟨θ, hθ, rfl⟩
        exact ⟨_, _, subst_pairTerm θ u w, (hPs _).mp ⟨θ, hθ, rfl⟩, (hQs _).mp ⟨θ, hθ, rfl⟩⟩
      · rintro ⟨a', b', rfl, ha, hb⟩
        obtain ⟨θ₁, hθ₁, rfl⟩ := (hPs a').mpr ha
        obtain ⟨θ₂, hθ₂, rfl⟩ := (hQs b').mpr hb
        refine ⟨fun y => if y ∈ varOccurrences u then θ₁ y else θ₂ y, fun y s hy => ?_, ?_⟩
        · show IsValue S s (if y ∈ varOccurrences u then θ₁ y else θ₂ y)
          by_cases h : y ∈ varOccurrences u
          · rw [ite_eq_left h]
            exact hθ₁ y s hy
          · rw [ite_eq_right h]
            exact hθ₂ y s hy
        · rw [subst_pairTerm]
          congr 1
          · exact Term.subst_congr_hasVar _ _ fun y hy =>
              ite_eq_left (mem_varOccurrences_iff.mpr hy)
          · exact Term.subst_congr_hasVar _ _ fun y hy =>
              ite_eq_right fun hu => hdisj y (mem_varOccurrences_iff.mp hu) hy
  | @base c us _ ih =>
      intro hl
      obtain ⟨hl₁, hl₂⟩ := linear_argsTerm _
        ((linear_app hl).1 ⟨0, lt_arity_of_six_le (six_le_baseSymbol _)⟩)
      obtain ⟨Ps, hPs⟩ := exists_fin_family fun i => ih i (hl₁ i)
      refine ⟨.base c Ps, .base fun i => (hPs i).1, fun v => ⟨?_, ?_⟩⟩
      · rintro ⟨θ, hθ, rfl⟩
        exact ⟨_, subst_baseTerm θ c us, fun i => ((hPs i).2 _).mp ⟨θ, hθ, rfl⟩⟩
      · rintro ⟨as, rfl, has⟩
        obtain ⟨θs, hθs⟩ := exists_fin_family fun i => ((hPs i).2 (as i)).mpr (has i)
        classical
        refine ⟨fun y => if h : ∃ i, (us i).HasVar y then θs (Classical.choose h) y
          else valueSubst hB Γ y, fun y s hy => ?_, ?_⟩
        · show IsValue S s (if h : ∃ i, (us i).HasVar y then θs (Classical.choose h) y
            else valueSubst hB Γ y)
          by_cases h : ∃ i, (us i).HasVar y
          · rw [dite_eq_left h]
            exact (hθs _).1 y s hy
          · rw [dite_eq_right h]
            exact closedSorted_valueSubst hB Γ y s hy
        · rw [subst_baseTerm]
          refine congrArg (baseTerm S c) (funext fun i => ?_)
          rw [← (hθs i).2]
          refine Term.subst_congr_hasVar _ _ fun y hy => ?_
          have h : ∃ j, (us j).HasVar y := ⟨i, hy⟩
          show (if h : ∃ i, (us i).HasVar y then θs (Classical.choose h) y
            else valueSubst hB Γ y) = θs i y
          rw [dite_eq_left h]
          by_cases hji : Classical.choose h = i
          · rw [hji]
          · exact (hl₂ _ _ y hji (Classical.choose_spec h) hy).elim

/-- **The variables of a value** (support; ledger S0.pres): none. -/
theorem varOccurrences_eq_nil_of_isValue {σ : CaseSort S.Base} {c : Term signature}
    (hc : IsValue S σ c) : varOccurrences c = [] :=
  eq_nil_of_forall_not_mem fun _ hz =>
    Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue hc) _ (mem_varOccurrences_iff.mp hz)

/-- **Substituting a closed term for `y` removes `y`'s occurrences** (support; ledger G3.exact). -/
theorem varOccurrences_subst_closed {y : Nat} {c : Term signature}
    (hc : varOccurrences c = []) (t : Term signature) :
    varOccurrences (Term.subst (fun z => if z = y then c else .var z) t) =
      (varOccurrences t).filter fun z => !(z == y) := by
  induction t with
  | var z =>
      show varOccurrences (if z = y then c else .var z) = [z].filter fun z => !(z == y)
      by_cases hz : z = y
      · rw [ite_eq_left hz, hc]
        subst hz
        simp
      · rw [ite_eq_right hz]
        show [z] = [z].filter fun z => !(z == y)
        simp [hz]
  | app h args ih =>
      show (List.ofFn fun i => varOccurrences (Term.subst _ (args i))).flatten =
        ((List.ofFn fun i => varOccurrences (args i)).flatten).filter _
      rw [List.filter_flatten, List.map_ofFn]
      exact congrArg (fun F => (List.ofFn F).flatten) (funext ih)

/-- **A term whose repeated variables have finite sorts is a finite union of patterns, read at the
term** (support; ledger G3.exact; IF report §1.3, l. 180, "Sharing of finite-sort variables expands
into finitely many linear terms"; VIF report §1.1, l. 66): by induction on its variable
occurrences, a repeated variable `y` of a finite sort is replaced, value by value, by the values of
its sort. The hypothesis is read at the term only: a closed value put for `y` removes `y`'s
occurrences and keeps the others' (`varOccurrences_subst_closed`), so the substituted term repeats
only variables that the term repeats. `exists_lpats` is its form with the hypothesis for every
term of the sort. -/
theorem exists_lpats_at (hB : BasesInhabited S) {τ : CaseSort S.Base} {Γ : SortCtx S} :
    ∀ (n : Nat) (t : Term signature), (varOccurrences t).length ≤ n → InT S Γ τ t →
      (∀ y s, Γ y = some s → 2 ≤ (varOccurrences t).count y → FiniteSort S s) →
      ∃ A : List (LPat S), (∀ P ∈ A, P.HasSort τ) ∧ ∀ v, InstanceSet S Γ t v ↔ ∃ P ∈ A, P.Sem v
  | n, t, hlen, ht, hfin => by
      by_cases hlin : ∀ y, (varOccurrences t).count y ≤ 1
      · obtain ⟨P, hP, hPs⟩ := exists_lpat_of_linear hB ht hlin
        exact ⟨[P], fun Q hQ => (List.mem_singleton.mp hQ) ▸ hP, fun v => (hPs v).trans
          ⟨fun h => ⟨P, List.mem_singleton_self _, h⟩,
            fun ⟨Q, hQ, h⟩ => (List.mem_singleton.mp hQ) ▸ h⟩⟩
      · obtain ⟨y, hy⟩ : ∃ y, 2 ≤ (varOccurrences t).count y :=
          Classical.byContradiction fun h => hlin fun y => Nat.le_of_lt_succ
            (Nat.lt_of_not_le fun h' => h ⟨y, h'⟩)
        have hyt : t.HasVar y := mem_varOccurrences_iff.mp (List.count_pos_iff.mp (by omega))
        obtain ⟨s, hs⟩ := InTWith.exists_of_hasVar ht hyt
        obtain ⟨l, hl⟩ := hfin y s hs.1 hy
        have hcl := List.count_le_length (a := y) (l := varOccurrences t)
        have hlen₀ : 0 < n := by omega
        let tc : Term signature → Term signature := fun c =>
          Term.subst (fun z => if z = y then c else .var z) t
        have htc : ∀ c, IsValue S s c → InT S Γ τ (tc c) := fun c hc =>
          InTWith.subst ht fun z s' hz => by
            show InTWith S _ s' (if z = y then c else .var z)
            by_cases hzy : z = y
            · subst hzy
              rw [ite_eq_left rfl]
              cases Option.some.inj (hs.1.symm.trans hz.1)
              exact InTWith.mono (fun _ _ h => h.elim) hc
            · rw [ite_eq_right hzy]
              exact .var hz
        have hlenc : ∀ c, IsValue S s c → (varOccurrences (tc c)).length ≤ n - 1 := fun c hc => by
          rw [varOccurrences_subst_closed (varOccurrences_eq_nil_of_isValue hc)]
          have : ((varOccurrences t).filter fun z => !(z == y)).length <
              (varOccurrences t).length :=
            List.length_filter_lt_length_iff_exists.mpr
              ⟨y, mem_varOccurrences_iff.mpr hyt, by simp⟩
          omega
        have hfinc : ∀ c, IsValue S s c → ∀ y' s', Γ y' = some s' →
            2 ≤ (varOccurrences (tc c)).count y' → FiniteSort S s' := fun c hc y' s' hy' h2 =>
          hfin y' s' hy' (Nat.le_trans h2 (by
            rw [varOccurrences_subst_closed (varOccurrences_eq_nil_of_isValue hc)]
            exact List.filter_sublist.count_le y'))
        have hcomb : ∀ l' : List (Term signature), ∃ A : List (LPat S), (∀ P ∈ A, P.HasSort τ) ∧
            ∀ v, (∃ c ∈ l', IsValue S s c ∧ InstanceSet S Γ (tc c) v) ↔ ∃ P ∈ A, P.Sem v := by
          intro l'
          induction l' with
          | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ =>
              ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil,
                fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩⟩
          | cons c l' ihl =>
              obtain ⟨A', hA', hA's⟩ := ihl
              by_cases hc : IsValue S s c
              · obtain ⟨Ac, hAc, hAcs⟩ :=
                  exists_lpats_at hB (n - 1) (tc c) (hlenc c hc) (htc c hc) (hfinc c hc)
                refine ⟨Ac ++ A', fun P hP => (List.mem_append.mp hP).elim (hAc P) (hA' P),
                  fun v => ⟨?_, ?_⟩⟩
                · rintro ⟨c', hc', hv', hinst⟩
                  rcases List.mem_cons.mp hc' with rfl | hc'
                  · obtain ⟨P, hP, hs'⟩ := (hAcs v).mp hinst
                    exact ⟨P, List.mem_append_left _ hP, hs'⟩
                  · obtain ⟨P, hP, hs'⟩ := (hA's v).mp ⟨c', hc', hv', hinst⟩
                    exact ⟨P, List.mem_append_right _ hP, hs'⟩
                · rintro ⟨P, hP, hs'⟩
                  rcases List.mem_append.mp hP with hP | hP
                  · exact ⟨c, List.mem_cons_self, hc, (hAcs v).mpr ⟨P, hP, hs'⟩⟩
                  · obtain ⟨c', hc', hv', hinst⟩ := (hA's v).mpr ⟨P, hP, hs'⟩
                    exact ⟨c', List.mem_cons_of_mem _ hc', hv', hinst⟩
              · refine ⟨A', hA', fun v => ⟨?_, fun h => ?_⟩⟩
                · rintro ⟨c', hc', hv', hinst⟩
                  rcases List.mem_cons.mp hc' with rfl | hc'
                  · exact absurd hv' hc
                  · exact (hA's v).mp ⟨c', hc', hv', hinst⟩
                · obtain ⟨c', hc', hv', hinst⟩ := (hA's v).mpr h
                  exact ⟨c', List.mem_cons_of_mem _ hc', hv', hinst⟩
        obtain ⟨A, hA, hAs⟩ := hcomb l
        refine ⟨A, hA, fun v => Iff.trans ?_ (hAs v)⟩
        constructor
        · rintro ⟨θ, hθ, rfl⟩
          have hθy : IsValue S s (θ y) := hθ y s hs.1
          refine ⟨θ y, hl _ hθy, hθy, θ, hθ, ?_⟩
          show Term.subst θ (Term.subst _ t) = Term.subst θ t
          rw [SourceDualDescent.subst_subst]
          refine Term.subst_congr_hasVar _ _ fun z _ => ?_
          show Term.subst θ (if z = y then θ y else .var z) = θ z
          by_cases hzy : z = y
          · subst hzy
            rw [ite_eq_left rfl]
            exact LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hθy) θ
          · rw [ite_eq_right hzy]
            rfl
        · rintro ⟨c, -, hc, θ', hθ', rfl⟩
          refine ⟨fun z => if z = y then c else θ' z, fun z s' hz => ?_, ?_⟩
          · show IsValue S s' (if z = y then c else θ' z)
            by_cases hzy : z = y
            · subst hzy
              rw [ite_eq_left rfl]
              cases Option.some.inj (hs.1.symm.trans hz)
              exact hc
            · rw [ite_eq_right hzy]
              exact hθ' z s' hz
          · show Term.subst _ t = Term.subst θ' (Term.subst _ t)
            rw [SourceDualDescent.subst_subst]
            refine Term.subst_congr_hasVar _ _ fun z _ => ?_
            show (if z = y then c else θ' z) = Term.subst θ' (if z = y then c else .var z)
            by_cases hzy : z = y
            · rw [ite_eq_left hzy, ite_eq_left hzy]
              exact (LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc) θ').symm
            · rw [ite_eq_right hzy, ite_eq_right hzy]
              rfl
  termination_by n => n
  decreasing_by omega

/-- **A term whose repeated variables have finite sorts is a finite union of patterns** (support;
ledger G3.exact; IF report §1.3, l. 180, "Sharing of finite-sort variables expands into finitely
many linear terms"; VIF report §1.1, l. 66): `exists_lpats_at`, with the hypothesis for every term
of the sort read at the given term. -/
theorem exists_lpats (hB : BasesInhabited S) {τ : CaseSort S.Base} {Γ : SortCtx S}
    (hfin : ∀ t, InT S Γ τ t → ∀ y s, Γ y = some s → 2 ≤ (varOccurrences t).count y →
      FiniteSort S s) :
    ∀ (n : Nat) (t : Term signature), (varOccurrences t).length ≤ n → InT S Γ τ t →
      ∃ A : List (LPat S), (∀ P ∈ A, P.HasSort τ) ∧ ∀ v, InstanceSet S Γ t v ↔ ∃ P ∈ A, P.Sem v :=
  fun n t hlen ht => exists_lpats_at hB n t hlen ht (hfin t ht)

end LinearTerms

/-! ## (iii) ⇒ (ii), and IF's exactness theorem -/

section Exactness

/-- **A list with the same members and no repetition** (support; ledger G3.exact), classically. -/
theorem exists_nodup_mem {α : Type} : ∀ l : List α, ∃ l' : List α, l'.Nodup ∧ ∀ a, a ∈ l' ↔ a ∈ l
  | [] => ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | a :: l => by
      obtain ⟨l', hnd, hmem⟩ := exists_nodup_mem l
      by_cases ha : a ∈ l'
      · exact ⟨l', hnd, fun b => ⟨fun h => List.mem_cons_of_mem _ ((hmem b).mp h),
          fun h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hmem b).mpr⟩⟩
      · exact ⟨a :: l', List.nodup_cons.mpr ⟨ha, hnd⟩, fun b => by
          rw [List.mem_cons, List.mem_cons, hmem]⟩

variable {τ : CaseSort S.Base}

/-- **(iii) ⇒ (ii) at one term: with no repeated variable of an infinite sort, its complement is
empty or realisable** (generated; ledger G3.exact, given S0.*; IF report §1.3, ll. 178–181; VIF
report §1.1, ll. 62–68): over a finite signature with inhabited bases. The term is a finite union
of linear patterns (`exists_lpats_at`, its repeated variables having finite sorts); the complement
of that union in `V_τ` is a finite list of pairwise disjoint linear patterns (`LPat.compList`, with
the finitely many constructors listed once); with their empty ones dropped, their guards are a
nonempty, well-sorted, pairwise non-unifiable family, or there is none and the complement is empty.
It reads (iii) at the tested term only; `complements_of_not_repeatsInfiniteVar` is its form for
every term of the sort. A closed value repeats no variable, so its complement is empty or
realisable at every sort (`CaseTyped.Naturals.ClosedPoints`' `complement_of_isValue`, `N × N`
included). -/
theorem complement_at_of_not_repeatsInfiniteVar (hB : BasesInhabited S) (hfc : FiniteCtors S)
    {Γ : SortCtx S} {t : Term signature} (ht : InT S Γ τ t) (hiii : ¬ RepeatsInfiniteVar S Γ t) :
    ComplementEmptyOrRealisable S Γ τ t := by
  obtain ⟨cs₀, hcs₀⟩ := hfc
  obtain ⟨cs, hnd, hmem⟩ := exists_nodup_mem cs₀
  have hcs : ∀ c, c ∈ cs := fun c => (hmem c).mpr (hcs₀ c)
  have hfin : ∀ y s, Γ y = some s → 2 ≤ (varOccurrences t).count y → FiniteSort S s :=
    fun y s hy h2 => Classical.byContradiction fun hinf => hiii ⟨y, s, hy, hinf, h2⟩
  obtain ⟨A, hA, hAs⟩ := exists_lpats_at hB _ t (Nat.le_refl _) ht hfin
  have hD := LPat.hasSort_compList (cs := cs) hA
  have hDsem : ∀ v, IsValue S τ v →
      ((∃ P ∈ LPat.compList cs τ A, P.Sem v) ↔ ¬ InstanceSet S Γ t v) := fun v hv =>
    (LPat.sem_compList hcs hA hv).trans ⟨fun h hi => let ⟨P, hP, hs⟩ := (hAs v).mp hi; h P hP hs,
      fun h P hP hs => h ((hAs v).mpr ⟨P, hP, hs⟩)⟩
  let L := (LPat.compList cs τ A).filter LPat.voidFreeB
  have hL : ∀ P ∈ L, P ∈ LPat.compList cs τ A ∧ P.VoidFree := fun P hP =>
    ⟨(List.mem_filter.mp hP).1, LPat.voidFreeB_iff.mp (List.mem_filter.mp hP).2⟩
  have hLsem : ∀ v, (∃ P ∈ L, P.Sem v) ↔ ∃ P ∈ LPat.compList cs τ A, P.Sem v := fun v =>
    ⟨fun ⟨P, hP, hs⟩ => ⟨P, (hL P hP).1, hs⟩, fun ⟨P, hP, hs⟩ => ⟨P, List.mem_filter.mpr
      ⟨hP, LPat.voidFreeB_iff.mpr (Classical.byContradiction fun hvf =>
        LPat.not_sem_of_not_voidFree hvf v hs)⟩, hs⟩⟩
  have hguard : ∀ P ∈ L, InT S P.toGuard.1 τ P.toGuard.2 := fun P hP =>
    LPat.inT_toGuard hB (hD P (hL P hP).1) (hL P hP).2
  have hguardSem : ∀ P ∈ L, ∀ v, InstanceSet S P.toGuard.1 P.toGuard.2 v ↔ P.Sem v :=
    fun P hP => LPat.instanceSet_toGuard_iff hB (hD P (hL P hP).1) (hL P hP).2
  by_cases hLe : L = []
  · left
    intro v hv
    apply Classical.byContradiction
    intro hvt
    obtain ⟨P, hP, _⟩ := (hLsem v).mpr ((hDsem v hv).mpr hvt)
    rw [hLe] at hP
    exact absurd hP List.not_mem_nil
  · right
    refine ⟨L.map LPat.toGuard, fun h => hLe (List.map_eq_nil_iff.mp h), fun g hg => ?_, ?_,
      fun v => ⟨fun ⟨hv, hvt⟩ => ?_, fun ⟨hv, g, hg, hgv⟩ => ?_⟩⟩
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hg
      exact hguard P hP
    · refine List.pairwise_map.mpr (((LPat.disj_compList hcs hnd hA).filter _).imp_of_mem
        fun hP hQ hPQ hu => ?_)
      obtain ⟨w, hwP, hwQ⟩ := (unifiable_iff_exists_instanceSet_of_bases hB (hguard _ hP)
        (hguard _ hQ)).mp hu
      exact hPQ w ⟨(hguardSem _ hP w).mp hwP, (hguardSem _ hQ w).mp hwQ⟩
    · obtain ⟨P, hP, hs⟩ := (hLsem v).mpr ((hDsem v hv).mpr hvt)
      exact ⟨hv, P.toGuard, List.mem_map.mpr ⟨P, hP, rfl⟩, (hguardSem P hP v).mpr hs⟩
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hg
      exact ⟨hv, (hDsem v hv).mp ((hLsem v).mp ⟨P, hP, (hguardSem P hP v).mp hgv⟩)⟩

/-- **(iii) ⇒ (ii): with no repeated variable of an infinite sort, every complement is empty or
realisable** (generated; ledger G3.exact, given S0.*; IF report §1.3, ll. 178–181; VIF report
§1.1, ll. 62–68): over a finite signature with inhabited bases,
`complement_at_of_not_repeatsInfiniteVar` at each term of the sort. -/
theorem complements_of_not_repeatsInfiniteVar (hB : BasesInhabited S) (hfc : FiniteCtors S)
    (hiii : ∀ Γ t, InT S Γ τ t → ¬ RepeatsInfiniteVar S Γ t) :
    ∀ Γ t, InT S Γ τ t → ComplementEmptyOrRealisable S Γ τ t :=
  fun Γ t ht => complement_at_of_not_repeatsInfiniteVar hB hfc ht (hiii Γ t ht)

/-- **IC7, IF's exactness theorem, proved** (generated; ledger G3.exact, given S0.*; IF report
§1.3, ll. 168–190; IF record 7238256438 §2; VIF report ll. 13–17 and §1.1): `exactness`. Over a
finite sort signature with inhabited bases, at every sort, Theorem 2's formula holds iff every
complement is empty or realisable (`theorem2Formula_iff_complements`), iff no term repeats a
variable of an infinite sort (`not_repeatsInfiniteVar_of_complements`, by Ramsey, and
`complements_of_not_repeatsInfiniteVar`, by linear complements). -/
theorem exactness_holds : exactness := fun _ _ o hfc hB =>
  ⟨theorem2Formula_iff_complements hB o,
    ⟨not_repeatsInfiniteVar_of_complements hB, complements_of_not_repeatsInfiniteVar hB hfc⟩⟩

end Exactness

end TranscendentalSyntax.MLL.CaseTyped
