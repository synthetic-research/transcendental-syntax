import Experiments.CaseTyped.CoPoints

/-!
# R_c⁺: the biorthogonal of a set of points, and the equality of points (IC5, IC4)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is IC5 and IC4 of the R_c⁺ Lean plan
(issuecomment-7284732686, §3, "Internal completeness": "IC4: two points are equal iff their instance
sets are"; "IC5: Theorem 2 at exact sorts; IC3; Terui's form"), kept apart from
`CaseTyped.InternalCompleteness` (IC3, IC6) by content, as the plan's §5 allows when that module
grows past its size. It proves the target `biorthogonalFormula` of `CaseTyped.Targets` at the
generated types (`genSignature`), and IC4, which has no target statement. It needs nothing of
`CaseTyped.InternalCompleteness`, so it imports `CaseTyped.CoPoints` only.

**What it proves.**
- *Unification is a common closed instance* (`unifiable_iff_exists_instanceSet`), over the generated
  types: F1's sort projection (`SortOracle.project`, `SortOracle.project_subst`) turns a unifier of
  two terms of one sort into closed sorted substitutions with one image
  (`exists_instanceSet_of_unifiable`, for any signature with a value at every sort).
- *The closed values of a generated type, listed* (`genValues`, `mem_genValues_iff`,
  `genValues_nodup`): finitely many and distinct, so their consumers have disjoint guards.
- *A point against a test of a set of points* (`lists_of_testsOf_points`,
  `pSh_point_iff_of_testLists`): the test passes a point, so it has no `−` ray at `o`
  (`negativeTestRejection_holds`) and Lemma B's count, read as a verdict, applies to every point:
  with no consumer or a guard unifying with the point, pass iff no blank star; otherwise iff one.
- *IC5, Theorem 2* (`biorthogonalFormula_holds`; TFa record 7230024791 §3; IF report
  ll. 157–159): `[−o(t)] ∈ X^⊥⊥` iff `⟦t⟧` contains some `⟦x⟧` and lies inside the union of the
  `⟦x⟧`, `x ∈ X`. (⇐) through common instances. (⇒) coverage by the test `[+o(v)] ⊎ []`, `v` a
  value of `⟦t⟧` outside every `⟦x⟧`; containment by the consumers of the closed values outside
  `⟦t⟧`. With `X` empty both sides fail, with no separate case.
- *IC4* (`equivC_point_iff`): two points of `T_τ` are `≃_c` iff their instance sets are equal; and,
  equivalently, a point is in the other's biorthogonal iff the instance sets are equal
  (`membersOf_testsOf_point_iff`), and the two biorthogonals coincide iff they are
  (`biorthogonal_point_eq_iff`). The correlated point `pair(v, v)` is separated from the
  independent `pair(v, w)` exactly when their instance sets differ, that is, when the component
  sort has two closed values or more: at `(1 + 1) × (1 + 1)` they are not `≃_c`, and at `1 × 1`,
  where both instance sets are `{pair(⋆, ⋆)}`, they are (`Fixtures.fixtureCorrelatedPair_holds`;
  the review of #487, P2).
- *Theorem 2's corollaries*: for a set `X` of closed points, `X^⊥⊥` is the points whose instance
  sets lie in `X` (`membersOf_testsOf_closedPoints_iff`, Terui's Lemma 4.17 in TFa's reading), so
  its closed points are `X` (`membersOf_testsOf_closedPoints_value_iff`); the generic point is a
  member iff the instance sets cover every value (`membersOf_testsOf_genericPoint_iff`, SA's IC4).

**Choices made here.**
- *IC4's equality is B20's `≃_c`*, the regime's equality, under which two constellations are
  separated exactly when an interface test tells them apart; TFa's record speaks of points
  "separated" by tests (7230024791 §3, "Equality of points is equality of instance sets. Correlated
  points such as pair(v, v) are members of the full types, and are separated from pair(v, w)"). The
  plan's other reading, one behaviour, `{t}^⊥⊥ = {t'}^⊥⊥`, is proved equivalent
  (`biorthogonal_point_eq_iff`).
- *The set of points of Theorem 2 is `theorem2Formula`'s*, a predicate on sort contexts and terms;
  IC4 takes it at one point, `Δ = Γ ∧ x = t`.

**What is not claimed.** Theorem 2 over other sort signatures, or with base sorts, here: which sorts
admit it is IC7, `exactness`, proved in `CaseTyped.Exactness` over finite signatures with inhabited
bases; and `EmptySortCalibration` refutes the unrestricted formula when a context sorts an unused
variable at an empty sort. Nor the empty-sort extension.

**Choice.** Lemma B's normal form decides classically (`exists_normalForm`), and the verdicts decide
whether a point unifies with a guard; so `lists_of_testsOf_points`, `pSh_point_iff_of_testLists`,
`biorthogonalFormula_holds` and everything after it use `Classical.choice`:
`membersOf_testsOf_point_iff`, `equivC_point_iff`, `biorthogonal_point_eq_iff`,
`membersOf_testsOf_closedPoints_iff`, `membersOf_testsOf_closedPoints_value_iff`,
`membersOf_testsOf_genericPoint_iff` and `Fixtures.fixtureCorrelatedPair_holds`. Theorem 2's
containment filters the closed values classically. The lemmas on unification, instances and values
use none, and neither do the fixture's lemmas.

**Ledger** (plan §4). Scope: base. Generated here: `biorthogonalFormula_holds`,
`membersOf_testsOf_point_iff`, `equivC_point_iff` (IC4), `biorthogonal_point_eq_iff`,
`membersOf_testsOf_closedPoints_iff`, `membersOf_testsOf_closedPoints_value_iff` and
`membersOf_testsOf_genericPoint_iff` (G0.biorth, given S0.*). Support: the verdicts of a point
against a test of points (G0.biorth), the consumer beside a blank star (G0.lemmaB), and the lemmas
on instances and values (S0.pres; `eq_unitTerm_of_isValue_one` among them) and on interface tests
(S0.interface), and `pairTerm_inj` (L.encoding); these two serve the fixture and
`CaseTyped.Exactness`. Calibration: IC4's example qualified, `Fixtures.fixtureCorrelatedPair` and
its proof (G0.biorth), with its sorts, payloads and context (S0.sorts, S0.pres) and their lemmas
(S0.sorts, S0.pres). Supplied here: nothing.

**Imports.** `CaseTyped.CoPoints`, for the families of consumers, the consumer beside a blank star
(`Fixtures.pairUniverseCore_consumerBlank`, `Fixtures.testLists_consumerBlank`),
`exists_value_of_inT` and `instanceSet_of_unifiable`; through it `CaseTyped.ConsumerTests` (Lemma
B's normal form and count, `h3c_point_of_structure`), `CaseTyped.PointTests`
(`negativeTestRejection_holds`), `CaseTyped.Roles` (`universeOne_point`, `not_dualC_self`),
and `CaseTyped.Grounding` (F1's sort projection, and `InTWith.subst`, which moved there from
`CaseTyped.RelationalInvariance` in the layering follow-up after D4).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Unification and instance sets -/

section Instances

/-- **Two sorted terms of one sort that unify have a common closed instance** (support; ledger
S0.pres): the sort projection (F1's `SortOracle.project`) of a unifier is a closed sorted solution,
when every sort has a value. -/
theorem exists_instanceSet_of_unifiable (O : SortOracle S) (hinh : ∀ s, SortInhabited S s)
    {Γ Γ' : SortCtx S} {τ : CaseSort S.Base} {t g : Term signature} (ht : InT S Γ τ t)
    (hg : InT S Γ' τ g) (hu : LocalisedStellar.Unifiable t g) :
    ∃ v, InstanceSet S Γ t v ∧ InstanceSet S Γ' g v := by
  obtain ⟨α, β, hαβ⟩ := hu
  let ζ : SortCtx S → (Nat → Term signature) → Nat → Term signature := fun Δ θ y =>
    match Δ y with
    | some s => O.project O.dflt (θ y) (.sort s)
    | none => .var y
  have hζ : ∀ (Δ : SortCtx S) (θ : Nat → Term signature) y s, Δ y = some s →
      ζ Δ θ y = O.project O.dflt (θ y) (.sort s) := fun Δ θ y s h => by
    show (match Δ y with | some s => _ | none => _) = _
    rw [h]
  have hcl : ∀ (Δ : SortCtx S) (θ : Nat → Term signature), ClosedSorted S Δ (ζ Δ θ) :=
    fun Δ θ y s h => by
      rw [hζ Δ θ y s h]
      exact O.project_value (θ y) (.sort s) (O.isSome_value_iff.mpr (hinh s))
  refine ⟨O.project O.dflt (Term.subst α t) (.sort τ), ⟨ζ Γ α, hcl Γ α, ?_⟩, ⟨ζ Γ' β, hcl Γ' β, ?_⟩⟩
  · exact O.project_subst O.dflt (hζ Γ α) ht
  · rw [hαβ]
    exact O.project_subst O.dflt (hζ Γ' β) hg

/-- **A common closed instance is a unifier** (support; ledger S0.pres). -/
theorem unifiable_of_instanceSet_instanceSet {Γ Γ' : SortCtx S} {t g v : Term signature}
    (h : InstanceSet S Γ t v) (h' : InstanceSet S Γ' g v) : LocalisedStellar.Unifiable t g := by
  obtain ⟨θ, -, rfl⟩ := h
  obtain ⟨θ', -, he⟩ := h'
  exact ⟨θ, θ', he.symm⟩

/-- **Over the generated types, two terms of one sort unify iff they share a closed instance**
(support; ledger S0.pres). -/
theorem unifiable_iff_exists_instanceSet {Γ Γ' : SortCtx genSignature}
    {τ : CaseSort genSignature.Base} {t g : Term signature} (ht : InT genSignature Γ τ t)
    (hg : InT genSignature Γ' τ g) :
    LocalisedStellar.Unifiable t g ↔
      ∃ v, InstanceSet genSignature Γ t v ∧ InstanceSet genSignature Γ' g v :=
  ⟨exists_instanceSet_of_unifiable SortOracle.gen sortInhabited_gen ht hg,
    fun ⟨_, h, h'⟩ => unifiable_of_instanceSet_instanceSet h h'⟩

/-- **The instance of a sorted term is a value of its sort** (support; ledger S0.pres). -/
theorem isValue_of_instanceSet {Γ : SortCtx S} {τ : CaseSort S.Base} {t v : Term signature}
    (ht : InT S Γ τ t) (h : InstanceSet S Γ t v) : IsValue S τ v := by
  obtain ⟨θ, hθ, rfl⟩ := h
  exact InTWith.subst ht fun y s hy => hθ y s hy.1

/-- **A closed value is its own only instance** (support; ledger S0.pres). -/
theorem instanceSet_value_iff {τ : CaseSort S.Base} {u v : Term signature}
    (hu : IsValue S τ u) : InstanceSet S (fun _ => none) u v ↔ v = u := by
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hu) θ
  · rintro rfl
    exact ⟨fun y => .var y, (fun _ _ h => by cases h), Term.subst_var _⟩

/-- **Two closed values that unify are equal** (support; ledger S0.pres). -/
theorem eq_of_unifiable_values {τ τ' : CaseSort S.Base} {u u' : Term signature}
    (hu : IsValue S τ u) (hu' : IsValue S τ' u') (h : LocalisedStellar.Unifiable u u') :
    u = u' := by
  obtain ⟨α, β, hαβ⟩ := h
  rwa [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hu),
    LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hu')] at hαβ

end Instances

/-! ## The closed values of a generated type, listed -/

section Values

/-- **The closed values of a generated type, as a list** (support; ledger S0.pres): `⋆`, the
injections of the summands' values, and the pairs of the factors' values. -/
def genValues : CaseSort genSignature.Base → List (Term signature)
  | .one => [unitTerm]
  | .sum a b => (genValues a).map inlTerm ++ (genValues b).map inrTerm
  | .prod a b => (genValues a).flatMap fun u => (genValues b).map (pairTerm u)
  | .base b => nomatch (b : Empty)

/-- **It lists them all, and only them** (support; ledger S0.pres). -/
theorem mem_genValues_iff {τ : CaseSort genSignature.Base} {v : Term signature} :
    v ∈ genValues τ ↔ IsValue genSignature τ v := by
  constructor
  · intro h
    induction τ generalizing v with
    | one =>
        rw [List.mem_singleton.mp h]
        exact InTWith.unit
    | sum a b iha ihb =>
        rcases List.mem_append.mp h with h | h
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
          exact InTWith.inl (iha hu)
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
          exact InTWith.inr (ihb hu)
    | prod a b iha ihb =>
        obtain ⟨u, hu, hv⟩ := List.mem_flatMap.mp h
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact InTWith.pair (iha hu) (ihb hw)
    | base b => exact nomatch (b : Empty)
  · intro h
    induction h with
    | var hv => exact hv.elim
    | unit => exact List.mem_singleton.mpr rfl
    | inl _ ih => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, ih, rfl⟩))
    | inr _ ih => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))
    | pair _ _ ih₁ ih₂ => exact List.mem_flatMap.mpr ⟨_, ih₁, List.mem_map.mpr ⟨_, ih₂, rfl⟩⟩
    | @base c => exact nomatch (c : Empty)

/-- **With no repetition** (support; ledger S0.pres): the constructors are injective and have
distinct heads. -/
theorem genValues_nodup : ∀ τ : CaseSort genSignature.Base, (genValues τ).Nodup
  | .one => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | .sum a b => by
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · exact List.pairwise_map.mpr ((genValues_nodup a).imp fun h e =>
          h (ctorTerm_inj (GenCtor.six_le_symbol .inl) e).2)
      · exact List.pairwise_map.mpr ((genValues_nodup b).imp fun h e =>
          h (ctorTerm_inj (GenCtor.six_le_symbol .inr) e).2)
      · intro u hu w hw e
        obtain ⟨u', -, rfl⟩ := List.mem_map.mp hu
        obtain ⟨w', -, rfl⟩ := List.mem_map.mp hw
        exact absurd (ctorTerm_inj (GenCtor.six_le_symbol .inr) e).1 (by decide)
  | .prod a b => by
      refine List.pairwise_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
      · exact List.pairwise_map.mpr ((genValues_nodup b).imp fun h e =>
          h (dot_inj (ctorTerm_inj (GenCtor.six_le_symbol .pair) e).2).2)
      · refine (genValues_nodup a).imp fun h x hx y hy e => ?_
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
        obtain ⟨w', -, rfl⟩ := List.mem_map.mp hy
        exact h (dot_inj (ctorTerm_inj (GenCtor.six_le_symbol .pair) e).2).1
  | .base b => nomatch (b : Empty)

end Values

/-! ## A point against a test of a set of points -/

section Verdict

variable {τ : CaseSort S.Base} {o : StableSite} {T : RawConstellation signature}

/-- **The verdict of a point against a test with no `−` ray, from the test's lists** (support;
ledger G0.biorth; TFa record 7230024791 §1): Lemma B's count (`shadowClassCount_of_testLists`) read
as a verdict (`pSh_iff_of_count`). With no consumer, or a guard unifying with `t`, the point passes
iff the test has no blank star; otherwise iff it has one. H3_c on the pair is the test's shape,
read off a pair of the universe with another point (`h3c_point_of_structure`). Whether `t` unifies
with a guard is decided classically. -/
theorem pSh_point_iff_of_testLists {x₁ : Term signature}
    (hT : TestUniverse (Location.single o τ) T) (hm : NoMinusRayAt o T)
    (hU₁ : PairUniverseCore (Location.single o τ) (point o x₁) T) {cs bl : List Nat}
    (hl : TestLists o T cs bl) {Γ : SortCtx S} {t : Term signature} (ht : InT S Γ τ t) :
    PSh (Location.single o τ) (point o t) T ↔
      ((cs = [] ∨ ∃ j q g, GuardAt T j o q g ∧ LocalisedStellar.Unifiable t g) ∧
          bl.length = 0) ∨
        ((cs ≠ [] ∧ ∀ j q g, GuardAt T j o q g → ¬ LocalisedStellar.Unifiable t g) ∧
          bl.length = 1) := by
  have hU : PairUniverseCore (Location.single o τ) (point o t) T :=
    ⟨universeOne_point ht, hT.1, h3c_point_of_structure hT.1.1 hm hU₁.h3c.splitsTest
      (guard_unique_of_universe hU₁)⟩
  obtain ⟨c₁, c₀⟩ := shadowClassCount_of_testLists hU hm hl
  by_cases hc : cs = [] ∨ ∃ j q g, GuardAt T j o q g ∧ LocalisedStellar.Unifiable t g
  · rw [pSh_iff_of_count hU (c₁ hc)]
    constructor
    · intro h
      exact .inl ⟨hc, by omega⟩
    · rintro (⟨-, h⟩ | ⟨⟨hne, hno⟩, -⟩)
      · omega
      · rcases hc with h | ⟨j, q, g, hg, hu⟩
        · exact (hne h).elim
        · exact (hno j q g hg hu).elim
  · have hc' : cs ≠ [] ∧ ∀ j q g, GuardAt T j o q g → ¬ LocalisedStellar.Unifiable t g :=
      ⟨fun h => hc (.inl h), fun j q g hg hu => hc (.inr ⟨j, q, g, hg, hu⟩)⟩
    rw [pSh_iff_of_count hU (c₀ hc')]
    constructor
    · intro h
      exact .inr ⟨hc', h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact (hc h).elim
      · exact h

/-- **A test of a non-empty set of points is in Lemma B's branch** (support; ledger G0.biorth;
`theorem2Formula`'s audit): it passes a point, so it has no `−` ray at `o`
(`negativeTestRejection_holds`), the pair is in the universe, and its consumers and blank stars are
listed (`exists_normalForm`, classically). -/
theorem lists_of_testsOf_points {X : SortCtx S → Term signature → Prop}
    (hX : ∀ Γ x, X Γ x → InT S Γ τ x)
    (hT : testsOf (Location.single o τ) (pointsOf o X) T) {Γ₁ : SortCtx S} {x₁ : Term signature}
    (hx₁ : X Γ₁ x₁) :
    NoMinusRayAt o T ∧ PairUniverseCore (Location.single o τ) (point o x₁) T ∧
      ∃ cs bl, TestLists o T cs bl := by
  have hP := hT.2 _ ⟨Γ₁, x₁, hx₁, rfl⟩
  have hm : NoMinusRayAt o T := fun hmin =>
    ((negativeTestRejection_holds S τ o T hT.1 hmin).2 Γ₁ x₁ (hX _ _ hx₁)).2 hP
  obtain ⟨cs, bl, -, hl, -⟩ :=
    exists_normalForm hT.1.1 hm hP.1.core.h3c.splitsTest (guard_unique_of_universe hP.1.core)
  exact ⟨hm, hP.1.core, cs, bl, hl⟩

/-- **A family's consumers have no internal link** (support; ledger S0.interface): their rays are
all `+` rays. -/
theorem noInternalLinks_familyConsumers {L : Location S} {G : GuardFamily S} :
    NoInternalLinks L (familyConsumers o G) := by
  rintro k p j q x y hx hy ⟨b, ℓ, u, u', rfl, rfl, -⟩
  obtain ⟨-, hk, he⟩ := rayRef_familyConsumers hx
  obtain ⟨-, hj, he'⟩ := rayRef_familyConsumers hy
  have h₁ := (LocalisedStellar.siteRay_inj he).1
  have h₂ := (LocalisedStellar.siteRay_inj he').1
  subst h₁
  cases h₂

/-- **One consumer beside a blank star is an interface test** (support; ledger S0.interface): its
one site ray has no partner in it. -/
theorem noInternalLinks_consumerBlank {L : Location S} {g : SortCtx S × Term signature} :
    NoInternalLinks L ((familyConsumers o [g]).disjointUnion (blanks 1)) := by
  intro k p j q x y hx hy hd
  rw [(Fixtures.rayRef_consumerBlank hx).2.2] at hd
  rw [(Fixtures.rayRef_consumerBlank hy).2.2] at hd
  exact not_dualC_self hd

/-- **The ray of one consumer beside a blank star** (support; ledger G0.lemmaB). -/
theorem guardAt_consumerBlank {g : SortCtx S × Term signature} :
    GuardAt ((familyConsumers o [g]).disjointUnion (blanks 1)) 0 o 0 g.2 := by
  show RawConstellation.rayRef _ 0 0 = _
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left rfl]
  exact rayRef_familyConsumers_of_lt (G := [g]) Nat.one_pos

end Verdict

/-! ## IC5, Theorem 2: the biorthogonal of a set of points, by instance sets -/

open Classical in
/-- **IC5, Theorem 2, proved at the generated types** (generated; ledger G0.biorth, given S0.*;
TFa record 7230024791 §3, "Theorem 2 [checked]. For any set X of points, X^⊥⊥ is given exactly by
instance sets: t is a member iff ⟦t⟧ contains some ⟦x⟧ and lies inside the union of the ⟦x⟧, for
x ∈ X"; IF report ll. 157–159, Theorem 2_N): `biorthogonalFormula`. Lemma B's verdicts
(`pSh_point_iff_of_testLists`) apply to every test of the set, which passes a point
(`lists_of_testsOf_points`); unification of sorted terms is a common closed instance
(`unifiable_iff_exists_instanceSet`).
- (⇐) A test passed by every point of `X`: if a point `x₁` with `⟦x₁⟧ ⊆ ⟦t⟧` passes it by a
  guard, so does `t`, through their common instance; if `x₁` passes it with one blank star, a guard
  meeting `⟦t⟧` would meet some `⟦x⟧`, and `x` would fail it.
- (⇒) Coverage: a value `v ∈ ⟦t⟧` outside every `⟦x⟧` gives the test `[+o(v)] ⊎ []`, passed by
  every point of `X` and failed by `t`. Containment: if no `⟦x⟧` lies in `⟦t⟧`, the consumers of
  the closed values outside `⟦t⟧` (`genValues`, finitely many, distinct, so disjoint guards) make a
  test that every point of `X` passes and `t` fails.
With `X` empty, both sides fail (`[] ⊎ []`-like tests reject every point); the proof needs no
separate case. -/
theorem biorthogonalFormula_holds : biorthogonalFormula := by
  intro τ o X hX Γ t ht
  have hinT : ∀ {Γ' x}, X Γ' x → InT genSignature Γ' τ x := fun h => hX _ _ h
  constructor
  · intro hmem
    -- Coverage: a value of `⟦t⟧` outside every `⟦x⟧` is caught by `[+o(v)] ⊎ []`.
    have hcov : ∀ v, InstanceSet genSignature Γ t v →
        ∃ Γ' x, X Γ' x ∧ InstanceSet genSignature Γ' x v := by
      intro v hv
      apply Classical.byContradiction
      intro hno
      have hval := isValue_of_instanceSet ht hv
      have hg : InT genSignature (fun _ => none) τ v := isValue_iff_inT_none.mp hval
      let g : SortCtx genSignature × Term signature := (fun _ => none, v)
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
          exact hno ⟨Γ', x, hx,
            instanceSet_of_unifiable isValue_genValue (hinT hx) hval hu.symm⟩
      have hU := Fixtures.pairUniverseCore_consumerBlank (o := o) (g := g) ht hg
      have hc := (shadowClassCount_of_testLists hU (fun ⟨j, p, u, h⟩ => Bool.noConfusion
        (LocalisedStellar.siteRay_inj (Fixtures.rayRef_consumerBlank h).2.2).1)
        Fixtures.testLists_consumerBlank).1
        (.inr ⟨0, 0, v, guardAt_consumerBlank, (unifiable_of_instanceSet hv).symm⟩)
      exact absurd ((pSh_iff_of_count hU hc).mp (hmem.2 _ hT₁)) (by decide)
    refine ⟨?_, hcov⟩
    -- Containment: else the closed values outside `⟦t⟧` make a test that `t` fails.
    apply Classical.byContradiction
    intro hno
    have hout : ∀ Γ' x, X Γ' x → ∃ u, InstanceSet genSignature Γ' x u ∧
        ¬ InstanceSet genSignature Γ t u := fun Γ' x hx =>
      Classical.byContradiction fun h => hno ⟨Γ', x, hx, fun u hu =>
        Classical.byContradiction fun hu' => h ⟨u, hu, hu'⟩⟩
    let C : List (Term signature) := (genValues τ).filter fun u =>
      decide (¬ InstanceSet genSignature Γ t u)
    have hmemC : ∀ {u}, u ∈ C ↔ IsValue genSignature τ u ∧ ¬ InstanceSet genSignature Γ t u :=
      fun {u} => by
        rw [List.mem_filter, mem_genValues_iff, decide_eq_true_iff]
    let G : GuardFamily genSignature := C.map fun u => (fun _ => none, u)
    have hmemG : ∀ {g : SortCtx genSignature × Term signature}, g ∈ G →
        g.1 = (fun _ => none) ∧ g.2 ∈ C := fun {g} hg => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
      exact ⟨rfl, hu⟩
    have hws : WellSortedFamily genSignature τ G := fun g hg => by
      obtain ⟨h1, h2⟩ := hmemG hg
      rw [h1]
      exact isValue_iff_inT_none.mp (hmemC.mp h2).1
    have hdisj : DisjointFamily genSignature G := by
      refine List.pairwise_map.mpr (((genValues_nodup τ).sublist List.filter_sublist).imp_of_mem
        fun hu hu' hne h => hne ?_)
      exact eq_of_unifiable_values (hmemC.mp hu).1 (hmemC.mp hu').1 h
    have hT₂ : testsOf (Location.single o τ) (pointsOf o X) (familyConsumers o G) := by
      refine ⟨⟨universeOne_familyConsumers hws, noInternalLinks_familyConsumers⟩, ?_⟩
      rintro _ ⟨Γ', x, hx, rfl⟩
      obtain ⟨u, hu, hut⟩ := hout Γ' x hx
      have huC : u ∈ C := hmemC.mpr ⟨isValue_of_instanceSet (hinT hx) hu, hut⟩
      exact psh_point_familyConsumers (hinT hx) hws hdisj (g := (fun _ => none, u))
        (List.mem_map.mpr ⟨u, huC, rfl⟩) (unifiable_of_instanceSet hu).symm
    -- `X` is not empty: a closed instance of `t` is covered.
    obtain ⟨v₀, hv₀, hu₀⟩ := exists_value_of_inT ht
    obtain ⟨Γ₀, x₀, hx₀, -⟩ := hcov v₀ (instanceSet_of_unifiable isValue_genValue ht hv₀ hu₀)
    obtain ⟨u₀, hu₀x, hu₀t⟩ := hout Γ₀ x₀ hx₀
    have hG : G ≠ [] := fun h => by
      have : (fun _ => none, u₀) ∈ G :=
        List.mem_map.mpr ⟨u₀, hmemC.mpr ⟨isValue_of_instanceSet (hinT hx₀) hu₀x, hu₀t⟩, rfl⟩
      rw [h] at this
      cases this
    have hU := pairUniverseCore_familyConsumers (o := o) ht hws hdisj
    have hc := (shadowClassCount_of_testLists hU noMinusRayAt_familyConsumers
      testLists_familyConsumers).2 ⟨fun h => hG (List.eq_nil_of_length_eq_zero
        (by have := congrArg List.length h; simpa using this)), fun j q g hg hu => ?_⟩
    · exact absurd ((pSh_iff_of_count hU hc).mp (hmem.2 _ hT₂)) (by decide)
    · obtain ⟨-, hj, he⟩ := rayRef_familyConsumers hg
      have hge : g = (G[j]'hj).2 := (LocalisedStellar.siteRay_inj he).2.2
      have hmj := hmemG (List.getElem_mem hj)
      rw [← hge] at hmj
      obtain ⟨hgv, hgt⟩ := hmemC.mp hmj.2
      exact hgt (instanceSet_of_unifiable isValue_genValue ht hgv hu.symm)
  · rintro ⟨⟨Γ₁, x₁, hx₁, hsub⟩, hcov⟩
    refine ⟨universeOne_point ht, fun T hT => ?_⟩
    obtain ⟨hm, hU₁, cs, bl, hl⟩ := lists_of_testsOf_points hX hT hx₁
    have hver := fun {Δ : SortCtx genSignature} {y : Term signature}
        (hy : InT genSignature Δ τ y) =>
      pSh_point_iff_of_testLists hT.1 hm hU₁ hl hy
    have h₁ := (hver (hinT hx₁)).mp (hT.2 _ ⟨Γ₁, x₁, hx₁, rfl⟩)
    refine (hver ht).mpr ?_
    rcases h₁ with ⟨hc | ⟨j, q, g, hg, hu⟩, hbl⟩ | ⟨⟨hne, -⟩, hbl⟩
    · exact .inl ⟨.inl hc, hbl⟩
    · obtain ⟨-, Γg, hgT⟩ := siteRay_of_typed_single hT.1.1.1 hg
      obtain ⟨v, hv₁, hvg⟩ := exists_instanceSet_of_unifiable SortOracle.gen sortInhabited_gen
        (hinT hx₁) hgT hu
      exact .inl ⟨.inr ⟨j, q, g, hg, unifiable_of_instanceSet_instanceSet (hsub v hv₁) hvg⟩, hbl⟩
    · refine .inr ⟨⟨hne, fun j q g hg hu => ?_⟩, hbl⟩
      obtain ⟨-, Γg, hgT⟩ := siteRay_of_typed_single hT.1.1.1 hg
      obtain ⟨v, hvt, hvg⟩ := exists_instanceSet_of_unifiable SortOracle.gen sortInhabited_gen ht
        hgT hu
      obtain ⟨Γ', x, hx, hvx⟩ := hcov v hvt
      rcases (hver (hinT hx)).mp (hT.2 _ ⟨Γ', x, hx, rfl⟩) with ⟨-, h0⟩ | ⟨⟨-, hno'⟩, -⟩
      · omega
      · exact hno' j q g hg (unifiable_of_instanceSet_instanceSet hvx hvg)

/-! ## IC4: two points are equal iff their instance sets are

TFa record 7230024791 §3: "Equality of points is equality of instance sets. Correlated points such
as pair(v, v) are members of the full types, and are separated from pair(v, w)." Equality is read
as B20's `≃_c`, the regime's equality, under which two constellations are separated exactly when an
interface test tells them apart (`equivC_point_iff`). The other readings are equivalent and are
proved beside it: membership of one point in the other's biorthogonal is inclusion both ways, and
the two biorthogonals coincide iff the instance sets do. All three are Theorem 2 at a one-point
set. The record's separation of `pair(v, v)` from `pair(v, w)` needs two closed values at the sort
of `v` and `w`; at a singleton sort the two points are `≃_c` (`Fixtures.fixtureCorrelatedPair`, the
review of #487, P2). -/

section Corollaries

variable {τ : CaseSort genSignature.Base} {o : StableSite}

/-- **The tests of a set depend on its members only** (support; ledger S0.interface). -/
theorem testsOf_congr {S : SortSignature} {L : Location S} {A B : PreBehaviour signature}
    (h : ∀ Φ, A Φ ↔ B Φ) (T : RawConstellation signature) : testsOf L A T ↔ testsOf L B T :=
  ⟨fun ⟨hT, hA⟩ => ⟨hT, fun Φ hΦ => hA Φ ((h Φ).mpr hΦ)⟩,
    fun ⟨hT, hB⟩ => ⟨hT, fun Φ hΦ => hB Φ ((h Φ).mp hΦ)⟩⟩

/-- **A point's biorthogonal, by instance sets** (generated; ledger G0.biorth, given S0.*; TFa
record 7230024791 §3, Theorem 2 at `X = {t}`): `[−o(t')]` is a member of `{[−o(t)]}^⊥⊥` iff `⟦t⟧`
and `⟦t'⟧` are equal. -/
theorem membersOf_testsOf_point_iff {Γ Γ' : SortCtx genSignature} {t t' : Term signature}
    (ht : InT genSignature Γ τ t) (ht' : InT genSignature Γ' τ t') :
    membersOf (Location.single o τ) (testsOf (Location.single o τ) (fun Φ => Φ = point o t))
        (point o t') ↔
      ∀ v, InstanceSet genSignature Γ t v ↔ InstanceSet genSignature Γ' t' v := by
  have hX : ∀ Δ x, (fun Δ x => Δ = Γ ∧ x = t) Δ x → InT genSignature Δ τ x := by
    rintro Δ x ⟨rfl, rfl⟩
    exact ht
  have hpts : ∀ Φ, (fun Φ => Φ = point o t) Φ ↔ pointsOf o (fun Δ x => Δ = Γ ∧ x = t) Φ :=
    fun Φ => ⟨fun h => ⟨Γ, t, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨_, h2⟩, h⟩ => h2 ▸ h⟩
  have hiff : membersOf (Location.single o τ)
      (testsOf (Location.single o τ) (fun Φ => Φ = point o t)) (point o t') ↔
      membersOf (Location.single o τ)
        (testsOf (Location.single o τ) (pointsOf o fun Δ x => Δ = Γ ∧ x = t)) (point o t') :=
    ⟨fun ⟨hU, hT⟩ => ⟨hU, fun T hT' => hT T ((testsOf_congr hpts T).mpr hT')⟩,
      fun ⟨hU, hT⟩ => ⟨hU, fun T hT' => hT T ((testsOf_congr hpts T).mp hT')⟩⟩
  rw [hiff, biorthogonalFormula_holds τ o _ hX Γ' t' ht']
  constructor
  · rintro ⟨⟨Δ, x, ⟨rfl, rfl⟩, hsub⟩, hcov⟩ v
    refine ⟨hsub v, fun hv => ?_⟩
    obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := hcov v hv
    exact h
  · intro h
    exact ⟨⟨Γ, t, ⟨rfl, rfl⟩, fun v => (h v).mp⟩, fun v hv => ⟨Γ, t, ⟨rfl, rfl⟩, (h v).mpr hv⟩⟩

/-- **IC4: two points are `≃_c` iff their instance sets are equal** (generated; ledger G0.biorth,
given S0.*; plan §3, IC4; TFa record 7230024791 §3, "Equality of points is equality of instance
sets"), at a generated type at its own site, for any points of `T_τ`, generic, partial and
correlated ones included. Equality is B20's `≃_c`; the proof reads each point as a member of the
other's biorthogonal (`membersOf_testsOf_point_iff`, Theorem 2).

*The record's example, qualified* (the review of #487, P2): the record says that `pair(v, v)` is
separated from `pair(v, w)`, with no condition. That holds exactly when their instance sets differ,
that is, when the sort of `v` and `w` has at least two closed values: at `(1 + 1) × (1 + 1)` the
value `pair(inl ⋆, inr ⋆)` is an instance of `pair(v, w)` only, and the points are not `≃_c`. At a
singleton sort they are `≃_c`: at `1 × 1` both instance sets are `{pair(⋆, ⋆)}`.
`Fixtures.fixtureCorrelatedPair` states both cases, and `Fixtures.fixtureCorrelatedPair_holds`
proves them from this theorem. -/
theorem equivC_point_iff {Γ Γ' : SortCtx genSignature} {t t' : Term signature}
    (ht : InT genSignature Γ τ t) (ht' : InT genSignature Γ' τ t') :
    EquivC (Location.single o τ) (point o t) (point o t') ↔
      ∀ v, InstanceSet genSignature Γ t v ↔ InstanceSet genSignature Γ' t' v := by
  constructor
  · intro h
    exact (membersOf_testsOf_point_iff ht ht').mp
      ⟨universeOne_point ht', fun T hT => (h T hT.1).mp (hT.2 _ rfl)⟩
  · intro h T hT
    have h₁ := (membersOf_testsOf_point_iff (o := o) ht ht').mpr h
    have h₂ := (membersOf_testsOf_point_iff (o := o) ht' ht).mpr fun v => (h v).symm
    refine ⟨fun hp => h₁.2 T ⟨hT, fun Φ hΦ => ?_⟩, fun hp => h₂.2 T ⟨hT, fun Φ hΦ => ?_⟩⟩
    · rw [hΦ]
      exact hp
    · rw [hΦ]
      exact hp

/-- **Two points have one behaviour iff their instance sets are equal** (generated; ledger
G0.biorth, given S0.*; plan §3, IC4, in the form `{t}^⊥⊥ = {t'}^⊥⊥`): their biorthogonals have the
same members exactly when `⟦t⟧ = ⟦t'⟧`. -/
theorem biorthogonal_point_eq_iff {Γ Γ' : SortCtx genSignature} {t t' : Term signature}
    (ht : InT genSignature Γ τ t) (ht' : InT genSignature Γ' τ t') :
    (∀ Φ, membersOf (Location.single o τ)
        (testsOf (Location.single o τ) (fun Ψ => Ψ = point o t)) Φ ↔
      membersOf (Location.single o τ)
        (testsOf (Location.single o τ) (fun Ψ => Ψ = point o t')) Φ) ↔
      ∀ v, InstanceSet genSignature Γ t v ↔ InstanceSet genSignature Γ' t' v := by
  constructor
  · intro h
    exact (membersOf_testsOf_point_iff ht ht').mp
      ((h _).mpr ⟨universeOne_point ht', fun T hT => hT.2 _ rfl⟩)
  · intro h Φ
    have he := (equivC_point_iff (o := o) ht ht').mpr h
    have htests : ∀ T, testsOf (Location.single o τ) (fun Ψ => Ψ = point o t) T ↔
        testsOf (Location.single o τ) (fun Ψ => Ψ = point o t') T := fun T =>
      ⟨fun ⟨hT, hp⟩ => ⟨hT, fun Ψ hΨ => by rw [hΨ]; exact (he T hT).mp (hp _ rfl)⟩,
        fun ⟨hT, hp⟩ => ⟨hT, fun Ψ hΨ => by rw [hΨ]; exact (he T hT).mpr (hp _ rfl)⟩⟩
    exact ⟨fun ⟨hU, hT⟩ => ⟨hU, fun T hT' => hT T ((htests T).mpr hT')⟩,
      fun ⟨hU, hT⟩ => ⟨hU, fun T hT' => hT T ((htests T).mp hT')⟩⟩

/-- **A closed value is an instance of itself, under any context** (support; ledger S0.pres): the
context's sorted variables get values of their sorts, which do not occur. -/
theorem instanceSet_self_of_value {Γ : SortCtx genSignature} {τ' : CaseSort genSignature.Base}
    {v : Term signature} (hv : IsValue genSignature τ' v) : InstanceSet genSignature Γ v v := by
  refine ⟨fun y => match Γ y with
    | some s => genValue s
    | none => .var y, fun y s hy => ?_, LocalisedStellar.subst_eq_self_of_ground
      (ground_of_isValue hv) _⟩
  show IsValue genSignature s (match Γ y with | some s => genValue s | none => .var y)
  rw [hy]
  exact isValue_genValue s

/-- **The biorthogonal of a set of closed points** (generated; ledger G0.biorth, given S0.*; TFa
record 7230024791 §3, "IC3: X^⊥⊥ = {t : ⟦t⟧ ⊆ X} for X ⊆ Bas_τ … This is the analogue of Terui's
Lemma 4.17"): a point of `T_τ` is a member iff its instance set lies in `X`. -/
theorem membersOf_testsOf_closedPoints_iff {X : SortCtx genSignature → Term signature → Prop}
    (hX : ∀ Δ x, X Δ x → IsValue genSignature τ x) {Γ : SortCtx genSignature}
    {t : Term signature} (ht : InT genSignature Γ τ t) :
    membersOf (Location.single o τ) (testsOf (Location.single o τ) (pointsOf o X)) (point o t) ↔
      ∀ v, InstanceSet genSignature Γ t v → ∃ Δ, X Δ v := by
  have hX' : ∀ Δ x, X Δ x → InT genSignature Δ τ x := fun Δ x h =>
    InTWith.mono (fun _ _ h => h.elim) (hX Δ x h)
  rw [biorthogonalFormula_holds τ o X hX' Γ t ht]
  constructor
  · rintro ⟨-, hcov⟩ v hv
    obtain ⟨Δ, x, hx, θ, -, rfl⟩ := hcov v hv
    rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue (hX Δ x hx))]
    exact ⟨Δ, hx⟩
  · intro h
    obtain ⟨v₀, hv₀, hu₀⟩ := exists_value_of_inT ht
    have hv₀t := instanceSet_of_unifiable isValue_genValue ht hv₀ hu₀
    obtain ⟨Δ₀, hX₀⟩ := h v₀ hv₀t
    refine ⟨⟨Δ₀, v₀, hX₀, fun w hw => ?_⟩, fun v hv => ?_⟩
    · obtain ⟨θ, -, rfl⟩ := hw
      rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv₀)]
      exact hv₀t
    · obtain ⟨Δ, hΔ⟩ := h v hv
      exact ⟨Δ, v, hΔ, instanceSet_self_of_value (hX Δ v hΔ)⟩

/-- **The closed points of the biorthogonal of a set of closed points are that set** (generated;
ledger G0.biorth, given S0.*; TFa record 7230024791 §3, "so ClosedPts(X^⊥⊥) = X"). -/
theorem membersOf_testsOf_closedPoints_value_iff
    {X : SortCtx genSignature → Term signature → Prop}
    (hX : ∀ Δ x, X Δ x → IsValue genSignature τ x) {v : Term signature}
    (hv : IsValue genSignature τ v) :
    membersOf (Location.single o τ) (testsOf (Location.single o τ) (pointsOf o X)) (point o v) ↔
      ∃ Δ, X Δ v := by
  rw [membersOf_testsOf_closedPoints_iff hX (isValue_iff_inT_none.mp hv)]
  constructor
  · intro h
    exact h v ((instanceSet_value_iff hv).mpr rfl)
  · intro h w hw
    rw [(instanceSet_value_iff hv).mp hw]
    exact h

/-- **The generic point is a member iff the instance sets cover every value** (generated; ledger
G0.biorth, given S0.*; TFa record 7230024791 §3, "SA's IC4: the generic point is a member iff the
⟦x⟧ cover every closed value"): `[−o(X)]`, `X` a variable of sort `τ`, is in `X^⊥⊥` exactly when
every closed value of `τ` is an instance of some `x ∈ X`. -/
theorem membersOf_testsOf_genericPoint_iff {X : SortCtx genSignature → Term signature → Prop}
    (hX : ∀ Δ x, X Δ x → InT genSignature Δ τ x) :
    membersOf (Location.single o τ) (testsOf (Location.single o τ) (pointsOf o X))
        (point o (.var 0)) ↔
      ∀ v, IsValue genSignature τ v → ∃ Δ x, X Δ x ∧ InstanceSet genSignature Δ x v := by
  let Γ₀ : SortCtx genSignature := fun y => if y = 0 then some τ else none
  have h0 : InT genSignature Γ₀ τ (.var 0) := InTWith.var ⟨ite_eq_left rfl, sortInhabited_gen τ⟩
  have hgen : ∀ v, InstanceSet genSignature Γ₀ (.var 0) v ↔ IsValue genSignature τ v := by
    intro v
    refine ⟨isValue_of_instanceSet h0, fun hv => ⟨fun y => if y = 0 then v else .var y,
      fun y s hy => ?_, ite_eq_left rfl⟩⟩
    by_cases hy0 : y = 0
    · subst hy0
      have : s = τ := Option.some.inj (hy.symm.trans (ite_eq_left rfl))
      subst this
      show IsValue genSignature s (if (0 : Nat) = 0 then v else .var 0)
      rw [ite_eq_left rfl]
      exact hv
    · have : Γ₀ y = none := ite_eq_right hy0
      rw [this] at hy
      cases hy
  rw [biorthogonalFormula_holds τ o X hX Γ₀ _ h0]
  constructor
  · rintro ⟨-, hcov⟩ v hv
    exact hcov v ((hgen v).mpr hv)
  · intro h
    obtain ⟨Δ₀, x₀, hx₀, -⟩ := h (genValue τ) (isValue_genValue τ)
    exact ⟨⟨Δ₀, x₀, hx₀, fun w hw => (hgen w).mpr (isValue_of_instanceSet (hX _ _ hx₀) hw)⟩,
      fun v hv => h v ((hgen v).mp hv)⟩

end Corollaries

/-! ## IC4's example, qualified (the review of #487, P2)

The TFa record's example of IC4, `pair(v, v)` separated from `pair(v, w)`, holds when the sort of
`v` and `w` has two closed values, and fails at a singleton sort. Both cases, from
`equivC_point_iff`. -/

/-- **`⋆` is the only value of `1`** (support; ledger S0.pres), at any signature. -/
theorem eq_unitTerm_of_isValue_one {v : Term signature} (h : IsValue S .one v) : v = unitTerm := by
  cases h with
  | var hv => exact hv.elim
  | unit => rfl

/-- **`pair` is injective** (support; ledger L.encoding). -/
theorem pairTerm_inj {u v u' v' : Term signature} (h : pairTerm u v = pairTerm u' v') :
    u = u' ∧ v = v' :=
  dot_inj (ctorTerm_inj (GenCtor.six_le_symbol .pair) h).2

namespace Fixtures

/-- **The generated type `1 × 1`** (calibration; ledger S0.sorts). -/
def oneOne : CaseSort genSignature.Base := .prod .one .one

/-- **The generated type `(1 + 1) × (1 + 1)`** (calibration; ledger S0.sorts). -/
def twoTwo : CaseSort genSignature.Base := .prod two two

/-- **The correlated payload `pair(v, v)`** (calibration; ledger S0.pres; TFa record 7230024791
§3), `v` the variable `0`. -/
def pairVV : Term signature := pairTerm (.var 0) (.var 0)

/-- **The independent payload `pair(v, w)`** (calibration; ledger S0.pres; TFa record 7230024791
§3), `v` and `w` the variables `0` and `1`. -/
def pairVW : Term signature := pairTerm (.var 0) (.var 1)

/-- **The sort context of `v` and `w`, both of sort `σ`** (calibration; ledger S0.sorts). -/
def ctxVW (σ : CaseSort genSignature.Base) : SortCtx genSignature :=
  fun y => if y ≤ 1 then some σ else none

/-- **IC4's example, qualified** (fixture; ledger G0.biorth; TFa record 7230024791 §3, "Correlated
points such as pair(v, v) … are separated from pair(v, w)"; the review of #487, P2): at every site
`o`, the correlated point `[−o(pair(v, v))]` and the independent point `[−o(pair(v, w))]` are not
`≃_c` at `(1 + 1) × (1 + 1)`, and are `≃_c` at `1 × 1`, where their instance sets coincide. -/
def fixtureCorrelatedPair : Prop :=
  ∀ o : StableSite,
    ¬ EquivC (Location.single o twoTwo) (point o pairVV) (point o pairVW) ∧
      EquivC (Location.single o oneOne) (point o pairVV) (point o pairVW)

theorem ctxVW_zero (σ : CaseSort genSignature.Base) : ctxVW σ 0 = some σ := ite_eq_left (by decide)

theorem ctxVW_one (σ : CaseSort genSignature.Base) : ctxVW σ 1 = some σ := ite_eq_left (by decide)

/-- **`pair(v, v)` is in `T_{σ×σ}`** (calibration; ledger S0.sorts). -/
theorem inT_pairVV (σ : CaseSort genSignature.Base) :
    InT genSignature (ctxVW σ) (.prod σ σ) pairVV :=
  .pair (.var ⟨ctxVW_zero σ, sortInhabited_gen σ⟩) (.var ⟨ctxVW_zero σ, sortInhabited_gen σ⟩)

/-- **`pair(v, w)` is in `T_{σ×σ}`** (calibration; ledger S0.sorts). -/
theorem inT_pairVW (σ : CaseSort genSignature.Base) :
    InT genSignature (ctxVW σ) (.prod σ σ) pairVW :=
  .pair (.var ⟨ctxVW_zero σ, sortInhabited_gen σ⟩) (.var ⟨ctxVW_one σ, sortInhabited_gen σ⟩)

/-- **At `1 × 1`, both instance sets are `{pair(⋆, ⋆)}`** (calibration; ledger S0.pres). -/
theorem instanceSet_oneOne_iff {t : Term signature} (ht : t = pairVV ∨ t = pairVW)
    (v : Term signature) :
    InstanceSet genSignature (ctxVW .one) t v ↔ v = pairTerm unitTerm unitTerm := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have h0 := eq_unitTerm_of_isValue_one (hθ 0 _ (ctxVW_zero _))
    have h1 := eq_unitTerm_of_isValue_one (hθ 1 _ (ctxVW_one _))
    rcases ht with rfl | rfl
    · show Term.subst θ (pairTerm (.var 0) (.var 0)) = _
      rw [subst_pairTerm]
      show pairTerm (θ 0) (θ 0) = _
      rw [h0]
    · show Term.subst θ (pairTerm (.var 0) (.var 1)) = _
      rw [subst_pairTerm]
      show pairTerm (θ 0) (θ 1) = _
      rw [h0, h1]
  · rintro rfl
    refine ⟨fun _ => unitTerm, fun y s h => ?_, ?_⟩
    · by_cases hy : y ≤ 1
      · rw [ctxVW, ite_eq_left hy] at h
        cases h
        exact InTWith.unit
      · rw [ctxVW, ite_eq_right hy] at h
        cases h
    · rcases ht with rfl | rfl
      · show Term.subst _ (pairTerm (.var 0) (.var 0)) = _
        rw [subst_pairTerm]
        rfl
      · show Term.subst _ (pairTerm (.var 0) (.var 1)) = _
        rw [subst_pairTerm]
        rfl

/-- **IC4's example, qualified, proved** (calibration; ledger G0.biorth; the review of #487, P2):
by `equivC_point_iff`, at `(1 + 1) × (1 + 1)` the value `pair(inl ⋆, inr ⋆)` is an instance of
`pair(v, w)` and not of `pair(v, v)`; at `1 × 1` both instance sets are `{pair(⋆, ⋆)}`. -/
theorem fixtureCorrelatedPair_holds : fixtureCorrelatedPair := by
  intro o
  refine ⟨fun h => ?_, (equivC_point_iff (inT_pairVV .one) (inT_pairVW .one)).mpr fun v =>
    (instanceSet_oneOne_iff (.inl rfl) v).trans (instanceSet_oneOne_iff (.inr rfl) v).symm⟩
  have hiff := (equivC_point_iff (o := o) (inT_pairVV two) (inT_pairVW two)).mp h
  have hw : InstanceSet genSignature (ctxVW two) pairVW
      (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) := by
    refine ⟨fun y => if y = 0 then inlTerm unitTerm else inrTerm unitTerm, fun y s hy => ?_, ?_⟩
    · by_cases hle : y ≤ 1
      · rw [ctxVW, ite_eq_left hle] at hy
        cases hy
        by_cases h0 : y = 0
        · show IsValue genSignature two (if y = 0 then _ else _)
          rw [ite_eq_left h0]
          exact InTWith.inl InTWith.unit
        · show IsValue genSignature two (if y = 0 then _ else _)
          rw [ite_eq_right h0]
          exact InTWith.inr InTWith.unit
      · rw [ctxVW, ite_eq_right hle] at hy
        cases hy
    · show Term.subst _ (pairTerm (.var 0) (.var 1)) = _
      rw [subst_pairTerm]
      rfl
  obtain ⟨θ, -, he⟩ := (hiff _).mpr hw
  rw [show pairVV = pairTerm (.var 0) (.var 0) from rfl, subst_pairTerm] at he
  obtain ⟨h₁, h₂⟩ := pairTerm_inj he
  have := (ctorTerm_inj (GenCtor.six_le_symbol .inr) (h₁.symm.trans h₂)).1
  exact absurd this (by decide)

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
