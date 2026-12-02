import Experiments.CaseTyped.NegativeGuards
import Experiments.CaseTyped.PointBiorthogonals
import Experiments.CaseTyped.InternalCompleteness
import Experiments.CaseTyped.ErasureInvariance

/-!
# R_c⁺: the negative-guard calibration, proved (H8-14, H8-15a)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the statement-first specification
`CaseTyped.NegativeGuards` (#513) of the H8 track's negative-guard calibration: H8-14's
negative-guard lemma (#58 record 7341973333) and its immediate consequences, with H8-15a's rigidity
at right combs and their products (record 7342327667), in the order that the review of #513
approved. It is a bounded calibration of how the pole `P_sh` counts shadow classes against one
consumer beside one blank star. It is not a step toward dependent or higher types, and nothing here
claims one. No Gate 0 definition, base target, base module, `CaseTyped.Targets` or checker changes,
and no proof uses `HMGU`.

**What it proves,** in the approved order.
1. *The negative-guard lemma* (`negativeGuard_pSh_iff_holds`; H8-14a, ll. 7–15), by H8-14a's
   route: `N_g` is an interface test (`testUniverse_guardTest`), with no `−` ray at `o`, one guard
   and one blank star, so Lemma B's verdict (`pSh_point_iff_of_testLists`) is "pass iff the point
   does not unify with the guard", and over the generated types unification is a common closed
   instance (`unifiable_iff_exists_instanceSet`).
2. *Cylinders* (`cylinder_instanceSet_holds`; H8-14a, l. 19; H8-15a, l. 9), from an induction on
   the cylinder at an arbitrary starting offset `n`:
   - the support interval: the context sorts only `n, …, n + width − 1`
     (`Cylinder.le_and_lt_of_ctxFrom`), and the pattern's variables lie there
     (`Cylinder.le_and_lt_of_hasVar_patternFrom`);
   - context agreement: a product's context extends each side's
     (`Cylinder.ctxFrom_prod_of_left`, `Cylinder.ctxFrom_prod_of_right`);
   - linearity: the pattern's variable occurrences are the interval, each once, in order
     (`Cylinder.varOccurrences_patternFrom`, `Cylinder.linearTerm_patternFrom`);
   - typing, under any sort context that extends the cylinder's (`Cylinder.inT_patternFrom`);
   - the exact instance set, under any such context (`Cylinder.instanceSet_patternFrom_iff`, from
     `Cylinder.mem_subst_patternFrom` and `Cylinder.instanceSet_patternFrom_of_mem`).

   The guard's theorem is the offset `0`, under the cylinder's own context. For a family:
   `familyCovers_guards_iff`, `wellSortedFamily_guards`.
3. *Reserved-value rigidity* (`reservedRigidity_holds`; H8-14b, l. 28; H8-15a, ll. 7 and 11).
   - The right-comb induction (`instanceSet_combReserved_of_ne`): a variable at a sum spans the
     reserved leaf (`instanceSet_var_of_isValue`), the left branch is unit, with one instance, and
     the right branch recurses.
   - Products (`CombProduct.exists_instanceSet_hasReservedLeaf`): the instances of a pair are the
     pairs of its components' instances under *one* sorted substitution on the common context
     (`instanceSet_pairTerm_iff`), so each projection of the pair's instance set is the component's
     instance set (`instanceSet_pairTerm_left_iff`, `instanceSet_pairTerm_right_iff`, with
     `pairTerm_inj`); for sums, `instanceSet_inlTerm_iff` and `instanceSet_inrTerm_iff`. Which
     component of two distinct pairs differs is decided on closed values
     (`isValue_gen_eq_or_ne`), by the constructors' injectivity and distinct heads.
   - The reserve cylinders, separately: well-formedness (`CombProduct.reserveCylinders_wellFormed`),
     sort (`CombProduct.reserveCylinders_sort`) and the exact union
     (`CombProduct.hasReservedLeaf_iff_mem_reserveCylinders`).
   - The literal corollary of the review's answer 1: a family that holds the reserve cylinders'
     guards covers the reserved values (`coversReserves_of_reserveCylinders`).
4. *Typed points*: `guardedPoints_members_iff_holds` (H8-14a, ll. 16–17), each `N_g` on its own
   beside the co-points (`psh_point_coPoint`); its closed-point form
   `guardedBehaviour_closedPoint_iff`; and `guardedPoints_closed_holds` (H8-14b, l. 28), from
   rigidity and the inhabitation of the generated sorts (`exists_instanceSet_gen`).
5. *Raw members and the classification*: `guardedBehaviour_members_iff_holds` (H8-14a, l. 18;
   H8-15a, l. 9) and `guardedBehaviour_classification_holds` (H8-14b, l. 28; H8-15a, l. 11). Both
   directions are lifted from typed points to arbitrary raw members: through the co-points'
   inclusion and the polar Galois law (`caseType_of_guardedBehaviour`, by
   `coPoints_iff_testsOf_basis`), `typeMembers_holds`, and typed erasure invariance
   (`membersOf_iff_of_erasedEquivalent`, by `psh_iff_of_erasedEquivalent`). The reverse biorthogonal
   inclusion goes through the type (`caseType_of_membersOf_testsOf_values`), the empty admitted set
   included, and then through the point theorem `membersOf_testsOf_closedPoints_iff`. The existence
   clause uses a typed point's instance. The classification is through `equivC_point_iff`.
6. *The fixtures* (H8-14b): `Fixtures.fixtureC2Guards_holds`, `Fixtures.fixtureC2Fibres_holds` and
   `Fixtures.fixtureC2Optimal_holds`, the last through the coordinate-box lemma for any well-formed
   cylinder over `T` (`Fixtures.c2Coordinates`, `Fixtures.c2Triple_mem_of_mem`), leaves at product
   nodes included (`Cylinder.exists_prod_of_sort_prod`, `Cylinder.eq_or_forall_mem_of_sort_sum`);
   and the two fixtures of the review of #513, `Fixtures.fixtureIllSortedGuard_holds` and
   `Fixtures.fixtureOverlappingGuards_holds` (`not_pSh_of_unifiable_guards`).

**Source contract.** The #58 records, by comment id, with the lines of the comment body, as in
`CaseTyped.NegativeGuards`.
- H8-14 (7341973333): §a, ll. 5–19: the lemma and its proof from the library's lemmas (ll. 7–15),
  the corollary for a finite guard family and the raw members (ll. 16–18), cylinders, and each
  `N_g` a test on its own (l. 19); §b, ll. 21–30: the C2 encoding and its fibres (ll. 23–26),
  rigidity and the classification (l. 28), optimality (l. 30).
- H8-15 (7342327667): §a, ll. 5–13: separate tests and reserve cylinders (l. 7), the behaviour and
  its raw members (l. 9), rigidity at right combs and products, the classification (l. 11).
- The review of #513, which approves the specification and this order: its points 1 (well-sorted
  families, each guard its own test, the two fixtures), 2 (the offset induction; one sorted
  substitution at pairs; the reserve cylinders proved separately), 3 (both directions lifted to raw
  members; the reverse inclusion through the type; existence through a typed instance), 4 (the
  coordinate-box lemma for any cylinder over `T`; the fixtures' strengthenings) and its answer 1
  (the semantic `CoversReserves`, with the literal corollary).
- The blind reproduction (7343331874) is cited as [computed] evidence for rigidity only, in
  `reservedRigidity_holds`; no proof here uses it. H8-14's own enumeration counts (l. 42) are
  unaudited (the correction, 7343109274), and are neither stated nor used.

**What is not claimed.**
- Anything about dependent or higher types, central extensions, weak names or H8-13's parameter
  category; nor a native empty sort or an initial object, from the empty fibre.
- That a point member is a closed term: it has one instance, and may hold variables at unit
  positions; at `combSort 0` every value is reserved. Nor that a raw member is `~E` to a closed
  point: it is `~E` to a typed point, and `≃_c` to the closed point of that point's one instance.
- Rigidity beyond products of right combs: no general "rigid family" framework.
- Minimality among arbitrary stellar tests, correlated term patterns or multi-consumer tests, or
  the uniqueness of the four-guard cover: optimality is among the well-formed cylinders over `T`.
- H8-14c's selected cut, H8-14d's restricted quotient category, H8-15a's uniform compiler as a
  general theorem, with its zero-field and empty-allowed cases, and H8-15b–c: deferred, as in the
  specification.

**Choices made here,** where the sources and the review leave something open.
- *Context agreement* is stated as extension: typing and the exact instance set hold under any
  sort context that extends the cylinder's, numbered from any `n`; a product's context extends both
  sides', the right side's because the two intervals are apart.
- *Rigidity without choice*: "two distinct instances" at a pair is split by deciding equality of
  the left components, closed values of a generated type (`isValue_gen_eq_or_ne`), not classically.
- *The coordinate-box lemma* takes a well-formed cylinder, as the fixture's families are: a leaf at
  a product node is then split into two leaves with the same values, a fixed value of a product
  being a pair of values.
- *Pairwise inequivalence* in `fixtureC2Guards` is `List.Pairwise` over the list of the six
  triples, which has no repetition.
- *The overlapping family* is the two reserve guards `(r, x)` and `(x, r)` of `(1 + 1) × (1 + 1)`,
  the smallest product of right combs whose reserve cylinders overlap; the fixture also states
  that the one test with both consumers is passed by nothing, the "ill-split collapse" that H8-14a
  avoids (l. 19).
- *Helpers beside `CaseTyped.Exactness`'.* `exists_closedSorted_gen` and `exists_instanceSet_gen`
  are the generated types' forms, without choice, of its `closedSorted_valueSubst` and
  `exists_instanceSet`, which pick values classically at inhabited bases; and
  `instanceSet_var_of_isValue` is the converse half of its `instanceSet_genericPoint_iff`, at any
  sorted variable of any context. That module also has one-line lemmas with the content of some
  steps here (`inlTerm_inj`, `inrTerm_inj`, `isValue_sum_inv`, `isValue_prod_inv`,
  `varOccurrences_eq_nil_of_isValue`). It is not imported: this module reads `ctorTerm_inj` and the
  constructors of `InTWith` directly, and defines no second copy of them.

**Choice.** Lemma B's verdict decides classically whether a point unifies with a guard, and `~E`
is R00's, classical. So these use `Classical.choice`: `negativeGuard_pSh_iff_holds`,
`pSh_point_guardTest_iff`, `guardedPoints_members_iff_holds`, `guardedBehaviour_closedPoint_iff`,
`guardedPoints_closed_holds`, `membersOf_iff_of_erasedEquivalent`,
`guardedBehaviour_members_iff_holds`, `guardedBehaviour_classification_holds`,
`Fixtures.fixtureC2Guards_holds`, `Fixtures.fixtureC2Fibres_holds`,
`Fixtures.fixtureC2Optimal_holds`, which also decides classically whether a family covers a
witness, and `Fixtures.fixtureOverlappingGuards_holds`. Every other declaration uses at most
`propext` and `Quot.sound`: `cylinder_instanceSet_holds` and `reservedRigidity_holds` with all
their lemmas, the interface-test lemmas, `Fixtures.fixtureIllSortedGuard_holds`, and the fixtures'
lemmas, the coordinate-box lemma among them. The library's `List.nodup_range'` uses choice; the
private `nodup_range'_from` replaces it.

**Ledger** (plan §4). Scope: base. Generated here: `negativeGuard_pSh_iff_holds`,
`cylinder_instanceSet_holds`, `reservedRigidity_holds`, `guardedPoints_members_iff_holds`,
`guardedPoints_closed_holds`, `guardedBehaviour_members_iff_holds` and
`guardedBehaviour_classification_holds` (G1.rel, given S0.*), each with its statement's row, which
is now proved. Support, proved: the lemmas on interface tests (S0.interface), on substitutions,
instance sets, cylinders' patterns and values, and the reserve cylinders (S0.pres), on contexts,
typing and sorts (S0.sorts), `membersOf_iff_of_erasedEquivalent` (S0.psh),
`not_pSh_of_unifiable_guards` (S0.H3c), and the steps of rigidity, of the point theorem and of the
raw members (G1.rel). Calibration, proved: the five fixtures' proofs (G1.rel, given S0.*) and their
lemmas (S0.pres, S0.sorts, L.encoding, G1.rel). Supplied here: nothing.

**Imports.** `CaseTyped.NegativeGuards`, for the statements; `CaseTyped.PointBiorthogonals`, for
Lemma B's verdict (`pSh_point_iff_of_testLists`), unification as a common instance, IC4
(`equivC_point_iff`) and Theorem 2's corollary (`membersOf_testsOf_closedPoints_iff`);
`CaseTyped.InternalCompleteness`, for `typeMembers_holds` and `psh_point_coPoint`;
`CaseTyped.ErasureInvariance`, for `psh_iff_of_erasedEquivalent` and `equivC_of_erasedEquivalent`.
Through them `CaseTyped.CoPoints` (the consumer beside a blank star, `genValue`,
`coPoints_iff_testsOf_basis`), `CaseTyped.Roles` (`universeOne_point`, `typed_point`,
`caseType_of_basisPoints`), `CaseTyped.PointTests` (`siteRay_of_typed_single`) and
`CaseTyped.Grounding` (`subst_pairTerm`, `subst_unitTerm`, `ground_of_isValue`). No calibration
module is imported, and no module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## 1. The negative-guard lemma (H8-14a) -/

section NegativeGuard

/-- **`N_g` is an interface test at `{o : τ}`, for a guard of `T_τ`** (support; ledger
S0.interface; H8-14a, l. 12, its `hT`), over any sort signature: the first clause of the
negative-guard lemma, which does not depend on the point. `N_g` is in the universe with a point of
`T_τ` (`Fixtures.pairUniverseCore_consumerBlank`, read at the guard's own point) and has no
internal link (`noInternalLinks_consumerBlank`). No axiom of choice. -/
theorem testUniverse_guardTest {S : SortSignature} {τ : CaseSort S.Base} {o : StableSite}
    {g : SortCtx S × Term signature} (hg : InT S g.1 τ g.2) :
    TestUniverse (Location.single o τ) (guardTest o g) :=
  ⟨(Fixtures.pairUniverseCore_consumerBlank (o := o) (g := g) hg hg).test,
    noInternalLinks_consumerBlank⟩

variable {τ : CaseSort genSignature.Base} {o : StableSite}

/-- **1. The negative-guard lemma, proved** (generated; ledger G1.rel, given S0.*; #58 record
7341973333, H8-14a, ll. 7–15; record 7342327667, H8-15a, l. 7): `negativeGuard_pSh_iff`, by H8-14a's
route.
- `N_g` is in the universe with the point (`Fixtures.pairUniverseCore_consumerBlank`) and has no
  internal link (`noInternalLinks_consumerBlank`): an interface test (l. 12;
  `testUniverse_guardTest`).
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
    testUniverse_guardTest (g := (Γg, g)) hg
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
instance set (`Cylinder.instanceSet_patternFrom_iff`). No axiom of choice. -/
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

/-! ## 6. The fixtures (H8-14b)

The C2 encoding, its fibres and its optimality, then the two fixtures that the review of #513 asked
for: the ill-sorted guard, and an overlapping family. -/

/-- **With the reserve cylinders' guards alone, the admitted values are the values with no reserved
leaf** (support; ledger G1.rel; H8-15a, l. 9, "contain no reserve"): `reservedRigidity`'s last
clause, read on `GuardAdmitted`. -/
theorem guardAdmitted_reserveCylinders_iff (P : CombProduct) (v : Term signature) :
    GuardAdmitted P.sort (P.reserveCylinders.map Cylinder.guard) v ↔
      IsValue genSignature P.sort v ∧ ¬ P.HasReservedLeaf v :=
  ⟨fun ⟨hv, hno⟩ => ⟨hv, fun h => hno (((reservedRigidity_holds P).2.2 v hv).mp h)⟩,
    fun ⟨hv, hno⟩ => ⟨hv, fun h => hno (((reservedRigidity_holds P).2.2 v hv).mpr h)⟩⟩

/-- **A test with two consumers at one case-typed site whose guards unify is passed by nothing**
(support; ledger S0.H3c; B10, B11 (i); H8-14a, l. 19, "#502 ill-split collapse"): the two stars are
alternatives of one split, whose guards H3_c asks to be pairwise non-unifiable
(`SplitsWellShaped.disjoint`), so no pair with the test is in the universe. -/
theorem not_pSh_of_unifiable_guards {S : SortSignature} {L : Location S}
    {T : RawConstellation signature} {k k' p p' : Nat} {d : StableSite} {g g' : Term signature}
    (hd : L.IsCaseTyped d) (hk : GuardAt T k d p g) (hk' : GuardAt T k' d p' g') (hne : k ≠ k')
    (hu : LocalisedStellar.Unifiable g g') (Φ : RawConstellation signature) : ¬ PSh L Φ T :=
  fun hP => hP.1.core.h3c.splitsTest.disjoint k k' d ⟨hd, ⟨p, g, hk⟩, k', hne.symm, p', g', hk'⟩
    ⟨hd, ⟨p', g', hk'⟩, k, hne, p, g, hk⟩ hne p p' g g' hk hk' hu

namespace Cylinder

/-- **The pairs of a product of cylinders** (support; ledger S0.pres): `pair(a, b)` is a value of
`l × r` iff `a` is one of `l` and `b` one of `r`, `pair` being injective (`pairTerm_inj`). -/
theorem mem_prod_pairTerm_iff {l r : Cylinder} {a b : Term signature} :
    (Cylinder.prod l r).Mem (pairTerm a b) ↔ l.Mem a ∧ r.Mem b := by
  constructor
  · rintro ⟨a', b', he, ha, hb⟩
    obtain ⟨rfl, rfl⟩ := pairTerm_inj he
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, b, rfl, ha, hb⟩

/-- **A leaf at a product node has the values of a product of two leaves** (support; ledger
S0.pres; the specification's choice on cylinders: "a cylinder may fix or free a whole sub-product
at once; its set of values is the same as with the sub-product's coordinates fixed or freed one by
one"): every well-formed cylinder over `σ × τ` has the values of a product of two well-formed
cylinders, over `σ` and over `τ`. A fixed value of `σ × τ` is a pair of values, and the values of
`σ × τ` are the pairs of values. -/
theorem exists_prod_of_sort_prod : ∀ {c : Cylinder}, c.WellFormed →
    ∀ {σ τ : CaseSort genSignature.Base}, c.sort = .prod σ τ →
    ∃ l r : Cylinder, l.WellFormed ∧ r.WellFormed ∧ l.sort = σ ∧ r.sort = τ ∧
      ∀ w, c.Mem w ↔ (Cylinder.prod l r).Mem w
  | .fixed _ v, hc, σ, τ, hs => by
      have hs' : _ = CaseSort.prod σ τ := hs
      subst hs'
      have hc' : InTWith genSignature (fun _ _ => False) (.prod σ τ) v := hc
      cases hc' with
      | var h => exact h.elim
      | @pair _ _ v₁ v₂ h₁ h₂ =>
          refine ⟨.fixed σ v₁, .fixed τ v₂, h₁, h₂, rfl, rfl, fun w => ⟨fun hw => ?_, ?_⟩⟩
          · exact ⟨v₁, v₂, hw, rfl, rfl⟩
          · rintro ⟨a, b, rfl, ha, hb⟩
            show pairTerm a b = pairTerm v₁ v₂
            rw [show a = v₁ from ha, show b = v₂ from hb]
  | .wild _, _, σ, τ, hs => by
      have hs' : _ = CaseSort.prod σ τ := hs
      subst hs'
      refine ⟨.wild σ, .wild τ, trivial, trivial, rfl, rfl, fun w => ⟨fun hw => ?_, ?_⟩⟩
      · have hw' : InTWith genSignature (fun _ _ => False) (.prod σ τ) w := hw
        cases hw' with
        | var h => exact h.elim
        | pair h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
      · rintro ⟨a, b, rfl, ha, hb⟩
        exact InTWith.pair ha hb
  | .prod l r, hc, σ, τ, hs => by
      have hs' : CaseSort.prod l.sort r.sort = CaseSort.prod σ τ := hs
      injection hs' with h₁ h₂
      exact ⟨l, r, hc.1, hc.2, h₁, h₂, fun _ => Iff.rfl⟩

/-- **A cylinder over a sum is one coordinate, fixed or free** (support; ledger S0.pres; H8-14b,
l. 30, "axis-aligned cylinders"): of two of its values, either they are equal, or the coordinate is
free and every value of the sort is one. -/
theorem eq_or_forall_mem_of_sort_sum : ∀ {c : Cylinder} {σ τ : CaseSort genSignature.Base},
    c.sort = .sum σ τ → ∀ {a a' : Term signature}, c.Mem a → c.Mem a' →
    a = a' ∨ ∀ x, IsValue genSignature (.sum σ τ) x → c.Mem x
  | .fixed _ _, _, _, _, _, _, ha, ha' =>
      .inl ((show _ = _ from ha).trans (show _ = _ from ha').symm)
  | .wild _, _, _, hs, _, _, _, _ => .inr fun x hx => by
      have hs' : _ = CaseSort.sum _ _ := hs
      subst hs'
      exact hx
  | .prod l r, _, _, hs, _, _, _, _ => by
      have hs' : CaseSort.prod l.sort r.sort = CaseSort.sum _ _ := hs
      cases hs'

end Cylinder

namespace Fixtures

/-! ### The C2 data: `D`'s three values, and the triples -/

/-- **`0 ≠ 1`** (calibration; ledger S0.pres): `inl` and `inr` have distinct heads. -/
theorem c2Zero_ne_c2One : c2Zero ≠ c2One := fun e =>
  absurd (ctorTerm_inj (GenCtor.six_le_symbol .inr) e).1 (by decide)

/-- **`0 ≠ j`** (calibration; ledger S0.pres). -/
theorem c2Zero_ne_c2Reserve : c2Zero ≠ c2Reserve := fun e =>
  absurd (ctorTerm_inj (GenCtor.six_le_symbol .inr) e).1 (by decide)

/-- **`1 ≠ j`** (calibration; ledger S0.pres): `inr` is injective, and `inl ⋆ ≠ inr ⋆`. -/
theorem c2One_ne_c2Reserve : c2One ≠ c2Reserve := fun e =>
  absurd (ctorTerm_inj (GenCtor.six_le_symbol .inr)
    (ctorTerm_inj (GenCtor.six_le_symbol .inr) e).2).1 (by decide)

/-- **`0` is a value of `D`** (calibration; ledger S0.pres). -/
theorem isValue_c2Zero : IsValue genSignature c2Field c2Zero := InTWith.inl InTWith.unit

/-- **`1` is a value of `D`** (calibration; ledger S0.pres). -/
theorem isValue_c2One : IsValue genSignature c2Field c2One := InTWith.inr (InTWith.inl InTWith.unit)

/-- **`j` is a value of `D`** (calibration; ledger S0.pres). -/
theorem isValue_c2Reserve : IsValue genSignature c2Field c2Reserve := isValue_combReserved 2

/-- **`D`'s values are `0`, `1` and `j`** (calibration; ledger S0.pres; H8-14b, l. 23). -/
theorem isValue_c2Field_iff {v : Term signature} :
    IsValue genSignature c2Field v ↔ v = c2Zero ∨ v = c2One ∨ v = c2Reserve := by
  constructor
  · intro hv
    have hv' : InTWith genSignature (fun _ _ => False) (.sum .one (.sum .one .one)) v := hv
    cases hv' with
    | var hx => exact hx.elim
    | inl hu =>
        rw [eq_unitTerm_of_isValue_one hu]
        exact .inl rfl
    | inr hu =>
        cases hu with
        | var hx => exact hx.elim
        | inl hu' =>
            rw [eq_unitTerm_of_isValue_one hu']
            exact .inr (.inl rfl)
        | inr hu' =>
            rw [eq_unitTerm_of_isValue_one hu']
            exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact isValue_c2Zero
    · exact isValue_c2One
    · exact isValue_c2Reserve

/-- **Triples are equal iff their coordinates are** (calibration; ledger L.encoding):
`pairTerm_inj`, twice. -/
theorem c2Triple_inj {e a z e' a' z' : Term signature} :
    c2Triple e a z = c2Triple e' a' z' ↔ e = e' ∧ a = a' ∧ z = z' := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := pairTerm_inj h
    obtain ⟨h₂, h₃⟩ := pairTerm_inj h₂
    exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- **`T`'s values are the triples of values of `D`** (calibration; ledger S0.pres; H8-14b,
l. 23). -/
theorem isValue_c2Ambient_iff {v : Term signature} :
    IsValue genSignature c2Ambient v ↔ ∃ e a z, v = c2Triple e a z ∧
      IsValue genSignature c2Field e ∧ IsValue genSignature c2Field a ∧
        IsValue genSignature c2Field z := by
  constructor
  · intro hv
    have hv' : InTWith genSignature (fun _ _ => False)
        (.prod c2Field (.prod c2Field c2Field)) v := hv
    cases hv' with
    | var hx => exact hx.elim
    | pair he haz =>
        cases haz with
        | var hx => exact hx.elim
        | pair ha hz => exact ⟨_, _, _, rfl, he, ha, hz⟩
  · rintro ⟨e, a, z, rfl, he, ha, hz⟩
    exact InTWith.pair he (InTWith.pair ha hz)

/-! ### The four guards, and the six admitted triples -/

/-- **The four cylinders are well-formed, over `T`** (calibration; ledger G1.rel; H8-14b,
ll. 24–25). -/
theorem wellFormed_c2Cylinders : ∀ c ∈ c2Cylinders, c.WellFormed ∧ c.sort = c2Ambient := by
  intro c hc
  have hc' : c ∈ [c2ReserveFirst, c2ReserveSecond, c2ReserveThird, c2Splitting] := hc
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact ⟨⟨isValue_c2Reserve, trivial, trivial⟩, rfl⟩
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact ⟨⟨trivial, isValue_c2Reserve, trivial⟩, rfl⟩
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact ⟨⟨trivial, trivial, isValue_c2Reserve⟩, rfl⟩
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact ⟨⟨isValue_c2One, isValue_c2One, trivial⟩, rfl⟩
  · cases hc'

/-- **The values that the four guards cover** (calibration; ledger G1.rel; H8-14b, ll. 25–26): a
triple of values of `D` is an instance of one of them iff a coordinate is the reserved `j`, or the
first two are `1`. -/
theorem familyCovers_c2Guards_iff {e a z : Term signature}
    (he : IsValue genSignature c2Field e) (ha : IsValue genSignature c2Field a)
    (hz : IsValue genSignature c2Field z) :
    FamilyCovers genSignature c2Guards (c2Triple e a z) ↔
      e = c2Reserve ∨ a = c2Reserve ∨ z = c2Reserve ∨ (e = c2One ∧ a = c2One) := by
  refine (familyCovers_guards_iff (fun c hc => (wellFormed_c2Cylinders c hc).1) _).trans ?_
  have h₁ : c2ReserveFirst.Mem (c2Triple e a z) ↔
      e = c2Reserve ∧ IsValue genSignature c2Field a ∧ IsValue genSignature c2Field z :=
    Cylinder.mem_prod_pairTerm_iff.trans (and_congr Iff.rfl Cylinder.mem_prod_pairTerm_iff)
  have h₂ : c2ReserveSecond.Mem (c2Triple e a z) ↔
      IsValue genSignature c2Field e ∧ a = c2Reserve ∧ IsValue genSignature c2Field z :=
    Cylinder.mem_prod_pairTerm_iff.trans (and_congr Iff.rfl Cylinder.mem_prod_pairTerm_iff)
  have h₃ : c2ReserveThird.Mem (c2Triple e a z) ↔
      IsValue genSignature c2Field e ∧ IsValue genSignature c2Field a ∧ z = c2Reserve :=
    Cylinder.mem_prod_pairTerm_iff.trans (and_congr Iff.rfl Cylinder.mem_prod_pairTerm_iff)
  have h₄ : c2Splitting.Mem (c2Triple e a z) ↔
      e = c2One ∧ a = c2One ∧ IsValue genSignature c2Field z :=
    Cylinder.mem_prod_pairTerm_iff.trans (and_congr Iff.rfl Cylinder.mem_prod_pairTerm_iff)
  constructor
  · rintro ⟨c, hc, hm⟩
    have hc' : c ∈ [c2ReserveFirst, c2ReserveSecond, c2ReserveThird, c2Splitting] := hc
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact .inl (h₁.mp hm).1
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact .inr (.inl (h₂.mp hm).2.1)
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact .inr (.inr (.inl (h₃.mp hm).2.2))
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact .inr (.inr (.inr ⟨(h₄.mp hm).1, (h₄.mp hm).2.1⟩))
    · cases hc'
  · rintro (h | h | h | ⟨h, h'⟩)
    · exact ⟨c2ReserveFirst, List.mem_cons_self, h₁.mpr ⟨h, ha, hz⟩⟩
    · exact ⟨c2ReserveSecond, List.mem_cons_of_mem _ List.mem_cons_self, h₂.mpr ⟨he, h, hz⟩⟩
    · exact ⟨c2ReserveThird, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        h₃.mpr ⟨he, ha, h⟩⟩
    · exact ⟨c2Splitting, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)), h₄.mpr ⟨h, h', hz⟩⟩

/-- **A triple over `{0, 1}` with `e·a = 0` is admitted** (calibration; ledger G1.rel; H8-14b,
l. 23: "admitted triple iff e,a,z∈{0,1}, e a=0"). -/
theorem guardAdmitted_c2Triple {e a z : Term signature} (he : e = c2Zero ∨ e = c2One)
    (ha : a = c2Zero ∨ a = c2One) (hz : z = c2Zero ∨ z = c2One)
    (hea : ¬ (e = c2One ∧ a = c2One)) : GuardAdmitted c2Ambient c2Guards (c2Triple e a z) := by
  have hbit : ∀ {x : Term signature}, x = c2Zero ∨ x = c2One →
      IsValue genSignature c2Field x ∧ x ≠ c2Reserve := by
    rintro x (rfl | rfl)
    · exact ⟨isValue_c2Zero, c2Zero_ne_c2Reserve⟩
    · exact ⟨isValue_c2One, c2One_ne_c2Reserve⟩
  refine ⟨isValue_c2Ambient_iff.mpr ⟨e, a, z, rfl, (hbit he).1, (hbit ha).1, (hbit hz).1⟩, ?_⟩
  rw [familyCovers_c2Guards_iff (hbit he).1 (hbit ha).1 (hbit hz).1]
  rintro (h | h | h | h)
  · exact (hbit he).2 h
  · exact (hbit ha).2 h
  · exact (hbit hz).2 h
  · exact hea h

/-- **The six admitted triples are distinct** (calibration; ledger G1.rel; H8-14b, l. 23). -/
theorem c2Admitted_nodup : c2Admitted.Nodup := by
  simp [c2Admitted, c2Triple_inj, c2Zero_ne_c2One, c2Zero_ne_c2One.symm]

/-- **Exactly the six triples are admitted** (calibration; ledger G1.rel; H8-14b, ll. 23 and 26):
a value of `T` that no guard covers has its coordinates in `{0, 1}`, the first two not both `1`. -/
theorem guardAdmitted_c2_iff {v : Term signature} :
    GuardAdmitted c2Ambient c2Guards v ↔ v ∈ c2Admitted := by
  constructor
  · rintro ⟨hv, hno⟩
    obtain ⟨e, a, z, rfl, he, ha, hz⟩ := isValue_c2Ambient_iff.mp hv
    rw [familyCovers_c2Guards_iff he ha hz] at hno
    have hbit : ∀ {x : Term signature}, IsValue genSignature c2Field x → x ≠ c2Reserve →
        x = c2Zero ∨ x = c2One := by
      intro x hx hne
      rcases isValue_c2Field_iff.mp hx with h | h | h
      · exact .inl h
      · exact .inr h
      · exact absurd h hne
    rcases hbit he fun h => hno (.inl h) with rfl | rfl <;>
      rcases hbit ha fun h => hno (.inr (.inl h)) with rfl | rfl <;>
        rcases hbit hz fun h => hno (.inr (.inr (.inl h))) with rfl | rfl <;>
          first
          | exact absurd (.inr (.inr (.inr ⟨rfl, rfl⟩))) hno
          | simp [c2Admitted]
  · intro hv
    have hv' : v ∈ [c2Triple c2Zero c2Zero c2Zero, c2Triple c2Zero c2Zero c2One,
        c2Triple c2Zero c2One c2Zero, c2Triple c2Zero c2One c2One, c2Triple c2One c2Zero c2Zero,
        c2Triple c2One c2Zero c2One] := hv
    have h01 : ¬ (c2Zero = c2One ∧ c2Zero = c2One) := fun h => c2Zero_ne_c2One h.1
    have h01' : ¬ (c2Zero = c2One ∧ c2One = c2One) := fun h => c2Zero_ne_c2One h.1
    have h10 : ¬ (c2One = c2One ∧ c2Zero = c2One) := fun h => c2Zero_ne_c2One h.2
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact guardAdmitted_c2Triple (.inl rfl) (.inl rfl) (.inl rfl) h01
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact guardAdmitted_c2Triple (.inl rfl) (.inl rfl) (.inr rfl) h01
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact guardAdmitted_c2Triple (.inl rfl) (.inr rfl) (.inl rfl) h01'
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact guardAdmitted_c2Triple (.inl rfl) (.inr rfl) (.inr rfl) h01'
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact guardAdmitted_c2Triple (.inr rfl) (.inl rfl) (.inl rfl) h10
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact guardAdmitted_c2Triple (.inr rfl) (.inl rfl) (.inr rfl) h10
    · cases hv'

/-- **The four guards cover the reserved values** (calibration; ledger G1.rel; H8-14b, l. 25):
they hold `T`'s three reserve cylinders (`coversReserves_of_reserveCylinders`). -/
theorem coversReserves_c2Guards : CoversReserves c2Shape c2Guards :=
  coversReserves_of_reserveCylinders fun c hc => by
    have hc' : c ∈ [c2ReserveFirst, c2ReserveSecond, c2ReserveThird] := hc
    refine List.mem_map.mpr ⟨c, ?_, rfl⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact List.mem_cons_self
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · cases hc'

/-- **The C2 fixture, proved** (calibration; ledger G1.rel, given S0.*; #58 record 7341973333,
H8-14b, ll. 23–28): `fixtureC2Guards`. The data are checked directly (`isValue_c2Field_iff`,
`wellFormed_c2Cylinders`, `c2Admitted_nodup`, `guardAdmitted_c2_iff`); at each site, the behaviour
is the biorthogonal of the six ground points by `guardedBehaviour_members_iff`, and the six classes
are `guardedBehaviour_classification` at `T`'s shape, the four guards covering the reserved values
(`coversReserves_c2Guards`): the six closed points are members, every member is `≃_c` to one, and
two of them are `≃_c` only if their values are equal, so, the six values being distinct, the six
points are pairwise not `≃_c`. -/
theorem fixtureC2Guards_holds : fixtureC2Guards := by
  have hws : WellSortedFamily genSignature c2Ambient c2Guards :=
    wellSortedFamily_guards wellFormed_c2Cylinders
  refine ⟨fun v => isValue_c2Field_iff, wellFormed_c2Cylinders, rfl, rfl, c2Admitted_nodup,
    fun v => guardAdmitted_c2_iff, fun o => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := guardedBehaviour_classification_holds c2Shape o c2Guards hws
    coversReserves_c2Guards
  refine ⟨fun Φ => ?_, fun v hv => h₁ v (guardAdmitted_c2_iff.mpr hv), fun Φ hΦ => ?_, ?_⟩
  · have he : (fun (_ : SortCtx genSignature) v => GuardAdmitted c2Ambient c2Guards v) =
        fun _ v => v ∈ c2Admitted :=
      funext fun _ => funext fun _ => propext guardAdmitted_c2_iff
    have h := (guardedBehaviour_members_iff_holds c2Ambient o c2Guards hws).2.1 Φ
    rw [he] at h
    exact h
  · obtain ⟨v, hv, hE⟩ := h₂ Φ hΦ
    exact ⟨v, guardAdmitted_c2_iff.mp hv, hE⟩
  · exact c2Admitted_nodup.imp_of_mem fun hv hv' hne hE =>
      hne ((h₃ _ _ (guardAdmitted_c2_iff.mpr hv) (guardAdmitted_c2_iff.mpr hv')).mp hE)

/-! ### The fibres over a fixed `(e, a)` -/

/-- **The fibres over a fixed `(e, a)`, proved** (calibration; ledger G1.rel, given S0.*; #58
record 7341973333, H8-14b, ll. 26 and 28): `fixtureC2Fibres`. The reserve guard `(j)` is `D`'s one
reserve cylinder, so its admitted values are the values other than `j`
(`guardAdmitted_reserveCylinders_iff`), and the classification at the comb `D` gives the two
classes: `[−o(0)]` and `[−o(1)]` are members, they are not `≃_c`, since `0 ≠ 1`, and every member
is `≃_c` to one of them. With the wildcard guard `(x)` every value is covered, so nothing is
admitted and, by the existence clause of `guardedBehaviour_members_iff`, there is no member. -/
theorem fixtureC2Fibres_holds : fixtureC2Fibres := by
  have hadm : ∀ v, GuardAdmitted c2Field [c2FibreReserve.guard] v ↔ v = c2Zero ∨ v = c2One := by
    intro v
    refine (guardAdmitted_reserveCylinders_iff (.comb 2) v).trans ⟨fun ⟨hv, hne⟩ => ?_, ?_⟩
    · rcases isValue_c2Field_iff.mp hv with h | h | h
      · exact .inl h
      · exact .inr h
      · exact absurd h hne
    · rintro (rfl | rfl)
      · exact ⟨isValue_c2Zero, c2Zero_ne_c2Reserve⟩
      · exact ⟨isValue_c2One, c2One_ne_c2Reserve⟩
  have hwf : ∀ c ∈ [c2FibreReserve, c2FibreWildcard], c.WellFormed ∧ c.sort = c2Field := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨isValue_c2Reserve, rfl⟩
    · rw [List.mem_singleton.mp hc]
      exact ⟨trivial, rfl⟩
  have hws₂ : WellSortedFamily genSignature c2Field
      [c2FibreReserve.guard, c2FibreWildcard.guard] := wellSortedFamily_guards hwf
  have hnone : ∀ v, ¬ GuardAdmitted c2Field [c2FibreReserve.guard, c2FibreWildcard.guard] v :=
    fun v ⟨hv, hno⟩ => hno ((familyCovers_guards_iff (fun c hc => (hwf c hc).1) v).mpr
      ⟨c2FibreWildcard, List.mem_cons_of_mem _ List.mem_cons_self, hv⟩)
  refine ⟨hadm, hnone, fun o Φ hΦ => ?_, fun o => ?_⟩
  · obtain ⟨v, hv⟩ := ((guardedBehaviour_members_iff_holds c2Field o _ hws₂).2.2).mp ⟨Φ, hΦ⟩
    exact hnone v hv
  · have hws₁ : WellSortedFamily genSignature c2Field [c2FibreReserve.guard] :=
      wellSortedFamily_guards (cs := [c2FibreReserve]) fun c hc => by
        rw [List.mem_singleton.mp hc]
        exact ⟨isValue_c2Reserve, rfl⟩
    have hcov : CoversReserves (.comb 2) [c2FibreReserve.guard] :=
      coversReserves_of_reserveCylinders fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := guardedBehaviour_classification_holds (.comb 2) o _ hws₁ hcov
    have h0 := (hadm c2Zero).mpr (.inl rfl)
    have h1 := (hadm c2One).mpr (.inr rfl)
    refine ⟨h₁ _ h0, h₁ _ h1, fun h => c2Zero_ne_c2One ((h₃ _ _ h0 h1).mp h), fun Φ hΦ => ?_⟩
    obtain ⟨v, hv, hE⟩ := h₂ Φ hΦ
    rcases (hadm v).mp hv with rfl | rfl
    · exact .inl hE
    · exact .inr hE

/-! ### Optimality among the cylinders over `T` -/

/-- **The coordinate-box lemma** (calibration; ledger G1.rel; #58 record 7341973333, H8-14b, l. 30,
"axis-aligned cylinders over T"; the review of #513, point 4: "for arbitrary Cylinder of sort T
(including fixed/wild whole subproducts)"): the triples of a well-formed cylinder over
`T = D × (D × D)` are those of three cylinders over `D`, one for each coordinate, whichever nodes of
the bracketing its leaves stand at (`Cylinder.exists_prod_of_sort_prod`, at both product nodes). -/
theorem c2Coordinates {c : Cylinder} (hc : c.WellFormed) (hs : c.sort = c2Ambient) :
    ∃ l m r : Cylinder, l.sort = c2Field ∧ m.sort = c2Field ∧ r.sort = c2Field ∧
      ∀ e a z, c.Mem (c2Triple e a z) ↔ l.Mem e ∧ m.Mem a ∧ r.Mem z := by
  obtain ⟨l, r', -, hr', hl, hrs, h₁⟩ :=
    Cylinder.exists_prod_of_sort_prod hc (σ := c2Field) (τ := .prod c2Field c2Field) hs
  obtain ⟨m, r, -, -, hm, hr, h₂⟩ := Cylinder.exists_prod_of_sort_prod hr' hrs
  refine ⟨l, m, r, hl, hm, hr, fun e a z => ?_⟩
  refine (h₁ _).trans (Cylinder.mem_prod_pairTerm_iff.trans (and_congr Iff.rfl ?_))
  exact (h₂ _).trans Cylinder.mem_prod_pairTerm_iff

/-- **Each coordinate of a cylinder over `T` is fixed or free** (calibration; ledger G1.rel;
H8-14b, l. 30: "their agreeing coordinates, if any, have value 0"): of two triples of a well-formed
cylinder over `T`, at each coordinate either they agree, or the coordinate is free, and the first
triple with any value of `D` there is a triple of the cylinder too. -/
theorem c2Triple_mem_of_mem {c : Cylinder} (hc : c.WellFormed) (hs : c.sort = c2Ambient)
    {e a z e' a' z' : Term signature} (h : c.Mem (c2Triple e a z))
    (h' : c.Mem (c2Triple e' a' z')) :
    (e = e' ∨ ∀ x, IsValue genSignature c2Field x → c.Mem (c2Triple x a z)) ∧
    (a = a' ∨ ∀ x, IsValue genSignature c2Field x → c.Mem (c2Triple e x z)) ∧
    (z = z' ∨ ∀ x, IsValue genSignature c2Field x → c.Mem (c2Triple e a x)) := by
  obtain ⟨l, m, r, hl, hm, hr, hiff⟩ := c2Coordinates hc hs
  obtain ⟨h₁, h₂, h₃⟩ := (hiff e a z).mp h
  obtain ⟨h₁', h₂', h₃'⟩ := (hiff e' a' z').mp h'
  exact ⟨(Cylinder.eq_or_forall_mem_of_sort_sum hl h₁ h₁').imp id fun hf x hx =>
      (hiff x a z).mpr ⟨hf x hx, h₂, h₃⟩,
    (Cylinder.eq_or_forall_mem_of_sort_sum hm h₂ h₂').imp id fun hf x hx =>
      (hiff e x z).mpr ⟨h₁, hf x hx, h₃⟩,
    (Cylinder.eq_or_forall_mem_of_sort_sum hr h₃ h₃').imp id fun hf x hx =>
      (hiff e a x).mpr ⟨h₁, h₂, hf x hx⟩⟩

/-- **The four guards are optimal among the cylinders over `T`, proved** (calibration; ledger
G1.rel, given S0.*; #58 record 7341973333, H8-14b, l. 30): `fixtureC2Optimal`.
- Two families of well-sorted guards with one guarded behaviour cover the same closed values, by
  the point theorem at closed points (`guardedBehaviour_closedPoint_iff`). So the family covers each
  of the four rejected witnesses `(j,0,0)`, `(0,j,0)`, `(0,0,j)` and `(1,1,0)`, and does not cover
  the admitted `(0,0,0)`.
- A cylinder over `T` with two of the witnesses holds `(0,0,0)`: the two differ at a coordinate
  where the first has `j`, so that coordinate is free (`c2Triple_mem_of_mem`), and the first with
  `0` there is `(0,0,0)`.
- So the four witnesses lie in cylinders at four distinct positions of the list.
Whether the family covers a witness is decided classically. -/
theorem fixtureC2Optimal_holds : fixtureC2Optimal := by
  intro o cs hcs hbeh
  have hws := wellSortedFamily_guards hcs
  have hws₀ : WellSortedFamily genSignature c2Ambient c2Guards :=
    wellSortedFamily_guards wellFormed_c2Cylinders
  have hwf : ∀ c ∈ cs, c.WellFormed := fun c hc => (hcs c hc).1
  have hnot : ∀ v, IsValue genSignature c2Ambient v →
      (¬ FamilyCovers genSignature (cs.map Cylinder.guard) v ↔
        ¬ FamilyCovers genSignature c2Guards v) := fun v hv =>
    (guardedBehaviour_closedPoint_iff hws hv).symm.trans
      ((hbeh (point o v)).trans (guardedBehaviour_closedPoint_iff hws₀ hv))
  have hzero : ∀ c ∈ cs, ¬ c.Mem (c2Triple c2Zero c2Zero c2Zero) := fun c hc hm =>
    (hnot _ (guardAdmitted_c2Triple (.inl rfl) (.inl rfl) (.inl rfl)
      fun h => c2Zero_ne_c2One h.1).1).mpr
      (guardAdmitted_c2Triple (.inl rfl) (.inl rfl) (.inl rfl) fun h => c2Zero_ne_c2One h.1).2
      ((familyCovers_guards_iff hwf _).mpr ⟨c, hc, hm⟩)
  have hwit : ∀ {e a z : Term signature}, IsValue genSignature c2Field e →
      IsValue genSignature c2Field a → IsValue genSignature c2Field z →
      (e = c2Reserve ∨ a = c2Reserve ∨ z = c2Reserve ∨ (e = c2One ∧ a = c2One)) →
      ∃ c ∈ cs, c.Mem (c2Triple e a z) := by
    intro e a z he ha hz hcovd
    apply Classical.byContradiction
    intro hno
    exact (hnot _ (isValue_c2Ambient_iff.mpr ⟨e, a, z, rfl, he, ha, hz⟩)).mp
      (fun h => hno ((familyCovers_guards_iff hwf _).mp h))
      ((familyCovers_c2Guards_iff he ha hz).mpr hcovd)
  obtain ⟨c₁, hc₁, hm₁⟩ := hwit isValue_c2Reserve isValue_c2Zero isValue_c2Zero (.inl rfl)
  obtain ⟨c₂, hc₂, hm₂⟩ := hwit isValue_c2Zero isValue_c2Reserve isValue_c2Zero (.inr (.inl rfl))
  obtain ⟨c₃, hc₃, hm₃⟩ :=
    hwit isValue_c2Zero isValue_c2Zero isValue_c2Reserve (.inr (.inr (.inl rfl)))
  obtain ⟨c₄, hc₄, hm₄⟩ :=
    hwit isValue_c2One isValue_c2One isValue_c2Zero (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  -- A cylinder of the family holds no two witnesses: it would hold `(0,0,0)`.
  have hfirst : ∀ {c : Cylinder} {e' a' z' : Term signature}, c ∈ cs →
      c.Mem (c2Triple c2Reserve c2Zero c2Zero) → c.Mem (c2Triple e' a' z') → c2Reserve ≠ e' →
      False := fun {c} _ _ _ hc h h' hne =>
    hzero c hc (((c2Triple_mem_of_mem (hcs c hc).1 (hcs c hc).2 h h').1.resolve_left hne) _
      isValue_c2Zero)
  have hsecond : ∀ {c : Cylinder} {e' a' z' : Term signature}, c ∈ cs →
      c.Mem (c2Triple c2Zero c2Reserve c2Zero) → c.Mem (c2Triple e' a' z') → c2Reserve ≠ a' →
      False := fun {c} _ _ _ hc h h' hne =>
    hzero c hc (((c2Triple_mem_of_mem (hcs c hc).1 (hcs c hc).2 h h').2.1.resolve_left hne) _
      isValue_c2Zero)
  have hthird : ∀ {c : Cylinder} {e' a' z' : Term signature}, c ∈ cs →
      c.Mem (c2Triple c2Zero c2Zero c2Reserve) → c.Mem (c2Triple e' a' z') → c2Reserve ≠ z' →
      False := fun {c} _ _ _ hc h h' hne =>
    hzero c hc (((c2Triple_mem_of_mem (hcs c hc).1 (hcs c hc).2 h h').2.2.resolve_left hne) _
      isValue_c2Zero)
  obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hc₁
  obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hc₂
  obtain ⟨k₃, hk₃, rfl⟩ := List.getElem_of_mem hc₃
  obtain ⟨k₄, hk₄, rfl⟩ := List.getElem_of_mem hc₄
  have h₁₂ : k₁ ≠ k₂ := fun e => by
    subst e
    exact hfirst hc₁ hm₁ hm₂ c2Zero_ne_c2Reserve.symm
  have h₁₃ : k₁ ≠ k₃ := fun e => by
    subst e
    exact hfirst hc₁ hm₁ hm₃ c2Zero_ne_c2Reserve.symm
  have h₁₄ : k₁ ≠ k₄ := fun e => by
    subst e
    exact hfirst hc₁ hm₁ hm₄ c2One_ne_c2Reserve.symm
  have h₂₃ : k₂ ≠ k₃ := fun e => by
    subst e
    exact hsecond hc₂ hm₂ hm₃ c2Zero_ne_c2Reserve.symm
  have h₂₄ : k₂ ≠ k₄ := fun e => by
    subst e
    exact hsecond hc₂ hm₂ hm₄ c2One_ne_c2Reserve.symm
  have h₃₄ : k₃ ≠ k₄ := fun e => by
    subst e
    exact hthird hc₃ hm₃ hm₄ c2Zero_ne_c2Reserve.symm
  omega

/-! ### The ill-sorted guard, and an overlapping family (the review of #513, point 1) -/

/-- **No `inl` is a term of `1`** (calibration; ledger S0.sorts), under any sort context. -/
theorem not_inT_one_inlTerm {Γ : SortCtx genSignature} {u : Term signature} :
    ¬ InT genSignature Γ .one (inlTerm u) := by
  intro h
  rcases InTWith.inv_ctorTerm h with ⟨e, -⟩ | ⟨-, a, b, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨c, -⟩
  · exact absurd e (by decide)
  · cases e
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · exact nomatch (c : Empty)

/-- **Without well-sortedness the guard lemma's corollary fails, proved** (calibration; ledger
G1.rel, given S0.*; H8-14a, ll. 7 and 16; the review of #513, point 1): `fixtureIllSortedGuard`.
`inl ⋆` is in no `T_1` (`not_inT_one_inlTerm`), its one instance is itself, and `⋆ ≠ inl ⋆`, so
`⋆` is admitted. But a test with the ray `+o(inl ⋆)` is not typed at `{o : 1}`
(`siteRay_of_typed_single`), so no pair with `N_g` is in the universe, and `P_sh` holds of none:
the point fails `N_g`, and the guarded behaviour, which asks every member to pass it, is empty. -/
theorem fixtureIllSortedGuard_holds : fixtureIllSortedGuard := by
  have hinst : ∀ v, InstanceSet genSignature illSortedGuard.1 illSortedGuard.2 v →
      v = inlTerm unitTerm := by
    rintro v ⟨θ, -, rfl⟩
    show inlTerm (Term.subst θ unitTerm) = inlTerm unitTerm
    rw [subst_unitTerm]
  have hne : unitTerm ≠ inlTerm unitTerm := fun e =>
    absurd (ctorTerm_inj (GenCtor.six_le_symbol .inl) e).1 (by decide)
  have hty : ∀ o : StableSite, ¬ Typed genSignature (Location.single o .one)
      (guardTest o illSortedGuard) := fun o h =>
    let ⟨_, _, hΓ⟩ :=
      siteRay_of_typed_single h (guardAt_consumerBlank (o := o) (g := illSortedGuard))
    not_inT_one_inlTerm hΓ
  refine ⟨fun h => not_inT_one_inlTerm (h illSortedGuard (List.mem_singleton.mpr rfl)),
    fun ⟨v, hv, hg⟩ => hne (((instanceSet_value_iff InTWith.unit).mp hv).symm.trans (hinst v hg)),
    ⟨InTWith.unit, fun ⟨g, hg, hi⟩ => ?_⟩,
    fun o => ⟨fun hT => hty o hT.1.1, fun hP => hty o hP.1.core.test.1, fun Φ hΦ => ?_⟩⟩
  · rw [List.mem_singleton.mp hg] at hi
    exact hne (hinst _ hi)
  · exact hty o (hΦ.2 _ (.inr ⟨illSortedGuard, List.mem_singleton.mpr rfl, rfl⟩)).1.core.test.1

/-- **An overlapping family, each guard its own test, proved** (calibration; ledger G1.rel, given
S0.*; H8-14a, l. 19; H8-15a, l. 7; the review of #513, point 1): `fixtureOverlappingGuards`. The
two guards are the reserve cylinders' of `(1 + 1) × (1 + 1)`, so they are well-sorted
(`reservedRigidity`) and admit the values with no reserved leaf
(`guardAdmitted_reserveCylinders_iff`), `(inl ⋆, inl ⋆)` alone; both hold `(r, r)`, so they unify
and are not a disjoint family. The test with their two consumers is passed by nothing
(`not_pSh_of_unifiable_guards`). Tested each on its own they cover the reserved values
(`coversReserves_of_reserveCylinders`), and the classification gives the one class. -/
theorem fixtureOverlappingGuards_holds : fixtureOverlappingGuards := by
  have hws : WellSortedFamily genSignature overlapShape.sort overlapGuards :=
    wellSortedFamily_guards fun c hc => (reservedRigidity_holds overlapShape).2.1 c hc
  have hcov : CoversReserves overlapShape overlapGuards :=
    coversReserves_of_reserveCylinders fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩
  have hshared : ∀ g ∈ overlapGuards, InstanceSet genSignature g.1 g.2 overlapShared := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    refine ((cylinder_instanceSet_holds c
      (overlapShape.reserveCylinders_wellFormed c hc)).2.2 _).mpr ?_
    have hc' : c ∈ [Cylinder.prod (.fixed (combSort 1) (combReserved 1)) (.wild (combSort 1)),
        Cylinder.prod (.wild (combSort 1)) (.fixed (combSort 1) (combReserved 1))] := hc
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact ⟨_, _, rfl, rfl, isValue_combReserved 1⟩
    · rw [List.mem_singleton.mp hc']
      exact ⟨_, _, rfl, isValue_combReserved 1, rfl⟩
  have h0 : 0 < overlapGuards.length := by decide
  have h1 : 1 < overlapGuards.length := by decide
  have hunif : LocalisedStellar.Unifiable (overlapGuards[0]'h0).2 (overlapGuards[1]'h1).2 :=
    unifiable_of_instanceSet_instanceSet (hshared _ (List.getElem_mem h0))
      (hshared _ (List.getElem_mem h1))
  have hadm : ∀ v, GuardAdmitted overlapShape.sort overlapGuards v ↔ v = overlapAdmitted := by
    intro v
    refine (guardAdmitted_reserveCylinders_iff overlapShape v).trans ⟨fun ⟨hv, hno⟩ => ?_, ?_⟩
    · have hv' : InTWith genSignature (fun _ _ => False)
          (.prod (.sum .one .one) (.sum .one .one)) v := hv
      have key : ∀ {x : Term signature}, IsValue genSignature (.sum .one .one) x →
          x ≠ combReserved 1 → x = inlTerm unitTerm := by
        intro x hx hne
        cases hx with
        | var h => exact h.elim
        | inl hu => rw [eq_unitTerm_of_isValue_one hu]
        | inr hu => exact absurd (by rw [eq_unitTerm_of_isValue_one hu]; rfl) hne
      cases hv' with
      | var h => exact h.elim
      | pair ha hb =>
          rw [key ha fun e => hno ⟨_, _, rfl, .inl e⟩, key hb fun e => hno ⟨_, _, rfl, .inr e⟩]
          rfl
    · rintro rfl
      refine ⟨InTWith.pair (InTWith.inl InTWith.unit) (InTWith.inl InTWith.unit), ?_⟩
      rintro ⟨u, w, he, h | h⟩
      · obtain ⟨rfl, -⟩ := pairTerm_inj he
        exact absurd (ctorTerm_inj (GenCtor.six_le_symbol .inr) h).1 (by decide)
      · obtain ⟨-, rfl⟩ := pairTerm_inj he
        exact absurd (ctorTerm_inj (GenCtor.six_le_symbol .inr) h).1 (by decide)
  refine ⟨hws, hshared, fun hd => ?_, hadm, fun o => ?_⟩
  · have hd' : List.Pairwise (fun g g' : SortCtx genSignature × Term signature =>
        ¬ LocalisedStellar.Unifiable g.2 g'.2) [overlapGuards[0]'h0, overlapGuards[1]'h1] := hd
    exact (List.pairwise_cons.mp hd').1 _ (List.mem_singleton.mpr rfl) hunif
  · obtain ⟨h₁, h₂, -⟩ :=
      guardedBehaviour_classification_holds overlapShape o overlapGuards hws hcov
    refine ⟨?_, h₁ _ ((hadm _).mpr rfl), fun Φ hΦ => ?_⟩
    · refine not_pSh_of_unifiable_guards (k := 0) (k' := 2) (p := 0) (p' := 0)
        ⟨overlapShape.sort, rfl, ite_eq_left rfl⟩ ?_ ?_ (by decide) hunif
      · show RawConstellation.rayRef _ 0 0 = _
        rw [RawConstellation.rayRef_disjointUnion, ite_eq_left rfl]
        exact rayRef_familyConsumers_of_lt h0
      · show RawConstellation.rayRef _ 2 0 = _
        rw [RawConstellation.rayRef_disjointUnion, ite_eq_left rfl]
        exact rayRef_familyConsumers_of_lt h1
    · obtain ⟨v, hv, hE⟩ := h₂ Φ hΦ
      rw [(hadm v).mp hv] at hE
      exact hE

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
