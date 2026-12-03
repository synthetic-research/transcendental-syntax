import Experiments.CaseTyped.Naturals.ClosedPoints

/-!
# R_c⁺ with N: a calibration of IC5 at `N × N`, the pointwise criterion

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the regression that the reviews of #509
(issuecomment-7342955052, item 4) and #518 (item 4) ask for with IF's IC5 at N
(`teruiClosedPoints`): "Add a small N×N regression contrasting a closed pair (finite complement)
and pair(x,x) at N (nonrealisable complement, using existing exactness theorem), and a
singleton-valued variable example to pin the extensional reading of IC5."

**What it proves.**
- *`N` is an infinite sort* (`not_finiteSort_nat`): no list holds every numeral.
- *A closed pair, whose complement is realisable* (`closedPair_complement_realisable`): at `N × N`,
  the complement of `{(p, q)}` is not empty and is `⟦G⟧` for a finite family `G` of guards, by the
  base's pointwise criterion at a closed value (`complement_of_isValue`).
- *The diagonal `pair(x, x)`, whose complement is not* (`diagonal_complement_not_realisable`): it
  repeats `x`, of the infinite sort `N` (`repeatsInfiniteVar_diagonal`), so by IC7's Ramsey step at
  the one term (`CaseTyped.not_repeatsInfiniteVar_at_of_complement`) its complement is neither
  empty nor realisable. `closedPair_vs_diagonal` sets the two side by side.
- *A singleton-valued variable* (`singletonVariable_closedPoint`): at `1 × N`, with `X` the one
  point `pair(x, n)`, `x : 1`, the closed value `pair(⋆, n)` is in `X^⊥⊥`, though it is no point of
  `X`: the point's instance set is `{pair(⋆, n)}` (`instanceSet_unitPairPoint_iff`). So IC5,
  `ClosedPts(X^⊥⊥) = ClosedPts(X)`, is read by instance sets, as `teruiClosedPoints` states it.

**Source contract.** IF report ll. 97–98 and §1.9, ll. 402–403 ("ClosedPts(X^⊥⊥) = ClosedPts(X),
up to ≃_c, for every set of points of every sort, N × N included. Closed terms are linear, so the
complement of {c} is realisable"); IF report §1.3, ll. 182–188 (the Ramsey step) and l. 192 ("Not
exact: N × N (pair(x, x))"); VIF report l. 37 and l. 214. The reviews of #509 (item 4: "For
arbitrary X of patterns, the exact conclusion is that a closed v in closure has some generating
pattern with instance set {v}, not necessarily that the literal ground syntax v was in X") and #518
(item 4: "at N×N, where closed values satisfy the local criterion but the diagonal pair(x,x) has
nonrealizable complement"). Read-only in the Gate 0 notes (reports/IF-final-report.md,
reports/VIF-final-report.md).

**What is not claimed.**
- `notExactNatPair`, or SC's set `Fixtures.fixtureDiagonalInClosure`: that Theorem 2's formula
  fails at `N × N` stays stated. Here only the pointwise criterion's hypothesis fails at the
  diagonal; the formula itself is not decided there.
- That the complement of a closed pair is finite as a set: it is infinite, and "finite" is the
  family of guards that realises it.
- An explicit family of guards for the complement of a closed pair: it is the base's, by linear
  patterns.

**Choices made here.**
- *The diagonal is `Fixtures.diagonalCtx` and `pair(x, x)`* of `CaseTyped.Naturals.Targets`, SC's
  correlated point.
- *The singleton-valued variable is at `1 × N`*: `N × N` has no variable of a one-value sort.
- *`not_finiteSort_nat` is proved here*, its one consumer; `exactNaturalSorts` and
  `notExactNatPair` will need it, and then it moves to `CaseTyped.Naturals.Constructors`.

**Choice.** `closedPair_complement_realisable`, `diagonal_complement_not_realisable`,
`closedPair_vs_diagonal` and `singletonVariable_closedPoint` use `Classical.choice`, as the base's
exactness proofs and `teruiClosedPoints_holds` do. The rest uses none.

**Ledger** (plan §4). Scope: naturals. Calibrations (kind calibration), proved: the data
`unitPairPoint` and the theorems above (G3.exact for the closed pair and the diagonal, G3.IC for the
singleton-valued variable). Support, proved: `not_finiteSort_nat` (S3.N). Supplied here: nothing.
Generated here: nothing.

**Imports.** `CaseTyped.Naturals.ClosedPoints`, for IC5 at N (`teruiClosedPoints_holds`,
`complement_of_isValue`, `instanceSet_isValue_iff`), and through it `CaseTyped.Exactness` (IC7's
Ramsey step at one term, `not_repeatsInfiniteVar_at_of_complement`),
`CaseTyped.Naturals.Constructors` (the numerals, `natValueSubst`), `CaseTyped.Sorts` (finite choice
without choice, `exists_fin_family`) and the main library's pigeonhole principle for `Fin`
(`no_injection_fin_succ`). No calibration module is imported, and no module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## `N` is an infinite sort -/

/-- **`N` has infinitely many values** (support; ledger S3.N; IF report l. 15, "⟦sⁿ(z)⟧ = {n}"): no
list holds every numeral. Were `l` one, each of the first `|l| + 1` numerals would have an index in
`l` (a finite family of indices, `exists_fin_family`), injectively, the numerals being pairwise
distinct (`numeral_injective`): against the pigeonhole principle for `Fin`
(`no_injection_fin_succ`). No choice. -/
theorem not_finiteSort_nat : ¬ FiniteSort natSignature sortNat := by
  rintro ⟨l, hl⟩
  have hidx : ∀ i : Fin (l.length + 1), ∃ j : Fin l.length, l[j.val] = numeral i.val :=
    fun i => by
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem (hl _ (isValue_numeral i.val))
      exact ⟨⟨j, hj⟩, e⟩
  obtain ⟨f, hf⟩ := exists_fin_family hidx
  exact no_injection_fin_succ l.length f fun i j hij =>
    Fin.ext (numeral_injective ((hf i).symm.trans
      ((congrArg (fun k : Fin l.length => l[k.val]) hij).trans (hf j))))

/-! ## A closed pair against the diagonal, at `N × N` -/

/-- (calibration; ledger G3.exact) A closed pair `pair(p, q)` is a value of `N × N`. -/
theorem isValue_closedPair (p q : Nat) :
    IsValue natSignature (.prod sortNat sortNat) (pairTerm (numeral p) (numeral q)) :=
  InTWith.pair (isValue_numeral p) (isValue_numeral q)

/-- **The complement of a closed pair at `N × N` is realisable** (calibration; ledger G3.exact; the
review of #509, issuecomment-7342955052, item 4: "a small N×N regression contrasting a closed pair
(finite complement) and pair(x,x) at N"; IF report l. 403, "Closed terms are linear, so the
complement of {c} is realisable"): `V_{N×N} ∖ {(p, q)}` is not empty, `(p + 1, q)` being in it, and
it is `⟦G⟧` for a finite, nonempty family `G` of well-sorted, pairwise non-unifiable guards.
"Finite" is the family's: the complement itself is infinite. The base's pointwise criterion at a
closed value (`complement_of_isValue`, an instance of `complement_at_of_not_repeatsInfiniteVar`),
which holds at `N × N` though exactness fails there. -/
theorem closedPair_complement_realisable (p q : Nat) :
    (∃ w, IsValue natSignature (.prod sortNat sortNat) w ∧
        ¬ InstanceSet natSignature (fun _ => none) (pairTerm (numeral p) (numeral q)) w) ∧
      Realisable natSignature (.prod sortNat sortNat) fun w =>
        IsValue natSignature (.prod sortNat sortNat) w ∧
          ¬ InstanceSet natSignature (fun _ => none) (pairTerm (numeral p) (numeral q)) w := by
  have hv := isValue_closedPair p q
  have hout : ¬ InstanceSet natSignature (fun _ => none) (pairTerm (numeral p) (numeral q))
      (pairTerm (numeral (p + 1)) (numeral q)) := fun h =>
    absurd (numeral_injective (pairTerm_inj ((instanceSet_isValue_iff hv).mp h)).1) (by omega)
  refine ⟨⟨_, isValue_closedPair (p + 1) q, hout⟩, ?_⟩
  rcases complement_of_isValue basesInhabited_nat finiteCtors_nat hv with hall | hreal
  · exact absurd (hall _ (isValue_closedPair (p + 1) q)) hout
  · exact hreal

/-- (calibration; ledger G3.exact) The diagonal `pair(x, x)`, `x : N`, is a term of `N × N`. -/
theorem inT_diagonal :
    InT natSignature Fixtures.diagonalCtx (.prod sortNat sortNat) (pairTerm (.var 0) (.var 0)) :=
  InTWith.pair (.var ⟨rfl, sortInhabited_of_bases basesInhabited_nat _⟩)
    (.var ⟨rfl, sortInhabited_of_bases basesInhabited_nat _⟩)

/-- **The diagonal repeats a variable of an infinite sort** (calibration; ledger G3.exact; IF report
§1.3, l. 192: "Not exact: N × N (pair(x, x))"): `x`, of sort `N`, occurs twice in `pair(x, x)`. -/
theorem repeatsInfiniteVar_diagonal :
    RepeatsInfiniteVar natSignature Fixtures.diagonalCtx (pairTerm (.var 0) (.var 0)) :=
  ⟨0, sortNat, rfl, not_finiteSort_nat, by decide⟩

/-- **The complement of the diagonal `pair(x, x)` at `N × N` is neither empty nor realisable**
(calibration; ledger G3.exact; the review of #509, item 4: "pair(x,x) at N (nonrealisable
complement, using existing exactness theorem)"; the review of #518, item 4: "closed values satisfy
the local criterion but the diagonal pair(x,x) has nonrealizable complement"; IF report §1.3,
ll. 182–188, the Ramsey step, and l. 192): by IC7's (ii) ⇒ (iii) at the one term
(`not_repeatsInfiniteVar_at_of_complement`, the existing exactness theorem's Ramsey step, which
reads (ii) at the tested term only), the diagonal repeating a variable of the infinite sort `N`. So
Theorem 2's formula at the diagonal does not follow from the pointwise criterion
(`theorem2Formula_at_of_complement`), as it does at a closed pair; SC's set, where it fails, is the
fixture `Fixtures.fixtureDiagonalInClosure`, stated. -/
theorem diagonal_complement_not_realisable :
    ¬ ComplementEmptyOrRealisable natSignature Fixtures.diagonalCtx (.prod sortNat sortNat)
        (pairTerm (.var 0) (.var 0)) ∧
      ¬ Realisable natSignature (.prod sortNat sortNat) fun w =>
        IsValue natSignature (.prod sortNat sortNat) w ∧
          ¬ InstanceSet natSignature Fixtures.diagonalCtx (pairTerm (.var 0) (.var 0)) w := by
  have h : ¬ ComplementEmptyOrRealisable natSignature Fixtures.diagonalCtx (.prod sortNat sortNat)
      (pairTerm (.var 0) (.var 0)) := fun hc =>
    not_repeatsInfiniteVar_at_of_complement basesInhabited_nat inT_diagonal hc
      repeatsInfiniteVar_diagonal
  exact ⟨h, fun hr => h (.inr hr)⟩

/-- **A closed pair against the diagonal** (calibration; ledger G3.exact; the reviews of #509 and
#518, item 4 of each): at `N × N`, the complement of every closed pair is empty or realisable, and
the diagonal's is not. The pointwise criterion separates the two terms of one sort, which the
criterion for every term of the sort, false at `N × N`, cannot. -/
theorem closedPair_vs_diagonal (p q : Nat) :
    ComplementEmptyOrRealisable natSignature (fun _ => none) (.prod sortNat sortNat)
        (pairTerm (numeral p) (numeral q)) ∧
      ¬ ComplementEmptyOrRealisable natSignature Fixtures.diagonalCtx (.prod sortNat sortNat)
        (pairTerm (.var 0) (.var 0)) :=
  ⟨complement_of_isValue basesInhabited_nat finiteCtors_nat (isValue_closedPair p q),
    diagonal_complement_not_realisable.1⟩

/-! ## A singleton-valued variable: IC5 is read by instance sets -/

/-- **The one point `pair(x, n)`, `x : 1`, of `1 × N`** (calibration; ledger G3.IC): a set of points
with no closed term, whose one point has one instance. -/
def unitPairPoint (n : Nat) : SortCtx natSignature → Term signature → Prop :=
  fun Γ t => Γ 0 = some .one ∧ t = pairTerm (.var 0) (numeral n)

/-- (calibration; ledger G3.IC) The point is a term of `1 × N`. -/
theorem inT_unitPairPoint {n : Nat} {Γ : SortCtx natSignature} {t : Term signature}
    (h : unitPairPoint n Γ t) : InT natSignature Γ (.prod .one sortNat) t := by
  obtain ⟨hΓ, rfl⟩ := h
  exact InTWith.pair (.var ⟨hΓ, unitTerm, InTWith.unit⟩)
    (InTWith.mono (fun _ _ h => h.elim) (isValue_numeral n))

/-- **`⟦pair(x, n)⟧ = {pair(⋆, n)}`, `x : 1`** (calibration; ledger G3.IC): the variable has one
value. -/
theorem instanceSet_unitPairPoint_iff {n : Nat} {Γ : SortCtx natSignature}
    (hΓ : Γ 0 = some .one) {w : Term signature} :
    InstanceSet natSignature Γ (pairTerm (.var 0) (numeral n)) w ↔
      w = pairTerm unitTerm (numeral n) := by
  have hg : Term.Ground (numeral n) := ground_of_isValue (isValue_numeral n)
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [subst_pairTerm, Term.subst_of_ground hg]
    show pairTerm (θ 0) (numeral n) = _
    rw [eq_unitTerm_of_isValue_one (hθ 0 .one hΓ)]
  · rintro rfl
    refine ⟨natValueSubst Γ, closedSorted_natValueSubst Γ, ?_⟩
    rw [subst_pairTerm, Term.subst_of_ground hg]
    show pairTerm (natValueSubst Γ 0) (numeral n) = _
    rw [eq_unitTerm_of_isValue_one (closedSorted_natValueSubst Γ 0 .one hΓ)]

/-- **A singleton-valued variable: the closed point is in the closure, though no closed term is in
the set** (calibration; ledger G3.IC; the review of #509, item 4: "For arbitrary X of patterns, the
exact conclusion is that a closed v in closure has some generating pattern with instance set {v},
not necessarily that the literal ground syntax v was in X … a singleton-valued variable example to
pin the extensional reading of IC5"): at `1 × N`, with `X` the one point `pair(x, n)`, `x : 1`, the
closed value `pair(⋆, n)` is in `X^⊥⊥` under every sort context (`teruiClosedPoints_holds`, the
point's instance set being `{pair(⋆, n)}`), and `pair(⋆, n)` itself is no point of `X`. So IF's
`ClosedPts(X^⊥⊥) = ClosedPts(X)` holds up to instance sets, not on the syntax. `N × N` has no such
variable, its variables having infinite sorts; the example is at the nearest type that has one. -/
theorem singletonVariable_closedPoint (o : StableSite) (n : Nat) (Γ : SortCtx natSignature) :
    pointClosure natSignature (.prod .one sortNat) o (unitPairPoint n) Γ
        (pairTerm unitTerm (numeral n)) ∧
      ∀ Γ', ¬ unitPairPoint n Γ' (pairTerm unitTerm (numeral n)) := by
  have hv : IsValue natSignature (.prod .one sortNat) (pairTerm unitTerm (numeral n)) :=
    InTWith.pair InTWith.unit (isValue_numeral n)
  refine ⟨(teruiClosedPoints_holds _ o (unitPairPoint n) (fun _ _ h => inT_unitPairPoint h) Γ _
    hv).mpr ⟨fun y => if y = 0 then some .one else none, pairTerm (.var 0) (numeral n),
      ⟨rfl, rfl⟩, fun _ => instanceSet_unitPairPoint_iff rfl⟩, fun Γ' h => ?_⟩
  exact absurd (pairTerm_inj h.2).1 ctorTerm_ne_var

end TranscendentalSyntax.MLL.CaseTyped.Naturals
