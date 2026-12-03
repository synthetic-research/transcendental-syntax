import Experiments.CaseTyped.Naturals.Constructors
import Experiments.CaseTyped.Exactness

/-!
# R_c⁺ with N: exactness fails at `N × N`

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the target `notExactNatPair`, the failure of
Theorem 2's formula at `N × N`, of P3's item 2 (`CaseTyped.Naturals.Targets`), which P3's second
proof wave left as a scratch check: a few lines from the base's exactness theorem.

**What it proves.**
- *`N` is an infinite sort* (`not_finiteSort_nat`): no list holds every numeral.
- *The diagonal* `pair(x, x)`, `x : N`, is a term of `N × N` (`inT_diagonal`) that repeats a
  variable of an infinite sort (`repeatsInfiniteVar_diagonal`).
- *Theorem 2's formula fails at `N × N`* (`notExactNatPair_holds`, the target `notExactNatPair`),
  at every site: by IF's exactness theorem (the base's `exactness_holds`, IC7), its formula for
  every set of points would give (iii), no term of the sort repeating a variable of an infinite
  sort, which the diagonal does.

**Source contract.** IF report §1.3, ll. 168–171 (the exactness theorem: "(i) Theorem 2's formula
holds for every set of τ-points; (ii) for every t, V_τ ∖ ⟦t⟧ is empty or realisable; (iii) no term
of T_τ has a variable of an infinite sort at two positions"), l. 177 ((i) ⇒ (ii)), ll. 182–188
((ii) ⇒ (iii), by Ramsey) and l. 192 ("Not exact: N × N (pair(x, x))"); §1.8 (a), ll. 357–361, SC's
counterexample; VIF report l. 31 and ll. 184–186; IF record 7238256438 §2. Read-only in the Gate 0
notes (reports/IF-final-report.md, reports/VIF-final-report.md).

**What is not claimed.**
- *SC's set.* The proof names no set of points at which the formula fails: it is by contradiction,
  through IC7's two implications. That SC's set `{closed (p, q) : p ≠ q} ∪ {pair(x, y)}` puts the
  diagonal in its biorthogonal is the fixture `Fixtures.fixtureDiagonalInClosure`, which stays
  stated.
- *The other targets of item 2*: `exactNaturalSorts` and `exactListsOverTwo` are not proved here
  (`CaseTyped.Naturals.ExactSorts` proves them, P3's fifth proof wave); nor IC4's
  escape criterion for `pair(sⁱx, sʲx)`.
- *Anything at a term of `N × N` that repeats no variable*: there the pointwise criterion holds
  (`CaseTyped.Naturals.ClosedPointsCalibration`, at a closed pair).

**Choices made here.**
- *The diagonal is `Fixtures.diagonalCtx` and `pair(x, x)`* of `CaseTyped.Naturals.Targets`, SC's
  correlated point.
- *The three lemmas on `N` and the diagonal moved here* from
  `CaseTyped.Naturals.ClosedPointsCalibration`, their names and statements unchanged, when the
  target's proof became their second consumer: no module may import a calibration module, and this
  one is the lowest that uses them. The calibration module now imports this one.

**Choice.** `notExactNatPair_holds` uses `Classical.choice`, as the base's `exactness_holds` does
(Theorem 2's biorthogonals, and Ramsey's theorem). `not_finiteSort_nat`, `inT_diagonal` and
`repeatsInfiniteVar_diagonal` use none.

**Ledger** (plan §4). Scope: naturals. Generated here: `notExactNatPair_holds` (G3.exact, given S0.*
and S3.N). Support, proved: `not_finiteSort_nat`, `inT_diagonal` and `repeatsInfiniteVar_diagonal`
(S3.N). The target `notExactNatPair` (G3.exact) is proved here. Supplied here: nothing.

**Imports.** `CaseTyped.Naturals.Constructors`, for the numerals (`numeral_injective`,
`isValue_numeral`), and through it the naturals' targets (`Fixtures.diagonalCtx`) and
`CaseTyped.Naturals.Sorts` (`basesInhabited_nat`, `finiteCtors_nat`); `CaseTyped.Exactness`, for
IF's exactness theorem (`exactness_holds`), and through it `CaseTyped.Sorts` (finite choice without
choice, `exists_fin_family`) and the main library's pigeonhole principle for `Fin`
(`no_injection_fin_succ`). No calibration module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## `N` is an infinite sort -/

/-- **`N` has infinitely many values** (support; ledger S3.N; IF report l. 15, "⟦sⁿ(z)⟧ = {n}"): no
list holds every numeral. Were `l` one, each of the first `|l| + 1` numerals would have an index in
`l` (a finite family of indices, `exists_fin_family`), injectively, the numerals being pairwise
distinct (`numeral_injective`): against the pigeonhole principle for `Fin`
(`no_injection_fin_succ`). No choice. Moved here from `CaseTyped.Naturals.ClosedPointsCalibration`,
its statement unchanged. -/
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

/-! ## The diagonal of `N × N` -/

/-- **The diagonal `pair(x, x)`, `x : N`, is a term of `N × N`** (support; ledger S3.N; IF report
§1.8 (a), l. 357, `t = pair(v, v)`). Moved here from `CaseTyped.Naturals.ClosedPointsCalibration`,
its statement unchanged. -/
theorem inT_diagonal :
    InT natSignature Fixtures.diagonalCtx (.prod sortNat sortNat) (pairTerm (.var 0) (.var 0)) :=
  InTWith.pair (.var ⟨rfl, sortInhabited_of_bases basesInhabited_nat _⟩)
    (.var ⟨rfl, sortInhabited_of_bases basesInhabited_nat _⟩)

/-- **The diagonal repeats a variable of an infinite sort** (support; ledger S3.N; IF report §1.3,
l. 192: "Not exact: N × N (pair(x, x))"): `x`, of sort `N`, occurs twice in `pair(x, x)`. Moved here
from `CaseTyped.Naturals.ClosedPointsCalibration`, its statement unchanged. -/
theorem repeatsInfiniteVar_diagonal :
    RepeatsInfiniteVar natSignature Fixtures.diagonalCtx (pairTerm (.var 0) (.var 0)) :=
  ⟨0, sortNat, rfl, not_finiteSort_nat, by decide⟩

/-! ## The target -/

/-- **`notExactNatPair`, proved** (generated; ledger G3.exact, given S0.* and S3.N; IF report §1.3,
ll. 168–171 and l. 192: "Not exact: N × N (pair(x, x))"; VIF report l. 31): at every site, Theorem
2's formula fails at `N × N`. By the base's exactness theorem (`exactness_holds`, IC7) at N's finite
signature with inhabited bases: the formula for every set of points gives (ii), every complement
empty or realisable, and (ii) gives (iii), no term repeating a variable of an infinite sort, which
the diagonal `pair(x, x)` does (`inT_diagonal`, `repeatsInfiniteVar_diagonal`). No set of points is
named: SC's is the fixture `Fixtures.fixtureDiagonalInClosure`, stated. -/
theorem notExactNatPair_holds : notExactNatPair := fun o h =>
  have hex := exactness_holds natSignature (.prod sortNat sortNat) o finiteCtors_nat
    basesInhabited_nat
  hex.2.mp (hex.1.mp h) _ _ inT_diagonal repeatsInfiniteVar_diagonal

end TranscendentalSyntax.MLL.CaseTyped.Naturals
