import Experiments.CaseTyped.Naturals.PM
import Experiments.CaseTyped.Naturals.Parity

/-!
# R_c⁺ with N: calibrations of PM adequacy and of A2

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module calibrates P3's third proof wave on the sources'
named maps: three maps that are not in PM, and one that is, with an output that repeats a variable.
Nothing imports it.

**What it proves.**
- *Parity, doubling and halving are no functions of PM* (`not_isPMFunction_parityGraph`,
  `not_isPMFunction_doublingGraph`, `not_isPMFunction_halvingGraph`): a function of PM out of `N`
  has A2's shape (`isUnaryNormalForm_of_isPMFunction`), which into `2` is eventually constant, and
  into `N` is, from some `k` on, a constant or a translation (`IsUnaryNormalForm.tail_nat`); parity
  changes at every step, `2n` grows by two, and `⌊n/2⌋` grows by one every two steps. These are
  three of the four conjuncts of the fixture `Fixtures.fixtureNotPM`.
- *The diagonal `n ↦ pair(n, n)` is a function of PM* (`isPMFunction_diagonalGraph`), by the one
  cell `(x₀, pair(x₀, x₀))`: its pattern is linear and its output is not. So it is the relation of
  a case-defined arrow `N → N × N` (`exists_caseArrow_diagonal`), by K2's `PM ⊆ image`.

**Source contract.** IK report l. 82 and l. 307 ("Not full in Set: parity, 2n, ⌊n/2⌋ and m + n are
missing"); l. 85 ("It is wrong if output terms must be linear: the diagonal x ↦ pair(x, x) is an
arrow, and products need it"); §1.2, ll. 196–199, the hom-sets out of `N`; VIK report l. 220.
Read-only in the Gate 0 notes (reports/IK-final-report.md, reports/VIK-final-report.md).

**What is not claimed.**
- *The fixture `Fixtures.fixtureNotPM`*, which stays stated: its fourth conjunct, that addition
  `(m, n) ↦ m + n` is no function of `PM(N × N, N)`, is not proved. Addition is a binary map, and
  A2 is about the arrows out of `N`; its exclusion needs the cells of a presentation at `N × N`.
- That these maps are no members' relations: for parity that is `parityNoMember`, proved; a member
  of `⊢ N^⊥, N` with a functional relation has A2's shape
  (`isUnaryNormalForm_of_functionalMember`), so doubling and halving are no functional members'
  relations either, which is not stated here.
- Anything about the diagonal as a product's pairing, or about products at N (`productsNat`).

**Choices made here.**
- *The diagonal's graph is calibration data* (`diagonalGraph`), written as the fixtures' graphs
  are: on numerals.
- *The three exclusions are stated apart*, not as the fixture's conjunction, which is not proved.

**Choice.** The three exclusions and `exists_caseArrow_diagonal` use `Classical.choice`, through
K2's `PM ⊆ image` (IC6) and A2. `isPMFunction_diagonalGraph` uses none.

**Ledger** (plan §4). Scope: naturals. Calibrations, proved: `diagonalGraph` (data, G3.PM),
`not_isPMFunction_parityGraph`, `not_isPMFunction_doublingGraph`, `not_isPMFunction_halvingGraph`,
`isPMFunction_diagonalGraph` and `exists_caseArrow_diagonal` (G3.PM, given S0.* and S3.N). The
fixture `Fixtures.fixtureNotPM` stays a target.

**Imports.** `CaseTyped.Naturals.PM`, for K2's two clauses and A2 on PM
(`isUnaryNormalForm_of_isPMFunction`, `exists_caseArrow_of_isPMFunction`), and through it
`CaseTyped.Naturals.UnaryArrows` (`IsUnaryNormalForm.tail_nat`) and
`CaseTyped.Naturals.SplitLemma` (`tailCtx`, `inT_tail`); `CaseTyped.Naturals.Parity`, for parity's
graph (`not_isUnaryNormalForm_parityGraph`). No calibration module is imported, and no module
imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## Three maps outside PM -/

/-- **Parity is no function of PM** (calibration; ledger G3.PM; IK report l. 82 and l. 307; the
first conjunct of `Fixtures.fixtureNotPM`): a function of PM out of `N` has A2's shape
(`isUnaryNormalForm_of_isPMFunction`), which parity's graph has not. -/
theorem not_isPMFunction_parityGraph : ¬ IsPMFunction sortNat sortTwo parityGraph :=
  fun h => not_isUnaryNormalForm_parityGraph (isUnaryNormalForm_of_isPMFunction h)

/-- **Doubling is no function of PM** (calibration; ledger G3.PM; IK report l. 82 and l. 307; the
second conjunct of `Fixtures.fixtureNotPM`): from some `k` on a function of `PM(N, N)` is a constant
or a translation (`IsUnaryNormalForm.tail_nat`), and `2n` grows by two at every step. -/
theorem not_isPMFunction_doublingGraph : ¬ IsPMFunction sortNat sortNat Fixtures.doublingGraph := by
  intro h
  obtain ⟨k, c, hc | hc⟩ := (isUnaryNormalForm_of_isPMFunction h).tail_nat
  · have h₀ := numeral_injective ((hc 0 _).mp ⟨k + 0, rfl, rfl⟩)
    have h₁ := numeral_injective ((hc 1 _).mp ⟨k + 1, rfl, rfl⟩)
    omega
  · have h₀ := numeral_injective ((hc 0 _).mp ⟨k + 0, rfl, rfl⟩)
    have h₁ := numeral_injective ((hc 1 _).mp ⟨k + 1, rfl, rfl⟩)
    omega

/-- **Halving is no function of PM** (calibration; ledger G3.PM; IK report l. 82 and l. 307; the
third conjunct of `Fixtures.fixtureNotPM`): from some `k` on a function of `PM(N, N)` is a constant
or a translation, and `⌊n/2⌋` grows by one every two steps. -/
theorem not_isPMFunction_halvingGraph : ¬ IsPMFunction sortNat sortNat Fixtures.halvingGraph := by
  intro h
  obtain ⟨k, c, hc | hc⟩ := (isUnaryNormalForm_of_isPMFunction h).tail_nat
  · have h₀ := numeral_injective ((hc 0 _).mp ⟨k + 0, rfl, rfl⟩)
    have h₂ := numeral_injective ((hc 2 _).mp ⟨k + 2, rfl, rfl⟩)
    omega
  · have h₀ := numeral_injective ((hc 0 _).mp ⟨k + 0, rfl, rfl⟩)
    have h₁ := numeral_injective ((hc 1 _).mp ⟨k + 1, rfl, rfl⟩)
    have h₂ := numeral_injective ((hc 2 _).mp ⟨k + 2, rfl, rfl⟩)
    omega

/-! ## A map in PM whose output repeats a variable -/

/-- **The graph of the diagonal** `n ↦ pair(n, n)` (calibration; ledger G3.PM; IK report l. 85). -/
def diagonalGraph (x y : Term signature) : Prop :=
  ∃ n, x = numeral n ∧ y = pairTerm (numeral n) (numeral n)

/-- **The diagonal is a function of PM** (calibration; ledger G3.PM; IK report l. 85: "It is wrong
if output terms must be linear: the diagonal x ↦ pair(x, x) is an arrow, and products need it"):
the one cell `(x₀, pair(x₀, x₀))`, `x₀` of sort `N`. Its pattern is linear, a variable; its output
repeats the variable, which `IsPMFunction` allows, asking linearity of the patterns only. -/
theorem isPMFunction_diagonalGraph :
    IsPMFunction sortNat (.prod sortNat sortNat) diagonalGraph := by
  have hclosed : ∀ n, ClosedSorted natSignature tailCtx fun _ => numeral n := fun n x s hs => by
    cases hs
    exact isValue_numeral n
  refine ⟨[(tailCtx, .var 0, pairTerm (.var 0) (.var 0))], fun c hc => ?_,
    List.pairwise_singleton _ _, fun v hv => ?_, fun x y => ⟨?_, ?_⟩⟩
  · rw [List.mem_singleton.mp hc]
    refine ⟨inT_tail 0, List.pairwise_singleton _ _, InTWith.pair (inT_tail 0) (inT_tail 0),
      fun x hx => ?_⟩
    obtain ⟨_, ⟨j, hj⟩, hx⟩ := hx
    match j, hj, hx with
    | 0, _, hx => exact hx
    | 1, _, hx => exact hx
  · obtain ⟨n, rfl⟩ := isValue_nat_iff.mp hv
    exact ⟨(tailCtx, .var 0), List.mem_singleton_self _, fun _ => numeral n, hclosed n, rfl⟩
  · rintro ⟨n, rfl, rfl⟩
    exact ⟨_, List.mem_singleton_self _, fun _ => numeral n, hclosed n, rfl,
      subst_pairTerm _ _ _⟩
  · rintro ⟨c, hc, σ, hσ, rfl, rfl⟩
    obtain rfl := List.mem_singleton.mp hc
    obtain ⟨n, hn⟩ := isValue_nat_iff.mp (hσ 0 sortNat rfl)
    refine ⟨n, hn, ?_⟩
    rw [subst_pairTerm]
    show pairTerm (σ 0) (σ 0) = _
    rw [hn]

/-- **The diagonal is the relation of a case-defined arrow `N → N × N`** (calibration; ledger
G3.PM; IK report l. 85 and §1.5, l. 304): K2's `PM ⊆ image` at the diagonal
(`exists_caseArrow_of_isPMFunction`), an arrow whose output repeats its guard's variable. -/
theorem exists_caseArrow_diagonal {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}
    (ha : κ a = some sortNat) (hb : κ b = some (.prod sortNat sortNat)) :
    ∃ f, CaseArrow κ a b f ∧
      ∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
        diagonalGraph x y :=
  exists_caseArrow_of_isPMFunction ha hb isPMFunction_diagonalGraph

end TranscendentalSyntax.MLL.CaseTyped.Naturals
