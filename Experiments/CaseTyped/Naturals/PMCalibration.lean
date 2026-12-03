import Experiments.CaseTyped.Naturals.PMMembers
import Experiments.CaseTyped.Naturals.Parity
import Experiments.CaseTyped.Naturals.PMCategoryTargets

/-!
# R_c⁺ with N: calibrations of PM adequacy and of A2

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module calibrates P3's third and fourth proof waves on the
sources' named maps: four maps that are not in PM, the fixture `Fixtures.fixtureNotPM`; one that
is, with an output that repeats a variable; and one presented with a guard that repeats a variable
of a finite sort, which the image clause linearises. Nothing imports it.

**What it proves.**
- *Parity, doubling and halving are no functions of PM* (`not_isPMFunction_parityGraph`,
  `not_isPMFunction_doublingGraph`, `not_isPMFunction_halvingGraph`): a function of PM out of `N`
  has A2's shape (`isUnaryNormalForm_of_isPMFunction`), which into `2` is eventually constant, and
  into `N` is, from some `k` on, a constant or a translation (`IsUnaryNormalForm.tail_nat`); parity
  changes at every step, `2n` grows by two, and `⌊n/2⌋` grows by one every two steps.
- *Addition is no function of PM* (`not_isPMFunction_additionGraph`), the fourth wave's: a function
  of `PM(N × N, N)` is, on a far quadrant, a constant or a translation of one coordinate
  (`hasQuadrantTail_of_isPMFunction`, `HasQuadrantTail.tail_nat`, read on the cells of a
  presentation), and `m + n` grows with both. No choice. Nor is it the relation of a member of
  `⊢ (N × N)^⊥, N` (`addition_no_member`): its graph is functional (`additionGraph_functional`),
  and the relation of a functional member is a function of PM
  (`isPMFunction_of_functionalMember`).
- *The fixture* (`Fixtures.fixtureNotPM_holds`): parity, doubling, halving and addition are no
  functions of PM.
- *The comparison of `M_c^N` with PM is not full into sets*
  (`natPMComparison_not_full_into_sets`, P3's fifth proof wave; the review of #531, 6165264900,
  item 6: "Do not call the comparison full into Set: the addition obstruction proves precisely
  the contrary"): addition is a function `V_{N×N} → V_N`, total and single-valued on the closed
  values, that is no hom of PM (`PMHom`) and the relation of no class of case-defined arrows
  (`NatHom.toPMHom`). So `CaseTyped.Naturals.PMCategory`'s comparison, full onto PM, is not full
  into the functions between the sets of values.
- *The diagonal `n ↦ pair(n, n)` is a function of PM* (`isPMFunction_diagonalGraph`), by the one
  cell `(x₀, pair(x₀, x₀))`: its pattern is linear and its output is not. So it is the relation of
  a case-defined arrow `N → N × N` (`exists_caseArrow_diagonal`), by K2's `PM ⊆ image`.
- *The regression at `2 × 2`, a guard that repeats a variable of a finite sort* (the review of
  #525, 6164060826, item 6). The join `2 × 2 → 2`, with `a ∨ b = b` (`joinGraph`), is presented by
  three cells (`joinCells`): the guard `pair(x, x)`, `x` of sort `2`, with the output `x`, and the
  two closed off-diagonal guards `pair(a, b)` and `pair(b, a)`, with the output `b`.
  - *The split of the diagonal cell* (`linearCells_diagonalCell`): `exists_linear_cells` at
    `(pair(x, x), x)` gives cells with linear guards, pairwise non-unifiable, whose relation is
    exactly the cell's, `pair(v, v) ↦ v`; each is a closed cell `(pair(v, v), v)`, `v` a value of
    `2`, the output specialised with the guard.
  - *The three cells, linearised* (`joinCells_linearised`): `exists_linear_presentation` gives
    cells with linear guards, pairwise non-unifiable, across the three cells too, whose relation is
    exactly `joinGraph`; each is a closed cell of the graph. So the join is a function of PM
    (`isPMFunction_joinGraph`, by `isPMFunction_of_cells`).
  - *As an arrow* (`caseArrow_joinSplit`): the split of the three cells is a case-defined arrow
    `2 × 2 → 2` with relation `joinGraph`, a guard of an arrow repeating a variable of a finite
    sort; K2's image clause, with Lemma L, makes its relation a function of PM.

**Source contract.** IK report l. 82 and l. 307 ("Not full in Set: parity, 2n, ⌊n/2⌋ and m + n are
missing"); l. 85 ("It is wrong if output terms must be linear: the diagonal x ↦ pair(x, x) is an
arrow, and products need it"); §1.2, ll. 196–199, the hom-sets out of `N`; §1.5, l. 297 ("Arrow
guards repeat only finite-sort variables, which η-ref refines into closed values"), and ll. 309–311
(the intrinsic description of `PM(N^k, N)`); VIK report l. 90 and l. 220. Read-only in the Gate 0
notes (reports/IK-final-report.md, reports/VIK-final-report.md). The review of #525 (6164060826):
item 5 ("eliminates repeated finite-sort variables by specializing the SAME value in both guard and
output … proves disjointness both across values … and across original cells"), item 6 ("A useful
positive regression would linearize the finite repeated-variable guard (x,x) at 2×2 alongside the
two off-diagonal singleton guards, with an output depending on x; verify the split preserves exact
relation and cross-cell disjointness") and item 7 ("Finish fixtureNotPM").

**What is not claimed.**
- That doubling and halving are no members' relations: a member of `⊢ N^⊥, N` with a functional
  relation has A2's shape (`isUnaryNormalForm_of_functionalMember`), so they are no functional
  members' relations either, which is not stated here. For parity that is `parityNoMember`, and for
  addition `addition_no_member`.
- Anything about the diagonal as a product's pairing, or about products at N (`productsNat`).
- That the join is a coproduct's copairing or a lattice operation of an object: it is a regression
  for the linearisation, chosen for its guard.
- A linear presentation of the join written by hand as the witness: the linear cells are those
  that `exists_linear_cells` and `exists_linear_presentation` give, and the statements say what
  they are.

**Choices made here.**
- *The diagonal's and the join's graphs are calibration data* (`diagonalGraph`, `joinGraph`),
  written as the fixtures' graphs are; the join's on the values `a` and `b` of `2`.
- *The four exclusions are stated apart*, and then as the fixture's conjunction.
- *The regression's output on the diagonal is the guard's variable*, "an output depending on x";
  the off-diagonal outputs are `b`, which makes the map the join, with `a` below `b`.
- *The diagonal guard's context gives every variable the sort `2`* (`twoCtx`), as `tailCtx` gives
  `N`; the closed cells have the empty context.

**Choice.** The three exclusions at `N`, `Fixtures.fixtureNotPM_holds`, `addition_no_member`,
`exists_caseArrow_diagonal`, `linearCells_diagonalCell`, `joinCells_linearised`,
`isPMFunction_joinGraph` and `caseArrow_joinSplit` use `Classical.choice`: through K2's
`PM ⊆ image` (IC6) and A2, through semantic determinacy, or through the listing of a finite sort's
values in `exists_linear_cells`; `natPMComparison_not_full_into_sets` uses it through the type of
its last clause, #531's classes. `not_isPMFunction_additionGraph`, `additionGraph_functional`,
`isPMFunction_diagonalGraph` and the lemmas on the join's cells use none.

**Ledger** (plan §4). Scope: naturals. Calibrations, proved: `diagonalGraph`, `twoCtx`,
`joinCells` and `joinGraph` (data, G3.PM), `not_isPMFunction_parityGraph`,
`not_isPMFunction_doublingGraph`, `not_isPMFunction_halvingGraph`,
`not_isPMFunction_additionGraph`, `additionGraph_functional`, `addition_no_member`,
`Fixtures.fixtureNotPM_holds`, `isPMFunction_diagonalGraph`, `exists_caseArrow_diagonal`,
`linearCells_diagonalCell`, `joinCells_linearised`, `isPMFunction_joinGraph`,
`caseArrow_joinSplit` and `natPMComparison_not_full_into_sets` (G3.PM, given S0.* and S3.N).
Support, proved: `isValue_valueA`,
`isValue_valueB` (S0.pres), `finiteSort_two`, `closedSorted_twoCtx` (S0.sorts),
`not_hasVar_of_linearTerm_pair_self` (S0.pres), `subst_pair_values` (S0.sorts),
`diagonalCell_rel_iff`, `inT_diagonalCell`, `joinCells_typed`, `joinCells_finite`,
`cellRel_joinCells_iff`, `joinCells_exhaustive` and `cellRel_of_closed` (S0.sequent), and
`joinCells_disjoint` (S0.H3c). The fixture `Fixtures.fixtureNotPM` (G3.PM) is proved here.

**Imports.** `CaseTyped.Naturals.PMMembers`, for the functional members
(`isPMFunction_of_functionalMember`), and through it `CaseTyped.Naturals.PMQuadrant` (the far
quadrant of `N × N`), `CaseTyped.Naturals.PM` (K2's two clauses, A2 on PM, `isPMFunction_of_cells`,
`exists_linear_cells`, `exists_linear_presentation`), `CaseTyped.Naturals.UnaryArrows`
(`IsUnaryNormalForm.tail_nat`), `CaseTyped.Naturals.SplitLemma` (`tailCtx`, `inT_tail`) and
`CaseTyped.NegativeGuardProofs` (`varOccurrences_pairTerm`); `CaseTyped.Naturals.Parity`, for
parity's graph (`not_isUnaryNormalForm_parityGraph`) and `valueA_ne_valueB`;
`CaseTyped.Naturals.PMCategoryTargets`, for the hom-types of PM and the comparison's map
(`PMHom`, `NatHom.toPMHom`). No calibration module is imported, and no module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## Four maps outside PM -/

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

/-- **Addition is no function of PM** (calibration; ledger G3.PM; IK report l. 82 and l. 307; the
fourth conjunct of `Fixtures.fixtureNotPM`; the review of #525, 6164060826, item 7: "Addition
varies in both coordinates; prove this for actual PM cells, not merely informal unary
composition"): on a far quadrant a function of `PM(N × N, N)` is a constant, or a translation of
one coordinate (`hasQuadrantTail_of_isPMFunction`, read on the cells of a presentation, and
`HasQuadrantTail.tail_nat`), and `m + n` grows with each of them: from `(M, M)` to `(M + 1, M)`,
and to `(M, M + 1)`. No choice, and no value of `N` is enumerated. -/
theorem not_isPMFunction_additionGraph :
    ¬ IsPMFunction (.prod sortNat sortNat) sortNat Fixtures.additionGraph := by
  intro h
  have hadd : ∀ M p q : Nat, Fixtures.additionGraph
      (pairTerm (numeral (M + p)) (numeral (M + q))) (numeral (M + p + (M + q))) :=
    fun M p q => ⟨M + p, M + q, rfl, rfl⟩
  obtain ⟨M, c, hc | hc | hc⟩ := (hasQuadrantTail_of_isPMFunction h).tail_nat
  · have h₀ := numeral_injective ((hc 0 0 _).mp (hadd M 0 0))
    have h₁ := numeral_injective ((hc 1 0 _).mp (hadd M 1 0))
    omega
  · have h₀ := numeral_injective ((hc 0 0 _).mp (hadd M 0 0))
    have h₁ := numeral_injective ((hc 0 1 _).mp (hadd M 0 1))
    omega
  · have h₀ := numeral_injective ((hc 0 0 _).mp (hadd M 0 0))
    have h₁ := numeral_injective ((hc 1 0 _).mp (hadd M 1 0))
    omega

/-- **`Fixtures.fixtureNotPM`, proved** (calibration; ledger G3.PM, given S0.* and S3.N; IK report
l. 82 and l. 307: "Not full in Set: parity, 2n, ⌊n/2⌋ and m + n are missing"; VIK report l. 220; the
review of #525, item 7, "Finish fixtureNotPM"): parity, doubling and halving by A2's shape on PM,
and addition by the far quadrant of `N × N`. -/
theorem Fixtures.fixtureNotPM_holds : Fixtures.fixtureNotPM :=
  ⟨not_isPMFunction_parityGraph, not_isPMFunction_doublingGraph, not_isPMFunction_halvingGraph,
    not_isPMFunction_additionGraph⟩

/-- **Addition's graph is functional** (calibration; ledger G3.PM): pairs and numerals are
injective. -/
theorem additionGraph_functional {x y y' : Term signature} (h : Fixtures.additionGraph x y)
    (h' : Fixtures.additionGraph x y') : y = y' := by
  obtain ⟨m, n, rfl, rfl⟩ := h
  obtain ⟨m', n', e, rfl⟩ := h'
  obtain ⟨e₁, e₂⟩ := pairTerm_inj e
  rw [numeral_injective e₁, numeral_injective e₂]

/-- **No member of `⊢ (N × N)^⊥, N` computes addition** (calibration; ledger G3.PM, given S0.* and
S3.N; IK report l. 307, with §1.3, A3): a member with addition's graph as its relation,
R_c-admissible or not, would have a functional relation (`additionGraph_functional`), so a function
of PM (`isPMFunction_of_functionalMember`: D1-a at N, semantic determinacy at N and K2's
`image ⊆ PM`), which addition is not. The analogue for addition of `parityNoMember`; no recursion
principle is claimed or refuted beyond this map. -/
theorem addition_no_member {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}
    {h : RawConstellation signature} (ha : κ a = some (.prod sortNat sortNat))
    (hb : κ b = some sortNat) (hmem : arrowSequent κ a b h) :
    ¬ ∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) h x y ↔
      Fixtures.additionGraph x y := fun hadd =>
  not_isPMFunction_additionGraph ((isPMFunction_of_functionalMember ha hb hmem
    fun x y y' hxy hxy' => additionGraph_functional ((hadd x y).mp hxy)
      ((hadd x y').mp hxy')).congr hadd)

/-- **The comparison of `M_c^N` with PM is not full into sets** (calibration; ledger G3.PM, given
S0.* and S3.N; IK report l. 307: "Not full in Set: parity, 2n, ⌊n/2⌋ and m + n are missing"; the
review of #531, 6165264900, item 6: "Do not call the comparison full into Set: the addition
obstruction proves precisely the contrary"): addition's graph
- is a function from the closed values of `N × N` to those of `N`: every value `pair(m, n)` has
  the sum `m + n`, and only it (`additionGraph_functional`);
- is no hom of PM from `N × N` to `N` (`not_isPMFunction_additionGraph`);
- so is the image under `NatHom.toPMHom` of no class of case-defined arrows.

The comparison `NatHom.toPMHom` is full onto the hom-types of PM
(`NatHom.toPMHom_surjective`); those are not all the functions between the sets of values. No
value of `N` is enumerated. -/
theorem natPMComparison_not_full_into_sets :
    (∀ x, IsValue natSignature (.prod sortNat sortNat) x →
      ∃ y, Fixtures.additionGraph x y ∧ IsValue natSignature sortNat y ∧
        ∀ y', Fixtures.additionGraph x y' → y' = y) ∧
    (∀ f : PMHom (.prod sortNat sortNat) sortNat, f.1 ≠ Fixtures.additionGraph) ∧
    ∀ p : NatHom (.prod sortNat sortNat) sortNat,
      (NatHom.toPMHom p).1 ≠ Fixtures.additionGraph := by
  refine ⟨fun x hx => ?_, fun f e => not_isPMFunction_additionGraph (e ▸ f.2),
    fun p e => not_isPMFunction_additionGraph (e ▸ (NatHom.toPMHom p).2)⟩
  obtain ⟨u, w, rfl, hu, hw⟩ := isValue_prod_inv hx
  obtain ⟨m, rfl⟩ := isValue_nat_iff.mp hu
  obtain ⟨n, rfl⟩ := isValue_nat_iff.mp hw
  exact ⟨numeral (m + n), ⟨m, n, rfl, rfl⟩, isValue_numeral _,
    fun y' hy' => additionGraph_functional hy' ⟨m, n, rfl, rfl⟩⟩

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

/-! ## A guard that repeats a variable of a finite sort: the join `2 × 2 → 2`

The regression that the review of #525 asks (6164060826, item 6): the guard `pair(x, x)` at
`2 × 2`, beside the two off-diagonal closed guards, with an output that depends on `x`, linearised
by `exists_linear_cells`. Lemma L forbids a guard of an exhaustive disjoint family to repeat a
variable of an infinite sort (`linearisation`, and `notExactNatPair` at `pair(x, x)`, `x` of sort
`N`); a variable of a finite sort may be repeated, and the image clause replaces it by each of its
values, in the guard and in the output. -/

/-- **The context of the diagonal guard** (calibration; ledger G3.PM): every variable of sort
`2`. -/
def twoCtx : SortCtx natSignature := fun _ => some sortTwo

/-- **The three cells of the join** (calibration; ledger G3.PM; the review of #525, item 6: "the
finite repeated-variable guard (x,x) at 2×2 alongside the two off-diagonal singleton guards, with
an output depending on x"): `pair(x, x) ↦ x`, with `x` of sort `2`, `pair(a, b) ↦ b` and
`pair(b, a) ↦ b`. The first guard is not linear. -/
def joinCells : List (SortCtx natSignature × Term signature × Term signature) :=
  [(twoCtx, pairTerm (.var 0) (.var 0), .var 0),
    (fun _ => none, pairTerm valueA valueB, valueB),
    (fun _ => none, pairTerm valueB valueA, valueB)]

/-- **The graph of the join `2 × 2 → 2`**, with `a` below `b` (calibration; ledger G3.PM). -/
def joinGraph (x y : Term signature) : Prop :=
  (x = pairTerm valueA valueA ∧ y = valueA) ∨ (x = pairTerm valueB valueB ∧ y = valueB) ∨
    (x = pairTerm valueA valueB ∧ y = valueB) ∨ (x = pairTerm valueB valueA ∧ y = valueB)

/-- **`a` is a value of `2`** (support; ledger S0.pres). -/
theorem isValue_valueA : IsValue natSignature sortTwo valueA := isValue_two_iff.mpr (.inl rfl)

/-- **`b` is a value of `2`** (support; ledger S0.pres). -/
theorem isValue_valueB : IsValue natSignature sortTwo valueB := isValue_two_iff.mpr (.inr rfl)

/-- **`2` is a finite sort** (support; ledger S0.sorts): its values are `a` and `b`. No choice. -/
theorem finiteSort_two : FiniteSort natSignature sortTwo :=
  ⟨[valueA, valueB], fun v hv => by
    rcases isValue_two_iff.mp hv with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- **The closed sorted substitutions of `twoCtx`** (support; ledger S0.sorts): `a` or `b` at each
variable. -/
theorem closedSorted_twoCtx {σ : Nat → Term signature} :
    ClosedSorted natSignature twoCtx σ ↔ ∀ x, σ x = valueA ∨ σ x = valueB :=
  ⟨fun h x => isValue_two_iff.mp (h x sortTwo rfl), fun h x s hs => by
    cases hs
    exact isValue_two_iff.mpr (h x)⟩

/-- **A pair of two values of `2` is closed** (support; ledger S0.sorts). -/
theorem subst_pair_values {θ : Nat → Term signature} {u v : Term signature}
    (hu : IsValue natSignature sortTwo u) (hv : IsValue natSignature sortTwo v) :
    Term.subst θ (pairTerm u v) = pairTerm u v := by
  rw [subst_pairTerm, Term.subst_of_ground (ground_of_isValue hu),
    Term.subst_of_ground (ground_of_isValue hv)]

/-- **The instances of the diagonal cell** (support; ledger S0.sequent): `pair(v, v) ↦ v`, for the
two values `v` of `2`. The exact relation that its split is to keep. -/
theorem diagonalCell_rel_iff {x y : Term signature} :
    (∃ σ, ClosedSorted natSignature twoCtx σ ∧
        Term.subst σ (pairTerm (.var 0) (.var 0)) = x ∧ Term.subst σ (.var 0) = y) ↔
      (x = pairTerm valueA valueA ∧ y = valueA) ∨ (x = pairTerm valueB valueB ∧ y = valueB) := by
  constructor
  · rintro ⟨σ, hσ, rfl, rfl⟩
    rw [subst_pairTerm]
    show (pairTerm (σ 0) (σ 0) = _ ∧ σ 0 = _) ∨ (pairTerm (σ 0) (σ 0) = _ ∧ σ 0 = _)
    rcases closedSorted_twoCtx.mp hσ 0 with h | h
    · rw [h]
      exact .inl ⟨rfl, rfl⟩
    · rw [h]
      exact .inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun _ => valueA, closedSorted_twoCtx.mpr fun _ => .inl rfl, subst_pairTerm _ _ _, rfl⟩
    · exact ⟨fun _ => valueB, closedSorted_twoCtx.mpr fun _ => .inr rfl, subst_pairTerm _ _ _, rfl⟩

/-- **The diagonal cell is typed, and its output is over its guard's variable** (support; ledger
S0.sequent). -/
theorem inT_diagonalCell :
    InT natSignature twoCtx (.prod sortTwo sortTwo) (pairTerm (.var 0) (.var 0)) ∧
      InT natSignature twoCtx sortTwo (.var 0) ∧
      ∀ x, (Term.var 0 : Term signature).HasVar x →
        (pairTerm (.var 0) (.var 0) : Term signature).HasVar x :=
  have hv : InT natSignature twoCtx sortTwo (.var 0) :=
    InTWith.var ⟨rfl, valueA, isValue_valueA⟩
  ⟨InTWith.pair hv hv, hv, fun _ hx => ⟨⟨0, by decide⟩, ⟨0, by decide⟩, hx⟩⟩

/-- **A linear pair `pair(u, u)` is closed** (support; ledger S0.pres): a variable of `u` would
occur twice. So a linear instance of `pair(x, x)` is a closed diagonal point. -/
theorem not_hasVar_of_linearTerm_pair_self {u : Term signature} (h : LinearTerm (pairTerm u u))
    (x : Nat) : ¬ (pairTerm u u).HasVar x := by
  unfold LinearTerm at h
  rw [varOccurrences_pairTerm] at h
  have hu : ¬ u.HasVar x := fun hx =>
    have hm := mem_varOccurrences_iff.mpr hx
    (List.pairwise_append.mp h).2.2 x hm x hm rfl
  rintro ⟨_, ⟨j, hj⟩, hx⟩
  match j, hj, hx with
  | 0, _, hx => exact hu hx
  | 1, _, hx => exact hu hx

/-- **A cell with a closed guard is its own instance** (support; ledger S0.sequent), in any list
that holds it, its output being over its guard's variables: the pair of its guard and its output
is a pair of the list's relation. -/
theorem cellRel_of_closed {cells : List (SortCtx natSignature × Term signature × Term signature)}
    {c : SortCtx natSignature × Term signature × Term signature} (hc : c ∈ cells)
    (hclosed : ∀ x, ¬ c.2.1.HasVar x) (hvars : ∀ x, c.2.2.HasVar x → c.2.1.HasVar x) :
    CellRel natSignature cells c.2.1 c.2.2 :=
  ⟨c, hc, natValueSubst c.1, closedSorted_natValueSubst c.1,
    Term.subst_of_ground (Term.ground_iff_forall_not_hasVar.mpr hclosed) _,
    Term.subst_of_ground
      (Term.ground_iff_forall_not_hasVar.mpr fun x hx => hclosed x (hvars x hx)) _⟩

/-- **The split of the diagonal cell: exact relation, closed cells** (calibration; ledger G3.PM,
given S0.* and S3.N; the review of #525, 6164060826, item 6: "linearize the finite
repeated-variable guard (x,x) at 2×2 … with an output depending on x; verify the split preserves
exact relation"; item 5, "specializing the SAME value in both guard and output"): #525's
`exists_linear_cells` at the cell `(pair(x, x), x)`, `x` of the finite sort `2`, gives a list of
cells with linear guards in `T_{2×2}`, outputs in `T_2` over their guards' variables, the guards
pairwise non-unifiable, whose relation is exactly the cell's, `pair(a, a) ↦ a` and
`pair(b, b) ↦ b`. Each cell of the list is one of the closed cells `(pair(a, a), a)` and
`(pair(b, b), b)`: its guard, a linear instance of `pair(x, x)`, is closed
(`not_hasVar_of_linearTerm_pair_self`), so the cell is its own instance (`cellRel_of_closed`), a
pair of that relation; the output has the guard's value. -/
theorem linearCells_diagonalCell :
    ∃ cells : List (SortCtx natSignature × Term signature × Term signature),
      (∀ c ∈ cells, (InT natSignature c.1 (.prod sortTwo sortTwo) c.2.1 ∧ LinearTerm c.2.1 ∧
          InT natSignature c.1 sortTwo c.2.2 ∧ ∀ x, c.2.2.HasVar x → c.2.1.HasVar x) ∧
        ((c.2.1 = pairTerm valueA valueA ∧ c.2.2 = valueA) ∨
          (c.2.1 = pairTerm valueB valueB ∧ c.2.2 = valueB))) ∧
      cells.Pairwise (fun c c' => ¬ LocalisedStellar.Unifiable c.2.1 c'.2.1) ∧
      ∀ x y, CellRel natSignature cells x y ↔
        (x = pairTerm valueA valueA ∧ y = valueA) ∨ (x = pairTerm valueB valueB ∧ y = valueB) := by
  obtain ⟨hπ, ht, hvars⟩ := inT_diagonalCell
  obtain ⟨cells, hcells, hpw, hrel⟩ := exists_linear_cells (S := natSignature) (Γ := twoCtx) _
    (pairTerm (.var 0) (.var 0)) (.var 0) (Nat.le_refl _) hπ ht hvars
    fun y s hy _ => by
      cases hy
      exact finiteSort_two
  have hrel' : ∀ x y, CellRel natSignature cells x y ↔
      (x = pairTerm valueA valueA ∧ y = valueA) ∨ (x = pairTerm valueB valueB ∧ y = valueB) :=
    fun x y => (hrel x y).symm.trans diagonalCell_rel_iff
  refine ⟨cells, fun c hc => ⟨(hcells c hc).1, ?_⟩, hpw, hrel'⟩
  obtain ⟨⟨-, hlin, -, hcv⟩, ρ, e⟩ := hcells c hc
  have e' : c.2.1 = pairTerm (ρ 0) (ρ 0) := by rw [e, subst_pairTerm]; rfl
  exact (hrel' c.2.1 c.2.2).mp (cellRel_of_closed hc
    (fun x => by rw [e'] at hlin ⊢; exact not_hasVar_of_linearTerm_pair_self hlin x) hcv)

/-- **The join's cells are typed, each output over its guard's variables** (support; ledger
S0.sequent). -/
theorem joinCells_typed : ∀ c ∈ joinCells,
    InT natSignature c.1 (.prod sortTwo sortTwo) c.2.1 ∧ InT natSignature c.1 sortTwo c.2.2 ∧
      ∀ x, c.2.2.HasVar x → c.2.1.HasVar x := by
  have hclosed : ∀ {u v w : Term signature}, IsValue natSignature sortTwo u →
      IsValue natSignature sortTwo v → IsValue natSignature sortTwo w →
      InT natSignature (fun _ => none) (.prod sortTwo sortTwo) (pairTerm u v) ∧
        InT natSignature (fun _ => none) sortTwo w ∧
        ∀ x, w.HasVar x → (pairTerm u v).HasVar x :=
    fun hu hv hw => ⟨isValue_iff_inT_none.mp (InTWith.pair hu hv), isValue_iff_inT_none.mp hw,
      fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue hw) x)⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact inT_diagonalCell
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact hclosed isValue_valueA isValue_valueB isValue_valueB
    · rw [List.mem_singleton.mp hc]
      exact hclosed isValue_valueB isValue_valueA isValue_valueB

/-- **A variable that a guard of the join repeats has a finite sort** (support; ledger
S0.sequent): the diagonal guard's variables have the sort `2`, and the other contexts sort no
variable. -/
theorem joinCells_finite : ∀ c ∈ joinCells, ∀ y s, c.1 y = some s →
    2 ≤ (varOccurrences c.2.1).count y → FiniteSort natSignature s := by
  intro c hc y s hy _
  rcases List.mem_cons.mp hc with rfl | hc
  · cases hy
    exact finiteSort_two
  · rcases List.mem_cons.mp hc with rfl | hc
    · cases hy
    · rw [List.mem_singleton.mp hc] at hy
      cases hy

/-- **The join's three guards are pairwise non-unifiable** (support; ledger S0.H3c): an instance
of `pair(x, x)` has equal components, and `a ≠ b`. -/
theorem joinCells_disjoint :
    DisjointFamily natSignature (joinCells.map fun c => (c.1, c.2.1)) := by
  have h₁ : ∀ {u v : Term signature}, IsValue natSignature sortTwo u →
      IsValue natSignature sortTwo v → u ≠ v →
      ¬ LocalisedStellar.Unifiable (pairTerm (.var 0) (.var 0)) (pairTerm u v) := by
    rintro u v hu hv hne ⟨α, β, e⟩
    rw [subst_pairTerm, subst_pair_values hu hv] at e
    obtain ⟨e₁, e₂⟩ := pairTerm_inj e
    exact hne (e₁.symm.trans e₂)
  have h₂ : ¬ LocalisedStellar.Unifiable (pairTerm valueA valueB) (pairTerm valueB valueA) := by
    rintro ⟨α, β, e⟩
    rw [subst_pair_values isValue_valueA isValue_valueB,
      subst_pair_values isValue_valueB isValue_valueA] at e
    exact valueA_ne_valueB (pairTerm_inj e).1
  refine List.pairwise_cons.mpr ⟨fun g hg => ?_, List.pairwise_cons.mpr ⟨fun g hg => ?_,
    List.pairwise_singleton _ _⟩⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact h₁ isValue_valueA isValue_valueB valueA_ne_valueB
    · rw [List.mem_singleton.mp hg]
      exact h₁ isValue_valueB isValue_valueA (Ne.symm valueA_ne_valueB)
  · rw [List.mem_singleton.mp hg]
    exact h₂

/-- **The relation of the join's cells is the join's graph** (support; ledger S0.sequent). -/
theorem cellRel_joinCells_iff {x y : Term signature} :
    CellRel natSignature joinCells x y ↔ joinGraph x y := by
  constructor
  · rintro ⟨c, hc, σ, hσ, rfl, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · rcases diagonalCell_rel_iff.mp ⟨σ, hσ, rfl, rfl⟩ with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact .inr (.inr (.inl ⟨subst_pair_values isValue_valueA isValue_valueB,
          Term.subst_of_ground (ground_of_isValue isValue_valueB) σ⟩))
      · rw [List.mem_singleton.mp hc]
        exact .inr (.inr (.inr ⟨subst_pair_values isValue_valueB isValue_valueA,
          Term.subst_of_ground (ground_of_isValue isValue_valueB) σ⟩))
  · rintro (h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨σ, hσ, e₁, e₂⟩ := diagonalCell_rel_iff.mpr (.inl h)
      exact ⟨_, List.mem_cons_self, σ, hσ, e₁, e₂⟩
    · obtain ⟨σ, hσ, e₁, e₂⟩ := diagonalCell_rel_iff.mpr (.inr h)
      exact ⟨_, List.mem_cons_self, σ, hσ, e₁, e₂⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun x => .var x,
        (fun _ _ h => nomatch h), Term.subst_var _, Term.subst_var _⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        fun x => .var x, (fun _ _ h => nomatch h), Term.subst_var _, Term.subst_var _⟩

/-- **The join's three guards are exhaustive at `2 × 2`** (support; ledger S0.sequent): a value is
a pair of two values of `2`, on the diagonal or off it. -/
theorem joinCells_exhaustive :
    ExhaustiveFamily natSignature (.prod sortTwo sortTwo)
      (joinCells.map fun c => (c.1, c.2.1)) := by
  intro v hv
  obtain ⟨u, w, rfl, hu, hw⟩ := isValue_prod_inv hv
  have key : ∀ y, joinGraph (pairTerm u w) y → FamilyCovers natSignature
      (joinCells.map fun c => (c.1, c.2.1)) (pairTerm u w) := by
    intro y hy
    obtain ⟨c, hc, σ, hσ, e, -⟩ := cellRel_joinCells_iff.mpr hy
    exact ⟨(c.1, c.2.1), List.mem_map.mpr ⟨c, hc, rfl⟩, σ, hσ, e⟩
  rcases isValue_two_iff.mp hu with rfl | rfl <;> rcases isValue_two_iff.mp hw with rfl | rfl
  · exact key _ (.inl ⟨rfl, rfl⟩)
  · exact key _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  · exact key _ (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  · exact key _ (.inr (.inl ⟨rfl, rfl⟩))

/-- **The join's three cells, linearised: exact relation, cross-cell disjointness, closed cells**
(calibration; ledger G3.PM, given S0.* and S3.N; the review of #525, 6164060826, item 6: "verify
the split preserves exact relation and cross-cell disjointness"; item 5, "proves disjointness both
across values … and across original cells"): `exists_linear_presentation` at the three cells of the
join, of which the first repeats a variable of the finite sort `2`, gives a list of cells with
linear guards in `T_{2×2}`, outputs in `T_2` over their guards' variables, whose guards are
pairwise non-unifiable, those that come from the diagonal cell and the two off-diagonal ones
together, and whose relation is exactly `joinGraph`. Each cell of the list is a closed cell of the
graph: its guard is an instance of one of the three guards, a linear instance of `pair(x, x)`
being closed and the other two guards being closed, so the cell is its own instance. -/
theorem joinCells_linearised :
    ∃ cells : List (SortCtx natSignature × Term signature × Term signature),
      (∀ c ∈ cells, (InT natSignature c.1 (.prod sortTwo sortTwo) c.2.1 ∧ LinearTerm c.2.1 ∧
          InT natSignature c.1 sortTwo c.2.2 ∧ ∀ x, c.2.2.HasVar x → c.2.1.HasVar x) ∧
        joinGraph c.2.1 c.2.2) ∧
      cells.Pairwise (fun c c' => ¬ LocalisedStellar.Unifiable c.2.1 c'.2.1) ∧
      ∀ x y, CellRel natSignature cells x y ↔ joinGraph x y := by
  obtain ⟨cells, hcells, hpw, hrel⟩ :=
    exists_linear_presentation joinCells_typed joinCells_finite joinCells_disjoint
  have hrel' : ∀ x y, CellRel natSignature cells x y ↔ joinGraph x y :=
    fun x y => (hrel x y).symm.trans cellRel_joinCells_iff
  refine ⟨cells, fun c hc => ⟨(hcells c hc).1, ?_⟩, hpw, hrel'⟩
  obtain ⟨⟨-, hlin, -, hcv⟩, c₀, hc₀, ρ, e⟩ := hcells c hc
  have hground : ∀ {u v : Term signature}, IsValue natSignature sortTwo u →
      IsValue natSignature sortTwo v → c.2.1 = Term.subst ρ (pairTerm u v) →
      ∀ x, ¬ c.2.1.HasVar x := fun hu hv e x => by
    rw [e, subst_pair_values hu hv]
    exact Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue (InTWith.pair hu hv)) x
  refine (hrel' c.2.1 c.2.2).mp (cellRel_of_closed hc ?_ hcv)
  rcases List.mem_cons.mp hc₀ with rfl | hc₀
  · have e' : c.2.1 = pairTerm (ρ 0) (ρ 0) := by rw [e, subst_pairTerm]; rfl
    exact fun x => by rw [e'] at hlin ⊢; exact not_hasVar_of_linearTerm_pair_self hlin x
  · rcases List.mem_cons.mp hc₀ with rfl | hc₀
    · exact hground isValue_valueA isValue_valueB e
    · rw [List.mem_singleton.mp hc₀] at e
      exact hground isValue_valueB isValue_valueA e

/-- **The join is a function of `PM(2 × 2, 2)`** (calibration; ledger G3.PM, given S0.* and S3.N;
IK report §1.5, l. 297; the review of #525, item 6): its three cells, of which one repeats a
variable of a finite sort, present a function of PM (`isPMFunction_of_cells`, the linearisation
step of K2's image clause), whose relation is `joinGraph` (`cellRel_joinCells_iff`). The linear
presentation is `joinCells_linearised`'s. -/
theorem isPMFunction_joinGraph : IsPMFunction (.prod sortTwo sortTwo) sortTwo joinGraph :=
  (isPMFunction_of_cells joinCells_typed joinCells_finite joinCells_disjoint
    joinCells_exhaustive).congr fun _ _ => cellRel_joinCells_iff

/-- **The join, as a case-defined arrow whose guard repeats a variable** (calibration; ledger
G3.PM, given S0.* and S3.N; IK report l. 27 and §1.5, l. 297, "Arrow guards repeat only
finite-sort variables"): the split of the three cells (`cellSplit`), the stars
`[+i(pair(x, x)), −o(x)]`, `[+i(pair(a, b)), −o(b)]` and `[+i(pair(b, a)), −o(b)]`, is a
case-defined arrow `2 × 2 → 2` (`caseArrow_cellSplit`, a member by IC6), its relation is
`joinGraph` (`arrowRel_cellSplit_iff`), and K2's image clause makes that relation a function of PM
(`isPMFunction_of_caseArrow`: the arrow's cells, Lemma L, which allows the repetition, the sort `2`
being finite, and the linearisation). The whole route of the image clause, on a guard that is not
linear. -/
theorem caseArrow_joinSplit {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}
    (ha : κ a = some (.prod sortTwo sortTwo)) (hb : κ b = some sortTwo) :
    CaseArrow κ a b (cellSplit joinCells) ∧
      (∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
        (cellSplit joinCells) x y ↔ joinGraph x y) ∧
      IsPMFunction (.prod sortTwo sortTwo) sortTwo
        (ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
          (cellSplit joinCells)) :=
  have hf := caseArrow_cellSplit isValue_natValue ha hb joinCells_typed joinCells_disjoint
    joinCells_exhaustive
  ⟨hf, fun _ _ => (arrowRel_cellSplit_iff isValue_natValue ha hb joinCells_typed).trans
    cellRel_joinCells_iff, isPMFunction_of_caseArrow ha hb hf⟩

end TranscendentalSyntax.MLL.CaseTyped.Naturals
