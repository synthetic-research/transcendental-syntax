import Experiments.CaseTyped.Naturals.Sorts
import Experiments.CaseTyped.Constellations

/-!
# R_c⁺ with N: the depth-grid presentation (S3.grid)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module carries IK's second supplied item of the naturals
extension E-N (plan issuecomment-7284732686, §1.3, the row E-N: "(S-N2) the depth-grid
presentation"), statement first: the canonical presentation of an arrow of `M_c^N` by the cells of
a uniform depth, which strict comprehension needs, "since full ground splits do not exist at N"
(IK report l. 449). Definitions only.

**What it defines.**
- *The depth-`d` grid of a type* (`gridCells`): at `N`, the cells `{0}, …, {d − 1}` and the tail
  `s^d(y)` (IK's `split_d`, IK report l. 174); at `1`, `⋆`; at `A + B`, the cells of `A` under
  `inl` and those of `B` under `inr`; at `A × B`, the pairs of a cell of `A` and a cell of `B`, their
  variables apart. Every variable of a cell has sort `N` (`gridCtx`), and the cells' variables are
  numbered by position (`nWidth`, the number of `N`-coordinates). `gridGuards` is the grid as a
  guard family.
- *A grid form* (`gridForm`): one star `[+i(P), −o(t_P)]` per cell `P`, in the grid's order; its
  outputs are given by terms (`GridOutputs`): each `t_P` in `T_B`, over the variables of its cell.
- *A good depth* (`GoodDepth`): some grid form at that depth has the relation of the arrow
  (`ArrowRel`, its closed-point graph): on every cell, the arrow is given by a term.
- *The canonical depth-grid presentation* (`IsCanonicalGridForm`, (S-N2)): the grid form at the
  least good depth.

**Source contract.** The P3 reports and records, read-only in the Gate 0 notes
(reports/IK-final-report.md, reports/VIK-final-report.md; evidence branch
`research/c3-judgment-evidence` at 934b2761), and the records 7238107856 (IK) and 7238822093 (VIK):
- (S-N2): IK report l. 377, "(S-N2), supplied: the canonical depth-grid presentation, made of the
  cells of the least uniform depth on which the function is given by terms. It is unique up to ~ps,
  by the term lemma"; l. 96, "Strictness on the nose needs a supplied canonical form, (S-N2), since
  full ground splits do not exist at N"; ll. 448–449 and l. 486, where it is supplied; IK record
  7238107856 §1, "a second supplied item, (S-N2), a canonical depth-grid presentation";
- its use as a decision tree: IK report l. 317, "Refine a presentation to a depth grid, which is a
  decision tree", and l. 381, "Take linear, N-only guards and a depth grid beyond all constants";
- its well-definedness: VIK report ll. 205–207, "The least good depth is upward closed, and at depth
  ≥ C every cell lies in one guard. So (S-N2) is well defined and depends only on f̄", and l. 207,
  "75 of 75 pairs (f, η-refinement) give ~ps-equal canonical forms, at depths 0 to 5"; VIK record
  7238822093 §1, "(S-N2) is well defined, since it depends only on the function";
- the synthesis's supplied bullet, 7240184179 §4, l. 81: "the depth-grid form for strict
  comprehension".

**Choices made here, where the sources leave them open.**
- *"Uniform depth".* Every `N`-coordinate is split at the same depth `d`, and the finite structure,
  units, sums and products, is expanded in full at every depth: a cell is built from closed values
  of the finite parts and the `N`-cells of depth `d`. This is how IK's separation expands "every
  non-N variable" (IK report l. 186) and what VIK's "at depth ≥ C every cell lies in one guard"
  needs (VIK report l. 206). At a finite type every depth gives TS's full ground split.
- *Variables.* The cells' variables are numbered apart by position, all of sort `N`. So two grid
  forms at one depth differ only in their outputs, and the term lemma makes the canonical form
  unique on the nose, not only up to `~ps` (the target `canonicalGridFormWellDefined`).
- *"The function"* is the arrow's closed-point relation `R_f` (`ArrowRel`), DT's `R_f`; a depth is
  good when a grid form has the same relation. For an arrow of `M_c^N` this is IK's `f̄`.
- *"Least"* is a clause of the predicate (no smaller depth is good), not a choice function, so the
  canonical form is defined without `Classical.choice`.

**What is not claimed.** That a good depth exists, that good depths are upward closed, or that the
canonical form depends only on the function: these are the target `canonicalGridFormWellDefined`
(`CaseTyped.Naturals.Targets`). Nor strict comprehension itself (IK's K4.3), which rests on TS's
Theorem 4, a base follow-up not yet stated (plan §3). The grid is defined at the types of
`natSignature` only, IK's objects of `M_c^N`.

**Choice.** No declaration here uses `Classical.choice`.

**Ledger** (plan §4). Scope: naturals. Supplied here: S3.grid (`nWidth`, `gridCells`, `gridCtx`,
`gridGuards`, `gridForm`, `GridOutputs`, `GoodDepth`, `IsCanonicalGridForm`; IK report l. 377,
l. 317, l. 381; VIK report ll. 205–207). Generated here: nothing.

**Imports.** `CaseTyped.Naturals.Sorts`, for N and its numerals; `CaseTyped.Constellations`, for
locations, site rays and the relation `ArrowRel`, and through it the guard families of
`CaseTyped.Patterns`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-- **The number of `N`-coordinates of a type** (ledger S3.grid): the variables that a cell of its
depth grid uses, the larger summand's for a sum. -/
def nWidth : CaseSort natSignature.Base → Nat
  | .one => 0
  | .base _ => 1
  | .sum a b => max (nWidth a) (nWidth b)
  | .prod a b => nWidth a + nWidth b

/-- **The cells of the depth-`d` grid of `τ`**, their variables numbered from `k` (ledger S3.grid;
IK report l. 377, "the cells of the least uniform depth"; l. 174, `split_d`): at `N`, the numerals
below `d` and the tail `s^d(y)`, `y` the variable `k`; at `1`, `⋆`; at a sum, the cells of each
summand under its injection; at a product, the pairs of cells, the second factor's variables
numbered after the first's. Each cell is a linear pattern; the cells of one grid are pairwise
apart and cover the type's values. -/
def gridCells (d : Nat) : Nat → CaseSort natSignature.Base → List (Term signature)
  | _, .one => [unitTerm]
  | k, .base _ => (List.range d).map numeral ++ [succIter d (.var k)]
  | k, .sum a b => (gridCells d k a).map inlTerm ++ (gridCells d k b).map inrTerm
  | k, .prod a b =>
      (gridCells d k a).flatMap fun P => (gridCells d (k + nWidth a) b).map (pairTerm P)

/-- **The sort context of every grid cell** (ledger S3.grid): every variable has sort `N`, the only
variables of a cell being its `N`-tails. -/
def gridCtx : SortCtx natSignature := fun _ => some sortNat

/-- **The depth-`d` grid of `τ` as a guard family** (ledger S3.grid), each cell under `gridCtx`. -/
def gridGuards (d : Nat) (τ : CaseSort natSignature.Base) : GuardFamily natSignature :=
  (gridCells d 0 τ).map fun P => (gridCtx, P)

/-- **The grid form from `i` to `o` at depth `d`** (ledger S3.grid; IK report l. 377): one star
`[+i(P), −o(t)]` for each cell `P` of the depth-`d` grid of `A`, paired with its output `t` from
`outs`, in the grid's order. -/
def gridForm (i o : StableSite) (d : Nat) (A : CaseSort natSignature.Base)
    (outs : List (Term signature)) : RawConstellation signature :=
  RawConstellation.ofList ((List.zip (gridCells d 0 A) outs).map fun c =>
    listStar [LocalisedStellar.siteRay true i c.1, LocalisedStellar.siteRay false o c.2])

/-- **The outputs of a grid form are given by terms** (ledger S3.grid; IK report l. 377, "on which
the function is given by terms"): one output per cell, each in `T_B` under `gridCtx`, with no
variable outside its cell's. -/
def GridOutputs (d : Nat) (A B : CaseSort natSignature.Base) (outs : List (Term signature)) :
    Prop :=
  outs.length = (gridCells d 0 A).length ∧ ∀ c ∈ List.zip (gridCells d 0 A) outs,
    InT natSignature gridCtx B c.2 ∧ ∀ x, c.2.HasVar x → c.1.HasVar x

/-- **The depth `d` is good for `f`** at `{i : A, o : B}` (ledger S3.grid; IK report l. 377; VIK
report l. 206, "the least good depth"): some grid form at depth `d`, with outputs given by terms,
has the closed-point relation of `f`. -/
def GoodDepth (L : Location natSignature) (i o : StableSite) (A B : CaseSort natSignature.Base)
    (d : Nat) (f : RawConstellation signature) : Prop :=
  ∃ outs, GridOutputs d A B outs ∧ ∀ x y,
    ArrowRel natSignature L i o (gridForm i o d A outs) x y ↔ ArrowRel natSignature L i o f x y

/-- **`Φ` is the canonical depth-grid presentation of `f`**, (S-N2) (supplied; ledger S3.grid; IK
report l. 377, "the canonical depth-grid presentation, made of the cells of the least uniform depth
on which the function is given by terms"): `Φ` is a grid form at a good depth `d` for `f`, and no
smaller depth is good. -/
def IsCanonicalGridForm (L : Location natSignature) (i o : StableSite)
    (A B : CaseSort natSignature.Base) (f Φ : RawConstellation signature) : Prop :=
  ∃ d outs, Φ = gridForm i o d A outs ∧ GridOutputs d A B outs ∧
    (∀ x y, ArrowRel natSignature L i o Φ x y ↔ ArrowRel natSignature L i o f x y) ∧
    ∀ d' < d, ¬ GoodDepth L i o A B d' f

end TranscendentalSyntax.MLL.CaseTyped.Naturals
