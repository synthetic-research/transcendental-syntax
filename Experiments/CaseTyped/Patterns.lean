import Experiments.CaseTyped.Sorts

/-!
# R_c⁺: guards, exhaustive families, realisable sets and linear complements

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module carries the pattern level of the plan's B4 and of
the records it cites (issuecomment-7284732686, §1.1 and §5): the guards of splits and consumers,
their families, the sets they realise, and the complements that IF's exactness theorem is about.
Definitions only.

**What it defines.**
- *Guard families* (`GuardFamily`): finite families of terms of one sort, each with its own sort
  context, as the guards of a split or the payloads of a set of consumers (TFa record 7230024791 §1,
  Lemma B: "a set G of one-ray consumers"; DT's candidates). `WellSortedFamily`: each in `T_τ`.
  `DisjointFamily`: pairwise non-unifiable, with R00's `Unifiable` (variables kept apart).
- *Covering*: `FamilyCovers G v`, `v ∈ ⟦G⟧`; `ExhaustiveFamily`: every closed value of `τ` is
  covered (H report l. 346: "exhaustively and disjointly over ground τ-values"; TFa brief ll. 27,
  83).
- *Realisable sets* (`Realisable`): `⟦G⟧` for a nonempty, well-sorted, disjoint guard family (IF
  record 7238256438, l. 11, and IF report l. 16: "⟦G⟧ for some finite such G"; the empty set is not
  realisable, VIF report l. 17 and VIF record 7238905935 §3, l. 89, so the family is nonempty).
- *Linear complements* (IF's exactness, condition (ii)): `ComplementEmptyOrRealisable`, the
  complement `V_τ ∖ ⟦t⟧` is empty or realisable; and condition (iii)'s notions, `varOccurrences`,
  `RepeatsInfiniteVar` and `FiniteSort`.

**Choices made here.**
- A guard family carries one sort context per guard: the guards of a split or of a set of
  consumers sit in different stars, whose variables are local (ES2022 Def 2.3).
- `Realisable` asks for a nonempty family, following VIF's correction (VIF report l. 17: "For
  ⟦t⟧ = V the complement is ∅, which is not realisable"; VIF record 7238905935, l. 89: "empty or
  realisable"), and the IF record's "non-empty finite and cofinite sets" at N (l. 11). With Z2 a
  nonempty well-sorted family covers some value. IF's text (report l. 16) would also admit `G = ∅`;
  this is a choice, which only the wording of IF's condition (ii) depends on.

**Source contract.** The regime's sources, on the evidence branch
`research/c3-judgment-evidence` at 934b2761, cited by the plan's labels (§0): TFa's brief, H's
brief and report, VH's report, and the executors `vh`, `tfsorts`, `gvh` and `rc`, with their
line numbers; the #58 records by comment id. Where the text and the scripts differ, the text
is followed, with the plan's choices (§§1.4–1.5).

**What is not claimed.** Anything about constellations or verdicts: these are sets of terms.
That realisable sets and complements behave as IF and VIF say is a target (`exactness`).

**Ledger** (plan §4). Scope: base. Supplied here: S0.pres's pattern notions (B4, guards and their
instance sets; TFa brief ll. 96, 103; IF record 7238256438 ll. 11, 72–75). Generated here: nothing;
IF's exactness theorem is a target (`exactness`, in `CaseTyped.Targets`).

**Imports.** `CaseTyped.Sorts`, for the term languages, values and instance sets.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable (S : SortSignature)

/-! ## Guard families -/

/-- **A guard family** (B4; ledger S0.pres): finitely many terms, each with the sort context of its
own star. -/
abbrev GuardFamily := List (SortCtx S × Term signature)

/-- **Every guard of the family is in `T_τ`** (B3, B4; ledger S0.pres). -/
def WellSortedFamily (τ : CaseSort S.Base) (G : GuardFamily S) : Prop :=
  ∀ g ∈ G, InT S g.1 τ g.2

/-- **Pairwise non-unifiable guards** (B10; ledger S0.H3c): no two guards of the family unify, with
their variables kept apart (H report l. 157; vh `splits`, ll. 260–262). -/
def DisjointFamily (G : GuardFamily S) : Prop :=
  G.Pairwise fun g g' => ¬ LocalisedStellar.Unifiable g.2 g'.2

/-- **`v ∈ ⟦G⟧`** (B4; ledger S0.pres): `v` is a closed instance of some guard of `G`. -/
def FamilyCovers (G : GuardFamily S) (v : Term signature) : Prop :=
  ∃ g ∈ G, InstanceSet S g.1 g.2 v

/-- **An exhaustive family** (B19; ledger S0.pres; H report l. 346; TFa brief ll. 27, 83): every
closed value of `τ` is an instance of some guard. -/
def ExhaustiveFamily (τ : CaseSort S.Base) (G : GuardFamily S) : Prop :=
  ∀ v, IsValue S τ v → FamilyCovers S G v

/-- **A realisable set of values of `τ`** (B4, IF record 7238256438 l. 11; ledger S0.pres):
`⟦G⟧` for a nonempty family of well-sorted, pairwise non-unifiable guards. -/
def Realisable (τ : CaseSort S.Base) (X : Term signature → Prop) : Prop :=
  ∃ G : GuardFamily S, G ≠ [] ∧ WellSortedFamily S τ G ∧ DisjointFamily S G ∧
    ∀ v, X v ↔ IsValue S τ v ∧ FamilyCovers S G v

/-! ## Complements and repeated variables (IF's exactness, (ii) and (iii)) -/

/-- **The complement of `⟦t⟧` in `V_τ` is empty or realisable** (IF's condition (ii), IF record
7238256438 l. 75; IF report l. 170, "empty or realisable", which VIF confirms, report l. 17;
ledger S0.pres). -/
def ComplementEmptyOrRealisable (Γ : SortCtx S) (τ : CaseSort S.Base) (t : Term signature) :
    Prop :=
  (∀ v, IsValue S τ v → InstanceSet S Γ t v) ∨
    Realisable S τ fun v => IsValue S τ v ∧ ¬ InstanceSet S Γ t v

/-- **A finite signature** (ledger S0.sorts): finitely many base constructors, a hypothesis of IF's
exactness theorem (IF report, §1.3: "a sort τ with a finite signature, every sort inhabited, and
Z2"). -/
def FiniteCtors : Prop := ∃ l : List S.Ctor, ∀ c, c ∈ l

/-- **A sort with finitely many values** (ledger S0.sorts). -/
def FiniteSort (τ : CaseSort S.Base) : Prop :=
  ∃ l : List (Term signature), ∀ v, IsValue S τ v → v ∈ l

/-- **The variable occurrences of a term** (ledger S0.pres), in order, repetitions kept. -/
def varOccurrences : Term signature → List Nat
  | .var x => [x]
  | .app _ args => (List.ofFn fun i => varOccurrences (args i)).flatten

/-- **`t` repeats a variable of an infinite sort** (IF's condition (iii), IF record 7238256438;
ledger S0.pres): some variable whose sort has infinitely many values occurs twice in `t`. -/
def RepeatsInfiniteVar (Γ : SortCtx S) (t : Term signature) : Prop :=
  ∃ x s, Γ x = some s ∧ ¬ FiniteSort S s ∧ 2 ≤ (varOccurrences t).count x

/-- **A linear term** (ledger S0.pres): no variable occurs twice (IK's Lemma L, IK report l. 288).
-/
def LinearTerm (t : Term signature) : Prop := (varOccurrences t).Nodup

end TranscendentalSyntax.MLL.CaseTyped
