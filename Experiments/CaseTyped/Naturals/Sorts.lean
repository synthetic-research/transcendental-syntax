import Experiments.CaseTyped.Patterns

/-!
# R_c⁺ with N: the sort N, and lists over 2, as instances of the sort signature (S3.N)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module opens the naturals extension E-N, P3 of the R_c⁺
Lean plan (issuecomment-7284732686, §1.3, the row E-N: "(S-N1) the sort N with z and s, an instance
of the sort signature … lists over 2"), statement first: its supplied sorts, as `SortSignature`s,
with the terms the other naturals modules use. The extension is a separate scope (`naturals`,
`Experiments/CaseTyped/Naturals/`): it imports the base, and no base module imports it.

**What it defines.**
- *The sort N* (S-N1; IK's (S-N1), IF's (S-N)): `natSignature`, one base sort `N`
  (`NatBase.nat`, written `sortNat`) with the constructors `z : N` and `s : N → N` (`NatCtor`).
  Its types are IK's, `τ ::= 1 | N | τ + τ | τ × τ` (`CaseSort natSignature.Base`), the objects
  of `M_c^N`.
- *Its terms*: `zeroTerm` (`z`, encoded `h_z(l)`), `succTerm` (`s(t)`, encoded `h_s(t)`), the
  iterates `succIter n t = sⁿ(t)` and the numerals `numeral n = sⁿ(z)`, the closed values of `N`
  (IF report l. 15: "⟦sⁿ(z)⟧ = {n}, and ⟦sⁿ(y)⟧ = ↑n").
- *Lists over 2* (IF's `L2 = μX. 1 + 2 × X`, IF report l. 14, §1.7): `listTwoSignature`, one base
  sort `L2` (`ListBase.list`, written `sortList`) with `nil : L2` and `cons : 2 × L2 → L2`
  (`ListCtor`), and its terms `nilTerm` and `consTerm`. `sortTwo` is the generated type
  `2 = 1 + 1` over either signature.

**What it proves** (support, the well-formedness of the supplied signatures): each signature has
finitely many constructors (`finiteCtors_nat`, `finiteCtors_listTwo`) and inhabited base sorts
(`basesInhabited_nat`, `basesInhabited_listTwo`). These are the hypotheses under which the base
states its results for every signature (`exactness`, `b18TestFamilies`, `arrowSequentTests`), and
the reason Z2 is automatic here (IK report l. 120: "Z2 is automatic, since every type of M_c^N is
inhabited"; IF report l. 13).

**Source contract.** The P3 reports and records, read-only in the Gate 0 notes
(reports/IK-final-report.md, reports/IF-final-report.md, reports/VIK-final-report.md,
reports/VIF-final-report.md; evidence branch `research/c3-judgment-evidence` at 934b2761), and the
records 7238107856 (IK), 7238822093 (VIK), 7238256438 (IF), 7238905935 (VIF) and 7238924693 (the
P3 synthesis):
- N: IK report l. 24, "(S-N1). N is a base sort inside nested sorts, with H's constants 0 and s and
  N-sorted variables. 0 and s may occur only at N positions", and l. 25, the types; IF report l. 13,
  "(S-N). The sort N with fresh constructors z (nullary) and s (unary), N-sorted variables and
  sorted constructors … the same item as IK's (S-N1)"; supplied in IK report l. 480 and IF report l.
  468;
- lists over 2: IF report l. 14, "the list sort L2 = μX. 1 + 2 × X with nil and cons", ll.
  329–330 (its terms, "spines cons(t₁, …, cons(t_k, e)), with t_i ∈ T_2 (sharing allowed) and e =
  nil or w : L2"), and l. 436 and l. 468, where it is supplied, in the same row as N; IF record
  7238256438 §3: "the sorts N and L2, their constructors and variables";
- the synthesis's supplied bullet, P1–P4 synthesis 7240184179 §4, l. 81: "P3: the sort N with z
  and s".

**Choices made here, where the sources leave them open.**
- *One signature per supplied sort.* `natSignature` carries N alone, so that its types are exactly
  IK's objects of `M_c^N` (IK report l. 25); lists over 2 get their own `listTwoSignature`, since
  only IF's §1.7 uses them and no source combines them with N.
- *The codes.* The sources fix no symbol. `z` and `s` take the codes `0` and `1`, so the symbols
  `14` and `16` (`baseSymbol`); `nil` and `cons` take `2` and `3`, so `18` and `20`, apart from N's,
  so that the two extensions' terms never coincide.
- *Sorted constructors.* IK and IF keep `z` and `s` at N positions (IK report l. 24). The base keeps
  only the generated constructors out of R00 positions (`NoGenCtor`; plan §1.4; VH's A3, whose
  refinement has a base constant at an R00 site), so in Lean `z` and `s` may occur in pads and in
  R00 payloads, as any plain symbol may. Pads never enter a verdict (plan §1.2, A2), so no P3
  verdict turns on it; the conservativity targets are stated on the base's typing
  (`CaseTyped.Naturals.Targets`).
- *L2's ledger item.* The synthesis's §4 has no bullet of its own for lists; IF supplies them in N's
  row (IF report l. 468; IF record §3), so they are S3.N here.

**What is not claimed.** That interaction generates the sorts or their constructors: they are
supplied (IK report l. 480; IF report l. 468). Nothing about verdicts: these are signatures and
terms.

**Choice.** No declaration here uses `Classical.choice`.

**Ledger** (plan §4). Scope: naturals. Supplied here: S3.N (`NatBase`, `NatCtor`, `NatCtor.code`,
`natSignature`, `sortNat`, `zeroTerm`, `succTerm`, `succIter`, `numeral`, `ListBase`, `ListCtor`,
`ListCtor.code`, `listTwoSignature`, `sortList`, `nilTerm`, `consTerm`; IK report ll. 24–25, IF
report ll. 13–15, 329–330), and `sortTwo` (S3.N, as a sort of both signatures). Support, proved:
`finiteCtors_nat`, `basesInhabited_nat`, `finiteCtors_listTwo` and `basesInhabited_listTwo` (S3.N).
Generated here: nothing.

**Imports.** `CaseTyped.Patterns`, for `FiniteCtors`, and through it `CaseTyped.Sorts`: the sort
signature, the encoding (`baseTerm`), the term languages (`InTWith`, `IsValue`) and
`BasesInhabited`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The sort N (S-N1) -/

/-- **The base sort of the naturals extension**, `N` (S-N1; ledger S3.N; IK report l. 24; IF report
l. 13). -/
inductive NatBase where
  /-- `N`. -/
  | nat
  deriving DecidableEq

/-- **N's constructors**, `z` and `s` (S-N1; ledger S3.N; IK report l. 24, "H's constants 0 and s";
IF report l. 13, "fresh constructors z (nullary) and s (unary)"). -/
inductive NatCtor where
  /-- `z`, written `0` by IK. -/
  | zero
  /-- `s`. -/
  | succ
  deriving DecidableEq

/-- (ledger S3.N) The codes of N's constructors: `z ↦ 0` and `s ↦ 1`, so the symbols `14` and `16`
(`baseSymbol`). A choice: the sources fix no symbol. -/
def NatCtor.code : NatCtor → Nat
  | .zero => 0
  | .succ => 1

/-- **The sort signature of the naturals extension** (S-N1, "an instance of the sort signature";
ledger S3.N; IK report ll. 24–25; IF report l. 13): one base sort `N`, with `z : N` and
`s : N → N`. Its sorts `CaseSort natSignature.Base` are IK's types `τ ::= 1 | N | τ + τ | τ × τ`,
the objects of `M_c^N` (IK report l. 25). -/
def natSignature : SortSignature where
  Base := NatBase
  Ctor := NatCtor
  result := fun _ => .nat
  args
    | .zero => []
    | .succ => [.base .nat]
  code := NatCtor.code
  code_injective := by
    intro c c' h
    cases c <;> cases c' <;> first | rfl | exact absurd h (by decide)

/-- **The sort `N`** (ledger S3.N). -/
def sortNat : CaseSort natSignature.Base := .base .nat

/-- **The generated type `2 = 1 + 1`** (ledger S3.N; TFa brief l. 89), over any base sorts: IF's
`2 × N` and the alphabet of `L2`. -/
def sortTwo {B : Type} : CaseSort B := .sum .one .one

/-- **`z`**, encoded `h_z(l)` (B2′; ledger S3.N). -/
def zeroTerm : Term signature := baseTerm natSignature .zero Fin.elim0

/-- **`s(t)`**, encoded `h_s(t)` (B2′; ledger S3.N). -/
def succTerm (t : Term signature) : Term signature := baseTerm natSignature .succ fun _ => t

/-- **`sⁿ(t)`** (ledger S3.N): `n` successors over `t`; `sⁿ(y)`, with `y` a variable of sort `N`,
is the partial point whose instances are the numbers from `n` on (IF report l. 15: "⟦sⁿ(y)⟧ = ↑n").
-/
def succIter : Nat → Term signature → Term signature
  | 0, t => t
  | n + 1, t => succTerm (succIter n t)

/-- **The numeral `sⁿ(z)`** (ledger S3.N; IF report l. 15: "⟦sⁿ(z)⟧ = {n}"): the closed value `n`
of `N`. -/
def numeral (n : Nat) : Term signature := succIter n zeroTerm

/-! ## Lists over 2 (IF's L2) -/

/-- **The base sort of lists over 2**, `L2 = μX. 1 + 2 × X` (ledger S3.N; IF report l. 14). -/
inductive ListBase where
  /-- `L2`. -/
  | list
  deriving DecidableEq

/-- **L2's constructors**, `nil` and `cons` (ledger S3.N; IF report l. 14). -/
inductive ListCtor where
  /-- `nil : L2`. -/
  | nil
  /-- `cons : 2 × L2 → L2`. -/
  | cons
  deriving DecidableEq

/-- (ledger S3.N) The codes of L2's constructors: `nil ↦ 2` and `cons ↦ 3`, so the symbols `18` and
`20`, apart from N's. A choice: the sources fix no symbol. -/
def ListCtor.code : ListCtor → Nat
  | .nil => 2
  | .cons => 3

/-- **The sort signature of lists over 2** (ledger S3.N; IF report l. 14, §1.7, ll. 329–330): one
base sort `L2`, with `nil : L2` and `cons : 2 × L2 → L2`, `2 = 1 + 1`. Its terms are IF's spines
`cons(t₁, …, cons(t_k, e))`, `t_i ∈ T_2`, `e` either `nil` or a variable of sort `L2`. -/
def listTwoSignature : SortSignature where
  Base := ListBase
  Ctor := ListCtor
  result := fun _ => .list
  args
    | .nil => []
    | .cons => [.sum .one .one, .base .list]
  code := ListCtor.code
  code_injective := by
    intro c c' h
    cases c <;> cases c' <;> first | rfl | exact absurd h (by decide)

/-- **The sort `L2`** (ledger S3.N). -/
def sortList : CaseSort listTwoSignature.Base := .base .list

/-- **`nil`**, encoded `h_nil(l)` (B2′; ledger S3.N). -/
def nilTerm : Term signature := baseTerm listTwoSignature .nil Fin.elim0

/-- **`cons(a, l)`**, encoded `h_cons(a·l)` (B2′; ledger S3.N): the head `a`, of sort `2`, and the
tail `l`, of sort `L2`. -/
def consTerm (a l : Term signature) : Term signature :=
  baseTerm listTwoSignature .cons fun i => if i.val = 0 then a else l

/-! ## The supplied signatures are well formed -/

/-- **N's signature has finitely many constructors** (support; ledger S3.N): the hypothesis
`FiniteCtors` of IF's exactness theorem (`exactness`), which the base states for every signature. -/
theorem finiteCtors_nat : FiniteCtors natSignature :=
  ⟨[NatCtor.zero, NatCtor.succ], fun
    | .zero => .head _
    | .succ => .tail _ (.head _)⟩

/-- **N is inhabited** (support; ledger S3.N; IK report l. 120, "Z2 is automatic, since every type
of M_c^N is inhabited"; IF report l. 13): `z` is a closed value of `N`. So every type of `M_c^N` is
inhabited (`sortInhabited_of_bases`), the hypothesis `BasesInhabited` of the base's results for
every signature. -/
theorem basesInhabited_nat : BasesInhabited natSignature
  | .nat => ⟨zeroTerm, InTWith.base (S := natSignature) (c := NatCtor.zero) fun i => i.elim0⟩

/-- **L2's signature has finitely many constructors** (support; ledger S3.N). -/
theorem finiteCtors_listTwo : FiniteCtors listTwoSignature :=
  ⟨[ListCtor.nil, ListCtor.cons], fun
    | .nil => .head _
    | .cons => .tail _ (.head _)⟩

/-- **L2 is inhabited** (support; ledger S3.N; IF report l. 118: Lemma A holds "at L2"): `nil` is a
closed value of `L2`. -/
theorem basesInhabited_listTwo : BasesInhabited listTwoSignature
  | .list => ⟨nilTerm, InTWith.base (S := listTwoSignature) (c := ListCtor.nil) fun i => i.elim0⟩

end TranscendentalSyntax.MLL.CaseTyped.Naturals
