import Experiments.CaseTyped.Shadows
import Experiments.LocalisedStellar.Interpretation

/-!
# R_c⁺: types, tests, sequents and `≃_c`

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module carries B16–B18, B20 and B23 of the plan
(issuecomment-7284732686, §1.1), and R00's sequent convention, transported (§2, "Re-instantiated":
`interp`, `tests`, `tensor`, the local `par`, `placedTests`, `placed` and `sequent`). Definitions,
and the symmetry and transitivity of `≃_c`; that a type's members are `T_τ`, the co-points and
"member iff exhaustive" are targets (`CaseTyped.Targets`), never definitions (decision of 30
November 2026, requirement 1).

**What it defines.**
- *Types* (B16): `caseType τ ℓ`, the members, by the pole, of the biorthogonal of the basis
  `Bas_τ` at the type's own location `{ℓ : τ}` (TFa brief l. 14; VH report ll. 203–210, repair 4: in
  the typed universe), and its tests `coPoints τ ℓ`. `pointsOf ℓ X`, the points of a set of terms.
- *`≃_c`* (B20): `EquivC L f g`, pass/fail under `P_sh` against every interface test at `L` (TFa
  brief l. 103; H report l. 7; plan §1.4, A8: a pair that fails typing or H3_c fails the test).
- *Sequents* (B18), R00's convention transported to an assignment `κ` of sorts to atom indices: a
  case type is a negative literal (values carry `−`, H report l. 152), so `negAtom i` with
  `κ i = some τ` is `⟦τ⟧` and `atom i` is its dual, the co-points as members; an atom with
  `κ i = none` keeps R00's generators (`LocalisedStellar.generators`), re-instantiated in R_c⁺'s
  universe (`posLiteral`, `negLiteral`). `tensorC`, `parC` (R00's local par, each operand negated at
  its own location), `interpC`, `testsC`, `placedTestsC`, `placedC` and `sequentC`, with R00's
  shapes and the negations by role (`testsOf`, `membersOf`). `arrowSequent κ a b` is `⊢ A^⊥, B` at
  the root placement, A and B the sorts of `a` and `b`, the home of the arrows of `M_c^gen` (B23),
  whose case-defined arrows are `CaseArrow κ a b`: R_c-admissible members, up to `≃_c`. `C_c`'s
  `⅋`-products are formulas `.par`, kept apart by the sequent's placement, which covers them.

**What it proves.** `≃_c` is symmetric and transitive (`EquivC.symm`, `EquivC.trans`), pointwise
from `↔`. Proved in `CaseTyped.CoPoints` (IC2) and moved here, beside `EquivC`, in the layering
follow-up after D4 (the review of #484): IC3–IC6 and the copy law use them too. Its reflexivity is
`Iff.rfl` at each test, stated by no lemma.

**Choices made here.**
- *Roles in the connectives*: a negation of members gives tests (`testsOf`) and a negation of tests
  gives members (`membersOf`), so R00's `neg` is replaced, level by level, by the one of the right
  role (plan §1.4, universes by role). The two have different codomains, since tests have no
  internal links, and three places swap roles: `posLiteral` takes `membersOf` of a type, whose
  members stand as tests; `negLiteral`'s R00 branch takes `membersOf` of `posLiteral`, likewise; and
  `parC` closes twice. That these give the intended behaviours is not assumed: it is the targets
  `b18TestFamilies`, `interpDualC` and `testsDualC`, on the symmetry `pshSymm`, and `parC`'s second
  closure is idempotent by the Galois connection (`parC_iff`), all in `CaseTyped.Targets` and
  `CaseTyped.Roles` (the review of #474, issuecomment-7288615250, its P1 gate requirement).
- *R00 atoms* keep R00's generators `[+ℓ(X)]` and `[+ℓ(i·Y)]` (R00's item 7), with R_c⁺'s pole: off
  case-typed sites, on the fragment common to R00 and R_c⁺, the payloads with no reserved
  constructor symbol (`NoGenCtor`), the pole is R00's (§1.2 (f), a target to come), so this is R00's
  basis there. Nothing is claimed from the numbering of the symbols alone: R00's universe admits
  plain payloads with any symbol.
- *The arrows' sequent* `⊢ A^⊥, B` places `A^⊥` at `(0, [])` and `B` at `(1, [])` (R00's root
  placement), so the input site is `address (0, [])` and the output site `address (1, [])`.

**Source contract.** The regime's sources, on the evidence branch
`research/c3-judgment-evidence` at 934b2761, cited by the plan's labels (§0): TFa's brief, H's
brief and report, VH's report, and the executors `vh`, `tfsorts`, `gvh` and `rc`, with their
line numbers; the #58 records by comment id. Where the text and the scripts differ, the text
is followed, with the plan's choices (§§1.4–1.5).

**What is not claimed.** That a type's members are its points, that the co-points are `∅`, `ε`
and the exhaustive splits, or that membership is exhaustiveness: these are the targets
`typeMembers`, `copoints` and `memberIffExhaustive`, never parts of the definitions. Nor that
`interp_dual` and `tests_dual` carry over, nor that the role swaps above give the intended families:
these are the targets `interpDualC`, `testsDualC`, `b18TestFamilies` and `arrowSequentTests` (plan
§2: "re-proved").

**Ledger** (plan §4). Scope: base. Supplied here: S0.pres (B16; TFa brief l. 14; VH report
ll. 203–210), S0.interface (B17, B20; TFa brief ll. 7, 97, 103), S0.sequent (B18, B23; TFa record
7230024791 §1; H report ll. 472–479; TFa brief ll. 28, 98–102; R00's `interp`, `tests`, `tensor`,
`par`, `placedTests`, `placed` and `sequent`). Support, proved: `EquivC.symm` and `EquivC.trans`
(S0.interface), with the rows they had in `CaseTyped.CoPoints`. Generated here: nothing.

**Imports.** `CaseTyped.Shadows`; `LocalisedStellar.Interpretation`, for R00's `generators`; through
them R00's syntax (`Formula`, `SequentVertex`, `Placement`, `rootPlacement`, `child`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Types (B16) and `≃_c` (B20) -/

/-- **The type `⟦τ⟧` at the site `ℓ`** (B16; ledger S0.pres): the members of `Bas_τ^⊥⊥` at the
type's own location `{ℓ : τ}`, in the typed universe, members defined by the pole (TFa brief l. 14;
VH report ll. 203–210, repair 4). That they are the points of `T_τ` is the target `typeMembers`. -/
def caseType (τ : CaseSort S.Base) (ℓ : StableSite) : PreBehaviour signature :=
  membersOf (Location.single ℓ τ) (testsOf (Location.single ℓ τ) (basisPoints S τ ℓ))

/-- **The co-points of `τ` at `ℓ`** (TFa brief ll. 26–28, G2′; ledger S0.pres): the interface tests
that every member of `⟦τ⟧` passes. Their classification is the target `copoints`. -/
def coPoints (τ : CaseSort S.Base) (ℓ : StableSite) : PreBehaviour signature :=
  testsOf (Location.single ℓ τ) (caseType τ ℓ)

/-- **The points of a set of terms** (B8; ledger S0.pres): `[−ℓ(x)]` for `x` in `X`, each with its
sort context. -/
def pointsOf (ℓ : StableSite) (X : SortCtx S → Term signature → Prop) : PreBehaviour signature :=
  fun Φ => ∃ Γ x, X Γ x ∧ Φ = point ℓ x

/-- **`f ≃_c g` at `L`** (B20; ledger S0.interface): the same verdict under `P_sh` against every
interface test at `L` (TFa brief l. 103; H report l. 7). -/
def EquivC (L : Location S) (f g : RawConstellation signature) : Prop :=
  ∀ T, TestUniverse L T → (PSh L f T ↔ PSh L g T)

/-- **`≃_c` is symmetric** (support; ledger S0.interface). Moved here from `CaseTyped.CoPoints` in
the layering follow-up after D4 (the review of #484), beside `EquivC`. -/
theorem EquivC.symm {S : SortSignature} {L : Location S} {f g : RawConstellation signature}
    (h : EquivC L f g) : EquivC L g f :=
  fun T hT => (h T hT).symm

/-- **`≃_c` is transitive** (support; ledger S0.interface). Moved here from `CaseTyped.CoPoints`,
with `EquivC.symm`. -/
theorem EquivC.trans {S : SortSignature} {L : Location S} {f g k : RawConstellation signature}
    (h : EquivC L f g) (h' : EquivC L g k) : EquivC L f k :=
  fun T hT => (h T hT).trans (h' T hT)

/-! ## Sequents (B18), R00's convention transported -/

section Sequents

variable (κ : Nat → Option (CaseSort S.Base))

/-- **The location of a literal** (ledger S0.sequent; B5, B18): its site, with the sort `κ i` or
none. -/
def literalLocation (i : Nat) (ℓ : StableSite) : Location S :=
  ⟨(· = ℓ), fun ℓ' => if ℓ' = ℓ then κ i else none⟩

/-- **The positive literal `Xᵢ` at `ℓ`** (B18; ledger S0.sequent): for a case-typed index, `τ^⊥`,
the members orthogonal to every member of `⟦τ⟧`, these standing as tests; for an R00 index, R00's
basis `{[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥`, re-instantiated. That the case-typed one is the set of co-points,
as members, is a role swap, the target `b18TestFamilies`, proved in `CaseTyped.Roles`. -/
def posLiteral (i : Nat) (ℓ : StableSite) : PreBehaviour signature :=
  match κ i with
  | some τ => membersOf (literalLocation κ i ℓ) (caseType τ ℓ)
  | none => membersOf (literalLocation κ i ℓ)
      (testsOf (literalLocation κ i ℓ) (LocalisedStellar.generators i ℓ))

/-- **The negative literal `Xᵢ^⊥` at `ℓ`** (B18; ledger S0.sequent): for a case-typed index, the
type `⟦τ⟧` (values carry `−`: H report l. 152); for an R00 index, the members orthogonal to R00's
basis, its members standing as tests. That this is R00's negation of the basis is a role swap,
`interpDualC` at the literal. -/
def negLiteral (i : Nat) (ℓ : StableSite) : PreBehaviour signature :=
  match κ i with
  | some τ => caseType τ ℓ
  | none => membersOf (literalLocation κ i ℓ) (posLiteral κ i ℓ)

/-- **The tensor** `(A ⊙ B)^⊥⊥` at `L₁ ∪ L₂` (B18; ledger S0.sequent; R00's `tensor`), with the
negations by role. -/
def tensorC (L₁ L₂ : Location S) (A B : PreBehaviour signature) : PreBehaviour signature :=
  membersOf (L₁.union L₂) (testsOf (L₁.union L₂) (A.pretensor B))

/-- **The local par** `(¬_{L₁}A ⊗ ¬_{L₂}B)^⊥` at `L₁ ∪ L₂` (B18; ledger S0.sequent; R00's `par`,
each operand negated at its own location), with the negations by role. Its second closure changes
nothing when the operands' tests unite into tests at `L₁ ∪ L₂` (`parC_iff`, in `CaseTyped.Roles`).
-/
def parC (L₁ L₂ : Location S) (A B : PreBehaviour signature) : PreBehaviour signature :=
  membersOf (L₁.union L₂) (testsOf (L₁.union L₂)
    (membersOf (L₁.union L₂) ((testsOf L₁ A).pretensor (testsOf L₂ B))))

/-- **The interpretation of a formula at an address** (B18; ledger S0.sequent; R00's `interp`). -/
def interpC : Formula → SequentVertex → PreBehaviour signature
  | .atom i, w => posLiteral κ i (.address w)
  | .negAtom i, w => negLiteral κ i (.address w)
  | .tensor a b, w => tensorC (formulaLocation κ a (child w .left))
      (formulaLocation κ b (child w .right)) (interpC a (child w .left))
      (interpC b (child w .right))
  | .par a b, w => parC (formulaLocation κ a (child w .left))
      (formulaLocation κ b (child w .right)) (interpC a (child w .left))
      (interpC b (child w .right))

/-- **The tests of a formula at an address** (B17, B18; ledger S0.sequent; R00's `tests`). -/
def testsC (C : Formula) (w : SequentVertex) : PreBehaviour signature :=
  testsOf (formulaLocation κ C w) (interpC κ C w)

/-- **The tests of a placement** (B18; ledger S0.sequent; R00's `placedTests`): the pre-tensor of
its formulas' tests, the sequent's tests "points ⊙ co-points" for an arrow (TFa record 7230024791
§1). -/
def placedTestsC : Placement → PreBehaviour signature
  | [] => fun Φ => Φ = emptyConstellation signature
  | (C, w) :: Θ => (testsC κ C w).pretensor (placedTestsC Θ)

/-- **The members of a placement** (B18; ledger S0.sequent; R00's `placed`): the members orthogonal
to its tests, at its location. -/
def placedC (Θ : Placement) : PreBehaviour signature :=
  membersOf (placedLocation κ Θ) (placedTestsC κ Θ)

/-- **The members of a sequent** `⊢ Γ` (B18; ledger S0.sequent; R00's `sequent`): at the root
placement. -/
def sequentC (Γ : List Formula) : PreBehaviour signature :=
  placedC κ (rootPlacement Γ 0)

/-- **The arrows' placement** `⊢ A^⊥, B` (B18, B23; ledger S0.sequent): `A^⊥` at `(0, [])` and `B`
at `(1, [])`, for the sorts `κ a` and `κ b`. -/
def arrowPlacement (a b : Nat) : Placement := rootPlacement [.atom a, .negAtom b] 0

/-- **The members of `⊢ A^⊥, B`** (B18, B23; ledger S0.sequent). -/
def arrowSequent (a b : Nat) : PreBehaviour signature := sequentC κ [.atom a, .negAtom b]

/-- **The location of `⊢ A^⊥, B`**, the interface location `{i : A, o : B}` (B5; ledger
S0.interface). -/
def arrowLocation (a b : Nat) : Location S := placedLocation κ (arrowPlacement a b)

/-- **A case-defined arrow `A → B` of `M_c^gen`** (B23; ledger S0.sequent): an R_c-admissible member
of `⊢ A^⊥, B`, taken up to `≃_c` at `arrowLocation` (TFa brief ll. 98–102: "single-leaf generated
types, with case-defined arrows up to ≃_c"). A reading choice: "case-defined" is R_c-admissibility
(B19) and "arrow" is membership; that the arrows are then the exhaustive ones is the target
`memberIffExhaustive`, and that their classes are the functions is DT's D4, a later target. -/
def CaseArrow (a b : Nat) (f : RawConstellation signature) : Prop :=
  RcAdmissible κ (arrowPlacement a b) f ∧ arrowSequent κ a b f

end Sequents

end TranscendentalSyntax.MLL.CaseTyped
