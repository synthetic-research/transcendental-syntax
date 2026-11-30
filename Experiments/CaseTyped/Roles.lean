import Experiments.CaseTyped.Targets

/-!
# R_c⁺: the negations by role, what they give without the symmetry of `P_sh`

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. The review of #474 (issuecomment-7288615250, its P1 gate
requirement) asked that the role swaps of the transported sequent convention be explicit targets;
`CaseTyped.Targets` states them. This module proves what they need that holds by the definitions
alone, with no symmetry of `P_sh`, so that what stays open is exactly the role swaps proper.

**What it proves.**
- `polarGalois_holds`: the negations by role, `testsOf` and `membersOf`, form a Galois connection
  between the members' and the tests' universes, each into its own codomain, with idempotent
  closures (`polarGalois`). It is a fact about any relation between two universes: no symmetry.
- `parC_iff`: `parC`'s second closure changes nothing once the unions of the operands' tests are
  tests at the union location, which is how R00's local par reads: the members orthogonal to every
  union of a test of each operand. The roles are kept: the inner `membersOf` takes tests.
- `formulaLocation_dual`: a formula and its dual have one location, the location of
  `interpDualC`.
- `testsC_negAtom_iff`: the tests of a negative case-typed literal are the co-points of its type, by
  the definitions: the third clause of `b18TestFamilies`.
- `arrowSequentTests_of_b18TestFamilies`: the sequent-test characterisation follows from B18's
  families, by the definition of `placedTestsC`.

**What stays a target.** `pshSymm`, the first two clauses of `b18TestFamilies` (the role swaps
proper), `interpDualC`, `testsDualC`, and so `arrowSequentTests`.

**Choices made here.** None: these are proofs about the definitions of `CaseTyped.Behaviours` and
`CaseTyped.Shadows`, unchanged.

**Ledger** (plan §4). Scope: base. Generated here: `polarGalois_holds` and `testsC_negAtom_iff`
(G0.roles). Support: `parC_iff`, `formulaLocation_dual`, `literalLocation_eq`,
`formulaLocation_literal` and `arrowSequentTests_of_b18TestFamilies`. Supplied here: nothing. No
proof uses the axiom of choice.

**Imports.** `CaseTyped.Targets`, for the statements; through it the regime's definitions.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## The Galois connection by role -/

/-- **The negations by role form a Galois connection, with their own codomains** (generated; ledger
G0.roles, given S0.interface and S0.psh): `polarGalois`, for any relation between the two
universes, so with no symmetry of `P_sh`. -/
theorem polarGalois_holds : polarGalois := by
  intro S L
  refine ⟨fun _ _ h => h.1, fun _ _ h => h.1, fun A B hA hB => ⟨?_, ?_⟩, fun A hA T => ⟨?_, ?_⟩,
    fun B hB M => ⟨?_, ?_⟩⟩
  · intro h T hT
    exact ⟨hB T hT, fun M hM => (h M hM).2 T hT⟩
  · intro h M hM
    exact ⟨hA M hM, fun T hT => (h T hT).2 M hM⟩
  · intro h
    exact ⟨h.1, fun M hM => h.2 M ⟨hA M hM, fun T' hT' => hT'.2 M hM⟩⟩
  · intro h
    exact ⟨h.1, fun M hM => hM.2 T h⟩
  · intro h
    exact ⟨h.1, fun T hT => h.2 T ⟨hB T hT, fun M' hM' => hM'.2 T hT⟩⟩
  · intro h
    exact ⟨h.1, fun T hT => hT.2 M h⟩

/-- **`parC`'s second closure changes nothing** (support; ledger S0.sequent): once every union of a
test of `A` at `L₁` with a test of `B` at `L₂` is a test at `L₁ ∪ L₂`, as for the operands of a
formula, whose sites are apart, `parC L₁ L₂ A B` is the set of members orthogonal to every such
union: R00's local par, with the roles kept (`polarGalois_holds`, its last clause). -/
theorem parC_iff {L₁ L₂ : Location S} {A B : PreBehaviour signature}
    (h : ∀ T₁ T₂, testsOf L₁ A T₁ → testsOf L₂ B T₂ →
      TestUniverse (L₁.union L₂) (T₁.disjointUnion T₂))
    (M : RawConstellation signature) :
    parC L₁ L₂ A B M ↔ membersOf (L₁.union L₂) ((testsOf L₁ A).pretensor (testsOf L₂ B)) M :=
  (polarGalois_holds S (L₁.union L₂)).2.2.2.2 _
    (by rintro _ ⟨T₁, T₂, h₁, h₂, rfl⟩; exact h T₁ T₂ h₁ h₂) M

/-! ## Locations -/

/-- **A formula and its dual have one location** (support; ledger S0.sequent), as their sites
(R00's `formulaSites_dual`). -/
theorem formulaLocation_dual (κ : Nat → Option (CaseSort S.Base)) :
    ∀ (C : Formula) (w : SequentVertex), formulaLocation κ C.dual w = formulaLocation κ C w
  | .atom _, _ => rfl
  | .negAtom _, _ => rfl
  | .tensor a b, w => by
      show (formulaLocation κ a.dual (child w .left)).union
          (formulaLocation κ b.dual (child w .right)) = _
      rw [formulaLocation_dual κ a, formulaLocation_dual κ b]
      rfl
  | .par a b, w => by
      show (formulaLocation κ a.dual (child w .left)).union
          (formulaLocation κ b.dual (child w .right)) = _
      rw [formulaLocation_dual κ a, formulaLocation_dual κ b]
      rfl

/-- **The location of a case-typed literal is its type's** (support; ledger S0.sequent):
`literalLocation κ i ℓ = {ℓ : τ}` when `κ i = some τ`. -/
theorem literalLocation_eq {κ : Nat → Option (CaseSort S.Base)} {i : Nat} {τ : CaseSort S.Base}
    (hκ : κ i = some τ) (ℓ : StableSite) : literalLocation κ i ℓ = Location.single ℓ τ := by
  unfold literalLocation Location.single
  rw [hκ]

/-- **The location of a case-typed literal formula is its type's** (support; ledger S0.sequent):
`formulaLocation κ (.negAtom i) w = {w : τ}` when `κ i = some τ`, and so for `.atom i`. -/
theorem formulaLocation_literal {κ : Nat → Option (CaseSort S.Base)} {i : Nat}
    {τ : CaseSort S.Base} (hκ : κ i = some τ) (w : SequentVertex) :
    formulaLocation κ (.atom i) w = Location.single (.address w) τ ∧
      formulaLocation κ (.negAtom i) w = Location.single (.address w) τ := by
  constructor <;>
  · show (⟨addressSite w, fun ℓ => if ℓ = .address w then κ i else none⟩ : Location S) = _
    unfold Location.single
    rw [hκ]
    rfl

/-! ## B18's families, what the definitions give -/

/-- **The tests of a negative case-typed literal are the co-points of its type** (generated; ledger
G0.roles, given S0.sequent and S0.pres): the third clause of `b18TestFamilies`, by the definitions,
with no symmetry of `P_sh`. -/
theorem testsC_negAtom_iff {κ : Nat → Option (CaseSort S.Base)} {i : Nat} {τ : CaseSort S.Base}
    (hκ : κ i = some τ) (w : SequentVertex) (T : RawConstellation signature) :
    testsC κ (.negAtom i) w T ↔ coPoints τ (.address w) T := by
  have hI : interpC κ (.negAtom i) w = caseType τ (.address w) := by
    show negLiteral κ i (.address w) = _
    unfold negLiteral
    rw [hκ]
  show testsOf (formulaLocation κ (.negAtom i) w) (interpC κ (.negAtom i) w) T ↔ _
  rw [(formulaLocation_literal hκ w).2, hI]
  rfl

/-- **The sequent-test characterisation follows from B18's families** (support; ledger G0.roles):
`placedTestsC` is the pre-tensor of its formulas' tests, ending with `∅`. -/
theorem arrowSequentTests_of_b18TestFamilies (h : b18TestFamilies) : arrowSequentTests := by
  intro S κ a b A B hS ha hb T
  have hA := (h S κ a A (0, []) hS ha).2.1
  have hB := (h S κ b B (1, []) hS hb).2.2
  constructor
  · rintro ⟨P, R, hP, ⟨Q, E, hQ, hE, rfl⟩, rfl⟩
    refine ⟨P, Q, (hA P).mp hP, (hB Q).mp hQ, ?_⟩
    rw [hE]
  · rintro ⟨P, Q, hP, hQ, rfl⟩
    exact ⟨P, Q.disjointUnion (emptyConstellation signature), (hA P).mpr hP,
      ⟨Q, _, (hB Q).mpr hQ, rfl, rfl⟩, rfl⟩

end TranscendentalSyntax.MLL.CaseTyped
