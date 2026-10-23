import TranscendentalSyntax.ProofStructureCutElimination

/-!
# A proof-net with a compound axiom

ES2022's axiom rule `⊢ A, A⊥` (Figures 21b and 24) is for any formula `A`, while the library's
typing (`ProofStructure.WellTyped`) asks for atomic axioms, a reading of the translated proofs
as η-expanded. This calibration shows what that reading avoids (#250).

`compoundAxiom` is the MLL proof of `⊢ X⊥, Y⊥, Z⊥, (X ⊗ Y) ⊗ Z` that cuts
`X⊥, Y⊥, Z⊥ ⊢ (X ⊗ Y) ⊗ Z` against `⊢ (X⊥ ⅋ Y⊥) ⅋ Z⊥, (X ⊗ Y) ⊗ Z`, whose axiom `(8, 9)` is on
the compound pair `X⊥ ⅋ Y⊥, X ⊗ Y`: the axioms `(0, 1)`, `(2, 3)`, `(5, 6)`, `(8, 9)` and
`(10, 11)`, the tensors `4 = 1 ⊗ 3`, `7 = 4 ⊗ 6` and `12 = 9 ⊗ 11`, the par `13 = 8 ⅋ 10`, and the
cut `(7, 13)`.
- It is well formed and correct for MLL (`compoundAxiom_correctMLL`).
- `compoundLabel` meets every typing constraint except that the axiom `(8, 9)` joins compound
  formulas (`compoundLabel_typed`), so the structure is not `WellTyped`
  (`compoundAxiom_not_wellTyped`).
- Its content is constructed (`compoundAxiom_content`), but its only cut step, ⊗/⅋
  (`compoundAxiom_step_eq`), cuts the tensor conclusion `4` against the axiom conclusion `8`,
  which Def 4.1 forbids (`compoundStep_not_wellFormed`), and no step applies after it
  (`compoundStep_irreducible`). So no reduction reaches a cut-free structure
  (`compoundAxiom_no_cutFree`), and Thm 4.19 (`executionEntries_cutElimination`) does not reach
  this proof-net.

With `WellTyped`'s atomic axioms, every step keeps Def 4.1 (`CutStep.wellFormed`).
-/

namespace TranscendentalSyntax.MLL.CompoundAxiomExamples

open ProofStructure

/-- An MLL proof of `⊢ X⊥, Y⊥, Z⊥, (X ⊗ Y) ⊗ Z` with a cut, whose axiom `(8, 9)` is on the
compound pair `X⊥ ⅋ Y⊥, X ⊗ Y`. -/
def compoundAxiom : ProofStructure 14 where
  live := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  axioms := [(0, 1), (2, 3), (5, 6), (8, 9), (10, 11)]
  tensors := [⟨4, 1, 3⟩, ⟨7, 4, 6⟩, ⟨12, 9, 11⟩]
  pars := [⟨13, 8, 10⟩]
  cuts := [(7, 13)]

/-- The labelling of the proof: `X`, `Y` and `Z` are the atoms `0`, `1` and `2`. -/
def compoundLabel (v : Fin 14) : Formula :=
  match v.val with
  | 0 => .negAtom 0 | 1 => .atom 0 | 2 => .negAtom 1 | 3 => .atom 1
  | 4 => .tensor (.atom 0) (.atom 1)
  | 5 => .negAtom 2 | 6 => .atom 2
  | 7 => .tensor (.tensor (.atom 0) (.atom 1)) (.atom 2)
  | 8 => .par (.negAtom 0) (.negAtom 1)
  | 9 => .tensor (.atom 0) (.atom 1)
  | 10 => .negAtom 2 | 11 => .atom 2
  | 12 => .tensor (.tensor (.atom 0) (.atom 1)) (.atom 2)
  | _ => .par (.par (.negAtom 0) (.negAtom 1)) (.negAtom 2)

theorem compoundAxiom_wellFormed : compoundAxiom.WellFormed = true := by decide

theorem compoundAxiom_tree_left : (compoundAxiom.switching [false]).tree = true := by
  decide +kernel

theorem compoundAxiom_tree_right : (compoundAxiom.switching [true]).tree = true := by
  decide +kernel

/-- **Correct for MLL**: both switching graphs are trees. -/
theorem compoundAxiom_correctMLL : compoundAxiom.CorrectMLL = true := by
  have hc : allChoices compoundAxiom.pars.length = [[false], [true]] := rfl
  simp only [CorrectMLL, hc, compoundAxiom_wellFormed, List.all_cons, List.all_nil,
    compoundAxiom_tree_left, compoundAxiom_tree_right, Bool.and_true]

/-- **A typing but for one axiom**: `compoundLabel` meets the axiom, tensor, par and cut
constraints, and only the axiom `(8, 9)` joins compound formulas. -/
theorem compoundLabel_typed :
    (∀ e ∈ compoundAxiom.axioms, compoundLabel e.2 = (compoundLabel e.1).dual) ∧
      (∀ l ∈ compoundAxiom.tensors,
        compoundLabel l.principal = .tensor (compoundLabel l.left) (compoundLabel l.right)) ∧
      (∀ l ∈ compoundAxiom.pars,
        compoundLabel l.principal = .par (compoundLabel l.left) (compoundLabel l.right)) ∧
      (∀ e ∈ compoundAxiom.cuts, compoundLabel e.2 = (compoundLabel e.1).dual) ∧
      (compoundLabel 8).IsAtomic = false := by
  decide

theorem compoundAxiom_not_wellTyped : compoundAxiom.WellTyped compoundLabel = false := by
  decide

/-- Its computational content is constructed. -/
theorem compoundAxiom_content : compoundAxiom.computationalContent?.isSome = true := by decide

/-- The ⊗/⅋ step on the cut `(7, 13)`. -/
def compoundStep : ProofStructure 14 := compoundAxiom.reduceTensorPar ⟨7, 4, 6⟩ ⟨13, 8, 10⟩

theorem compoundAxiom_step : CutStep compoundAxiom compoundStep :=
  .tensorPar _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- **The step leaves Def 4.1**: it cuts the tensor conclusion `4` against the axiom
conclusion `8`. -/
theorem compoundStep_not_wellFormed :
    compoundStep.WellFormed = false ∧ (4, 8) ∈ compoundStep.cuts ∧
      compoundStep.IsTensorConclusion 4 = true ∧ compoundStep.IsAtom 8 = true := by
  decide

/-- So no step applies after it. -/
theorem compoundStep_irreducible (q : ProofStructure 14) : ¬ CutStep compoundStep q := by
  intro h
  cases h with
  | axiomCut _ _ _ _ hWF _ _ _ _ => exact absurd hWF (by decide)
  | tensorPar _ _ hWF _ _ _ => exact absurd hWF (by decide)

/-- Every step from `compoundAxiom` is that ⊗/⅋ step. -/
theorem compoundAxiom_step_eq (q : ProofStructure 14) (h : CutStep compoundAxiom q) :
    q = compoundStep := by
  cases h with
  | axiomCut x u y v _ hLeft _ hCut _ =>
      exfalso
      have key : ∀ x u y : Fin 14, hasUndirectedEdge compoundAxiom.axioms x u = true →
          hasUndirectedEdge compoundAxiom.cuts x y = true → False := by decide
      exact key x u y hLeft hCut
  | tensorPar t s _ ht hs hCut =>
      have ht' : t = ⟨4, 1, 3⟩ ∨ t = ⟨7, 4, 6⟩ ∨ t = ⟨12, 9, 11⟩ := by
        simpa [compoundAxiom] using ht
      have hs' : s = ⟨13, 8, 10⟩ := by simpa [compoundAxiom] using hs
      subst hs'
      rcases ht' with rfl | rfl | rfl
      · exact absurd hCut (by decide)
      · rfl
      · exact absurd hCut (by decide)

/-- **No reduction of this MLL proof-net reaches a cut-free structure**, so Thm 4.19
(`executionEntries_cutElimination`) says nothing about it. -/
theorem compoundAxiom_no_cutFree (S : ProofStructure 14) (h : CutStep.Reduces compoundAxiom S) :
    S.cuts ≠ [] := by
  cases h with
  | refl => decide
  | head hs hr =>
      have := compoundAxiom_step_eq _ hs
      subst this
      cases hr with
      | refl => decide
      | head hs' _ => exact absurd hs' (compoundStep_irreducible _)

end TranscendentalSyntax.MLL.CompoundAxiomExamples
