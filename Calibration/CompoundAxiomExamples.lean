import TranscendentalSyntax.ProofStructureCutElimination

/-!
# A structure translating a proof with a compound axiom

ES2022's axiom rule `⊢ A, A⊥` (Figures 21b and 24) is for any formula `A`, while the library's
typing (`ProofStructure.WellTyped`) asks for atomic axioms, a reading of the translated proofs
as η-expanded. This calibration shows what that reading avoids (#250).

`compoundAxiom` has the axioms `(0, 1)`, `(2, 3)`, `(5, 6)`, `(8, 9)` and `(10, 11)`, the tensors
`4 = 1 ⊗ 3`, `7 = 4 ⊗ 6` and `12 = 9 ⊗ 11`, the par `13 = 8 ⅋ 10`, and the cut `(7, 13)`. By
hand, it is the translation (Figure 24) of this MLL proof of `⊢ X⊥, Y⊥, Z⊥, (X ⊗ Y) ⊗ Z`, with
each formula's position in brackets:
- from the axioms `⊢ X⊥ [0], X [1]` and `⊢ Y⊥ [2], Y [3]`, a tensor gives
  `⊢ X⊥, Y⊥, X ⊗ Y [4]`, and with the axiom `⊢ Z⊥ [5], Z [6]` another gives
  `⊢ X⊥, Y⊥, Z⊥, (X ⊗ Y) ⊗ Z [7]`;
- from the axiom `⊢ X⊥ ⅋ Y⊥ [8], X ⊗ Y [9]`, on a compound formula, and the axiom
  `⊢ Z⊥ [10], Z [11]`, a tensor gives `⊢ X⊥ ⅋ Y⊥, Z⊥, (X ⊗ Y) ⊗ Z [12]`, and a par gives
  `⊢ (X⊥ ⅋ Y⊥) ⅋ Z⊥ [13], (X ⊗ Y) ⊗ Z`;
- a cut on `[7]` and `[13]` gives `⊢ X⊥ [0], Y⊥ [2], Z⊥ [5], (X ⊗ Y) ⊗ Z [12]`.

The library does not formalise Figure 24's translation, so that correspondence is not checked
here. What is checked is about the structure and its labelling:
- It is well formed and correct for MLL (`compoundAxiom_correctMLL`).
- `compoundLabel`, the labelling of the proof above, meets every typing constraint, and the
  axiom `(8, 9)` joins compound formulas (`compoundLabel_typed`).
- No labelling makes it `WellTyped` (`compoundAxiom_not_wellTyped`): the cut and the par force
  position `8` to carry the dual of the tensor at `4`, so the axiom `(8, 9)` never joins atoms.
- Its content is constructed (`compoundAxiom_content`), but its only cut step, ⊗/⅋
  (`compoundAxiom_step_eq`), cuts the tensor conclusion `4` against the axiom conclusion `8`,
  which Def 4.1 forbids (`compoundStep_not_wellFormed`), and no step applies after it
  (`compoundStep_irreducible`). So no reduction reaches a cut-free structure
  (`compoundAxiom_no_cutFree`), and Thm 4.19 (`executionEntries_cutElimination`), which asks for
  a reduction to a cut-free structure, says nothing about it.

With `WellTyped`'s atomic axioms, every step keeps Def 4.1 (`CutStep.wellFormed`).
-/

namespace TranscendentalSyntax.MLL.CompoundAxiomExamples

open ProofStructure

/-- The structure of the MLL proof of `⊢ X⊥, Y⊥, Z⊥, (X ⊗ Y) ⊗ Z` in the module docstring,
whose axiom `(8, 9)` is on the compound pair `X⊥ ⅋ Y⊥, X ⊗ Y`; the correspondence is by hand. -/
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

/-- **No labelling makes it well typed.** The cut `(7, 13)` and the par `13 = 8 ⅋ 10` force
position `8` to carry the dual of the tensor at `4`, so the axiom `(8, 9)` never joins atoms. -/
theorem compoundAxiom_not_wellTyped (label : Fin 14 → Formula) :
    compoundAxiom.WellTyped label = false := by
  rcases h : compoundAxiom.WellTyped label
  · rfl
  · exfalso
    simp only [WellTyped, compoundAxiom, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨-, -, -, ⟨h8, -⟩, -⟩, h4, h7, -⟩, h13⟩, hcut⟩ := h
    rw [h13, h7, h4] at hcut
    simp only [Formula.dual, Formula.par.injEq] at hcut
    rw [hcut.1] at h8
    simp [Formula.IsAtomic] at h8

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

/-- **No reduction of this structure reaches a cut-free structure**, so Thm 4.19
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
