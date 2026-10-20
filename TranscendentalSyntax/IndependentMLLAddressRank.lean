import TranscendentalSyntax.IndependentMLLAddress

/-!
# Formula-size progress along MLL connective links (Track C2)

This file establishes a semantic progress invariant independent of
occurrence numbering: the principal formula of a correctly labelled
tensor/par link is strictly deeper than each of its premises.

This is the first ingredient in removing the explicit IndexRanked
condition from address termination. The finite parent-chain bound
has to be established separately; increasing depth is not itself a
finite fuel bound without a finite-live-carrier argument.

No stellar calculus or execution predicate is used.
-/

namespace TranscendentalSyntax.IndependentMLL

namespace Formula

/-- Maximum connective depth: intrinsic to formula syntax. -/
def height : Formula → Nat
  | .pos _ => 0
  | .neg _ => 0
  | .tensor a b => max a.height b.height + 1
  | .par a b => max a.height b.height + 1

theorem height_lt_tensor_left (a b : Formula) :
    a.height < (Formula.tensor a b).height := by
  simp only [height]
  exact Nat.lt_succ_of_le (Nat.le_max_left _ _)

theorem height_lt_tensor_right (a b : Formula) :
    b.height < (Formula.tensor a b).height := by
  simp only [height]
  exact Nat.lt_succ_of_le (Nat.le_max_right _ _)

theorem height_lt_par_left (a b : Formula) :
    a.height < (Formula.par a b).height := by
  simp only [height]
  exact Nat.lt_succ_of_le (Nat.le_max_left _ _)

theorem height_lt_par_right (a b : Formula) :
    b.height < (Formula.par a b).height := by
  simp only [height]
  exact Nat.lt_succ_of_le (Nat.le_max_right _ _)

end Formula

namespace ProofStructure

variable {n : Nat}

/-- A labelled tensor principal is deeper than its left premise. -/
theorem tensor_left_height_progress (p : ProofStructure n)
    (l : BinaryLink n)
    (h : p.label l.principal =
      .tensor (p.label l.left) (p.label l.right)) :
    (p.label l.left).height < (p.label l.principal).height := by
  rw [h]
  exact Formula.height_lt_tensor_left _ _

theorem tensor_right_height_progress (p : ProofStructure n)
    (l : BinaryLink n)
    (h : p.label l.principal =
      .tensor (p.label l.left) (p.label l.right)) :
    (p.label l.right).height < (p.label l.principal).height := by
  rw [h]
  exact Formula.height_lt_tensor_right _ _

theorem par_left_height_progress (p : ProofStructure n)
    (l : BinaryLink n)
    (h : p.label l.principal =
      .par (p.label l.left) (p.label l.right)) :
    (p.label l.left).height < (p.label l.principal).height := by
  rw [h]
  exact Formula.height_lt_par_left _ _

theorem par_right_height_progress (p : ProofStructure n)
    (l : BinaryLink n)
    (h : p.label l.principal =
      .par (p.label l.left) (p.label l.right)) :
    (p.label l.right).height < (p.label l.principal).height := by
  rw [h]
  exact Formula.height_lt_par_right _ _

end ProofStructure

namespace RankExamples

example :
    (Formula.pos 0).height <
      (Formula.tensor (.pos 0) (.par (.neg 1) (.pos 2))).height := by
  decide

example :
    (Formula.neg 1).height <
      (Formula.par (.neg 1) (.pos 2)).height := by
  decide

end RankExamples

end TranscendentalSyntax.IndependentMLL
