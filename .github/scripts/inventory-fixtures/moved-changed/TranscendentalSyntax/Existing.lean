/-! A fixture for `test_inventory_fixtures.py`: a module that a declaration moves into. -/

namespace Fixture

theorem existing : 1 = 1 := rfl

/-- Its nested proof's auxiliary, of `1 < n + 2`, is the one that `movedFin` uses once it moves
here: Lean reuses an auxiliary proof within a module for any proof of its statement. -/
def existingFin (n : Nat) : Fin (n + 2) := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_add_left 2 n)⟩

/-- Its matcher is the one that `movedSign` uses once it moves here. -/
def existingSign : Nat → Bool
  | 0 => true
  | _ => false

/-- Its nested proof, of `3 < n + 4`, is classical: a declaration that moves here after it
and proves that statement otherwise gets this auxiliary, and its axioms. -/
def existingClassical (n : Nat) : Fin (n + 4) :=
  ⟨3, Classical.byContradiction fun h => h (Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 n))⟩

/-- Moves into `Existing`. -/
def triple (n : Nat) : Nat := n * 3

/-- Moves into `Existing`, where `existingFin`'s auxiliary proof replaces its first one, so
that its second one takes the first one's number. -/
def movedFin (n : Nat) : Fin (n + 2) × Fin (n + 5) :=
  (⟨1, Nat.lt_of_le_of_lt (Nat.le_refl 1) (Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_add_left 2 n))⟩,
   ⟨4, Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_left 5 n)⟩)

/-- Moves into `Existing`, where `existingSign`'s matcher replaces its own. -/
def movedSign : Nat → Bool
  | 0 => true
  | _ => false

/-- Moves into `Target` in `moved`, and into `Existing`, after `existingClassical`, in
`moved-changed`. Its proof uses no axiom. -/
def classicalFin (n : Nat) : Fin (n + 4) := ⟨3, Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 n)⟩

/-- `moves-base` and `moved` also have `written.match_1` and `written._proof_1`, with the same
content as these: deleting them fails, as they are declarations of their own. -/
def written.match_2 : Nat := 0

theorem written._proof_2 : 1 = 1 := rfl

end Fixture
