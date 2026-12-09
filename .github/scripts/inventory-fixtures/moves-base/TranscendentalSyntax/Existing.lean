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

end Fixture
