/-! A fixture for `test_inventory_fixtures.py`: a module that a declaration moves into. -/

namespace Fixture

theorem existing : 1 = 1 := rfl

/-- Moves into `Existing`. -/
def triple (n : Nat) : Nat := 3 * n

end Fixture
