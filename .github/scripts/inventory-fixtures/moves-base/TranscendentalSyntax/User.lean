import TranscendentalSyntax.Source

/-! A fixture for `test_inventory_fixtures.py`: uses of the declarations that move. -/

namespace Fixture

theorem user_double : double 1 = 2 := rfl

theorem user_point : (Point.mk 1 2).x = 1 := rfl

theorem user_wrap : ⟪3⟫ = 3 := rfl

theorem user_triple : triple 1 = 3 := rfl

end Fixture
