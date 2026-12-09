module

import all TranscendentalSyntax.Moved.B

/-! A fixture for `test_inventory_fixtures.py`: the move of `renamed/`, with the bodies of the
two `helper`s swapped. -/

namespace Fixture

private def helper : Nat := 2

/-- This module's `helper`, declared above. -/
public def pub : Nat := helper

end Fixture
