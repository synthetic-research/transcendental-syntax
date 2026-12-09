module

import all TranscendentalSyntax.Moved.B

/-! A fixture for `test_inventory_fixtures.py`: the move of `renamed/`, but `pub` comes before
this module's `helper`, so it refers to `B`'s. Both helpers keep their names and bodies. -/

namespace Fixture

/-- `B`'s `helper`, the only one in scope here: the reference is swapped. -/
public def pub : Nat := helper

private def helper : Nat := 1

end Fixture
