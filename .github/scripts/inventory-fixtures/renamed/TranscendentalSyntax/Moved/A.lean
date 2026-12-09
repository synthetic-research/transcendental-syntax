module

import all TranscendentalSyntax.Moved.B

/-! A fixture for `test_inventory_fixtures.py`: a private `helper`, with the suffix of `B`'s,
and a public definition that refers to it. `B`'s `helper` is in scope too, through `import all`. -/

namespace Fixture

private def helper : Nat := 1

/-- This module's `helper`, declared above. -/
public def pub : Nat := helper

end Fixture
