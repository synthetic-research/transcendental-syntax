import TranscendentalSyntax.Existing

/-! A fixture for `test_inventory_fixtures.py`: the declarations that `moved` moves into
`Target` and `Existing`, and those that stay. -/

namespace Fixture

/-- Stays. Its equation lemmas are realised where `fib_add_two` is. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- Stays. -/
theorem keep : True := trivial

/-- Stays. In `moves-base`, it reuses the auxiliary proof of `leavingFin`. -/
def staysFin (n : Nat) : Fin (n + 3) := ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 n)⟩

end Fixture
