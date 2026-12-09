import TranscendentalSyntax.Source

/-! A fixture for `test_inventory_fixtures.py`: the module that `moved` adds, with the
declarations it moves out of `Source`. -/

namespace Fixture

/-- A theorem. -/
theorem add_zero' (n : Nat) : n + 0 = n := Nat.add_zero n

/-- A definition with equation lemmas, which `double_succ` realises. -/
def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

theorem double_succ (n : Nat) : double (n + 1) = double n + 2 := by simp [double]

/-- A structure, with derived instances. -/
structure Point where
  x : Nat
  y : Nat
deriving DecidableEq, Repr

/-- A private declaration, and a theorem that uses it. -/
private theorem helper (n : Nat) : 0 + n = n := Nat.zero_add n

theorem uses_helper (n : Nat) : 0 + (0 + n) = n := (helper (0 + n)).trans (helper n)

/-- A theorem that realises the equation lemmas of `fib`, which stays. -/
theorem fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := by simp [fib]

/-- A definition and its notation, whose auxiliary names write this module. -/
def wrap (n : Nat) : Nat := n

notation (name := wrapNotation) "⟪" x "⟫" => wrap x

/-- Moves into `Target`; `staysFin` used its auxiliary proof, and gets its own. -/
def leavingFin (n : Nat) : Fin (n + 3) := ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 n)⟩

/-- Moves into `Target` in `moved`, and into `Existing`, after `existingClassical`, in
`moved-changed`. Its proof uses no axiom. -/
def classicalFin (n : Nat) : Fin (n + 4) := ⟨3, Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 n)⟩

end Fixture
