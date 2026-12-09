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

/-- Moves into `Existing`. -/
def triple (n : Nat) : Nat := 3 * n

/-- Moves into `Existing`, where `existingFin`'s auxiliary proof replaces its first one, so
that its second one takes the first one's number. -/
def movedFin (n : Nat) : Fin (n + 2) × Fin (n + 5) :=
  (⟨1, Nat.lt_of_le_of_lt (Nat.le_refl 1) (Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_add_left 2 n))⟩,
   ⟨4, Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_left 5 n)⟩)

/-- Moves into `Existing`, where `existingSign`'s matcher replaces its own. -/
def movedSign : Nat → Bool
  | 0 => true
  | _ => false

/-- Moves into `Target`; `staysFin` used its auxiliary proof, and gets its own. -/
def leavingFin (n : Nat) : Fin (n + 3) := ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 n)⟩

/-- Stays. In `moves-base`, it reuses the auxiliary proof of `leavingFin`. -/
def staysFin (n : Nat) : Fin (n + 3) := ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 n)⟩

/-- Moves into `Target` in `moved`, and into `Existing`, after `existingClassical`, in
`moved-changed`. Its proof uses no axiom. -/
def classicalFin (n : Nat) : Fin (n + 4) := ⟨3, Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 n)⟩

end Fixture
