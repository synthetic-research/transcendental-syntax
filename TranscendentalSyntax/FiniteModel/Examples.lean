import TranscendentalSyntax.FiniteModel.Finite

/-!
# Small unification and scope checks

These are base-level checks, *not* proofs of the full examples in Studies 44
or 58. In particular, the global-execution and weakening theorems are open.
-/

namespace TranscendentalSyntax

/-- One variable cannot simultaneously equal two distinct ground constructors:
    the elementary obstruction to jointly correct matching in Study 44. -/
theorem inconsistent_ground_constraints
    (ρ : Nat → Term Nat)
    (h₀ : Term.subst ρ (.var 0) = .atom 0)
    (h₁ : Term.subst ρ (.var 0) = .atom 1) : False := by
  have h : Term.atom (0 : Nat) = Term.atom 1 := h₀.symm.trans h₁
  exact (by decide : Term.atom (0 : Nat) ≠ Term.atom 1) h

/-- A shared copy coordinate propagates syntactically to both boundary rays,
    without assuming a global shared variable across distinct star instances. -/
theorem shared_copy_coordinate
    (ρ : Nat → Term Nat) (y : Nat) :
    Term.subst ρ (Term.pair (.atom 0) (.var y)) =
      Term.pair (.atom 0) (ρ y) := rfl

end TranscendentalSyntax
