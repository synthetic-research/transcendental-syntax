/-!
# First-order terms and substitutions

A small free term algebra used for the address examples in Studies 20, 44, 56–58.
The binary constructor is deliberately not associative.
-/

namespace TranscendentalSyntax

universe u

inductive Term (Symbol : Type u) where
  | var : Nat → Term Symbol
  | atom : Symbol → Term Symbol
  | pair : Term Symbol → Term Symbol → Term Symbol
  deriving DecidableEq, Repr

namespace Term

variable {Symbol : Type u}

def subst (ρ : Nat → Term Symbol) : Term Symbol → Term Symbol
  | .var x => ρ x
  | .atom a => .atom a
  | .pair a b => .pair (subst ρ a) (subst ρ b)

@[simp] theorem subst_var (ρ : Nat → Term Symbol) (x : Nat) :
    subst ρ (.var x) = ρ x := rfl

@[simp] theorem subst_atom (ρ : Nat → Term Symbol) (a : Symbol) :
    subst ρ (.atom a) = .atom a := rfl

@[simp] theorem subst_pair (ρ : Nat → Term Symbol) (a b : Term Symbol) :
    subst ρ (.pair a b) = .pair (subst ρ a) (subst ρ b) := rfl

theorem subst_id (t : Term Symbol) : subst var t = t := by
  induction t with
  | var _ => rfl
  | atom _ => rfl
  | pair a b ha hb => simp [ha, hb]

theorem subst_comp (ρ σ : Nat → Term Symbol) (t : Term Symbol) :
    subst σ (subst ρ t) = subst (fun x => subst σ (ρ x)) t := by
  induction t with
  | var _ => rfl
  | atom _ => rfl
  | pair a b ha hb => simp [ha, hb]

theorem pair_right_injective {a x y : Term Symbol}
    (h : Term.pair a x = Term.pair a y) : x = y := by
  cases h
  rfl

end Term
end TranscendentalSyntax
