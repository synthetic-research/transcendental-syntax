import TranscendentalSyntax.FiniteModel.ResidualInstanceQuotient

/-!
# Study 21 — Rigidity of a first-order term under a substitution cycle

In a free first-order term algebra, if substituting θ then ψ
returns exactly the original term, every variable appearing in the
original term must be taken by θ to a variable (not to an atom or
compound). Furthermore ψ maps that variable back to the original.

This is the key missing step between mutual instantiation and
alpha-renaming on the finite support of a residual.
-/

namespace TranscendentalSyntax
namespace VariableRenaming

open UnificationObstructions

variable {Symbol : Type}

/-- A variable that occurs in a term fixed by a substitution cycle
    must be sent to a variable, which is mapped back by the inverse
    factor on that occurrence. -/
theorem variable_image_of_fixed_term
    (θ ψ : Nat → Term Symbol) (t : Term Symbol) (x : Nat)
    (hocc : Occurs x t)
    (hfix : Term.subst ψ (Term.subst θ t) = t) :
    ∃ y : Nat, θ x = .var y ∧ ψ y = .var x := by
  induction t with
  | var z =>
      change z = x at hocc
      subst z
      cases ht : θ x with
      | var y =>
          refine ⟨y, rfl, ?_⟩
          simpa [ht] using hfix
      | atom a =>
          simp [ht] at hfix
      | pair a b =>
          simp [ht] at hfix
  | atom a =>
      cases hocc
  | pair a b ha hb =>
      change Occurs x a ∨ Occurs x b at hocc
      simp only [Term.subst_pair] at hfix
      injection hfix with hleft hright
      rcases hocc with hx | hx
      · exact ha hx hleft
      · exact hb hx hright

/-- The variable map induced by a substitution cycle is injective
    on the set of variables actually present in the fixed term. -/
theorem variable_images_injective_on_term
    (θ ψ : Nat → Term Symbol) (t : Term Symbol)
    (hfix : Term.subst ψ (Term.subst θ t) = t)
    (x z y : Nat) (hx : Occurs x t) (hz : Occurs z t)
    (hxy : θ x = .var y) (hzy : θ z = .var y) :
    x = z := by
  obtain ⟨u, hxu, hu⟩ :=
    variable_image_of_fixed_term θ ψ t x hx hfix
  obtain ⟨v, hzv, hv⟩ :=
    variable_image_of_fixed_term θ ψ t z hz hfix
  have hyu : y = u := by
    rw [hxy] at hxu
    cases hxu
    rfl
  have hyv : y = v := by
    rw [hzy] at hzv
    cases hzv
    rfl
  subst u
  subst v
  rw [hu] at hv
  cases hv
  rfl

end VariableRenaming
end TranscendentalSyntax
