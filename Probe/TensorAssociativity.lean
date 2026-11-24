import Probe.FormulaAssociativity

/-!
# Probe (research only, #58 C3): the local tensor is associative on formulas, by duality

The tensor companion of stage F7 (branch `research/c3-v0-formula-associativity`). For all MLL
formulas `C₁`, `C₂`, `C₃` at the root placement, under `hMGU`:

`⟦C₁⟧ ⊗ (⟦C₂⟧ ⊗ ⟦C₃⟧) = (⟦C₁⟧ ⊗ ⟦C₂⟧) ⊗ ⟦C₃⟧` (`tensor_assoc`),

with each tensor `(A ⊙ B)^⊥⊥` taken at the union of its operands' sites.

- Duality (`tensor_eq_neg_par`): for operands closed at their sites (`A^⊥⊥ = A`), the local tensor
  is the negation of the local par of their negations, `A ⊗ B = (A^⊥ ⅋ B^⊥)^⊥`; tensors and pars are
  closed (`neg_neg_tensor`, `neg_neg_par`), by `A^⊥⊥⊥ = A^⊥`.
- The interpretations are closed (`neg_neg_interp`), and their negations are the interpretations of
  the duals at the same sites (`interp_dual`, `formulaSites_dual`). So both bracketings of the
  tensor are negations of the two bracketings of the par for `C₁^⊥`, `C₂^⊥`, `C₃^⊥` (`par_assoc`),
  at site sets equal up to the associativity of `∨`.

Scope: as stage F7; `hMGU` is the only hypothesis.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar

/-! ## Tensors and pars of closed operands -/

section Duality

/-- **A local tensor is closed** at its sites. -/
theorem neg_neg_tensor (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) :
    neg (sitesUnion L₁ L₂) (neg (sitesUnion L₁ L₂) (tensor L₁ L₂ A B)) = tensor L₁ L₂ A B :=
  neg_neg_neg _ _ fun _ h => h.1

/-- **A local par is closed** at its sites. -/
theorem neg_neg_par (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) :
    neg (sitesUnion L₁ L₂) (neg (sitesUnion L₁ L₂) (par L₁ L₂ A B)) = par L₁ L₂ A B :=
  neg_neg_neg _ _ fun _ h => h.1

/-- **Duality: the local tensor of closed operands is the negation of the local par of their
negations.** -/
theorem tensor_eq_neg_par {L₁ L₂ : StableSite → Prop} {A B : PreBehaviour signature}
    (hA : neg L₁ (neg L₁ A) = A) (hB : neg L₂ (neg L₂ B) = B) :
    tensor L₁ L₂ A B = neg (sitesUnion L₁ L₂) (par L₁ L₂ (neg L₁ A) (neg L₂ B)) := by
  show tensor L₁ L₂ A B = neg (sitesUnion L₁ L₂)
    (neg (sitesUnion L₁ L₂) (tensor L₁ L₂ (neg L₁ (neg L₁ A)) (neg L₂ (neg L₂ B))))
  rw [hA, hB, neg_neg_tensor]

end Duality

/-! ## The tensor is associative on formulas -/

section Tensor

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The local tensor is associative on the interpretations of formulas** at the root placement,
under `hMGU`: `⟦C₁⟧ ⊗ (⟦C₂⟧ ⊗ ⟦C₃⟧) = (⟦C₁⟧ ⊗ ⟦C₂⟧) ⊗ ⟦C₃⟧`, by duality with `par_assoc` for the
duals. -/
theorem tensor_assoc (C₁ C₂ C₃ : Formula) :
    tensor (formulaSites C₁ (0, []))
        (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])))
        (interp C₁ (0, []))
        (tensor (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (interp C₂ (1, []))
          (interp C₃ (2, []))) =
      tensor (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
          (formulaSites C₃ (2, []))
        (tensor (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (interp C₁ (0, []))
          (interp C₂ (1, [])))
        (interp C₃ (2, [])) := by
  have h7 := par_assoc hMGU C₁.dual C₂.dual C₃.dual
  simp only [formulaSites_dual, interp_dual] at h7
  have eR : tensor (formulaSites C₁ (0, []))
        (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, []))) (interp C₁ (0, []))
        (tensor (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (interp C₂ (1, []))
          (interp C₃ (2, []))) =
      neg (sitesUnion (formulaSites C₁ (0, []))
          (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, []))))
        (par (formulaSites C₁ (0, []))
          (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])))
          (tests C₁ (0, []))
          (par (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (tests C₂ (1, []))
            (tests C₃ (2, [])))) := by
    rw [tensor_eq_neg_par (neg_neg_interp C₁ _) (neg_neg_tensor _ _ _ _),
      tensor_eq_neg_par (neg_neg_interp C₂ _) (neg_neg_interp C₃ _), neg_neg_par]
    rfl
  have eL : tensor (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
        (formulaSites C₃ (2, []))
        (tensor (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (interp C₁ (0, []))
          (interp C₂ (1, [])))
        (interp C₃ (2, [])) =
      neg (sitesUnion (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
          (formulaSites C₃ (2, [])))
        (par (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
          (formulaSites C₃ (2, []))
          (par (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (tests C₁ (0, []))
            (tests C₂ (1, [])))
          (tests C₃ (2, []))) := by
    rw [tensor_eq_neg_par (neg_neg_tensor _ _ _ _) (neg_neg_interp C₃ _),
      tensor_eq_neg_par (neg_neg_interp C₁ _) (neg_neg_interp C₂ _), neg_neg_par]
    rfl
  have hL : sitesUnion (formulaSites C₁ (0, []))
        (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, []))) =
      sitesUnion (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
        (formulaSites C₃ (2, [])) :=
    funext fun _ => propext or_assoc.symm
  rw [eR, eL, h7, hL]

end Tensor

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
