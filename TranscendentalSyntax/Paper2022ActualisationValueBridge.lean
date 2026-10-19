import TranscendentalSyntax.Paper2022RealFreePortIso
import TranscendentalSyntax.Paper2022FusedFreeActualisation
import TranscendentalSyntax.Paper2022PrincipalResidual

/-!
# Occurrence-scoped actualisation: reification is not a free renaming

ES2022 Defs. 2.21–2.25 use occurrence-scoped substitutions to compute
free rays and a nondeleting Φ+φ fusion step. A newly introduced fused
source star stores the selected old-scope substitution as a *source*
Nat-variable ray; the new residual diagram scopes that raw ray again
at a NEW graph vertex.

This module proves the algebraic bridge from the old indexed variable
supply to that re-scoped raw ray. It is deliberately distinct from:
* the old/new free-port bijection;
* an MGU chosen for the NEW diagram equation system;
* the equivalence/quotient of the resulting execution stars.

The possibility of fresh residual substitutions modifying the newly
embedded old codes is central to the remaining A2 proof obligation.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- Reifying an old occurrence-scoped term into source Nat variables
and then scoping it at a NEW occurrence is not identity transport.
Applying a new-scope substitution to that freshly scoped raw term
is *exactly* an old-term substitution in which (v,x) is interpreted
through the code allocated to the original occurrence.

This is a literal source-colour-preserving identity for arbitrary
ranked constructors; the code does not erase signed heads. -/
theorem ScopedTerm.subst_rescoped_toSource
    {V W : Type} (code : ScopeCode V) (w : W)
    (η : W → Nat → ScopedTerm σ W) (t : ScopedTerm σ V) :
    ScopedTerm.subst η
      (ScopedTerm.fromTerm w (t.toSource code)) =
    ScopedTerm.subst (fun v x => η w (code.encode v x)) t := by
  induction t with
  | var v x =>
      rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst η
          (ScopedTerm.fromTerm w ((args i).toSource code))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.subst
            (fun v x => η w (code.encode v x)) (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Consequently, applying the selected old-edge MGU before copying
a raw ray to the new fused-vertex occurrence is exactly composition
of two substitutions, not a bare equality of the old and new
occurrence scopes. -/
theorem ScopedTerm.subst_rescoped_selected
    {V W : Type} (code : ScopeCode V) (w : W)
    (u : V → Nat → ScopedTerm σ V)
    (η : W → Nat → ScopedTerm σ W)
    (t : ScopedTerm σ V) :
    ScopedTerm.subst η
      (ScopedTerm.fromTerm w
        ((ScopedTerm.subst u t).toSource code)) =
    ScopedTerm.subst
      (fun v x =>
        ScopedTerm.subst (fun v' y => η w (code.encode v' y))
          (u v x)) t := by
  rw [ScopedTerm.subst_rescoped_toSource code w η
    (ScopedTerm.subst u t)]
  exact (ScopedTerm.subst_comp u
    (fun v x => η w (code.encode v x)) t).symm

end TranscendentalSyntax.SourceStellar
