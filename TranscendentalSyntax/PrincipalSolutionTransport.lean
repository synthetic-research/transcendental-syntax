import TranscendentalSyntax.ActualisationTransport

/-!
# Transport of principal equation-family solutions

This module establishes the universal factorization part of
representative invariance without assuming an executable MGU
algorithm. A mathematical equivalence of the solution sets of the
complete source and target equation problems, under the explicit
conjugation of scoped substitutions, suffices to transport an MGU.

The remaining source-specific lemma should derive this equivalence
from DiagramOverIso.equation_correspondence, which already accounts
for independent source-template alpha-renaming, vertex/edge
reindexing and reversal of undirected links.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Principality transports along a proven bijection of solution
spaces. In particular, an arbitrary target solution factors through
the transported principal source solution with ONE COMMON further
substitution, not per residual ray. -/
def ScopedEquation.PrincipalFamilySolution.transport_of_solution_equiv
    {σ : Signature} {V W E F : Type}
    (p : E → ScopedEquation σ V)
    (q : F → ScopedEquation σ W)
    (f : IndexIso V W)
    (ν : V → VariablePermutation)
    (u : ScopedEquation.PrincipalFamilySolution p)
    (forwardSolves :
      ∀ θ : V → Nat → ScopedTerm σ V,
        (∀ e, ScopedEquation.Satisfied θ (p e)) →
        ∀ e, ScopedEquation.Satisfied
          (ScopedTerm.representativeConjugateSubst f ν θ) (q e))
    (backwardSolves :
      ∀ η : W → Nat → ScopedTerm σ W,
        (∀ e, ScopedEquation.Satisfied η (q e)) →
        ∀ e, ScopedEquation.Satisfied
          (ScopedTerm.representativeConjugateSubst f.symm
            (fun w => (ν (f.backward w)).symm) η) (p e)) :
    ScopedEquation.PrincipalFamilySolution q where
  substitution :=
    ScopedTerm.representativeConjugateSubst f ν u.substitution
  solves := forwardSolves u.substitution u.solves
  principal := by
    intro η hη
    let back : V → Nat → ScopedTerm σ V :=
      ScopedTerm.representativeConjugateSubst f.symm
        (fun w => (ν (f.backward w)).symm) η
    obtain ⟨μ, hμ⟩ := u.principal back (backwardSolves η hη)
    refine ⟨ScopedTerm.representativeConjugateSubst f ν μ, ?_⟩
    intro w x
    have hback :
        back = fun v y => ScopedTerm.subst μ (u.substitution v y) := by
      funext v y
      exact hμ v y
    calc
      η w x =
          (ScopedTerm.representativeConjugateSubst f ν back) w x := by
            have h := ScopedTerm.conjugateSubst_inverse_right f ν η
            exact (congrFun (congrFun h w) x).symm
      _ = (ScopedTerm.representativeConjugateSubst f ν
            (fun v y => ScopedTerm.subst μ (u.substitution v y))) w x := by
              rw [hback]
      _ = ScopedTerm.subst
            (ScopedTerm.representativeConjugateSubst f ν μ)
            ((ScopedTerm.representativeConjugateSubst f ν
              u.substitution) w x) := by
                exact congrFun (congrFun
                  (ScopedTerm.representativeConjugateSubst_comp
                    f ν u.substitution μ) w) x

end TranscendentalSyntax.SourceStellar
