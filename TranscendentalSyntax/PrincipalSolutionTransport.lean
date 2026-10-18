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


/-- The combined representative transform on the two sides of
a single scoped equation. -/
def ScopedEquation.representativeTransport
    {σ : Signature} {V W : Type}
    (f : IndexIso V W)
    (ν : V → VariablePermutation)
    (q : ScopedEquation σ V) : ScopedEquation σ W :=
  ⟨ScopedTerm.representativeTransport f ν q.lhs,
   ScopedTerm.representativeTransport f ν q.rhs⟩

/-- Source solutions are carried to solutions of a transformed
equation; both sides of the equation are transported, never erased. -/
theorem ScopedEquation.representativeTransport_satisfied
    {σ : Signature} {V W : Type}
    (f : IndexIso V W)
    (ν : V → VariablePermutation)
    (θ : V → Nat → ScopedTerm σ V)
    (q : ScopedEquation σ V)
    (h : ScopedEquation.Satisfied θ q) :
    ScopedEquation.Satisfied
      (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedEquation.representativeTransport f ν q) := by
  change ScopedTerm.subst
      (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedTerm.representativeTransport f ν q.lhs) =
    ScopedTerm.subst
      (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedTerm.representativeTransport f ν q.rhs)
  rw [ScopedTerm.subst_representativeConjugate,
    ScopedTerm.subst_representativeConjugate]
  exact congrArg (ScopedTerm.representativeTransport f ν) h

/-- Reflection of equation satisfaction does not require that the
target terms and substitutions have a preferred raw presentation. -/
theorem ScopedEquation.representativeTransport_reflects
    {σ : Signature} {V W : Type}
    (f : IndexIso V W)
    (ν : V → VariablePermutation)
    (η : W → Nat → ScopedTerm σ W)
    (q : ScopedEquation σ V)
    (h : ScopedEquation.Satisfied η
      (ScopedEquation.representativeTransport f ν q)) :
    ScopedEquation.Satisfied
      (ScopedTerm.representativeConjugateSubst f.symm
        (fun w => (ν (f.backward w)).symm) η) q := by
  let θ := ScopedTerm.representativeConjugateSubst f.symm
    (fun w => (ν (f.backward w)).symm) η
  have hη : ScopedTerm.representativeConjugateSubst f ν θ = η :=
    ScopedTerm.conjugateSubst_inverse_right f ν η
  have ht : ScopedEquation.Satisfied
      (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedEquation.representativeTransport f ν q) := by
    rw [hη]
    exact h
  change ScopedTerm.subst
      (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedTerm.representativeTransport f ν q.lhs) =
    ScopedTerm.subst
      (ScopedTerm.representativeConjugateSubst f ν θ)
      (ScopedTerm.representativeTransport f ν q.rhs) at ht
  rw [ScopedTerm.subst_representativeConjugate,
    ScopedTerm.subst_representativeConjugate] at ht
  have hinv := congrArg
    (ScopedTerm.representativeTransport f.symm
      (fun w => (ν (f.backward w)).symm)) ht
  rw [ScopedTerm.representativeTransport_leftInverse,
    ScopedTerm.representativeTransport_leftInverse] at hinv
  exact hinv

end TranscendentalSyntax.SourceStellar
