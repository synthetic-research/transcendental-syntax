import TranscendentalSyntax.EquationInvariance
import TranscendentalSyntax.PrincipalUnification

/-!
# Equation reduction for one contraction step

Eng–Seiller (2022), Definition 2.22 and Lemma 2.24.

ES2022 calls the step on a diagram fusion. The thesis calls it diagram
contraction (§49.33) and keeps "fusion" for merging two stars (§49.30);
this repository follows the thesis. A step contracts an edge after
finding a *principal* unifier of its underlying equation and propagating
that substitution to the remaining stars and links. This module
reconstructs only the independently meaningful **equation-problem
reduction**: eliminate one selected equation, substitute its principal
unifier into every remaining equation, and preserve and reflect global
solvability.

It does not build the contracted graph, quotient the new star, claim an
MGU algorithm, or prove the theorem relating contraction to
actualisation. Unlike a bare existential solution, a principal unifier
(`PrincipalUnification`) requires that *every* other solution factor
through it. The declarations `fusionRemainder` and `afterFusion` keep
ES2022's word.

Principal solutions also compose by sub-families
(`PrincipalFamilySolution.compose`): solving part of a problem first and the
rest, with that solution substituted, afterwards gives a principal solution of
the whole, and the whole is solvable exactly when the rest is
(`PrincipalFamilySolution.solvable_sum_iff`). This is the equation side of
comparing a diagram's actualisation in stages with its actualisation at once
(#135, gate 5); that comparison itself, with its diagrams, ports and saturation,
is not proved here.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Apply a substitution to both sides of an equation. -/
def ScopedEquation.substitute {σ : Signature} {ι : Type}
    (θ : ι → Nat → ScopedTerm σ ι)
    (q : ScopedEquation σ ι) : ScopedEquation σ ι :=
  ⟨ScopedTerm.subst θ q.lhs, ScopedTerm.subst θ q.rhs⟩

/-- Once an edge's equation is solved by a principal unifier,
the remaining problem is the old problem with that edge deleted
and the resulting substitution propagated to every other equation.
The edge subtype retains multiplicity and exact edge identity. -/
def ScopedEquation.fusionRemainder {σ : Signature}
    {ι κ : Type} (P : κ → ScopedEquation σ ι) (e₀ : κ)
    (u : ScopedEquation.PrincipalUnifier (P e₀)) :
    {e : κ // e ≠ e₀} → ScopedEquation σ ι :=
  fun e => (P e.val).substitute u.substitution

/-- The source-equation component of fusion is sound **and complete
for solvability**, provided the selected edge equation has a principal
unifier. This quantifies over every remaining indexed equation and
uses the factorisation property in the forward direction.

This is not yet a diagram-contraction/fusion theorem. -/
theorem ScopedEquation.familySolvable_fusionRemainder_iff
    {σ : Signature} {ι κ : Type}
    (P : κ → ScopedEquation σ ι) (e₀ : κ)
    (u : ScopedEquation.PrincipalUnifier (P e₀)) :
    ScopedEquation.FamilySolvable
        (ScopedEquation.fusionRemainder P e₀ u) ↔
      ScopedEquation.FamilySolvable P := by
  constructor
  · rintro ⟨μ, hμ⟩
    let η : ι → Nat → ScopedTerm σ ι :=
      fun v x => ScopedTerm.subst μ (u.substitution v x)
    refine ⟨η, ?_⟩
    intro e
    by_cases he : e = e₀
    · subst e
      have h := congrArg (ScopedTerm.subst μ) u.solves
      change ScopedTerm.subst μ
        (ScopedTerm.subst u.substitution (P e₀).lhs) =
        ScopedTerm.subst μ
          (ScopedTerm.subst u.substitution (P e₀).rhs) at h
      rw [ScopedTerm.subst_comp, ScopedTerm.subst_comp] at h
      exact h
    · have h := hμ ⟨e, he⟩
      change ScopedTerm.subst μ
        (ScopedTerm.subst u.substitution (P e).lhs) =
        ScopedTerm.subst μ
          (ScopedTerm.subst u.substitution (P e).rhs) at h
      rw [ScopedTerm.subst_comp, ScopedTerm.subst_comp] at h
      exact h
  · rintro ⟨η, hη⟩
    obtain ⟨μ, hfactor⟩ := u.principal η (hη e₀)
    refine ⟨μ, ?_⟩
    intro e
    change ScopedTerm.subst μ
      (ScopedTerm.subst u.substitution (P e.val).lhs) =
      ScopedTerm.subst μ
        (ScopedTerm.subst u.substitution (P e.val).rhs)
    rw [ScopedTerm.subst_comp, ScopedTerm.subst_comp]
    have hfun :
        (fun v x => ScopedTerm.subst μ (u.substitution v x)) = η := by
      funext v x
      exact (hfactor v x).symm
    rw [hfun]
    exact hη e.val

/-- A principal solution of the equations *remaining after* one
principal edge-unification step composes with that edge's unifier
to give a principal solution of the entire original indexed problem.

This is the mathematical substitution-composition component behind
small-step fusion versus whole-problem actualisation. It neither
constructs a fused graph nor assumes an algorithm finds the two MGUs. -/
def ScopedEquation.PrincipalFamilySolution.afterFusion
    {σ : Signature} {ι κ : Type}
    (P : κ → ScopedEquation σ ι) (e₀ : κ)
    (u : ScopedEquation.PrincipalUnifier (P e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder P e₀ u)) :
    ScopedEquation.PrincipalFamilySolution P where
  substitution := fun v x =>
    ScopedTerm.subst r.substitution (u.substitution v x)
  solves := by
    intro e
    by_cases he : e = e₀
    · subst e
      have h := congrArg (ScopedTerm.subst r.substitution) u.solves
      change ScopedTerm.subst r.substitution
        (ScopedTerm.subst u.substitution (P e₀).lhs) =
        ScopedTerm.subst r.substitution
          (ScopedTerm.subst u.substitution (P e₀).rhs) at h
      rw [ScopedTerm.subst_comp, ScopedTerm.subst_comp] at h
      exact h
    · have h := r.solves ⟨e, he⟩
      change ScopedTerm.subst r.substitution
        (ScopedTerm.subst u.substitution (P e).lhs) =
        ScopedTerm.subst r.substitution
          (ScopedTerm.subst u.substitution (P e).rhs) at h
      rw [ScopedTerm.subst_comp, ScopedTerm.subst_comp] at h
      exact h
  principal := by
    intro η hη
    obtain ⟨μ, hfactor⟩ := u.principal η (hη e₀)
    have hμsolves :
        ∀ e : {e : κ // e ≠ e₀},
          ScopedEquation.Satisfied μ
            (ScopedEquation.fusionRemainder P e₀ u e) := by
      intro e
      change ScopedTerm.subst μ
        (ScopedTerm.subst u.substitution (P e.val).lhs) =
        ScopedTerm.subst μ
          (ScopedTerm.subst u.substitution (P e.val).rhs)
      rw [ScopedTerm.subst_comp, ScopedTerm.subst_comp]
      have hf : (fun v x =>
          ScopedTerm.subst μ (u.substitution v x)) = η := by
        funext v x
        exact (hfactor v x).symm
      rw [hf]
      exact hη e.val
    obtain ⟨ν, hν⟩ := r.principal μ hμsolves
    refine ⟨ν, ?_⟩
    intro v x
    calc
      η v x = ScopedTerm.subst μ (u.substitution v x) :=
        hfactor v x
      _ = ScopedTerm.subst
            (fun v x => ScopedTerm.subst ν (r.substitution v x))
            (u.substitution v x) := by
              have hf : μ = fun v x =>
                  ScopedTerm.subst ν (r.substitution v x) := by
                funext v x
                exact hν v x
              rw [hf]
      _ = ScopedTerm.subst ν
            (ScopedTerm.subst r.substitution (u.substitution v x)) :=
        (ScopedTerm.subst_comp r.substitution ν
          (u.substitution v x)).symm

/-- **Principal solutions compose.** A principal solution `u` of one sub-family,
then a principal solution `r` of the other sub-family with `u` substituted, give
the principal solution `r ∘ u` of the two together. This generalises
`afterFusion` from one equation to a sub-family: solving part of a problem first
and the rest afterwards is solving it at once. -/
def ScopedEquation.PrincipalFamilySolution.compose
    {σ : Signature} {ι κ₁ κ₂ : Type}
    {P₁ : κ₁ → ScopedEquation σ ι} {P₂ : κ₂ → ScopedEquation σ ι}
    (u : ScopedEquation.PrincipalFamilySolution P₁)
    (r : ScopedEquation.PrincipalFamilySolution
      (fun e => (P₂ e).substitute u.substitution)) :
    ScopedEquation.PrincipalFamilySolution (Sum.elim P₁ P₂) where
  substitution := fun v x => ScopedTerm.subst r.substitution (u.substitution v x)
  solves := by
    intro e
    cases e with
    | inl e =>
        have h := congrArg (ScopedTerm.subst r.substitution) (u.solves e)
        change ScopedTerm.subst r.substitution (ScopedTerm.subst u.substitution (P₁ e).lhs) =
          ScopedTerm.subst r.substitution (ScopedTerm.subst u.substitution (P₁ e).rhs) at h
        rw [ScopedTerm.subst_comp, ScopedTerm.subst_comp] at h
        exact h
    | inr e =>
        have h := r.solves e
        change ScopedTerm.subst r.substitution (ScopedTerm.subst u.substitution (P₂ e).lhs) =
          ScopedTerm.subst r.substitution (ScopedTerm.subst u.substitution (P₂ e).rhs) at h
        rw [ScopedTerm.subst_comp, ScopedTerm.subst_comp] at h
        exact h
  principal := by
    intro η hη
    obtain ⟨μ, hfactor⟩ := u.principal η (fun e => hη (.inl e))
    have hf : (fun v x => ScopedTerm.subst μ (u.substitution v x)) = η := by
      funext v x
      exact (hfactor v x).symm
    have hμsolves : ∀ e, ScopedEquation.Satisfied μ ((P₂ e).substitute u.substitution) := by
      intro e
      change ScopedTerm.subst μ (ScopedTerm.subst u.substitution (P₂ e).lhs) =
        ScopedTerm.subst μ (ScopedTerm.subst u.substitution (P₂ e).rhs)
      rw [ScopedTerm.subst_comp, ScopedTerm.subst_comp, hf]
      exact hη (.inr e)
    obtain ⟨ν, hν⟩ := r.principal μ hμsolves
    refine ⟨ν, fun v x => ?_⟩
    have hμ : μ = fun v x => ScopedTerm.subst ν (r.substitution v x) := by
      funext v x
      exact hν v x
    rw [hfactor v x, hμ]
    exact (ScopedTerm.subst_comp r.substitution ν (u.substitution v x)).symm

/-- **Solving in stages is solving at once**: the two sub-families together are
solvable exactly when the first is solvable by its principal solution's
instances and the second, with that solution substituted, is solvable. -/
theorem ScopedEquation.PrincipalFamilySolution.solvable_sum_iff
    {σ : Signature} {ι κ₁ κ₂ : Type}
    {P₁ : κ₁ → ScopedEquation σ ι} {P₂ : κ₂ → ScopedEquation σ ι}
    (u : ScopedEquation.PrincipalFamilySolution P₁) :
    (∃ η : ι → Nat → ScopedTerm σ ι, ∀ e, ScopedEquation.Satisfied η (Sum.elim P₁ P₂ e)) ↔
      ∃ μ : ι → Nat → ScopedTerm σ ι,
        ∀ e, ScopedEquation.Satisfied μ ((P₂ e).substitute u.substitution) := by
  constructor
  · rintro ⟨η, hη⟩
    obtain ⟨μ, hfactor⟩ := u.principal η (fun e => hη (.inl e))
    have hf : (fun v x => ScopedTerm.subst μ (u.substitution v x)) = η := by
      funext v x
      exact (hfactor v x).symm
    refine ⟨μ, fun e => ?_⟩
    change ScopedTerm.subst μ (ScopedTerm.subst u.substitution (P₂ e).lhs) =
      ScopedTerm.subst μ (ScopedTerm.subst u.substitution (P₂ e).rhs)
    rw [ScopedTerm.subst_comp, ScopedTerm.subst_comp, hf]
    exact hη (.inr e)
  · rintro ⟨μ, hμ⟩
    refine ⟨fun v x => ScopedTerm.subst μ (u.substitution v x), fun e => ?_⟩
    cases e with
    | inl e =>
        have h := congrArg (ScopedTerm.subst μ) (u.solves e)
        change ScopedTerm.subst μ (ScopedTerm.subst u.substitution (P₁ e).lhs) =
          ScopedTerm.subst μ (ScopedTerm.subst u.substitution (P₁ e).rhs) at h
        rw [ScopedTerm.subst_comp, ScopedTerm.subst_comp] at h
        exact h
    | inr e =>
        have h := hμ e
        change ScopedTerm.subst μ (ScopedTerm.subst u.substitution (P₂ e).lhs) =
          ScopedTerm.subst μ (ScopedTerm.subst u.substitution (P₂ e).rhs) at h
        rw [ScopedTerm.subst_comp, ScopedTerm.subst_comp] at h
        exact h

end TranscendentalSyntax.SourceStellar
