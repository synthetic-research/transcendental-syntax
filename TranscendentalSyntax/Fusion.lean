import TranscendentalSyntax.EquationRenaming

/-!
# The equation-reduction component of fusion

Eng–Seiller (2022), Definition 2.22 and Lemma 2.24.

Fusion contracts an edge after finding a *principal* unifier of its
underlying equation and propagating that substitution to the remaining
stars and links. This module reconstructs only the independently
meaningful **equation-problem reduction**: eliminate one selected
equation, substitute its principal unifier into every remaining equation,
and preserve/refelect global solvability.

It does not yet build the contracted graph, quotient the new star,
claim an MGU algorithm, or prove the full fusion/actualisation theorem.
Unlike a bare existential solution, a principal unifier explicitly
requires that *every* other solution factor through it.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Sequential application of mathematical substitutions equals a
single substitution whose variable images are substituted. -/
theorem ScopedTerm.subst_comp {σ : Signature} {ι : Type}
    (θ μ : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι) :
    ScopedTerm.subst μ (ScopedTerm.subst θ t) =
      ScopedTerm.subst (fun v x => ScopedTerm.subst μ (θ v x)) t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst μ (ScopedTerm.subst θ (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.subst
            (fun v x => ScopedTerm.subst μ (θ v x)) (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- The factorisation condition used by the word *principal*: every
unifier of q is an instance of this one. No algorithm is assumed. -/
structure ScopedEquation.PrincipalUnifier {σ : Signature} {ι : Type}
    (q : ScopedEquation σ ι) where
  substitution : ι → Nat → ScopedTerm σ ι
  solves : ScopedEquation.Satisfied substitution q
  principal : ∀ η : ι → Nat → ScopedTerm σ ι,
    ScopedEquation.Satisfied η q →
    ∃ μ : ι → Nat → ScopedTerm σ ι,
      ∀ v x, η v x = ScopedTerm.subst μ (substitution v x)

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

end TranscendentalSyntax.SourceStellar
