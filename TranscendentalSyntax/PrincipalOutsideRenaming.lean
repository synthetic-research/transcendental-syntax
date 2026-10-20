import TranscendentalSyntax.PrincipalUnification

/-!
# Principal unifiers only rename variables outside their equation

Outside the variables of its own equation, a
`ScopedEquation.PrincipalUnifier` can only rename variables, and does
so injectively. Hence substituting an untouched diagram occurrence by
the selected principal unifier yields a renamed copy of its star,
never a genuinely specialised one.

Free rays and actualisation at untouched vertices need this after one
contraction step (#58 A2).
-/

namespace TranscendentalSyntax.SourceStellar.PrincipalOutsideRenaming
open TranscendentalSyntax.SourceStellar

variable {σ : Signature} {ι : Type}

/-- The scoped variable `(v, x)` occurs in a term. -/
inductive Occurs (v : ι) (x : Nat) : ScopedTerm σ ι → Prop
  | var : Occurs v x (.var v x)
  | app {head : Head σ} {args : Fin head.arity → ScopedTerm σ ι}
      (i : Fin head.arity) :
      Occurs v x (args i) → Occurs v x (.app head args)

def OccursIn (q : ScopedEquation σ ι) (v : ι) (x : Nat) : Prop :=
  Occurs v x q.lhs ∨ Occurs v x q.rhs

/-- Substitutions that agree on the variables of a term agree on it. -/
theorem subst_congr (θ η : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι)
    (h : ∀ v x, Occurs v x t → θ v x = η v x) :
    ScopedTerm.subst θ t = ScopedTerm.subst η t := by
  induction t with
  | var v x => exact h v x .var
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst θ (args i)) =
        ScopedTerm.app head (fun i => ScopedTerm.subst η (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i (fun v x hx => h v x (.app i hx))

open Classical in
/-- Keep a solution on the equation's variables, identity elsewhere. -/
noncomputable def relevant (θ : ι → Nat → ScopedTerm σ ι)
    (q : ScopedEquation σ ι) : ι → Nat → ScopedTerm σ ι :=
  fun v x => if OccursIn q v x then θ v x else .var v x

theorem relevant_satisfied {θ : ι → Nat → ScopedTerm σ ι}
    {q : ScopedEquation σ ι} (h : ScopedEquation.Satisfied θ q) :
    ScopedEquation.Satisfied (relevant θ q) q := by
  have hl : ScopedTerm.subst (relevant θ q) q.lhs = ScopedTerm.subst θ q.lhs :=
    subst_congr _ _ _ (fun v x hx => by simp [relevant, OccursIn, hx])
  have hr : ScopedTerm.subst (relevant θ q) q.rhs = ScopedTerm.subst θ q.rhs :=
    subst_congr _ _ _ (fun v x hx => by simp [relevant, OccursIn, hx])
  change ScopedTerm.subst (relevant θ q) q.lhs =
    ScopedTerm.subst (relevant θ q) q.rhs
  rw [hl, hr]
  exact h

/-- The factorisation of the relevant solution through a principal one. -/
theorem principal_factor (q : ScopedEquation σ ι)
    (u : ScopedEquation.PrincipalUnifier q) :
    ∃ μ : ι → Nat → ScopedTerm σ ι, ∀ v x, ¬ OccursIn q v x →
      ScopedTerm.subst μ (u.substitution v x) = .var v x := by
  obtain ⟨μ, hμ⟩ :=
    u.principal (relevant u.substitution q) (relevant_satisfied u.solves)
  refine ⟨μ, fun v x hv => ?_⟩
  have h := hμ v x
  simp only [relevant, hv, ite_false] at h
  exact h.symm

/-- Outside its equation, a principal unifier maps variables to variables. -/
theorem principal_var_outside (q : ScopedEquation σ ι)
    (u : ScopedEquation.PrincipalUnifier q) (v : ι) (x : Nat)
    (hv : ¬ OccursIn q v x) :
    ∃ v' x', u.substitution v x = .var v' x' := by
  obtain ⟨μ, hμ⟩ := principal_factor q u
  have h := hμ v x hv
  cases hθ : u.substitution v x with
  | var v' x' => exact ⟨v', x', rfl⟩
  | app head args =>
      rw [hθ] at h
      cases h

/-- …and does so injectively. -/
theorem principal_injective_outside (q : ScopedEquation σ ι)
    (u : ScopedEquation.PrincipalUnifier q)
    (v₁ v₂ : ι) (x₁ x₂ : Nat)
    (h₁ : ¬ OccursIn q v₁ x₁) (h₂ : ¬ OccursIn q v₂ x₂)
    (heq : u.substitution v₁ x₁ = u.substitution v₂ x₂) :
    v₁ = v₂ ∧ x₁ = x₂ := by
  obtain ⟨μ, hμ⟩ := principal_factor q u
  have e₁ := hμ v₁ x₁ h₁
  have e₂ := hμ v₂ x₂ h₂
  rw [heq, e₂] at e₁
  cases e₁
  exact ⟨rfl, rfl⟩

/-- Variables of `fromTerm w t` are all scoped at `w`. -/
theorem occurs_fromTerm {w v : ι} {x : Nat} :
    ∀ t : Term σ, Occurs v x (ScopedTerm.fromTerm w t) → v = w := by
  intro t
  induction t with
  | var y =>
      intro h
      cases h
      rfl
  | app head args ih =>
      intro h
      cases h with
      | app i hi => exact ih i hi

/-- **Untouched occurrences are only renamed.** For any vertex other
than the selected edge's endpoints, every principal unifier of that
edge's underlying equation sends each variable of the vertex to a
variable, injectively. So the occurrence-expanded constellation's
substituted copy of an untouched star is an injective renaming of
the original star. -/
theorem untouched_vertex_renamed
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (t : Fin δ.diagram.presentation.graph.vertexCount)
    (hs : t ≠ δ.diagram.presentation.graph.source e₀)
    (ht : t ≠ δ.diagram.presentation.graph.target e₀) :
    (∀ x, ∃ v' x', u.substitution t x = .var v' x') ∧
      (∀ x₁ x₂, u.substitution t x₁ = u.substitution t x₂ → x₁ = x₂) := by
  have hout : ∀ x, ¬ OccursIn (δ.underlyingEquation e₀) t x := by
    intro x h
    rcases h with h | h
    · exact hs (occurs_fromTerm _ h)
    · exact ht (occurs_fromTerm _ h)
  exact ⟨fun x => principal_var_outside _ u t x (hout x),
    fun x₁ x₂ h =>
      (principal_injective_outside _ u t t x₁ x₂ (hout x₁) (hout x₂) h).2⟩

end TranscendentalSyntax.SourceStellar.PrincipalOutsideRenaming
