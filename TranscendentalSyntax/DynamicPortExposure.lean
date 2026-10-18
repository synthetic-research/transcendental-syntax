import TranscendentalSyntax.Fusion
import TranscendentalSyntax.Duality

/-!
# A labelled port that acquires polarity after a scoped f-interaction

Eng thesis (2026), §§49.50–49.53 and 51.17–51.18:
  [-f(+g(X))] + [Y,+f(Y)]   -->   [+g(X)].

We reproduce the SOURCE'S REPORTED OUTPUT, but use an EXPLICITLY
PROPOSED coloured first-order *argument equation* Y_R = +g(X_L).
The source's printed §49.27 underlying equation instead erases the
internal polarity and yields Y_R = g(X_L); the earlier source audit
proved those operations cannot simply be identified.

This file proves:
* the candidate equation has an actual principal scoped unifier;
* it turns exactly one originally neutral, free occurrence-port into
  a positive g-ray, without changing its immutable source/port labels;
* no original edge can be drawn from that neutral ray to a negative
  g-ray, although the resulting ray becomes source-dual;
* a fixed neutral free-port label can remain stable even while its
  matchability changes.

It does NOT implement the thesis's diagram contraction, §51.9, or
hyperexecution, and does NOT prove dynamic-graph provenance or
quantitative execution soundness.
-/

namespace TranscendentalSyntax.SourceStellar.DynamicPortExposure

private def σ : Signature where
  arity := fun f => if f = 0 ∨ f = 1 then 1 else 0
  colourable := fun f => f = 0 ∨ f = 1

private def allColours : Bool → Nat → Prop := fun _ _ => True

private def plusG : Term σ :=
  .app (.colour true 1 (Or.inr rfl)) (fun _ => .var 0)

private def minusG : Term σ :=
  .app (.colour false 1 (Or.inr rfl)) (fun _ => .var 0)

private def minusFOfPlusG : Term σ :=
  .app (.colour false 0 (Or.inl rfl)) (fun _ => plusG)

private def plusF : Term σ :=
  .app (.colour true 0 (Or.inl rfl)) (fun _ => .var 0)

private def referenceLeft : Star σ 1 :=
  fun _ => minusFOfPlusG

private def referenceRight : Star σ 2 :=
  fun j => if j.val = 0 then .var 0 else plusF

/-- The first f-link is source-dual; this is only link *eligibility*,
    before choosing an actual fusion equation. -/
theorem initial_f_rays_matchable :
    Dual allColours minusFOfPlusG plusF := by
  refine ⟨Or.inl trivial, Or.inl trivial,
    (fun n => if n = 1 then plusG else .var n), ?_⟩
  rfl

/-- An explicitly chosen *coloured argument equation*, distinct from
    Eng's published fully erased underlying equation. We scope X and Y
    in separate origin occurrences 0 and 1. -/
def firstArgumentEquation : ScopedEquation σ (Fin 2) :=
  ⟨.var (1 : Fin 2) 0,
    ScopedTerm.fromTerm (0 : Fin 2) plusG⟩

private def μ : Fin 2 → Nat → ScopedTerm σ (Fin 2) :=
  fun v x =>
    if v = (1 : Fin 2) ∧ x = 0 then
      ScopedTerm.fromTerm (0 : Fin 2) plusG
    else .var v x

private theorem μ_solves :
    ScopedEquation.Satisfied μ firstArgumentEquation := by
  rfl

private theorem every_solution_right
    (η : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (hη : ScopedEquation.Satisfied η firstArgumentEquation) :
    η (1 : Fin 2) 0 =
      ScopedTerm.app (.colour true 1 (Or.inr rfl))
        (fun _ => η (0 : Fin 2) 0) := by
  exact hη

/-- The candidate first stage has a principal ordinary unifier.
    This does not resolve whether Eng's published generalised
    coloured "solution" denotes this particular equation. -/
def firstPrincipal :
    ScopedEquation.PrincipalUnifier firstArgumentEquation where
  substitution := μ
  solves := μ_solves
  principal := by
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases h : v = (1 : Fin 2) ∧ x = 0
    · have hv : v = (1 : Fin 2) := h.1
      have hx : x = 0 := h.2
      subst v
      subst x
      change η (1 : Fin 2) 0 =
        ScopedTerm.subst η (μ (1 : Fin 2) 0)
      rw [every_solution_right η hη]
      rfl
    · change η v x = ScopedTerm.subst η (μ v x)
      simp [μ, h, ScopedTerm.subst]

/-- A small immutable identity + mutable mathematical ray value,
    deliberately NOT a full star-history or diagram. The first two
    fields denote a SOURCE occurrence and its ORIGINAL port position,
    not the post-fusion index of the contracted star. -/
structure OriginPort where
  sourceOccurrence : Fin 2
  sourcePosition : Nat
  value : ScopedTerm σ (Fin 2)

/-- Substitution cannot silently overwrite the source occurrence or
    source port identity. Its only effect is on the value. -/
def OriginPort.apply (θ : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (p : OriginPort) : OriginPort :=
  { p with value := ScopedTerm.subst θ p.value }

theorem OriginPort.apply_source
    (θ : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (p : OriginPort) :
    (p.apply θ).sourceOccurrence = p.sourceOccurrence := by
  rfl

theorem OriginPort.apply_position
    (θ : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (p : OriginPort) :
    (p.apply θ).sourcePosition = p.sourcePosition := by
  rfl

/-- Source occurrence 1, ray position 0 of [Y,+f(Y)] is free
    before the chosen interaction. The ray is an uncoloured variable. -/
def before : OriginPort where
  sourceOccurrence := 1
  sourcePosition := 0
  value := .var 1 0

/-- The explicit stage transition applies the verified principal
    substitution to that SAME labelled free port. -/
def after : OriginPort := before.apply firstPrincipal.substitution

theorem original_port_stable :
    after.sourceOccurrence = before.sourceOccurrence ∧
    after.sourcePosition = before.sourcePosition := by
  exact ⟨rfl, rfl⟩

theorem before_is_neutral :
    before.value = .var 1 0 := by
  rfl

theorem after_is_positive_g :
    after.value =
      ScopedTerm.app (.colour true 1 (Or.inr rfl))
        (fun _ => .var (0 : Fin 2) 0) := by
  rfl

/-- The mathematical value changes but the origin port does not.
    Polarity of a free source ray is NOT invariant under this stage. -/
theorem polarity_is_new :
    before.value ≠ after.value := by
  intro h
  simp [before, after, OriginPort.apply, μ, firstPrincipal,
    plusG, ScopedTerm.fromTerm, ScopedTerm.subst] at h

/-- Prior to exposure, the original source ray cannot be a selected
    dependency endpoint opposite a negative g, for ANY colour set. -/
theorem before_no_g_dependency (C : Bool → Nat → Prop) :
    ¬ Dual C (.var 0 : Term σ) minusG := by
  rintro ⟨h, _, _⟩
  exact h

/-- The value displayed after the first stage is eligible to form
    a NEW link with the negative g-ray. This theorem is about
    existential α-duality, not contextual unification or permission
    to merge two intermediate Ψ-stars. -/
theorem after_g_dependency :
    Dual allColours plusG minusG := by
  refine ⟨Or.inl trivial, Or.inl trivial,
    (fun _ => .var 2), ?_⟩
  rfl

end TranscendentalSyntax.SourceStellar.DynamicPortExposure
