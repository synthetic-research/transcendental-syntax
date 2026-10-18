import TranscendentalSyntax.Fusion
import TranscendentalSyntax.SpaceToSpacePair

/-!
# PROPOSED interaction between two distinct intermediate Ψ-stars

Eng 2026 thesis §51.18 exhibits [+g(X)] and [-g(+g(X)),a] as
two distinct already-produced interaction-space stars. Its published
§51.9 does NOT contain a transition fusing such two Ψ occurrences.

The present module is NOT the published §51.9 executor. It isolates
one *proposed* extension:
  1. retain occurrence identifiers and independently scope variables;
  2. compare the opposite outer +g and -g constructors;
  3. apply ordinary FIRST-ORDER equality to their arguments;
  4. consume those two selected rays and retain the one free a ray.

We prove the selected argument equation has a principal unifier,
and the output is [a] for EVERY solution, on this exact fixture.
This does not establish a general coloured fusion rule or execution
adequacy and does not resolve the thesis's full-erasure semantics.
-/

namespace TranscendentalSyntax.SourceStellar.SpaceToSpaceCandidate

private def σ : Signature where
  arity := fun f => if f = 0 then 1 else 0
  colourable := fun f => f = 0

private def posG : Term σ :=
  .app (.colour true 0 rfl) (fun _ => .var 0)

private def minusGPosG : Term σ :=
  .app (.colour false 0 rfl) (fun _ => posG)

private def a : Term σ := .app (.plain 1) Fin.elim0

private def leftStar : Star σ 1 := fun _ => posG
private def rightStar : Star σ 2 :=
  fun i => if i.val = 0 then minusGPosG else a

/-- Two distinct *intermediate* occurrences; neither is automatically
    a fresh occurrence from the reference constellation. -/
def interactionSpace : FiniteConstellation σ 2 :=
  fun i => if i.val = 0 then ⟨1, leftStar⟩ else ⟨2, rightStar⟩

theorem selected_occurrences_distinct :
    (0 : Fin 2) ≠ (1 : Fin 2) := by
  decide

/-- In the original §51.18 reference constellation, the first
    intermediate +g-ray descends from the NEUTRAL variable port X of
    [X,+f(X)]. It is not initially an eligible source dependency
    endpoint, for ANY selected-colour set C. -/
private def sourceNeutralRay : Term σ := .var 0

private def sourceNegativeG : Term σ :=
  .app (.colour false 0 rfl) (fun _ => .var 0)

/-- No copying or refreshing the original constellation creates a
    source dependency edge at its UNPOLARISED X port.
    The later coloured ray is an effect of a previous substitution. -/
theorem original_g_link_not_admissible
    (C : Bool → Nat → Prop) :
    ¬ Dual C sourceNeutralRay sourceNegativeG := by
  rintro ⟨hleft, _, _⟩
  exact hleft

/-- Yet AFTER the first f-interaction exposes +g, the intended
    g-connection becomes eligible by existential duality.
    This is a dynamic NEW edge, not a static original-Φ edge. -/
private def allG : Bool → Nat → Prop :=
  fun _ f => f = 0

private def afterWitness : Nat → Term σ
  | 0 => .app (.colour false 0 rfl) (fun _ => .var 2)
  | 1 => .var 2
  | x => .var x

theorem exposed_g_link_is_matchable :
    Dual allG posG minusGPosG := by
  refine ⟨Or.inl rfl, Or.inl rfl, afterWitness, ?_⟩
  rfl

/-- The compatible-opposite OUTER heads +g and -g are handled here by
    equating their two arguments with ORIGINAL OCCURRENCES renamed
    into distinct variable scopes. This is OUR proposed equation,
    not the thesis's fully erased §49.27 equation. -/
def argumentEquation : ScopedEquation σ (Fin 2) :=
  ⟨.var (0 : Fin 2) 0,
   ScopedTerm.fromTerm (1 : Fin 2) posG⟩

/-- Principal ordinary unifier of X_left = +g(X_right). -/
private def μ : Fin 2 → Nat → ScopedTerm σ (Fin 2) :=
  fun v x =>
    if v = (0 : Fin 2) ∧ x = 0 then
      ScopedTerm.fromTerm (1 : Fin 2) posG
    else .var v x

private theorem μ_solves :
    ScopedEquation.Satisfied μ argumentEquation := by
  rfl

/-- Any solution must bind X_left to +g of X_right's image. -/
private theorem every_solution_left
    (η : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (hη : ScopedEquation.Satisfied η argumentEquation) :
    η (0 : Fin 2) 0 =
      ScopedTerm.app (.colour true 0 rfl)
        (fun _ => η (1 : Fin 2) 0) := by
  exact hη

/-- This one-edge proposed space-to-space argument equation has
    an actual principal unifier in the existing source-level
    mathematical interface. We are not asserting that §51.9
    ever invokes it. -/
def principal : ScopedEquation.PrincipalUnifier argumentEquation where
  substitution := μ
  solves := μ_solves
  principal := by
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases h : v = (0 : Fin 2) ∧ x = 0
    · have hv : v = (0 : Fin 2) := h.1
      have hx : x = 0 := h.2
      subst v
      subst x
      change η (0 : Fin 2) 0 =
        ScopedTerm.subst η (μ (0 : Fin 2) 0)
      rw [every_solution_left η hη]
      rfl
    · change η v x = ScopedTerm.subst η (μ v x)
      simp [μ, h, ScopedTerm.subst]

/-- The leftover neutral ray a of the second intermediate star
    is invariant under ALL possible substitutions, regardless
    of coloured-unifier orientation or an occurs-check strategy. -/
theorem ground_survivor_invariant
    (η : Fin 2 → Nat → ScopedTerm σ (Fin 2)) :
    ScopedTerm.subst η
      (ScopedTerm.fromTerm (1 : Fin 2) a) =
        ScopedTerm.fromTerm (1 : Fin 2) a := by
  simp [a, σ, ScopedTerm.fromTerm, ScopedTerm.subst]
  all_goals
    funext i
    exact Fin.elim0 i

/-- A candidate one-step result is the single indexed ray [a].
    This is a typed *output candidate*, not a source execution trace. -/
def proposedResult : Fin 1 → ScopedTerm σ (Fin 2) :=
  fun _ => ScopedTerm.subst μ
    (ScopedTerm.fromTerm (1 : Fin 2) a)

theorem proposedResult_eq_a :
    proposedResult (0 : Fin 1) =
      ScopedTerm.fromTerm (1 : Fin 2) a := by
  exact ground_survivor_invariant μ

end TranscendentalSyntax.SourceStellar.SpaceToSpaceCandidate
