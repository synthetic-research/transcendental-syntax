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
  sourceTemplate : Fin 3
  sourcePosition : Nat
  value : ScopedTerm σ (Fin 2)

/-- Substitution cannot silently overwrite the source occurrence or
    source port identity. Its only effect is on the value. -/
def OriginPort.apply (θ : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (p : OriginPort) : OriginPort :=
  { p with value := ScopedTerm.subst θ p.value }

theorem OriginPort.apply_sourceTemplate
    (θ : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (p : OriginPort) :
    (p.apply θ).sourceTemplate = p.sourceTemplate := by
  rfl

theorem OriginPort.apply_position
    (θ : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (p : OriginPort) :
    (p.apply θ).sourcePosition = p.sourcePosition := by
  rfl

/-- Source occurrence 1, ray position 0 of [Y,+f(Y)] is free
    before the chosen interaction. The ray is an uncoloured variable. -/
def before : OriginPort where
  sourceTemplate := 1
  sourcePosition := 0
  value := .var 1 0

/-- The explicit stage transition applies the verified principal
    substitution to that SAME labelled free port. -/
def after : OriginPort := before.apply firstPrincipal.substitution

theorem original_port_stable :
    after.sourceTemplate = before.sourceTemplate ∧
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


/-!
## Two alternative f-interactions from the exact §51.18 reference

The same source -f(+g(X)) can interact with either [+f(Y),Y]
or [+f(Z),-g(Z),a] using different fresh right-star occurrences.
We do NOT identify their histories: these are two *branches*,
not an already-glued source diagram. The labels below are source
TEMPLATE indices and ports, not unique history/diagram IDs.
-/

private def constantA : Term σ := .app (.plain 2) Fin.elim0

private def referenceThird : Star σ 3 :=
  fun j =>
    if j.val = 0 then minusG
    else if j.val = 1 then plusF
    else constantA

/-- The original three source star templates in their indexed order. -/
def referencePhi : FiniteConstellation σ 3 :=
  fun i =>
    if i.val = 0 then ⟨1, referenceLeft⟩
    else if i.val = 1 then ⟨2, referenceRight⟩
    else ⟨3, referenceThird⟩

theorem reference_first :
    referencePhi (0 : Fin 3) = ⟨1, referenceLeft⟩ := by
  rfl

theorem reference_second :
    referencePhi (1 : Fin 3) = ⟨2, referenceRight⟩ := by
  rfl

theorem reference_third :
    referencePhi (2 : Fin 3) = ⟨3, referenceThird⟩ := by
  rfl

/-- The nonselected -g(Z) ray of the third source star, before
    a separate first f-interaction of a FRESH copy of the left
    source star with a FRESH occurrence of the third source star. -/
def thirdBeforeG : OriginPort where
  sourceTemplate := 2
  sourcePosition := 0
  value := ScopedTerm.fromTerm (1 : Fin 2) minusG

def thirdAfterG : OriginPort :=
  thirdBeforeG.apply firstPrincipal.substitution

theorem third_g_becomes_nested :
    thirdAfterG.value =
      ScopedTerm.app (.colour false 1 (Or.inr rfl))
        (fun _ =>
          ScopedTerm.app (.colour true 1 (Or.inr rfl))
            (fun _ => .var (0 : Fin 2) 0)) := by
  rfl

/-- The neutral a ray is retained at source-template port (2,2). -/
def thirdBeforeA : OriginPort where
  sourceTemplate := 2
  sourcePosition := 2
  value := ScopedTerm.fromTerm (1 : Fin 2) constantA

def thirdAfterA : OriginPort :=
  thirdBeforeA.apply firstPrincipal.substitution

theorem third_ground_port_stable :
    thirdAfterA.sourceTemplate = (2 : Fin 3) ∧
    thirdAfterA.sourcePosition = 2 := by
  exact ⟨rfl, rfl⟩

theorem third_ground_value_stable :
    thirdAfterA.value = thirdBeforeA.value := by
  simp [thirdAfterA, thirdBeforeA, OriginPort.apply,
    constantA, ScopedTerm.fromTerm, ScopedTerm.subst]
  all_goals
    funext i
    exact Fin.elim0 i

/-- Branch 0 has a single generated +g ray; branch 1 has the
    generated -g(+g(X)) ray AND the surviving neutral a ray.
    Branch indices are separate to preserve *multiplicity* here,
    but do not yet express the complete diagram-equivalence class. -/
def firstBranch : Fin 1 → OriginPort :=
  fun _ => after

def secondBranch : Fin 2 → OriginPort :=
  fun j => if j.val = 0 then thirdAfterG else thirdAfterA

theorem firstBranch_output :
    (firstBranch 0).value =
      ScopedTerm.app (.colour true 1 (Or.inr rfl))
        (fun _ => .var (0 : Fin 2) 0) := by
  exact after_is_positive_g

theorem secondBranch_output_g :
    (secondBranch 0).value = thirdAfterG.value := by
  rfl

theorem secondBranch_output_a :
    (secondBranch 1).value = thirdBeforeA.value := by
  exact third_ground_value_stable

theorem branch_origin_templates_distinct :
    (firstBranch 0).sourceTemplate ≠
      (secondBranch 0).sourceTemplate := by
  decide

/-- The newly generated rays from the two first-stage branches
    are alpha-dual, even though the corresponding original neutral
    X port was NOT a dependency-graph endpoint. -/
private def minusGOfPlusG : Term σ :=
  .app (.colour false 1 (Or.inr rfl)) (fun _ => plusG)

private def intermediateWitness : Nat → Term σ
  | 0 => .app (.colour false 1 (Or.inr rfl))
      (fun _ => .var 2)
  | 1 => .var 2
  | n => .var n

theorem firstStage_rays_matchable :
    Dual allColours plusG minusGOfPlusG := by
  refine ⟨Or.inl trivial, Or.inl trivial,
    intermediateWitness, ?_⟩
  rfl


/-!
## A minimal genuine stage-numbered finite PORT state (NOT a diagram)

The next structure records source-template ports and their surviving
scoped terms, then deletes exactly the consumed selected ports and
substitutes into the remaining port values. This makes the first
transition a typed state transformation instead of an informal
after/before witness.

No source dependency graph, complete diagram-history, clone IDs or
saturation predicate is asserted: those are separate proof gates.
-/

structure PortStage (κ : Type) where
  stageNumber : Nat
  templateIndex : κ → Fin 3
  originalPosition : κ → Nat
  rays : κ → Option (ScopedTerm σ (Fin 2))

/-- Proposed stage transition: consume the chosen ports and apply the
    substitution to all remaining port values. It never creates a new
    *port identifier*; what can emerge is NEW POLARITY on an old port. -/
def PortStage.advance {κ : Type}
    (s : PortStage κ)
    (consume : κ → Bool)
    (θ : Fin 2 → Nat → ScopedTerm σ (Fin 2)) :
    PortStage κ where
  stageNumber := s.stageNumber + 1
  templateIndex := s.templateIndex
  originalPosition := s.originalPosition
  rays := fun k =>
    if consume k then none
    else (s.rays k).map (ScopedTerm.subst θ)

theorem PortStage.advance_template {κ : Type}
    (s : PortStage κ) (consume : κ → Bool)
    (θ : Fin 2 → Nat → ScopedTerm σ (Fin 2)) (k : κ) :
    (s.advance consume θ).templateIndex k =
      s.templateIndex k := by
  rfl

theorem PortStage.advance_position {κ : Type}
    (s : PortStage κ) (consume : κ → Bool)
    (θ : Fin 2 → Nat → ScopedTerm σ (Fin 2)) (k : κ) :
    (s.advance consume θ).originalPosition k =
      s.originalPosition k := by
  rfl

theorem PortStage.advance_consumed {κ : Type}
    (s : PortStage κ) (consume : κ → Bool)
    (θ : Fin 2 → Nat → ScopedTerm σ (Fin 2)) (k : κ)
    (hk : consume k = true) :
    (s.advance consume θ).rays k = none := by
  simp [PortStage.advance, hk]

theorem PortStage.advance_survivor {κ : Type}
    (s : PortStage κ) (consume : κ → Bool)
    (θ : Fin 2 → Nat → ScopedTerm σ (Fin 2)) (k : κ)
    (hk : consume k = false)
    (t : ScopedTerm σ (Fin 2))
    (ht : s.rays k = some t) :
    (s.advance consume θ).rays k =
      some (ScopedTerm.subst θ t) := by
  simp [PortStage.advance, hk, ht]

/-- Exactly the source's two selected f-ports and one neutral
    survivor, with globally stable indexed port identifiers:
      0 = (-f(+g(X_L)), source template 0, ray 0)
      1 = (Y_R,          source template 1, ray 0)
      2 = (+f(Y_R),      source template 1, ray 1).
    This is a PORT STATE and deliberately not a source diagram. -/
def beforeF : PortStage (Fin 3) where
  stageNumber := 0
  templateIndex := fun k => if k.val = 0 then 0 else 1
  originalPosition := fun k => if k.val = 2 then 1 else 0
  rays := fun k =>
    if k.val = 0 then
      some (ScopedTerm.fromTerm (0 : Fin 2) minusFOfPlusG)
    else if k.val = 1 then some (.var (1 : Fin 2) 0)
    else some (ScopedTerm.fromTerm (1 : Fin 2) plusF)

private def consumeSelectedF : Fin 3 → Bool :=
  fun k => if k.val = 1 then false else true

def afterF : PortStage (Fin 3) :=
  beforeF.advance consumeSelectedF firstPrincipal.substitution

theorem afterF_stage_is_one : afterF.stageNumber = 1 := by
  rfl

theorem beforeF_neutral_survivor :
    beforeF.rays (1 : Fin 3) =
      some (.var (1 : Fin 2) 0) := by
  rfl

theorem afterF_consumed_left :
    afterF.rays (0 : Fin 3) = none := by
  rfl

theorem afterF_consumed_right :
    afterF.rays (2 : Fin 3) = none := by
  rfl

theorem afterF_exposed_survivor :
    afterF.rays (1 : Fin 3) =
      some (ScopedTerm.app (.colour true 1 (Or.inr rfl))
        (fun _ => .var (0 : Fin 2) 0)) := by
  rfl

theorem afterF_survivor_identity :
    afterF.templateIndex (1 : Fin 3) =
      beforeF.templateIndex (1 : Fin 3) ∧
    afterF.originalPosition (1 : Fin 3) =
      beforeF.originalPosition (1 : Fin 3) := by
  exact ⟨rfl, rfl⟩

end TranscendentalSyntax.SourceStellar.DynamicPortExposure
