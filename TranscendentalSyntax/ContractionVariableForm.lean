import TranscendentalSyntax.ContractionFreePortValues
import TranscendentalSyntax.ContractionScopes
import TranscendentalSyntax.ContractionSequence
import TranscendentalSyntax.ContractionTwoStep

/-!
# Contraction keeps bare variables bare under variable-valued unifiers

A shape result for ES2022's nondeleting Φ+φ step (Def 2.22): when the
selected edge's principal unifier sends every variable to a variable, each free
ray that is a bare variable stays one after the step
(`DiagramOver.contractEdge_forward_variableForm`), and the constructor skeleton
of every free ray is unchanged (`DiagramOver.contractEdge_forward_variableSkeleton`).
Both compose along two steps, and, given variable-valued unifiers in both
orders, the two orders give free rays with the same skeleton
(`DiagramOver.TwoStepContraction.variableSkeleton_crossOrder`). The step also
keeps the skeleton of every surviving equation
(`DiagramOver.contractEdge_underlyingEquation_variableSkeleton`), so when the
second edge's two sides have the same skeleton, the second unifier is
variable-valued too (`DiagramOver.TwoStepContraction.second_variableValued`).
More generally, a diagram whose every equation has two sides with the same
skeleton (`DiagramOver.SkeletonBalanced`) stays so after any step, so along any
sequence of moves every unifier is variable-valued, every free ray keeps its
skeleton, and bare variables stay bare (`ContractionStage.Reaches.skeletonBalanced`,
`ContractionStage.Reaches.variableSkeleton`, `ContractionStage.Reaches.variableForm`):
a term is a bare variable exactly when its skeleton is one
(`ScopedTerm.variableForm_iff_skeleton`).

When does a principal unifier send variables to variables? Exactly when the
equation has some solution that does
(`ScopedEquation.PrincipalUnifier.variableValued_of_solution`), and that holds
exactly when the two sides have the same skeleton
(`ScopedEquation.variableValued_solution_iff_skeleton`).

Source scope:
- **Exactness.** ES2022 Def 3.9 calls a constellation exact when every equation
  its dependency graph induces has the shape `t = t`. Lemma 3.13 states
  `Diags_A(Φ) = CSatDiags_A(Φ)` for an exact Φ. Its proof shows every diagram
  correct, remarking that the solution of a diagram's problem "must always be a
  renaming": a substitution replacing variables by variables, in the sense of
  Notation 2.4. Edge by edge, this is `DiagramOver.variableValued_of_exactEdge`:
  at an edge whose two rays have the same underlying term, every principal
  unifier is variable-valued. Variable-valued is not a bijective renaming
  (`VariablePermutation`): it need not be injective (`f(X, Y) = f(Z, Z)` has
  variable-valued solutions identifying `X` and `Y`), and nothing here shows
  that a diagram's solution keeps distinct variables distinct. Exactness of
  whole constellations, and the content of Lemma 3.13's proof, are in
  `ExactConstellations`.
- **What is not claimed.** Variable form says nothing about which variables
  two free rays share, so it is not output equivalence or confluence; and the
  cross-order statement is conditional on variable-valued unifiers in both
  orders. Nothing here concerns the execution.

Adapted from #77, which proved these for its repeated-occurrence fixture
(`Calibration.RepeatedLeafVariableForm`).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Bare variables and skeletons -/

/-- A term is a **bare variable**. -/
def ScopedTerm.VariableForm {V : Type} : ScopedTerm σ V → Prop
  | .var _ _ => True
  | .app _ _ => False

/-- A substitution is **variable-valued**: it sends every variable to a
variable. -/
def ScopedTerm.VariableValued {V : Type} (θ : V → Nat → ScopedTerm σ V) : Prop :=
  ∀ v x, ScopedTerm.VariableForm (θ v x)

/-- The **skeleton** of a term: every variable replaced by one marker, every
constructor, colour and polarity kept. -/
def ScopedTerm.VariableSkeleton {V : Type} : ScopedTerm σ V → ScopedTerm σ Unit
  | .var _ _ => .var () 0
  | .app head args => .app head (fun i => VariableSkeleton (args i))

/-- A term is a bare variable exactly when its skeleton is the marker. -/
theorem ScopedTerm.variableForm_iff_skeleton {V : Type} (t : ScopedTerm σ V) :
    ScopedTerm.VariableForm t ↔ ScopedTerm.VariableSkeleton t = .var () 0 := by
  cases t with
  | var => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | app head args => exact ⟨False.elim, fun h => nomatch h⟩

theorem ScopedTerm.variableForm_of_subst {V : Type} (θ : V → Nat → ScopedTerm σ V)
    (t : ScopedTerm σ V) (h : ScopedTerm.VariableForm (ScopedTerm.subst θ t)) :
    ScopedTerm.VariableForm t := by
  cases t with
  | var => trivial
  | app => exact h

theorem ScopedTerm.variableForm_subst {V : Type} {θ : V → Nat → ScopedTerm σ V}
    (hθ : ScopedTerm.VariableValued θ) {t : ScopedTerm σ V}
    (ht : ScopedTerm.VariableForm t) :
    ScopedTerm.VariableForm (ScopedTerm.subst θ t) := by
  cases t with
  | var v x => exact hθ v x
  | app => exact ht.elim

/-- A variable-valued substitution keeps the skeleton. -/
theorem ScopedTerm.variableSkeleton_subst {V : Type} {θ : V → Nat → ScopedTerm σ V}
    (hθ : ScopedTerm.VariableValued θ) (t : ScopedTerm σ V) :
    ScopedTerm.VariableSkeleton (ScopedTerm.subst θ t) = ScopedTerm.VariableSkeleton t := by
  induction t with
  | var v x =>
      have h := hθ v x
      change ScopedTerm.VariableSkeleton (θ v x) = _
      cases hval : θ v x with
      | var => rfl
      | app => rw [hval] at h; exact h.elim
  | app head args ih =>
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- A substitution sending every variable to one variable sends a term to its
skeleton, with that variable in place of the marker. -/
theorem ScopedTerm.subst_constant_eq_skeleton {V : Type} (anchor : V)
    (t : ScopedTerm σ V) :
    ScopedTerm.subst (fun _ _ => ScopedTerm.var anchor 0) t =
      ScopedTerm.substAcross (fun (_ : Unit) (_ : Nat) => ScopedTerm.var anchor 0)
        (ScopedTerm.VariableSkeleton t) := by
  induction t with
  | var => rfl
  | app head args ih => exact congrArg (ScopedTerm.app head) (funext ih)

/-- Re-scoping a source term does not change its skeleton. -/
theorem ScopedTerm.variableSkeleton_fromTerm {V W : Type} (v : V) (w : W)
    (t : Term σ) :
    ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm v t) =
      ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm w t) := by
  induction t with
  | var => rfl
  | app head args ih => exact congrArg (ScopedTerm.app head) (funext ih)

private theorem ScopedTerm.variableSkeleton_fromTerm_toSource {V W : Type}
    (code : ScopeCode V) (w : W) (t : ScopedTerm σ V) :
    ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm w (t.toSource code)) =
      ScopedTerm.VariableSkeleton t := by
  induction t with
  | var => rfl
  | app head args ih => exact congrArg (ScopedTerm.app head) (funext ih)

private theorem ScopedTerm.variableForm_fromTerm_toSource {V W : Type}
    (code : ScopeCode V) (w : W) (t : ScopedTerm σ V) :
    ScopedTerm.VariableForm (ScopedTerm.fromTerm w (t.toSource code)) ↔
      ScopedTerm.VariableForm t := by
  cases t <;> rfl

private theorem ScopedTerm.variableForm_fromTerm {V W : Type} (v : V) (w : W)
    (t : Term σ) :
    ScopedTerm.VariableForm (ScopedTerm.fromTerm v t) ↔
      ScopedTerm.VariableForm (ScopedTerm.fromTerm w t) := by
  cases t <;> rfl

/-! ## Variable-valued principal unifiers -/

/-- **A principal unifier is variable-valued when some solution is**: the
solution is an instance of it, and an instance of a constructor is never a
variable. -/
theorem ScopedEquation.PrincipalUnifier.variableValued_of_solution {V : Type}
    {q : ScopedEquation σ V} (u : ScopedEquation.PrincipalUnifier q)
    (θ : V → Nat → ScopedTerm σ V) (hθ : ScopedEquation.Satisfied θ q)
    (hv : ScopedTerm.VariableValued θ) :
    ScopedTerm.VariableValued u.substitution := by
  obtain ⟨μ, hμ⟩ := u.principal θ hθ
  intro v x
  exact ScopedTerm.variableForm_of_subst μ (u.substitution v x) (by
    rw [← hμ v x]
    exact hv v x)

/-- **An equation has a variable-valued solution exactly when its two sides
have the same skeleton**, in a nonempty scope. -/
theorem ScopedEquation.variableValued_solution_iff_skeleton {V : Type}
    (q : ScopedEquation σ V) (anchor : V) :
    (∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ q ∧ ScopedTerm.VariableValued θ) ↔
      ScopedTerm.VariableSkeleton q.lhs = ScopedTerm.VariableSkeleton q.rhs := by
  constructor
  · rintro ⟨θ, hsolves, hv⟩
    rw [← ScopedTerm.variableSkeleton_subst hv q.lhs,
      ← ScopedTerm.variableSkeleton_subst hv q.rhs]
    exact congrArg ScopedTerm.VariableSkeleton hsolves
  · intro heq
    refine ⟨fun _ _ => ScopedTerm.var anchor 0, ?_, fun _ _ => trivial⟩
    change ScopedTerm.subst (fun _ _ => ScopedTerm.var anchor 0) q.lhs =
      ScopedTerm.subst (fun _ _ => ScopedTerm.var anchor 0) q.rhs
    rw [ScopedTerm.subst_constant_eq_skeleton anchor q.lhs,
      ScopedTerm.subst_constant_eq_skeleton anchor q.rhs, heq]

/-- Equal skeletons force every principal unifier to be variable-valued. -/
theorem ScopedEquation.PrincipalUnifier.variableValued_of_skeleton {V : Type}
    {q : ScopedEquation σ V} (u : ScopedEquation.PrincipalUnifier q) (anchor : V)
    (hs : ScopedTerm.VariableSkeleton q.lhs = ScopedTerm.VariableSkeleton q.rhs) :
    ScopedTerm.VariableValued u.substitution := by
  obtain ⟨θ, hθ, hv⟩ := (ScopedEquation.variableValued_solution_iff_skeleton q anchor).mpr hs
  exact u.variableValued_of_solution θ hθ hv

/-- **At an exact edge, every principal unifier is variable-valued.** The two
rays of the edge have the same underlying term, so the equation equates two
renamings of one term: the per-edge content of "the solution must always be a
renaming" in the proof of ES2022 Lemma 3.13, with renaming in the sense of
Notation 2.4 (variables to variables, not necessarily injectively). -/
theorem DiagramOver.variableValued_of_exactEdge {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (hexact : Term.underlying (δ.diagram.presentation.map.edge e).left.value =
      Term.underlying (δ.diagram.presentation.map.edge e).right.value)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e)) :
    ScopedTerm.VariableValued u.substitution := by
  refine u.variableValued_of_skeleton (δ.diagram.presentation.graph.source e) ?_
  change ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm _ _) =
    ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm _ _)
  rw [hexact]
  exact ScopedTerm.variableSkeleton_fromTerm _ _ _

/-! ## The step -/

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **A bare-variable free ray stays a bare variable** after a contraction step
whose principal unifier is variable-valued, whether it is at an end of the
contracted edge or untouched. -/
theorem DiagramOver.contractEdge_forward_variableForm (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (ho : δ.ObjectiveLinks) (hc : δ.correct2022)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e))
    (hv : ScopedTerm.VariableValued u.substitution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hp : ScopedTerm.VariableForm (δ.freeRayTerm p)) :
    ScopedTerm.VariableForm ((δ.contractEdge hi ho hc e u).freeRayTerm
      ((δ.contractEdgeFreePortBijection hi ho hc e u).forward p)) := by
  classical
  rcases δ.contractEdge_forward_freeRayTerm hi ho hc e u p with
    ⟨_, hvalue⟩ | ⟨_, hvalue⟩
  · rw [hvalue, ScopedTerm.variableForm_fromTerm_toSource]
    exact ScopedTerm.variableForm_subst hv hp
  · rw [hvalue]
    exact (ScopedTerm.variableForm_fromTerm _ p.val.vertex _).mpr hp

/-- **The skeleton of every free ray is unchanged** by a contraction step whose
principal unifier is variable-valued. -/
theorem DiagramOver.contractEdge_forward_variableSkeleton (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (ho : δ.ObjectiveLinks) (hc : δ.correct2022)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e))
    (hv : ScopedTerm.VariableValued u.substitution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    ScopedTerm.VariableSkeleton ((δ.contractEdge hi ho hc e u).freeRayTerm
      ((δ.contractEdgeFreePortBijection hi ho hc e u).forward p)) =
      ScopedTerm.VariableSkeleton (δ.freeRayTerm p) := by
  classical
  rcases δ.contractEdge_forward_freeRayTerm hi ho hc e u p with
    ⟨_, hvalue⟩ | ⟨_, hvalue⟩
  · rw [hvalue, ScopedTerm.variableSkeleton_fromTerm_toSource]
    exact ScopedTerm.variableSkeleton_subst hv _
  · rw [hvalue]
    exact ScopedTerm.variableSkeleton_fromTerm _ p.val.vertex _

/-- A cross-scope substitution by variables keeps the skeleton. -/
private theorem ScopedTerm.variableSkeleton_substAcross {V W : Type}
    {θ : V → Nat → ScopedTerm σ W} (hθ : ∀ v x, ScopedTerm.VariableForm (θ v x))
    (t : ScopedTerm σ V) :
    ScopedTerm.VariableSkeleton (ScopedTerm.substAcross θ t) =
      ScopedTerm.VariableSkeleton t := by
  induction t with
  | var v x =>
      have h := hθ v x
      change ScopedTerm.VariableSkeleton (θ v x) = _
      cases hval : θ v x with
      | var => rfl
      | app => rw [hval] at h; exact h.elim
  | app head args ih =>
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- With a variable-valued unifier, the step's forward map sends variables to
variables. -/
private theorem DiagramOver.contractEdgeForward_variableForm (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (hv : ScopedTerm.VariableValued u.substitution) (v : Fin δ.diagram.presentation.graph.vertexCount)
    (x : Nat) : ScopedTerm.VariableForm (δ.contractEdgeForward e₀ u v x) := by
  unfold DiagramOver.contractEdgeForward
  split
  · rw [ScopedTerm.variableForm_fromTerm_toSource]
    exact hv v x
  · trivial

/-- **The skeleton of every surviving equation is unchanged** by a contraction
step whose principal unifier is variable-valued. -/
theorem DiagramOver.contractEdge_underlyingEquation_variableSkeleton (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (ho : δ.ObjectiveLinks) (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (hv : ScopedTerm.VariableValued u.substitution)
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount) :
    ScopedTerm.VariableSkeleton ((δ.contractEdge hi ho hc e₀ u).underlyingEquation e).lhs =
        ScopedTerm.VariableSkeleton (δ.underlyingEquation
          ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edge.forward e).val).lhs ∧
      ScopedTerm.VariableSkeleton ((δ.contractEdge hi ho hc e₀ u).underlyingEquation e).rhs =
        ScopedTerm.VariableSkeleton (δ.underlyingEquation
          ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edge.forward e).val).rhs := by
  obtain ⟨hl, hr⟩ := δ.contractEdgeForward_underlyingEquation hi ho hc e₀ u e
  have hF := δ.contractEdgeForward_variableForm e₀ u hv
  exact ⟨(congrArg ScopedTerm.VariableSkeleton hl).symm.trans
      (ScopedTerm.variableSkeleton_substAcross hF _),
    (congrArg ScopedTerm.VariableSkeleton hr).symm.trans
      (ScopedTerm.variableSkeleton_substAcross hF _)⟩

/-! ## Two steps, and the two orders -/

/-- **The second unifier is variable-valued** when the first is and the second
edge's two sides have the same skeleton: the first step keeps that skeleton. -/
theorem DiagramOver.TwoStepContraction.second_variableValued
    {δ : DiagramOver Ψ A} {h : δ.ContractionDomain}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount} {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction h e₀ e₁ hne)
    (h₀ : ScopedTerm.VariableValued w.first.substitution)
    (hs : ScopedTerm.VariableSkeleton (δ.underlyingEquation e₁).lhs =
      ScopedTerm.VariableSkeleton (δ.underlyingEquation e₁).rhs) :
    ScopedTerm.VariableValued w.second.substitution := by
  have hfwd : ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edge.forward
      (δ.contractEdgeSurvivorEdge h e₀ e₁ hne w.first)).val = e₁ := by
    unfold DiagramOver.contractEdgeSurvivorEdge
    rw [(δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edge.rightInv]
  obtain ⟨hl, hr⟩ := δ.contractEdge_underlyingEquation_variableSkeleton h.rayInjective
    h.objectiveLinks h.correct e₀ w.first h₀ (δ.contractEdgeSurvivorEdge h e₀ e₁ hne w.first)
  rw [hfwd] at hl hr
  exact w.second.variableValued_of_skeleton
    ((δ.contractEdge h.rayInjective h.objectiveLinks h.correct e₀ w.first).diagram.presentation.graph.source
      (δ.contractEdgeSurvivorEdge h e₀ e₁ hne w.first))
    (hl.trans (hs.trans hr.symm))

/-- Along two steps with variable-valued unifiers, a bare-variable free ray
stays a bare variable. -/
theorem DiagramOver.TwoStepContraction.variableForm_after_two_steps
    {δ : DiagramOver Ψ A} {h : δ.ContractionDomain}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount} {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction h e₀ e₁ hne)
    (h₀ : ScopedTerm.VariableValued w.first.substitution)
    (h₁ : ScopedTerm.VariableValued w.second.substitution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hp : ScopedTerm.VariableForm (δ.freeRayTerm p)) :
    ScopedTerm.VariableForm (w.finalDiagram.freeRayTerm (w.freePortBijection.forward p)) :=
  w.middle.contractEdge_forward_variableForm w.middle_inDomain.rayInjective
    w.middle_inDomain.objectiveLinks w.middle_inDomain.correct
    (δ.contractEdgeSurvivorEdge h e₀ e₁ hne w.first) w.second h₁ _
    (δ.contractEdge_forward_variableForm h.rayInjective h.objectiveLinks h.correct e₀
      w.first h₀ p hp)

/-- Along two steps with variable-valued unifiers, the skeleton of every free
ray is unchanged. -/
theorem DiagramOver.TwoStepContraction.variableSkeleton_after_two_steps
    {δ : DiagramOver Ψ A} {h : δ.ContractionDomain}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount} {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction h e₀ e₁ hne)
    (h₀ : ScopedTerm.VariableValued w.first.substitution)
    (h₁ : ScopedTerm.VariableValued w.second.substitution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    ScopedTerm.VariableSkeleton (w.finalDiagram.freeRayTerm (w.freePortBijection.forward p)) =
      ScopedTerm.VariableSkeleton (δ.freeRayTerm p) :=
  (w.middle.contractEdge_forward_variableSkeleton w.middle_inDomain.rayInjective
    w.middle_inDomain.objectiveLinks w.middle_inDomain.correct
    (δ.contractEdgeSurvivorEdge h e₀ e₁ hne w.first) w.second h₁ _).trans
    (δ.contractEdge_forward_variableSkeleton h.rayInjective h.objectiveLinks h.correct e₀
      w.first h₀ p)

/-- **If the unifiers are variable-valued in both orders**, contracting two
edges in either order gives each free ray the same skeleton. This is a
conditional statement about skeletons: it forgets which variables the free rays
share, so it is not output equivalence. -/
theorem DiagramOver.TwoStepContraction.variableSkeleton_crossOrder
    {δ : DiagramOver Ψ A} {h : δ.ContractionDomain}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount} (hne : e₁ ≠ e₀)
    (w₀₁ : δ.TwoStepContraction h e₀ e₁ hne)
    (w₁₀ : δ.TwoStepContraction h e₁ e₀ hne.symm)
    (h₀ : ScopedTerm.VariableValued w₀₁.first.substitution)
    (h₁ : ScopedTerm.VariableValued w₀₁.second.substitution)
    (k₀ : ScopedTerm.VariableValued w₁₀.first.substitution)
    (k₁ : ScopedTerm.VariableValued w₁₀.second.substitution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    ScopedTerm.VariableSkeleton
        (w₀₁.finalDiagram.freeRayTerm (w₀₁.freePortBijection.forward p)) =
      ScopedTerm.VariableSkeleton
        (w₁₀.finalDiagram.freeRayTerm (w₁₀.freePortBijection.forward p)) :=
  (w₀₁.variableSkeleton_after_two_steps h₀ h₁ p).trans
    (w₁₀.variableSkeleton_after_two_steps k₀ k₁ p).symm

/-! ## Along a contraction sequence -/

/-- A diagram is **skeleton-balanced**: the two sides of each of its equations
have the same skeleton. -/
def DiagramOver.SkeletonBalanced (δ : DiagramOver Ψ A) : Prop :=
  ∀ e, ScopedTerm.VariableSkeleton (δ.underlyingEquation e).lhs =
    ScopedTerm.VariableSkeleton (δ.underlyingEquation e).rhs

/-- On a balanced diagram every principal unifier is variable-valued. -/
theorem DiagramOver.SkeletonBalanced.variableValued {δ : DiagramOver Ψ A}
    (h : δ.SkeletonBalanced) (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e)) :
    ScopedTerm.VariableValued u.substitution :=
  u.variableValued_of_skeleton (δ.diagram.presentation.graph.source e) (h e)

/-- **A contraction step keeps a diagram balanced**: its unifier is
variable-valued, so every surviving equation keeps its skeletons. -/
theorem DiagramOver.SkeletonBalanced.contractEdge {δ : DiagramOver Ψ A}
    (h : δ.SkeletonBalanced) (hi : DiagramRayInjective δ) (ho : δ.ObjectiveLinks)
    (hc : δ.correct2022) (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.contractEdge hi ho hc e₀ u).SkeletonBalanced := fun e => by
  obtain ⟨hl, hr⟩ := δ.contractEdge_underlyingEquation_variableSkeleton hi ho hc e₀ u
    (h.variableValued e₀ u) e
  exact hl.trans ((h _).trans hr.symm)

/-- **A balanced stage stays balanced along any sequence of moves.** -/
theorem ContractionStage.Reaches.skeletonBalanced {s t : ContractionStage σ A}
    {i : IndexBijection s.FreePorts t.FreePorts} {n : Nat} (h : s.Reaches t i n) :
    s.diagram.SkeletonBalanced → t.diagram.SkeletonBalanced := by
  induction h with
  | refl => exact id
  | cons m _ ih =>
      intro hs
      exact ih (hs.contractEdge _ _ _ m.step.edge m.step.unifier)

/-- **From a balanced stage, every free ray keeps its skeleton** along any
sequence of moves, whatever the principal unifiers chosen. -/
theorem ContractionStage.Reaches.variableSkeleton {s t : ContractionStage σ A}
    {i : IndexBijection s.FreePorts t.FreePorts} {n : Nat} (h : s.Reaches t i n) :
    s.diagram.SkeletonBalanced → ∀ p : s.FreePorts,
      ScopedTerm.VariableSkeleton (t.diagram.freeRayTerm (i.forward p)) =
        ScopedTerm.VariableSkeleton (s.diagram.freeRayTerm p) := by
  induction h with
  | refl => exact fun _ _ => rfl
  | cons m _ ih =>
      intro hs p
      exact (ih (hs.contractEdge _ _ _ m.step.edge m.step.unifier) _).trans
        (DiagramOver.contractEdge_forward_variableSkeleton _ _ _ _ m.step.edge m.step.unifier
          (hs.variableValued m.step.edge m.step.unifier) p)

/-- **From a balanced stage, a bare-variable free ray stays a bare variable**
along any sequence of moves: its skeleton stays the marker
(`ScopedTerm.variableForm_iff_skeleton`). -/
theorem ContractionStage.Reaches.variableForm {s t : ContractionStage σ A}
    {i : IndexBijection s.FreePorts t.FreePorts} {n : Nat} (h : s.Reaches t i n) :
    s.diagram.SkeletonBalanced → ∀ p : s.FreePorts,
      ScopedTerm.VariableForm (s.diagram.freeRayTerm p) →
        ScopedTerm.VariableForm (t.diagram.freeRayTerm (i.forward p)) :=
  fun hs p hp => (ScopedTerm.variableForm_iff_skeleton _).mpr
    ((h.variableSkeleton hs p).trans ((ScopedTerm.variableForm_iff_skeleton _).mp hp))

end TranscendentalSyntax.SourceStellar
