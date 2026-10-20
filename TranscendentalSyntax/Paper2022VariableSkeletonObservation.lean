import TranscendentalSyntax.Paper2022VariableFreeShape

/-!
# Coloured constructor-skeleton invariance under actual source fusion

Variable-valued principal edge unifiers can rename/identify source
variables, but cannot add or erase constructors. This file proves
exact invariance of the entire FULLY COLOURED constructor skeleton
along actual nondeleting source Φ+φ contraction, indexed by genuine
free occurrence ports and across genuinely different source scopes.

This is more informative than the bare-variable shape criterion:
it applies to arbitrarily nested free-ray terms and both polarities.
It is weaker than source output independence / confluence because
the skeleton deliberately forgets variable-sharing identity.
-/

namespace TranscendentalSyntax.SourceStellar

/-- The constructor skeleton of a genuine source ray is independent
of the vertex at which that raw star ray is re-scoped. All coloured
heads and recursively nested subtrees are preserved literally. -/
theorem ScopedTerm.variableSkeleton_fromTerm_scope_indep
    {σ : Signature} {V W : Type}
    (v : V) (w : W) (t : Term σ) :
    ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm v t) =
      ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm w t) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.VariableSkeleton
            (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.VariableSkeleton
            (ScopedTerm.fromTerm w (args i)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Converting fully coloured scoped syntax into the genuine Nat
source syntax and re-scoping it at an unrelated variable supply
does not alter the constructor skeleton. No inverse to the old/new
variable-scope substitution is used. -/
theorem ScopedTerm.variableSkeleton_fromTerm_toSource
    {σ : Signature} {V W : Type}
    (code : ScopeCode V)
    (w : W) (t : ScopedTerm σ V) :
    ScopedTerm.VariableSkeleton
        (ScopedTerm.fromTerm w (t.toSource code)) =
      ScopedTerm.VariableSkeleton t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.VariableSkeleton
          (ScopedTerm.fromTerm w ((args i).toSource code))) =
        ScopedTerm.app head
        (fun i => ScopedTerm.VariableSkeleton (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Source-accurate one-step FULLY COLOURED constructor-skeleton
invariance for EVERY genuine original free occurrence, provided
the selected mathematical MGU maps variables to variables.

The proof checks BOTH real residual cases from the occurrence
isomorphism: selected-u fusion and unchanged raw-source templates.
It does not identify different graph variable scopes, nor assume
the stronger property of variable-name nonidentification. -/
theorem DiagramOver.paper2022VariableSkeleton_forward
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e))
    (hv : ScopedTerm.VariableValued u.substitution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    let Δ := δ.contractEdge
      hi ho hc e u
    let q := (δ.contractEdgeFreePortIso hi ho hc e u).forward p
    ScopedTerm.VariableSkeleton (Δ.freeRayTerm q) =
      ScopedTerm.VariableSkeleton (δ.freeRayTerm p) := by
  classical
  change ScopedTerm.VariableSkeleton
      ((δ.contractEdge hi ho hc e u).freeRayTerm
        ((δ.contractEdgeFreePortIso hi ho hc e u).forward p)) =
      ScopedTerm.VariableSkeleton (δ.freeRayTerm p)
  rcases δ.contractEdge_forward_freeRayTerm hi ho hc e u p with
    ⟨_, hvalue⟩ | ⟨_, hvalue⟩
  · rw [hvalue]
    calc
      ScopedTerm.VariableSkeleton
          (ScopedTerm.fromTerm _
            ((ScopedTerm.subst u.substitution (δ.freeRayTerm p)).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))) =
        ScopedTerm.VariableSkeleton
          (ScopedTerm.subst u.substitution (δ.freeRayTerm p)) :=
        ScopedTerm.variableSkeleton_fromTerm_toSource _ _ _
      _ = ScopedTerm.VariableSkeleton (δ.freeRayTerm p) :=
        ScopedTerm.variableSkeleton_subst_of_variableValued
          u.substitution hv _
  · rw [hvalue]
    change ScopedTerm.VariableSkeleton
        (ScopedTerm.fromTerm _
          (Classical.choose
            (δ.rawRayAtAvailablePort p.val p.property.1)).value) =
      ScopedTerm.VariableSkeleton
        (ScopedTerm.fromTerm p.val.vertex
          (Classical.choose
            (δ.rawRayAtAvailablePort p.val p.property.1)).value)
    exact ScopedTerm.variableSkeleton_fromTerm_scope_indep _ _ _

/-- Complete coloured constructor-skeleton invariance along
TWO genuinely ordered physical source contractions, for any
original free occurrence and either ordered edge pair. Both
selected edge MGUs are explicitly required to be variable-valued
in their respective actual diagram variable scopes. -/
theorem DiagramOver.TwoStepContraction.variableSkeleton_after_two_steps
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A} {h : δ.ContractionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction h e₀ e₁ hne)
    (h₀ : ScopedTerm.VariableValued w.first.substitution)
    (h₁ : ScopedTerm.VariableValued w.second.substitution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    ScopedTerm.VariableSkeleton
        (w.finalDiagram.freeRayTerm (w.freePortIso.forward p)) =
      ScopedTerm.VariableSkeleton (δ.freeRayTerm p) := by
  let p₁ := (δ.contractEdgeFreePortIso
    h.rayInjective h.prefixOnly h.correct e₀ w.first).forward p
  have hs₁ := δ.paper2022VariableSkeleton_forward
    h.rayInjective h.prefixOnly h.correct
    e₀ w.first h₀ p
  have hs₂ := w.middle.paper2022VariableSkeleton_forward
    w.middle_ready.rayInjective w.middle_ready.prefixOnly
    w.middle_ready.correct
    (δ.contractEdgeSurvivorEdge h e₀ e₁ hne w.first)
    w.second h₁ p₁
  exact hs₂.trans hs₁

/-- A genuinely two-order source-Φ+φ confluence theorem for the
FULLY COLOURED CONSTRUCTOR SKELETON of ALL original free rays,
assuming each path's independently chosen MGUs are variable-valued.
It preserves nested arities and polarities, but not variable
identity, shared-variable constraints or output witness multiplicity.

The two terminal graphs may have DIFFERENT occurrence-scope types:
all skeletons are compared in the common external Unit scope. -/
theorem DiagramOver.TwoStepContraction.variableSkeleton_crossOrder
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A} {h : δ.ContractionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    (hne : e₁ ≠ e₀)
    (w₀₁ : δ.TwoStepContraction h e₀ e₁ hne)
    (w₁₀ : δ.TwoStepContraction h e₁ e₀ hne.symm)
    (h₀ : ScopedTerm.VariableValued w₀₁.first.substitution)
    (h₁ : ScopedTerm.VariableValued w₀₁.second.substitution)
    (k₀ : ScopedTerm.VariableValued w₁₀.first.substitution)
    (k₁ : ScopedTerm.VariableValued w₁₀.second.substitution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    ScopedTerm.VariableSkeleton
        (w₀₁.finalDiagram.freeRayTerm (w₀₁.freePortIso.forward p)) =
      ScopedTerm.VariableSkeleton
        (w₁₀.finalDiagram.freeRayTerm (w₁₀.freePortIso.forward p)) :=
  (w₀₁.variableSkeleton_after_two_steps h₀ h₁ p).trans
    (w₁₀.variableSkeleton_after_two_steps k₀ k₁ p).symm

end TranscendentalSyntax.SourceStellar
