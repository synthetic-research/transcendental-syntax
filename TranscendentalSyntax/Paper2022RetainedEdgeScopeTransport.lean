import TranscendentalSyntax.Paper2022PrincipalInstanceBridge
import TranscendentalSyntax.PrincipalRayErasureProvenance

/-!
# Track A2 — retained-edge equation transport

Unlike the already-proved free-port value result, this investigates
the ray terms at both ends of every SURVIVING edge in the actual
nondeleting 2022 Phi+phi source diagram. No arbitrary old/new
principal solutions are identified.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The new-to-old scope-back substitution sends all variable images
to plain terms. Fused variables decode to bare original variables;
untouched variables are substituted by the source principal edge
unifier, known to be plain from the prior theorem. -/
theorem DiagramOver.paper2022ScopeBack_plain
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    ∀ w x, PlainScopedTerm (δ.paper2022ScopeBack e₀ u w x) := by
  intro w x
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  have hn : 0 < δ.diagram.presentation.graph.vertexCount :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (δ.diagram.presentation.graph.source e₀).isLt
  cases hv : indices.vertex.forward w with
  | inr unitVal =>
      cases unitVal
      change PlainScopedTerm
        (match indices.vertex.forward w with
         | .inr _ => ScopedTerm.decodeFiniteCode
             δ.diagram.presentation.graph.vertexCount hn x
         | .inl old => u.substitution old.val x)
      rw [hv]
      exact PlainScopedTerm.var _ _
  | inl old =>
      change PlainScopedTerm
        (match indices.vertex.forward w with
         | .inr _ => ScopedTerm.decodeFiniteCode
             δ.diagram.presentation.graph.vertexCount hn x
         | .inl old => u.substitution old.val x)
      rw [hv]
      exact δ.selectedEdgePrincipal_plain e₀ u old.val x

/-- Heterogeneous substitution and recursive erasure commute whenever
the substitution images are plain. This is a structurally proved law,
rather than a new assumption about the source. -/
theorem ScopedTerm.changeScopes_underlying_plain
    {ι κ : Type}
    (τ : ι → Nat → ScopedTerm σ κ)
    (hτ : ∀ w x, PlainScopedTerm (τ w x))
    (t : ScopedTerm σ ι) :
    (ScopedTerm.changeScopes τ t).underlying =
      ScopedTerm.changeScopes τ (t.underlying) := by
  induction t with
  | var w x =>
      change (τ w x).underlying = τ w x
      rw [← ScopedTerm.eraseColours_eq_underlying]
      exact (hτ w x).eraseColours_eq
  | app head args ih =>
      change ScopedTerm.app (.plain head.underlying)
        (fun i => (ScopedTerm.changeScopes τ (args i)).underlying) =
        ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.changeScopes τ ((args i).underlying))
      apply congrArg (ScopedTerm.app (.plain head.underlying))
      funext i
      exact ih i

/-- The selected edge's source-Nat instance and the genuinely
new-scoped back map act identically on each variable, once the
source-Nat instance has been decoded into the original scope. -/
theorem DiagramOver.paper2022ScopeBack_instance_var
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (w : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)
    (x : Nat) :
    let n := δ.diagram.presentation.graph.vertexCount
    let hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _)
      (δ.diagram.presentation.graph.source e₀).isLt
    δ.paper2022ScopeBack e₀ u w x =
      ScopedTerm.changeScopes
        (fun (_ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) k =>
          ScopedTerm.decodeFiniteCode n hn k)
        (ScopedTerm.fromTerm w (δ.paper2022VertexInstance e₀ u w x)) := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let n := δ.diagram.presentation.graph.vertexCount
  let hn : 0 < n :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (δ.diagram.presentation.graph.source e₀).isLt
  cases hv : indices.vertex.forward w with
  | inr unitVal =>
      cases unitVal
      have hback : δ.paper2022ScopeBack e₀ u w x =
          ScopedTerm.decodeFiniteCode n hn x := by
        change (match indices.vertex.forward w with
          | .inr _ => ScopedTerm.decodeFiniteCode n hn x
          | .inl old => u.substitution old.val x) = _
        rw [hv]
      have hinst : δ.paper2022VertexInstance e₀ u w x = Term.var x := by
        unfold DiagramOver.paper2022VertexInstance
        change (match indices.vertex.forward w with
          | .inr _ => (fun x => Term.var x)
          | .inl old => (fun x =>
              (u.substitution old.val x).toSource (ScopeCode.forFin n))) x =
          Term.var x
        rw [hv]
      rw [hback, hinst]
      rfl
  | inl old =>
      have hback : δ.paper2022ScopeBack e₀ u w x =
          u.substitution old.val x := by
        change (match indices.vertex.forward w with
          | .inr _ => ScopedTerm.decodeFiniteCode n hn x
          | .inl old' => u.substitution old'.val x) = _
        rw [hv]
      have hinst : δ.paper2022VertexInstance e₀ u w x =
          (u.substitution old.val x).toSource (ScopeCode.forFin n) := by
        unfold DiagramOver.paper2022VertexInstance
        change (match indices.vertex.forward w with
          | .inr _ => (fun x => Term.var x)
          | .inl old' => (fun x =>
              (u.substitution old'.val x).toSource (ScopeCode.forFin n))) x =
          (u.substitution old.val x).toSource (ScopeCode.forFin n)
        rw [hv]
      rw [hback,hinst]
      exact (ScopedTerm.changeScopes_from_reified n hn w
        (u.substitution old.val x)).symm

/-- The scope-back and source instance equality extends to entire
fully coloured raw ray terms, without requiring any variable-image
plainness. Colours are still present on both sides of this theorem. -/
theorem DiagramOver.paper2022ScopeBack_instance_term
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (w : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)
    (t : Term σ) :
    let n := δ.diagram.presentation.graph.vertexCount
    let hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _)
      (δ.diagram.presentation.graph.source e₀).isLt
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.fromTerm w t) =
    ScopedTerm.changeScopes
      (fun (_ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) k =>
        ScopedTerm.decodeFiniteCode n hn k)
      (ScopedTerm.fromTerm w
        (Term.subst (δ.paper2022VertexInstance e₀ u w) t)) := by
  induction t with
  | var x =>
      exact δ.paper2022ScopeBack_instance_var e₀ u w x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
          (ScopedTerm.fromTerm w (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.changeScopes
            (fun (_ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) k =>
              ScopedTerm.decodeFiniteCode _
                (Nat.lt_of_le_of_lt (Nat.zero_le _)
                  (δ.diagram.presentation.graph.source e₀).isLt) k)
            (ScopedTerm.fromTerm w
              (Term.subst (δ.paper2022VertexInstance e₀ u w) (args i))))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i


/-- A genuine linked ray in the new paper-style source retains the
selected-MGU-substituted old edge-end term *after* the concrete scope
back map. Unlike free-port transport, this covers USED link ports. -/
theorem DiagramOver.paper2022RetainedSide_scopeBack
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount)
    (side : Bool) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    let w := if side then Δ.diagram.presentation.graph.target e
      else Δ.diagram.presentation.graph.source e
    let ray := if side then (Δ.diagram.presentation.map.edge e).right.value
      else (Δ.diagram.presentation.map.edge e).left.value
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.fromTerm w ray) =
    ScopedTerm.subst u.substitution
      (δ.oldEdgeSideScopedTerm (indices.edge.forward e).val side) := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let c := δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  let w := if side then indices.toFiniteMultigraph.target e
    else indices.toFiniteMultigraph.source e
  let t := (c.selectedRay e side).value
  let n := δ.diagram.presentation.graph.vertexCount
  let code := ScopeCode.forFin n
  have hn : 0 < n :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (δ.diagram.presentation.graph.source e₀).isLt
  have hinstance := δ.paper2022InstanceRelabelling_coherentValue
    hi ho hc e₀ u e side
  have hcanonical :
      (if side then (d.presentation.map.edge e).right.value
        else (d.presentation.map.edge e).left.value) =
      (ScopedTerm.subst u.substitution
        (δ.oldEdgeSideScopedTerm (indices.edge.forward e).val side)).toSource code := by
    cases side with
    | false =>
        exact δ.canonicalTracedRetainedRay_value
          hi e₀ indices u.substitution e false
    | true =>
        exact δ.canonicalTracedRetainedRay_value
          hi e₀ indices u.substitution e true
  have hsource : (if side then (Δ.diagram.presentation.map.edge e).right.value
      else (Δ.diagram.presentation.map.edge e).left.value) = t := by
    cases side <;> rfl
  change ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.fromTerm w
        (if side then (Δ.diagram.presentation.map.edge e).right.value
          else (Δ.diagram.presentation.map.edge e).left.value)) =
    ScopedTerm.subst u.substitution
      (δ.oldEdgeSideScopedTerm (indices.edge.forward e).val side)
  rw [hsource]
  calc
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
        (ScopedTerm.fromTerm w t) =
      ScopedTerm.changeScopes
        (fun (_ : Fin indices.vertexCount) k =>
          ScopedTerm.decodeFiniteCode n hn k)
        (ScopedTerm.fromTerm w
          (Term.subst (δ.paper2022VertexInstance e₀ u w) t)) :=
      δ.paper2022ScopeBack_instance_term e₀ u w t
    _ = ScopedTerm.changeScopes
        (fun (_ : Fin indices.vertexCount) k =>
          ScopedTerm.decodeFiniteCode n hn k)
        (ScopedTerm.fromTerm w
          ((ScopedTerm.subst u.substitution
            (δ.oldEdgeSideScopedTerm (indices.edge.forward e).val side)).toSource code)) := by
        apply congrArg (fun t' : Term σ =>
          ScopedTerm.changeScopes
            (fun (_ : Fin indices.vertexCount) k =>
              ScopedTerm.decodeFiniteCode n hn k)
            (ScopedTerm.fromTerm w t'))
        exact hinstance.symm.trans hcanonical
    _ = ScopedTerm.subst u.substitution
        (δ.oldEdgeSideScopedTerm (indices.edge.forward e).val side) :=
      ScopedTerm.changeScopes_from_reified n hn w _

/-- The colour-erased old edge-end is the corresponding indexed
underlying-equation side, with exactly the same original occurrence. -/
theorem DiagramOver.oldEdgeSideScopedTerm_underlying
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    (δ.oldEdgeSideScopedTerm e side).underlying =
      if side then (δ.underlyingEquation e).rhs
      else (δ.underlyingEquation e).lhs := by
  cases side with
  | false =>
      exact (ScopedTerm.fromTerm_underlying
        (δ.diagram.presentation.graph.source e)
        (δ.diagram.presentation.map.edge e).left.value).symm
  | true =>
      exact (ScopedTerm.fromTerm_underlying
        (δ.diagram.presentation.graph.target e)
        (δ.diagram.presentation.map.edge e).right.value).symm

/-- Erased retained-edge provenance in the ORIGINAL occurrence scope.
The chosen principal edge MGU is automatically plain, so we do NOT
impose a further neutrality hypothesis on the theorem. -/
theorem DiagramOver.paper2022RetainedSide_erasedScopeBack
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount)
    (side : Bool) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    let w := if side then Δ.diagram.presentation.graph.target e
      else Δ.diagram.presentation.graph.source e
    let ray := if side then (Δ.diagram.presentation.map.edge e).right.value
      else (Δ.diagram.presentation.map.edge e).left.value
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.fromTerm w (Term.underlying ray)) =
    ScopedTerm.subst u.substitution
      (if side then (δ.underlyingEquation (indices.edge.forward e).val).rhs
        else (δ.underlyingEquation (indices.edge.forward e).val).lhs) := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let w := if side then Δ.diagram.presentation.graph.target e
    else Δ.diagram.presentation.graph.source e
  let ray := if side then (Δ.diagram.presentation.map.edge e).right.value
    else (Δ.diagram.presentation.map.edge e).left.value
  have ht := δ.paper2022RetainedSide_scopeBack hi ho hc e₀ u e side
  have hp := δ.paper2022ScopeBack_plain e₀ u
  have hu := δ.selectedEdgePrincipal_plain e₀ u
  change ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.fromTerm w (Term.underlying ray)) =
    ScopedTerm.subst u.substitution
      (if side then (δ.underlyingEquation (indices.edge.forward e).val).rhs
        else (δ.underlyingEquation (indices.edge.forward e).val).lhs)
  calc
    _ = ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
          ((ScopedTerm.fromTerm w ray).underlying) :=
            congrArg (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u))
              (ScopedTerm.fromTerm_underlying w ray)
    _ = (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
          (ScopedTerm.fromTerm w ray)).underlying :=
            (ScopedTerm.changeScopes_underlying_plain
              (δ.paper2022ScopeBack e₀ u) hp _).symm
    _ = (ScopedTerm.subst u.substitution
          (δ.oldEdgeSideScopedTerm (indices.edge.forward e).val side)).underlying :=
            congrArg ScopedTerm.underlying ht
    _ = ScopedTerm.subst u.substitution
          ((δ.oldEdgeSideScopedTerm (indices.edge.forward e).val side).underlying) :=
            ScopedTerm.underlying_subst_plain u.substitution hu _
    _ = _ := by
          rw [δ.oldEdgeSideScopedTerm_underlying]


/-- The actual new residual equation at EVERY surviving edge, when
transported through the source scope-back, is precisely the selected
old MGU's substituted equation. This is not a property postulated
about residual equation families: it follows from the two link-end
ray values of the genuine nondeleting 2022 source diagram. -/
theorem DiagramOver.paper2022RetainedEquation_scopeBack
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount) :
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    let old := (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edge.forward e
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (Δ.underlyingEquation e).lhs =
        ((δ.underlyingEquation old.val).substitute u.substitution).lhs
    ∧
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (Δ.underlyingEquation e).rhs =
        ((δ.underlyingEquation old.val).substitute u.substitution).rhs := by
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let old := (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edge.forward e
  constructor
  · exact δ.paper2022RetainedSide_erasedScopeBack hi ho hc e₀ u e false
  · exact δ.paper2022RetainedSide_erasedScopeBack hi ho hc e₀ u e true

/-- The outstanding A2 edge-adequacy condition is a consequence
of the actual nondeleting source contraction; it is not an independent
global-coherence axiom. Every old remainder solution solves the
transported equations of the new diagram. -/
theorem DiagramOver.paper2022Remainder_edgeAdequacy
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u)) :
    ∀ e,
      ScopedTerm.subst r.substitution (ScopedTerm.changeScopes
        (δ.paper2022ScopeBack e₀ u)
        ((δ.objectivePaper2022InstanceResidualDiagramOver
          hi ho hc e₀ u).underlyingEquation e).lhs) =
      ScopedTerm.subst r.substitution (ScopedTerm.changeScopes
        (δ.paper2022ScopeBack e₀ u)
        ((δ.objectivePaper2022InstanceResidualDiagramOver
          hi ho hc e₀ u).underlyingEquation e).rhs) := by
  intro e
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  have h := δ.paper2022RetainedEquation_scopeBack hi ho hc e₀ u e
  rw [h.1, h.2]
  exact r.solves (indices.edge.forward e)

/-- Main current positive A2 result: one new-scope substitution μ
works for ALL real residual free ray occurrences, such that the old
globally principal actualisation is obtained by instantiating the
new globally principal actualisation and transporting its scope.

Crucially no equation-transport assumption is left; it was proved
from the retained linked rays above. We do NOT identify outputs
as equal in any quotient or claim bidirectional principality. -/
theorem DiagramOver.paper2022Principal_actualisation_commonInstance_source
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (ν : (δ.objectivePaper2022InstanceResidualDiagramOver
      hi ho hc e₀ u).PrincipalProblemSolution) :
    ∃ μ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ
          (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount),
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
        ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
          (ScopedTerm.subst μ (ν.actualisation q)) =
          (DiagramOver.PrincipalProblemSolution.afterEquationFusion
            δ e₀ u r).actualisation p := by
  exact δ.paper2022Principal_actualisation_commonInstance hi ho hc e₀
    u r ν (δ.paper2022Remainder_edgeAdequacy hi ho hc e₀ u r)

end TranscendentalSyntax.SourceStellar
