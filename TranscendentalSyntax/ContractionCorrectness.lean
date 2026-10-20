import TranscendentalSyntax.DiagramCorrectness
import TranscendentalSyntax.ContractionDescent
import TranscendentalSyntax.ContractionResidual

/-!
# Correctness after one contraction step

A contraction step is correct in the sense of ES2022 Def 2.23. Coherent
instance substitutions, one per vertex, carry one common solution of the
remaining old equations to every new equation.

This module merges `CoherentInstanceCorrectness`, `ContractionCorrectness` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## Joint equation-solvability descent via coherent vertex substitutions

"All linked ray pairs are Dual" is NOT enough for 2022 correctness.
Independent edge-end instantiations are likewise insufficient. This
module identifies and proves the exact stronger structure needed:
one instance substitution PER GRAPH VERTEX that is shared between
all edge ends meeting that occurrence, together with one old source
diagram equation solution. The conclusion constructs ONE solution
of every new source edge equation, not per-edge solutions.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Evaluation of an occurrence-scoped erased ray after a source
instance substitution equals direct evaluation of the instantiated
ray under the original scoped solution. The per-vertex new
substitution is the composition, with original names preserved. -/
theorem ScopedTerm.subst_fromTerm_underlying_instance
    {σ : Signature} {V : Type}
    (θ : V → Nat → ScopedTerm σ V)
    (μ : V → Nat → Term σ)
    (v : V) (t : Term σ) :
    ScopedTerm.subst
      (fun w x => ScopedTerm.subst θ
        (ScopedTerm.fromTerm w (Term.underlying (μ w x))))
      (ScopedTerm.fromTerm v (Term.underlying t)) =
    ScopedTerm.subst θ
      (ScopedTerm.fromTerm v
        (Term.underlying (Term.subst (μ v) t))) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change
        ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.subst
            (fun w x => ScopedTerm.subst θ
              (ScopedTerm.fromTerm w (Term.underlying (μ w x))))
            (ScopedTerm.fromTerm v (Term.underlying (args i)))) =
        ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.subst θ
            (ScopedTerm.fromTerm v
              (Term.underlying (Term.subst (μ v) (args i)))))
      apply congrArg (ScopedTerm.app (.plain head.underlying))
      funext i
      exact ih i

/-- A source diagram's CORRECTNESS descends through real source-ray
instance transport when the actual instantiated endpoint VALUES are obtained from one
substitution shared by each graph vertex. There is no assumed new solution, no equality between
raw stars and no restriction on nested coloured constructors: full
colour erasure is handled by the transport lemma above. -/
theorem PresentedDiagram.InstanceRelabelling.correct2022_of_coherent
    {σ : Signature} {Φ Φ' : RawConstellation σ}
    {A : Bool → Nat → Prop}
    {d : PresentedDiagram Φ A}
    (c : d.InstanceRelabelling Φ')
    (hc : (presentedDiagramOver d).correct2022)
    (μ : Fin d.presentation.graph.vertexCount → Nat → Term σ)
    (hcoherent :
      ∀ e side,
        (if side then (d.presentation.map.edge e).right.value
         else (d.presentation.map.edge e).left.value) =
        Term.subst
          (μ (if side then d.presentation.graph.target e
              else d.presentation.graph.source e))
          (c.selectedRay e side).value) :
    c.toDiagramOver.correct2022 := by
  change ∃ ν : Fin d.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin d.presentation.graph.vertexCount),
    ∀ e : Fin d.presentation.graph.edgeCount,
      ScopedEquation.Satisfied ν
        ((presentedDiagramOver d).underlyingEquation e) at hc
  obtain ⟨θ, hθ⟩ := hc
  let ψ : Fin d.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin d.presentation.graph.vertexCount) :=
    fun v x => ScopedTerm.subst θ
      (ScopedTerm.fromTerm v (Term.underlying (μ v x)))
  change ∃ ν : Fin d.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin d.presentation.graph.vertexCount),
    ∀ e : Fin d.presentation.graph.edgeCount,
      ScopedEquation.Satisfied ν ((c.toDiagramOver).underlyingEquation e)
  refine ⟨ψ, ?_⟩
  intro e
  have hl :
      (d.presentation.map.edge e).left.value =
        Term.subst (μ (d.presentation.graph.source e))
          (c.selectedRay e false).value := by
    simpa using hcoherent e false
  have hr :
      (d.presentation.map.edge e).right.value =
        Term.subst (μ (d.presentation.graph.target e))
          (c.selectedRay e true).value := by
    simpa using hcoherent e true
  change
    ScopedTerm.subst (fun w x => ScopedTerm.subst θ
      (ScopedTerm.fromTerm w (Term.underlying (μ w x))))
      (ScopedTerm.fromTerm (d.presentation.graph.source e)
        (Term.underlying (c.selectedRay e false).value)) =
    ScopedTerm.subst (fun w x => ScopedTerm.subst θ
      (ScopedTerm.fromTerm w (Term.underlying (μ w x))))
      (ScopedTerm.fromTerm (d.presentation.graph.target e)
        (Term.underlying (c.selectedRay e true).value))
  rw [ScopedTerm.subst_fromTerm_underlying_instance θ μ
        (d.presentation.graph.source e) (c.selectedRay e false).value,
      ScopedTerm.subst_fromTerm_underlying_instance θ μ
        (d.presentation.graph.target e) (c.selectedRay e true).value]
  rw [← hl, ← hr]
  exact hθ e

/-- Lifting the same source Nat substitution at every scope maps the
reification of ANY original source term to its substituted image at
one fixed output scope. This retains the sharing of variables that
occurs across different residual vertices. -/
theorem ScopedTerm.subst_fromTerm_constant
    {σ : Signature} {ι : Type}
    (η : Nat → Term σ) (root v : ι) (t : Term σ) :
    ScopedTerm.subst (fun _ x => ScopedTerm.fromTerm root (η x))
      (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm root (Term.subst η t) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change
        ScopedTerm.app head
          (fun i => ScopedTerm.subst
            (fun _ x => ScopedTerm.fromTerm root (η x))
            (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.fromTerm root (Term.subst η (args i)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

end TranscendentalSyntax.SourceStellar


/-!
## The step is correct

One substitution per contracted vertex carries a common solution of the
remaining old equations to the new ones: the identity at the fused vertex,
whose star already carries the selected unifier, and that unifier on an
untouched occurrence's variables.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- ONE substitution policy per contracted vertex. At the new fused
vertex it is identity, since that star already contains the selected
unifier's substituted rays. At an untouched vertex it is the selected
principal unifier instantiated in that original diagram occurrence's
variables and reified in the original collision-free source Nat code. -/
noncomputable def DiagramOver.paper2022VertexInstance
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (w : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) :
    Nat → Term σ :=
  match (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.forward w with
  | .inr _ => fun x => Term.var x
  | .inl old => fun x =>
      (u.substitution old.val x).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)

/-- **The step is correct** in the sense of ES2022 Def 2.23. One solution
of the remaining equations, carried to each vertex by its instance, solves
every new equation. -/
theorem DiagramOver.contractEdge_correct2022
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.contractEdge hi ho hc e₀ u).correct2022 := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  obtain ⟨η, hη⟩ :=
    δ.principalContraction_reifiedRemainder_solvable hc e₀ u indices
  let root : Fin indices.vertexCount := indices.vertex.backward (.inr ())
  let μ : Fin indices.vertexCount → Nat → Term σ := fun w =>
    δ.contractionVertexInstance e₀ u.substitution (indices.vertex.forward w)
  let θ' : Fin indices.vertexCount → Nat →
      ScopedTerm σ (Fin indices.vertexCount) :=
    fun _ x => ScopedTerm.fromTerm root (η x)
  let code := ScopeCode.forFin δ.diagram.presentation.graph.vertexCount
  let ψ : Fin indices.vertexCount → Nat →
      ScopedTerm σ (Fin indices.vertexCount) :=
    fun w x => ScopedTerm.subst θ'
      (ScopedTerm.fromTerm w (Term.underlying (μ w x)))
  change ∃ τ : Fin indices.vertexCount → Nat →
      ScopedTerm σ (Fin indices.vertexCount),
    ∀ e : Fin indices.edgeCount,
      ScopedEquation.Satisfied τ
        ((δ.contractEdge hi ho hc e₀ u).underlyingEquation e)
  refine ⟨ψ, ?_⟩
  intro e
  have hside : ∀ (w : Fin indices.vertexCount) (r : Term σ) (side : Bool),
      Term.subst (μ w) r =
        δ.substitutedEdgeSide u.substitution (indices.edge.forward e).val side →
      ScopedTerm.subst ψ (ScopedTerm.fromTerm w (Term.underlying r)) =
        ScopedTerm.fromTerm root (Term.subst η
          ((if side then
              ((δ.underlyingEquation (indices.edge.forward e).val).substitute
                u.substitution).rhs
            else
              ((δ.underlyingEquation (indices.edge.forward e).val).substitute
                u.substitution).lhs).toSource code)) := by
    intro w r side h
    calc
      ScopedTerm.subst ψ (ScopedTerm.fromTerm w (Term.underlying r)) =
          ScopedTerm.subst θ'
            (ScopedTerm.fromTerm w (Term.underlying (Term.subst (μ w) r))) :=
        ScopedTerm.subst_fromTerm_underlying_instance θ' μ w r
      _ = ScopedTerm.subst θ' (ScopedTerm.fromTerm w (Term.underlying
            (δ.substitutedEdgeSide u.substitution
              (indices.edge.forward e).val side))) := by
        rw [h]
      _ = ScopedTerm.fromTerm root (Term.subst η (Term.underlying
            (δ.substitutedEdgeSide u.substitution
              (indices.edge.forward e).val side))) :=
        ScopedTerm.subst_fromTerm_constant η root w _
      _ = _ := by
        rw [δ.substitutedEdgeSide_underlying e₀ u _ side]
  have hl : Term.subst (μ (indices.toFiniteMultigraph.source e))
      (δ.contractEdgeRay hi e₀ indices u.substitution e false).value =
      δ.substitutedEdgeSide u.substitution (indices.edge.forward e).val false :=
    δ.contractEdgeRay_instance hi e₀ indices u.substitution e false
  have hr : Term.subst (μ (indices.toFiniteMultigraph.target e))
      (δ.contractEdgeRay hi e₀ indices u.substitution e true).value =
      δ.substitutedEdgeSide u.substitution (indices.edge.forward e).val true :=
    δ.contractEdgeRay_instance hi e₀ indices u.substitution e true
  change
    ScopedTerm.subst ψ (ScopedTerm.fromTerm (indices.toFiniteMultigraph.source e)
      (Term.underlying
        (δ.contractEdgeRay hi e₀ indices u.substitution e false).value)) =
    ScopedTerm.subst ψ (ScopedTerm.fromTerm (indices.toFiniteMultigraph.target e)
      (Term.underlying
        (δ.contractEdgeRay hi e₀ indices u.substitution e true).value))
  rw [hside _ _ false hl, hside _ _ true hr]
  exact congrArg (ScopedTerm.fromTerm root) (hη e)

/-- The value of every edge end of `contractEdge` under its vertex
instance is the substituted old ray. Later work can cite this instead of
unfolding the step's construction. -/
theorem DiagramOver.contractEdge_edgeSide_instance
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount)
    (side : Bool) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.contractEdge hi ho hc e₀ u
    Term.subst (δ.paper2022VertexInstance e₀ u
        (if side then indices.toFiniteMultigraph.target e
          else indices.toFiniteMultigraph.source e))
      (if side then (Δ.diagram.presentation.map.edge e).right.value
       else (Δ.diagram.presentation.map.edge e).left.value) =
      δ.substitutedEdgeSide u.substitution (indices.edge.forward e).val side := by
  intro indices Δ
  have hray : (if side then (Δ.diagram.presentation.map.edge e).right.value
      else (Δ.diagram.presentation.map.edge e).left.value) =
      (δ.contractEdgeRay hi e₀ indices u.substitution e side).value := by
    cases side <;> rfl
  have hμ : δ.paper2022VertexInstance e₀ u
      (if side then indices.toFiniteMultigraph.target e
        else indices.toFiniteMultigraph.source e) =
      δ.contractionVertexInstance e₀ u.substitution (indices.vertex.forward
        (if side then indices.toFiniteMultigraph.target e
          else indices.toFiniteMultigraph.source e)) := by
    unfold DiagramOver.paper2022VertexInstance
    cases indices.vertex.forward
      (if side then indices.toFiniteMultigraph.target e
        else indices.toFiniteMultigraph.source e) <;> rfl
  rw [hray, hμ]
  exact δ.contractEdgeRay_instance hi e₀ indices u.substitution e side

end TranscendentalSyntax.SourceStellar
