import TranscendentalSyntax.DiagramCorrectness
import TranscendentalSyntax.SourceInstanceDiagramTransport
import TranscendentalSyntax.ContractionResidual
import TranscendentalSyntax.CanonicalResidualCorrectness

/-!
# Correctness after one contraction step

The residual of a contraction step is correct in the sense of ES2022
Def 2.23. Coherent instance substitutions, one per vertex, descend a common
solution of the old equations to the new ones.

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

end TranscendentalSyntax.SourceStellar


/-!
## The exact 2022 direct residual has vertex-coherent instance VALUES

The #48 instance-relabelling proves one independently chosen instance
witness for every linked edge end, enough to reflect Dual. Correctness
needs a stronger fact: every chosen source ray term at each contracted
vertex has the SAME substitution instance policy, regardless of edge.
We recover it by the UNIQUE source-ray value at a fixed source star
label and finite ray position. Thus no equality of the existentially
chosen per-edge substitution functions is required.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

private theorem source_subst_id (t : Term σ) :
    Term.subst (fun x => Term.var x) t = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.subst (fun x => Term.var x) (args i)) =
        Term.app head args
      apply congrArg (Term.app head)
      funext i
      exact ih i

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

/-- The full coloured endpoint value chosen in #48 is exactly the
vertexwise instance of its actual 2022 Phi+phi source ray.
Proof uses source ray INDEX and PORT, never a fabricated equality of
old and substituted source star inventories. -/
theorem DiagramOver.paper2022InstanceRelabelling_coherentValue
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount)
    (side : Bool) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
    let c := δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u
    let w := if side then indices.toFiniteMultigraph.target e
        else indices.toFiniteMultigraph.source e
    (if side then (d.presentation.map.edge e).right.value
        else (d.presentation.map.edge e).left.value) =
      Term.subst (δ.paper2022VertexInstance e₀ u w)
        (c.selectedRay e side).value := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  let c := δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u
  let w := if side then indices.toFiniteMultigraph.target e
    else indices.toFiniteMultigraph.source e
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  let ray := δ.canonicalTracedRetainedRay hi e₀ indices u.substitution e side
  let r := c.selectedRay e side
  have hval : (if side then (d.presentation.map.edge e).right.value
      else (d.presentation.map.edge e).left.value) = ray.value := by
    cases side <;> rfl
  have hpos : r.index.val = ray.index.val := by
    have hp := c.samePosition e side
    change r.index.val =
      (if side then (d.presentation.map.edge e).right.index.val
       else (d.presentation.map.edge e).left.index.val) at hp
    cases side <;> exact hp
  let p := δ.portAtEdgeSide (indices.edge.forward e).val side
  have htrace : δ.canonicalPortDecode e₀ indices
      ⟨w, ray.index.val⟩ = some p :=
    δ.canonicalTracedRetainedRay_port hi e₀ indices u.substitution e side
  cases hv : indices.vertex.forward w with
  | inr unitVal =>
      cases unitVal
      have hstar :
          (δ.withFusedStar fused) (c.label w) =
          (δ.canonicalResidualConstellation e₀ u.substitution)
            (δ.canonicalResidualVertexLabel e₀ indices w) := by
        change
          (δ.withFusedStar fused)
            (δ.shiftedContractionVertexLabel e₀ (indices.vertex.forward w)) =
          (δ.canonicalResidualConstellation e₀ u.substitution)
            (δ.occurrenceContractedVertexLabel e₀ (indices.vertex.forward w))
        rw [hv]
        rfl
      let fusedRay := ray.relocateByRawStar hstar
      have hr : r.value = ray.value := by
        calc
          r.value = fusedRay.value :=
            IndexedRay.value_eq_of_position r fusedRay
              (hpos.trans (IndexedRay.relocateByRawStar_position ray hstar).symm)
          _ = ray.value := IndexedRay.relocateByRawStar_value ray hstar
      have hμ : δ.paper2022VertexInstance e₀ u w =
          (fun x => Term.var x) := by
        funext x
        change
          (match indices.vertex.forward w with
           | .inr _ => (fun x => Term.var x)
           | .inl j => (fun x => (u.substitution j.val x).toSource
                (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))) x =
            Term.var x
        rw [hv]
      change (if side then (d.presentation.map.edge e).right.value
        else (d.presentation.map.edge e).left.value) =
          Term.subst (δ.paper2022VertexInstance e₀ u w) r.value
      calc
        _ = ray.value := hval
        _ = Term.subst (δ.paper2022VertexInstance e₀ u w) r.value := by
          rw [hμ, hr, source_subst_id]
  | inl old =>
      have hvNew : indices.vertex.backward (.inl old) = w := by
        rw [← hv]
        exact indices.vertex.leftInv w
      have hdecode : δ.canonicalPortDecode e₀ indices
          ⟨indices.vertex.backward (.inl old), ray.index.val⟩ = some p := by
        rw [hvNew]
        exact htrace
      rw [δ.canonicalPortDecode_untouched e₀ indices old ray.index.val] at hdecode
      have hOldPair := Option.some.inj hdecode
      have hOldVertex : old.val = p.vertex := congrArg RayPort.vertex hOldPair
      have hOldPosition : ray.index.val = p.position :=
        congrArg RayPort.position hOldPair
      have hlabel : c.label w = δ.diagram.presentation.map.vertex p.vertex + 1 := by
        change δ.shiftedContractionVertexLabel e₀
          (indices.vertex.forward w) =
          δ.diagram.presentation.map.vertex p.vertex + 1
        rw [hv]
        change δ.diagram.presentation.map.vertex old.val + 1 =
          δ.diagram.presentation.map.vertex p.vertex + 1
        rw [hOldVertex]
      let oldRay := δ.paper2022OldEdgeSideRay fused
        (indices.edge.forward e).val side
      let atLabel : IndexedRay (δ.withFusedStar fused) (c.label w) :=
        hlabel.symm ▸ oldRay
      have hr : r.value = oldRay.value := by
        calc
          r.value = atLabel.value :=
            IndexedRay.value_eq_of_position r atLabel (by
              rw [hpos, IndexedRay.transportSource_position hlabel.symm oldRay,
                δ.paper2022OldEdgeSideRay_position]
              exact hOldPosition)
          _ = oldRay.value := IndexedRay.transportSource_value hlabel.symm oldRay
      have hμ : δ.paper2022VertexInstance e₀ u w =
          (fun x => (u.substitution p.vertex x).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) := by
        funext x
        change
          (match indices.vertex.forward w with
           | .inr _ => (fun x => Term.var x)
           | .inl j => (fun x => (u.substitution j.val x).toSource
                (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))) x =
            (u.substitution p.vertex x).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)
        rw [hv]
        change (u.substitution old.val x).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) =
          (u.substitution p.vertex x).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)
        rw [hOldVertex]
      have hinstance := δ.canonicalTracedRetainedRay_oldTemplate_instance
        hi e₀ indices u.substitution e side
      change ray.value =
        Term.subst (fun x => (u.substitution p.vertex x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
          oldRay.value at hinstance
      change (if side then (d.presentation.map.edge e).right.value
        else (d.presentation.map.edge e).left.value) =
          Term.subst (δ.paper2022VertexInstance e₀ u w) r.value
      calc
        _ = ray.value := hval
        _ = Term.subst (δ.paper2022VertexInstance e₀ u w) r.value := by
          rw [hμ, hr]
          exact hinstance

/-- The exact #48 2022 diagram inherits a single common solution from
the correct canonical occurrence-expanded residual. No additional
correctness hypothesis or per-edge unifier is supplied. -/
theorem DiagramOver.contractEdge_correct2022
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.contractEdge hi ho hc e₀ u).correct2022 := by
  let c := δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  apply c.correct2022_of_coherent
    (δ.objectiveCanonicalResidual_correct2022 hi ho hc e₀ u)
    (δ.paper2022VertexInstance e₀ u)
  exact δ.paper2022InstanceRelabelling_coherentValue hi ho hc e₀ u

end TranscendentalSyntax.SourceStellar
