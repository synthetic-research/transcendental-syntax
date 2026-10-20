import TranscendentalSyntax.ContractionDescent
import TranscendentalSyntax.ContractionResidualEdges
import TranscendentalSyntax.ContractionFusedRays
import TranscendentalSyntax.ContractionRemainder
import TranscendentalSyntax.CanonicalPortDecoder
import TranscendentalSyntax.ObjectiveFragment

/-!
# The contraction step over Φ+φ

ES2022 Def 2.22 lands a contraction step in the nondeleting Φ+φ: the fused
star at index 0, the old templates at `i + 1`. `contractEdge` builds that
diagram as a `ResidualEdgeRealisation`:
- at an untouched end, the ray is the old template ray at its old position;
- at the fused end, it is the fused star's ray for the old port, taken from
  `ContractionFusedRays` (index 0 holds the same raw star in Φ+φ and in the
  occurrence-expanded constellation);
- `Dual` is reflected (`SourceDualDescent.dual_of_subst`) from the
  θ-substituted old rays. Those are dual by the objective fragment, the
  plainness of the principal unifier, and one common solution of the
  remaining equations (#38's theorem).

**Source scope.** This is ES2022's nondeleting step on a restricted domain,
not a verified implementation of thesis §§49.33–49.38:
- the diagram is ray-injective (ES2020 Def 18, thesis §49.16), objective
  (ES2022 p. 9) and correct (ES2022 Def 2.23), and a principal unifier of the
  selected edge's equation is given. ES2022 Def 2.16 asks only for simple
  ray links, so the 2022 definitions admit more diagrams;
- thesis §49.33 instead deletes the two fused templates
  (`IΦ′ := IΦ − {i, i′}`), which can strand other occurrences of them
  (§49.18). Keeping the templates is a choice between the two formulations,
  and no equivalence with the deleting update is claimed;
- a self-loop consumes two distinct rays of its one star, a formal reading
  of the thesis's incident-edge notation (§§49.16, 49.18);
- free rays are counted per diagram occurrence (ES2022 Notation 2.18), not by
  the ambient degree that thesis §49.21 prints.

Until #104 the step was built through an occurrence-expanded residual
diagram, then relabelled into Φ+φ. #98 built it directly and proved the two
constructions equal (`DiagramOver.contractEdgeDirect_eq`, commit 61dae16).
That is a propositional equality between two implementations of the same
nondeleting step, and the proof went with the old construction. The step's
correctness is in `ContractionCorrectness`.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

private theorem subst_var_id (t : Term σ) :
    Term.subst (fun x => Term.var x) t = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.subst
        (fun x => Term.var x) (args i)) = Term.app head args
      apply congrArg (Term.app head)
      funext i
      exact ih i

/-- The old ray at one end of an edge after the scoped substitution θ,
reified in the diagram's collision-free source code. -/
noncomputable def DiagramOver.substitutedEdgeSide
    (δ : DiagramOver Ψ A)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin δ.diagram.presentation.graph.edgeCount) (side : Bool) :
    Term σ :=
  (ScopedTerm.subst θ (δ.oldEdgeSideScopedTerm e side)).toSource
    (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)

/-- The substituted old ray is the substitution instance of the old
template ray by θ at that occurrence. -/
theorem DiagramOver.substitutedEdgeSide_eq_subst
    (δ : DiagramOver Ψ A)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin δ.diagram.presentation.graph.edgeCount) (side : Bool) :
    δ.substitutedEdgeSide θ e side =
      Term.subst
        (fun x => (θ (δ.portAtEdgeSide e side).vertex x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
        (δ.oldEdgeSideIndexedRay e side).value :=
  SourceDualDescent.toSource_subst_fromTerm _ θ _ _

theorem DiagramOver.substitutedEdgeSide_selectedColour
    (δ : DiagramOver Ψ A)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin δ.diagram.presentation.graph.edgeCount) (side : Bool) :
    HasSelectedColour A (δ.substitutedEdgeSide θ e side) := by
  rw [δ.substitutedEdgeSide_eq_subst]
  exact HasSelectedColour.subst _ (δ.oldEdgeSide_selectedColour e side)

/-- In the objective fragment, both substituted ends of an edge keep
opposite signed heads and plain arguments under the selected principal
unifier. -/
theorem DiagramOver.substitutedEdgeSide_prefix
    (δ : DiagramOver Ψ A)
    (ho : δ.ObjectivePrefixOnly)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ∃ (pol : Bool) (f : Nat) (hf : σ.colourable f)
      (argsL argsR : Fin (σ.arity f) → Term σ),
      δ.substitutedEdgeSide u.substitution e false =
        Term.app (.colour pol f hf) argsL ∧
      δ.substitutedEdgeSide u.substitution e true =
        Term.app (.colour (!pol) f hf) argsR ∧
      (∀ i, PlainTerm (argsL i)) ∧
      (∀ i, PlainTerm (argsR i)) ∧
      A pol f ∧ A (!pol) f := by
  obtain ⟨pol, f, hf, left, right, hl, hr, hpl, hpr, ha, hb⟩ := ho e
  let code := ScopeCode.forFin δ.diagram.presentation.graph.vertexCount
  have hplain := δ.selectedEdgePrincipal_plain e₀ u
  obtain ⟨left', hleft', hpl'⟩ :=
    ScopedTerm.reified_prefix_after_plain_subst
      code u.substitution hplain
      (δ.diagram.presentation.graph.source e) pol f hf left hpl
  obtain ⟨right', hright', hpr'⟩ :=
    ScopedTerm.reified_prefix_after_plain_subst
      code u.substitution hplain
      (δ.diagram.presentation.graph.target e) (!pol) f hf right hpr
  refine ⟨pol, f, hf, left', right', ?_, ?_, hpl', hpr', ha, hb⟩
  · calc
      δ.substitutedEdgeSide u.substitution e false =
          (ScopedTerm.subst u.substitution
            (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e)
              (Term.app (.colour pol f hf) left))).toSource code := by
        unfold DiagramOver.substitutedEdgeSide
        rw [δ.oldEdgeSideScopedTerm_eq e false, hl]
        rfl
      _ = Term.app (.colour pol f hf) left' := hleft'
  · calc
      δ.substitutedEdgeSide u.substitution e true =
          (ScopedTerm.subst u.substitution
            (ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e)
              (Term.app (.colour (!pol) f hf) right))).toSource code := by
        unfold DiagramOver.substitutedEdgeSide
        rw [δ.oldEdgeSideScopedTerm_eq e true, hr]
        rfl
      _ = Term.app (.colour (!pol) f hf) right' := hright'

/-- With colours erased, a substituted end is the matching side of the
edge's equation after the principal unifier. -/
theorem DiagramOver.substitutedEdgeSide_underlying
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin δ.diagram.presentation.graph.edgeCount) (side : Bool) :
    Term.underlying (δ.substitutedEdgeSide u.substitution e side) =
      (if side then ((δ.underlyingEquation e).substitute u.substitution).rhs
       else ((δ.underlyingEquation e).substitute u.substitution).lhs).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  unfold DiagramOver.substitutedEdgeSide
  rw [δ.oldEdgeSideScopedTerm_eq]
  exact δ.principal_oldEdgeSide_erasedProvenance e₀ u e side

/-- The two substituted ends of every surviving edge are dual. -/
theorem DiagramOver.substitutedEdgeSide_dual
    (δ : DiagramOver Ψ A)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (e : Fin indices.edgeCount) :
    Dual A
      (δ.substitutedEdgeSide u.substitution (indices.edge.forward e).val false)
      (δ.substitutedEdgeSide u.substitution (indices.edge.forward e).val true) := by
  obtain ⟨η, hη⟩ :=
    δ.principalContraction_reifiedRemainder_solvable hc e₀ u indices
  obtain ⟨pol, f, hf, argsL, argsR, hl, hr, hpl, hpr, ha, hb⟩ :=
    δ.substitutedEdgeSide_prefix ho e₀ u (indices.edge.forward e).val
  have herasedL := δ.substitutedEdgeSide_underlying e₀ u
    (indices.edge.forward e).val false
  have herasedR := δ.substitutedEdgeSide_underlying e₀ u
    (indices.edge.forward e).val true
  rw [hl] at herasedL ⊢
  rw [hr] at herasedR ⊢
  apply dual_prefix_of_erased_unifiable A pol f hf argsL argsR hpl hpr ha hb
  refine ⟨η, ?_⟩
  rw [herasedL, herasedR]
  exact hη e

/-- One substitution per contracted vertex: the identity at the fused
vertex, whose star already carries θ, and θ on an untouched occurrence's
variables, reified. -/
noncomputable def DiagramOver.contractionVertexInstance
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    δ.diagram.presentation.graph.ContractedVertices e₀ → Nat → Term σ
  | .inr _ => fun x => Term.var x
  | .inl old => fun x => (θ old.val x).toSource
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)

@[simp] theorem DiagramOver.contractionVertexInstance_fused
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (t : Unit) :
    δ.contractionVertexInstance e₀ θ (.inr t) = fun x => Term.var x := rfl

@[simp] theorem DiagramOver.contractionVertexInstance_untouched
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (old : {v : Fin δ.diagram.presentation.graph.vertexCount //
      v ≠ δ.diagram.presentation.graph.source e₀ ∧
        v ≠ δ.diagram.presentation.graph.target e₀}) :
    δ.contractionVertexInstance e₀ θ (.inl old) =
      fun x => (θ old.val x).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := rfl

/-- **The vertex instance along the canonical vertex isomorphism.** The right
side is the case split by which the retired `paper2022VertexInstance e₀ u w`
was defined, with `θ := u.substitution`. So this theorem is the transport
between the two, the certificate for batch 4's one change of an elaborated
statement (`contractEdge_edgeSide_instance`, #123). -/
theorem DiagramOver.contractionVertexInstance_transport
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (w : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) :
    δ.contractionVertexInstance e₀ θ
        ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.forward w) =
      match (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.forward w with
      | .inr _ => fun x => Term.var x
      | .inl old => fun x => (θ old.val x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  cases (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.forward w <;> rfl

/-- At the fused end of a surviving edge, the fused star has a ray for
the old port: its value is the substituted old ray, and its position
decodes to that port. -/
theorem DiagramOver.fusedEndRay_exists
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool)
    (hv : (δ.portAtEdgeSide (indices.edge.forward e).val side).vertex =
        δ.diagram.presentation.graph.source e₀ ∨
      (δ.portAtEdgeSide (indices.edge.forward e).val side).vertex =
        δ.diagram.presentation.graph.target e₀) :
    ∃ r : IndexedRay (δ.withFusedStar (δ.fusedRawStar e₀ θ))
        (δ.shiftedContractionVertexLabel e₀ (.inr ())),
      r.value = δ.substitutedEdgeSide θ (indices.edge.forward e).val side ∧
      δ.canonicalPortDecode e₀ indices
        ⟨indices.vertex.backward (.inr ()), r.index.val⟩ =
        some (δ.portAtEdgeSide (indices.edge.forward e).val side) := by
  classical
  let g := δ.diagram.presentation.graph
  let old := (indices.edge.forward e).val
  let p := δ.portAtEdgeSide old side
  by_cases hloop : g.source e₀ = g.target e₀
  · have hstar :
        (δ.withFusedStar (δ.fusedRawStar e₀ θ))
          (δ.shiftedContractionVertexLabel e₀ (.inr ())) =
        (δ.occurrenceExpandedConstellation θ
          (δ.loopCanonicalRawStar e₀ hloop θ)) 0 := by
      have hF : δ.fusedRawStar e₀ θ =
          δ.loopCanonicalRawStar e₀ hloop θ := dite_eq_left hloop
      rw [hF]
      rfl
    have hs : p.vertex = g.source e₀ := by
      rcases hv with h | h
      · exact h
      · exact h.trans hloop.symm
    have hp := δ.retainedEndpoint_is_loopSurvivor hi e₀ hloop
      (indices.edge.forward e) side hs
    obtain ⟨q, hq⟩ := δ.loopLocalSurvivor_has_position e₀ hloop p hp
    refine ⟨(δ.loopCanonicalIndexedRay e₀ hloop θ q).relocateByRawStar hstar,
      ?_, ?_⟩
    · change (δ.loopCanonicalIndexedRay e₀ hloop θ q).value = _
      rw [δ.loopCanonicalIndexedRay_value]
      unfold DiagramOver.substitutedEdgeSide
      rw [δ.loopFusedRay_matches_oldEdgeEnd e₀ hloop θ q old side hq]
    · exact (δ.canonicalPortDecode_loopFusion e₀ indices hloop q).trans
        (congrArg some hq)
  · have hstar :
        (δ.withFusedStar (δ.fusedRawStar e₀ θ))
          (δ.shiftedContractionVertexLabel e₀ (.inr ())) =
        (δ.occurrenceExpandedConstellation θ
          (δ.nonloopCanonicalRawStar e₀ θ)) 0 := by
      have hF : δ.fusedRawStar e₀ θ =
          δ.nonloopCanonicalRawStar e₀ θ := dite_eq_right hloop
      rw [hF]
      rfl
    have hp := δ.retainedEndpoint_is_nonloopSurvivor hi e₀ hloop
      (indices.edge.forward e) side hv
    obtain ⟨q, hq⟩ := δ.localSurvivor_has_position e₀ p hp
    refine ⟨(δ.nonloopCanonicalIndexedRay e₀ θ q).relocateByRawStar hstar,
      ?_, ?_⟩
    · change (δ.nonloopCanonicalIndexedRay e₀ θ q).value = _
      rw [δ.nonloopCanonicalIndexedRay_value]
      unfold DiagramOver.substitutedEdgeSide
      rw [δ.fusedStarRay_matches_oldEdgeEnd e₀ θ q old side hq]
    · exact (δ.canonicalPortDecode_nonloopFusion e₀ indices hloop q).trans
        (congrArg some hq)

/-- Each end of a surviving edge has a ray in Φ+φ: the old template ray
at an untouched end, the fused star's ray at the fused end. Under the
vertex's instance it is the substituted old ray, its position decodes to
the old port, and it carries a selected colour. -/
theorem DiagramOver.contractEdgeRay_exists
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    ∃ r : IndexedRay (δ.withFusedStar (δ.fusedRawStar e₀ θ))
        (δ.shiftedContractionVertexLabel e₀ (indices.vertex.forward
          (if side then indices.toFiniteMultigraph.target e
            else indices.toFiniteMultigraph.source e))),
      Term.subst (δ.contractionVertexInstance e₀ θ (indices.vertex.forward
          (if side then indices.toFiniteMultigraph.target e
            else indices.toFiniteMultigraph.source e))) r.value =
        δ.substitutedEdgeSide θ (indices.edge.forward e).val side ∧
      δ.canonicalPortDecode e₀ indices
        ⟨if side then indices.toFiniteMultigraph.target e
           else indices.toFiniteMultigraph.source e, r.index.val⟩ =
        some (δ.portAtEdgeSide (indices.edge.forward e).val side) ∧
      HasSelectedColour A r.value := by
  classical
  let g := δ.diagram.presentation.graph
  let old := (indices.edge.forward e).val
  let p := δ.portAtEdgeSide old side
  let newV : Fin indices.vertexCount :=
    if side then indices.toFiniteMultigraph.target e
      else indices.toFiniteMultigraph.source e
  have hv : indices.vertex.forward newV = g.contractVertex e₀ p.vertex :=
    δ.retainedEdge_newVertex_eq e₀ indices e side
  have hvb : newV = indices.vertex.backward (g.contractVertex e₀ p.vertex) := by
    calc
      newV = indices.vertex.backward (indices.vertex.forward newV) :=
        (indices.vertex.leftInv _).symm
      _ = indices.vertex.backward (g.contractVertex e₀ p.vertex) :=
        congrArg indices.vertex.backward hv
  have hlocal :
      ∃ r : IndexedRay (δ.withFusedStar (δ.fusedRawStar e₀ θ))
          (δ.shiftedContractionVertexLabel e₀ (g.contractVertex e₀ p.vertex)),
        Term.subst (δ.contractionVertexInstance e₀ θ
            (g.contractVertex e₀ p.vertex)) r.value =
          δ.substitutedEdgeSide θ old side ∧
        δ.canonicalPortDecode e₀ indices
          ⟨indices.vertex.backward (g.contractVertex e₀ p.vertex),
            r.index.val⟩ = some p ∧
        HasSelectedColour A r.value := by
    by_cases hfused : p.vertex = g.source e₀ ∨ p.vertex = g.target e₀
    · have hc : g.contractVertex e₀ p.vertex = .inr () := by
        rcases hfused with hs | ht
        · rw [hs]
          exact g.contractVertex_source e₀
        · rw [ht]
          exact g.contractVertex_target e₀
      rw [hc]
      obtain ⟨r, hval, hdec⟩ :=
        δ.fusedEndRay_exists hi e₀ indices θ e side hfused
      refine ⟨r, ?_, hdec, ?_⟩
      · change Term.subst (fun x => Term.var x) r.value = _
        rw [subst_var_id, hval]
      · have hcol := δ.substitutedEdgeSide_selectedColour (A := A) θ old side
        rw [← hval] at hcol
        exact hcol
    · have hs : p.vertex ≠ g.source e₀ := fun h => hfused (Or.inl h)
      have ht : p.vertex ≠ g.target e₀ := fun h => hfused (Or.inr h)
      have hc : g.contractVertex e₀ p.vertex = .inl ⟨p.vertex, hs, ht⟩ := by
        simp [FiniteMultigraph.contractVertex, hs, ht]
      rw [hc]
      refine ⟨δ.retainedTemplateEdgeSideRay (δ.fusedRawStar e₀ θ) old side,
        ?_, ?_, ?_⟩
      · exact (δ.substitutedEdgeSide_eq_subst θ old side).symm
      · rw [δ.canonicalPortDecode_untouched e₀ indices ⟨p.vertex, hs, ht⟩,
          δ.retainedTemplateEdgeSideRay_position]
      · exact δ.oldEdgeSide_selectedColour old side
  let P : Term σ → Nat → Prop := fun value position =>
    Term.subst (δ.contractionVertexInstance e₀ θ
        (g.contractVertex e₀ p.vertex)) value =
      δ.substitutedEdgeSide θ old side ∧
    δ.canonicalPortDecode e₀ indices
      ⟨indices.vertex.backward (g.contractVertex e₀ p.vertex), position⟩ =
        some p ∧
    HasSelectedColour A value
  obtain ⟨r, hinst, hdec, hcol⟩ := IndexedRay.exists_sourceIndex_transport
    (congrArg (δ.shiftedContractionVertexLabel e₀) hv) P hlocal
  refine ⟨r, ?_, ?_, hcol⟩
  · exact (congrArg (fun w => Term.subst (δ.contractionVertexInstance e₀ θ w)
      r.value) hv).trans hinst
  · exact (congrArg (fun v => δ.canonicalPortDecode e₀ indices
      ⟨v, r.index.val⟩) hvb).trans hdec

/-- The ray of Φ+φ chosen at one end of a surviving edge. -/
noncomputable def DiagramOver.contractEdgeRay
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    IndexedRay (δ.withFusedStar (δ.fusedRawStar e₀ θ))
      (δ.shiftedContractionVertexLabel e₀ (indices.vertex.forward
        (if side then indices.toFiniteMultigraph.target e
          else indices.toFiniteMultigraph.source e))) :=
  Classical.choose (δ.contractEdgeRay_exists hi e₀ indices θ e side)

theorem DiagramOver.contractEdgeRay_instance
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    Term.subst (δ.contractionVertexInstance e₀ θ (indices.vertex.forward
        (if side then indices.toFiniteMultigraph.target e
          else indices.toFiniteMultigraph.source e)))
        (δ.contractEdgeRay hi e₀ indices θ e side).value =
      δ.substitutedEdgeSide θ (indices.edge.forward e).val side :=
  (Classical.choose_spec (δ.contractEdgeRay_exists hi e₀ indices θ e side)).1

theorem DiagramOver.contractEdgeRay_port
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    δ.canonicalPortDecode e₀ indices
      ⟨if side then indices.toFiniteMultigraph.target e
         else indices.toFiniteMultigraph.source e,
        (δ.contractEdgeRay hi e₀ indices θ e side).index.val⟩ =
      some (δ.portAtEdgeSide (indices.edge.forward e).val side) :=
  (Classical.choose_spec (δ.contractEdgeRay_exists hi e₀ indices θ e side)).2.1

theorem DiagramOver.contractEdgeRay_selectedColour
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    HasSelectedColour A (δ.contractEdgeRay hi e₀ indices θ e side).value :=
  (Classical.choose_spec (δ.contractEdgeRay_exists hi e₀ indices θ e side)).2.2

/-- Every surviving edge realised over Φ+φ, with `Dual` reflected from
the substituted old rays through the vertex instances. -/
noncomputable def DiagramOver.contractEdgeRealisation
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    δ.ResidualEdgeRealisation e₀
      (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀)
      (δ.withFusedStar (δ.fusedRawStar e₀ u.substitution)) where
  vertexLabel v := δ.shiftedContractionVertexLabel e₀
    ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.forward v)
  vertexDefined := δ.shiftedFinContractionVertexDefined e₀ _ _
  selectedRay := δ.contractEdgeRay hi e₀ _ u.substitution
  duality := by
    intro e
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    have h := δ.substitutedEdgeSide_dual ho hc e₀ u indices e
    rw [← δ.contractEdgeRay_instance hi e₀ indices u.substitution e false,
      ← δ.contractEdgeRay_instance hi e₀ indices u.substitution e true] at h
    exact SourceDualDescent.dual_of_subst A _ _ _ _
      (δ.contractEdgeRay_selectedColour hi e₀ indices u.substitution e false)
      (δ.contractEdgeRay_selectedColour hi e₀ indices u.substitution e true) h
  reflectsOldPort := by
    intro e f s t h
    exact δ.canonicalPortDecode_reflects e₀ _ _ _ _ _
      (δ.contractEdgeRay_port hi e₀ _ u.substitution e s)
      (δ.contractEdgeRay_port hi e₀ _ u.substitution f t) h

/-- The step's diagram over Φ+φ, as a presented diagram. -/
noncomputable def DiagramOver.contractEdgePresentedDiagram
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    PresentedDiagram
      (δ.withFusedStar
        (δ.fusedRawStar e₀ u.substitution)) A :=
  (δ.contractEdgeRealisation hi ho hc e₀ u).toPresentedDiagram hi

/-- **One contraction step** (ES2022 Def 2.22, nondeleting): the diagram
over Φ+φ obtained by contracting edge `e₀` of a ray-injective, objective,
correct diagram with the principal unifier `u`. It is not the thesis's
deleting update (§49.33); the module docstring states the source scope. -/
noncomputable def DiagramOver.contractEdge
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    DiagramOver
      (quotientOfRaw (δ.withFusedStar
        (δ.fusedRawStar e₀ u.substitution))) A :=
  (δ.contractEdgeRealisation hi ho hc e₀ u).toDiagramOver hi

end TranscendentalSyntax.SourceStellar
