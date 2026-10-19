import TranscendentalSyntax.Paper2022DirectInstanceDescent

/-!
# Source-valid canonical ray positions always have an old occurrence

For the true 2022 nondeleting Φ+φ source diagram, a source-valid ray
position can never decode to none. The previous decoder was partial
on arbitrary Nat positions, a necessary defensive definition because
ray ports in FiniteMultigraph store a Nat position. Here genuine source
availability supplies the missing Fin bounds.

Every decoded old ray position also genuinely exists in the old
source star. This excludes invented free rays in the contracted graph.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The converse of the existing port_lt_occurrenceRawStar lemma. -/
theorem DiagramOver.portAvailable_of_occurrenceRawStar_lt
    (δ : DiagramOver Ψ A)
    (p : RayPort δ.diagram.presentation.graph)
    (hp : p.position < (δ.occurrenceRawStar p.vertex).1) :
    PortAvailable δ p := by
  refine ⟨alphaClassOfRaw (δ.occurrenceRawStar p.vertex), ?_, hp⟩
  change Ψ (δ.diagram.presentation.map.vertex p.vertex) =
      some (alphaClassOfRaw (δ.occurrenceRawStar p.vertex))
  have heq : (quotientOfRaw δ.raw)
      (δ.diagram.presentation.map.vertex p.vertex) =
        Ψ (δ.diagram.presentation.map.vertex p.vertex) :=
    congrArg (fun family : Constellation σ =>
      family (δ.diagram.presentation.map.vertex p.vertex)) δ.identifies
  apply heq.symm.trans
  change (δ.raw (δ.diagram.presentation.map.vertex p.vertex)).map
      alphaClassOfRaw =
      some (alphaClassOfRaw (δ.occurrenceRawStar p.vertex))
  rw [δ.occurrenceRawStar_found]
  rfl

/-- Every surviving local endpoint ray position of a nonloop fusion
belongs to an actual old raw source star, whether or not a dependency
edge uses it. -/
theorem DiagramOver.fusedStarOriginalPort_available
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (s : δ.FusedStarPositions e₀) :
    PortAvailable δ (δ.fusedStarOriginalPort e₀ s) := by
  cases s with
  | inl j =>
      let ray := (δ.diagram.presentation.map.edge e₀).left
      refine ⟨alphaClassOfRaw (⟨ray.count, ray.star⟩ : RawStar σ), ?_, j.val.isLt⟩
      change Ψ (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e₀)) =
        some (alphaClassOfRaw (⟨ray.count, ray.star⟩ : RawStar σ))
      have heq : (quotientOfRaw δ.raw)
          (δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.source e₀)) =
          Ψ (δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.source e₀)) :=
        congrArg (fun family : Constellation σ =>
          family (δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.source e₀))) δ.identifies
      apply heq.symm.trans
      change (δ.raw (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e₀))).map
          alphaClassOfRaw = some _
      rw [← δ.diagram.presentation.map.preservesSource e₀, ray.found]
      rfl
  | inr j =>
      let ray := (δ.diagram.presentation.map.edge e₀).right
      refine ⟨alphaClassOfRaw (⟨ray.count, ray.star⟩ : RawStar σ), ?_, j.val.isLt⟩
      change Ψ (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e₀)) =
        some (alphaClassOfRaw (⟨ray.count, ray.star⟩ : RawStar σ))
      have heq : (quotientOfRaw δ.raw)
          (δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.target e₀)) =
          Ψ (δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.target e₀)) :=
        congrArg (fun family : Constellation σ =>
          family (δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.target e₀))) δ.identifies
      apply heq.symm.trans
      change (δ.raw (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e₀))).map
          alphaClassOfRaw = some _
      rw [← δ.diagram.presentation.map.preservesTarget e₀, ray.found]
      rfl

/-- The same fact for a selected graph self-loop, whose residual ray
positions come from ONE star and are not copied as a disjoint sum. -/
theorem DiagramOver.loopFusedOriginalPort_available
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (s : δ.LoopFusedPositions e₀ hloop) :
    PortAvailable δ (δ.loopFusedOriginalPort e₀ hloop s) := by
  let ray := (δ.diagram.presentation.map.edge e₀).left
  refine ⟨alphaClassOfRaw (⟨ray.count, ray.star⟩ : RawStar σ), ?_, s.val.isLt⟩
  change Ψ (δ.diagram.presentation.map.vertex
    (δ.diagram.presentation.graph.source e₀)) =
    some (alphaClassOfRaw (⟨ray.count, ray.star⟩ : RawStar σ))
  have heq : (quotientOfRaw δ.raw)
      (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e₀)) =
      Ψ (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e₀)) :=
    congrArg (fun family : Constellation σ =>
      family (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e₀))) δ.identifies
  apply heq.symm.trans
  change (δ.raw (δ.diagram.presentation.map.vertex
    (δ.diagram.presentation.graph.source e₀))).map alphaClassOfRaw = some _
  rw [← δ.diagram.presentation.map.preservesSource e₀, ray.found]
  rfl

/-- Every source-AVAILABLE new ray of the exact #48 quotient-level
diagram has one old source-AVAILABLE ray occurrence, with the exact
finite port decoder equality. No ray may appear out of thin air.
This includes newly fused self-loop star positions and untouched
reused templates, but not any arbitrary Nat position outside stars. -/
theorem DiagramOver.paper2022Residual_available_decodes
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (q : RayPort
      (δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u).diagram.presentation.graph)
    (hq : PortAvailable
      (δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u) q) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    ∃ p : RayPort δ.diagram.presentation.graph,
      PortAvailable δ p ∧
      δ.canonicalPortDecode e₀ indices q = some p := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  have hbound := Δ.port_lt_occurrenceRawStar q hq
  cases hv : indices.vertex.forward q.vertex with
  | inl old =>
      have hlabel : Δ.diagram.presentation.map.vertex q.vertex =
          δ.diagram.presentation.map.vertex old.val + 1 := by
        change δ.shiftedContractionVertexLabel e₀
          (indices.vertex.forward q.vertex) =
            δ.diagram.presentation.map.vertex old.val + 1
        rw [hv]
        rfl
      have hs : Δ.occurrenceRawStar q.vertex =
          δ.occurrenceRawStar old.val := by
        apply Option.some.inj
        calc
          some (Δ.occurrenceRawStar q.vertex) =
            Δ.raw (Δ.diagram.presentation.map.vertex q.vertex) :=
              (Δ.occurrenceRawStar_found q.vertex).symm
          _ = δ.raw (δ.diagram.presentation.map.vertex old.val) := by
            rw [hlabel]
            rfl
          _ = some (δ.occurrenceRawStar old.val) :=
            δ.occurrenceRawStar_found old.val
      rw [hs] at hbound
      let p : RayPort δ.diagram.presentation.graph :=
        ⟨old.val, q.position⟩
      have hav : PortAvailable δ p :=
        δ.portAvailable_of_occurrenceRawStar_lt p hbound
      refine ⟨p, hav, ?_⟩
      change δ.canonicalPortDecode e₀ indices
        ⟨q.vertex, q.position⟩ = some (⟨old.val, q.position⟩ :
          RayPort δ.diagram.presentation.graph)
      simp [DiagramOver.canonicalPortDecode, hv]
  | inr unitV =>
      cases unitV
      have hlabel : Δ.diagram.presentation.map.vertex q.vertex = 0 := by
        change δ.shiftedContractionVertexLabel e₀
          (indices.vertex.forward q.vertex) = 0
        rw [hv]
        rfl
      have hs : Δ.occurrenceRawStar q.vertex = fused := by
        apply Option.some.inj
        calc
          some (Δ.occurrenceRawStar q.vertex) =
            Δ.raw (Δ.diagram.presentation.map.vertex q.vertex) :=
              (Δ.occurrenceRawStar_found q.vertex).symm
          _ = some fused := by rw [hlabel]; rfl
      rw [hs] at hbound
      by_cases hloop : δ.diagram.presentation.graph.source e₀ =
          δ.diagram.presentation.graph.target e₀
      · have hj : q.position < δ.loopFusionRayCount e₀ := by
          have hstar : fused = δ.loopCanonicalRawStar e₀ hloop u.substitution := by
            simp [fused, DiagramOver.canonicalResidualRawStar, hloop]
          rw [hstar] at hbound
          change q.position < δ.loopFusionRayCount e₀ at hbound
          exact hbound
        let s := (δ.loopFusionIndex e₀ hloop).forward ⟨q.position, hj⟩
        let p := δ.loopFusedOriginalPort e₀ hloop s
        refine ⟨p, δ.loopFusedOriginalPort_available e₀ hloop s, ?_⟩
        have hvertex : q.vertex = indices.vertex.backward (.inr ()) :=
          (indices.vertex.leftInv q.vertex).symm.trans
            (congrArg indices.vertex.backward hv)
        have hpos : q.position =
            ((δ.loopFusionIndex e₀ hloop).backward s).val := by
          have hx := congrArg Fin.val
            ((δ.loopFusionIndex e₀ hloop).leftInv ⟨q.position, hj⟩)
          exact hx.symm
        have hq' : q =
            (⟨indices.vertex.backward (.inr ()),
                ((δ.loopFusionIndex e₀ hloop).backward s).val⟩ :
              RayPort indices.toFiniteMultigraph) :=
          rayPort_eq_parts q _ hvertex hpos
        rw [hq']
        exact δ.canonicalPortDecode_loopFusion e₀ indices hloop s
      · have hj : q.position < δ.nonloopFusionRayCount e₀ := by
          have hstar : fused = δ.nonloopCanonicalRawStar e₀ u.substitution := by
            simp [fused, DiagramOver.canonicalResidualRawStar, hloop]
          rw [hstar] at hbound
          change q.position < δ.nonloopFusionRayCount e₀ at hbound
          exact hbound
        let s := (δ.nonloopFusionIndex e₀).forward ⟨q.position, hj⟩
        let p := δ.fusedStarOriginalPort e₀ s
        refine ⟨p, δ.fusedStarOriginalPort_available e₀ s, ?_⟩
        have hvertex : q.vertex = indices.vertex.backward (.inr ()) :=
          (indices.vertex.leftInv q.vertex).symm.trans
            (congrArg indices.vertex.backward hv)
        have hpos : q.position =
            ((δ.nonloopFusionIndex e₀).backward s).val := by
          have hx := congrArg Fin.val
            ((δ.nonloopFusionIndex e₀).leftInv ⟨q.position, hj⟩)
          exact hx.symm
        have hq' : q =
            (⟨indices.vertex.backward (.inr ()),
                ((δ.nonloopFusionIndex e₀).backward s).val⟩ :
              RayPort indices.toFiniteMultigraph) :=
          rayPort_eq_parts q _ hvertex hpos
        rw [hq']
        exact δ.canonicalPortDecode_nonloopFusion e₀ indices hloop s

end TranscendentalSyntax.SourceStellar
