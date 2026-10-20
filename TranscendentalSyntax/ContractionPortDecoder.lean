import TranscendentalSyntax.CanonicalPortDecoder
import TranscendentalSyntax.ContractionCarrierFreeRays
import TranscendentalSyntax.ContractionResidual

/-!
# Decoding the ports of the residual

On the residual over Φ+φ, the port decoder maps each new ray position back to
its old occurrence port. Each available position decodes to an available
old port, decoding is injective where it is defined, and no position
decodes to a port the selected edge consumed. `CanonicalPortDecoder` defines
the decoder itself.

This module merges `Paper2022PortDecoderUnique`, `Paper2022AvailablePortDecode`, `Paper2022DecoderPortSafety` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## Unique decoding of actual canonical residual ray positions

The decoder is not total on arbitrary Nat positions; outside the
finite fused star it returns none. But when it returns a valid old
occurrence port, its preimage is unique, even when two ray terms are
equal or several old vertices carry a single source-star template.

This is a fact about the finite ray position isomorphisms, not about
coloured term content, unification, or principal solutions.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The old and new occurrence indices are injectively paired on
every *decodable* contracted port. This holds for selected self-loops
and non-loops and includes untouched vertices. -/
theorem DiagramOver.canonicalPortDecode_injective_on_some
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (q r : RayPort indices.toFiniteMultigraph)
    (p : RayPort δ.diagram.presentation.graph)
    (hq : δ.canonicalPortDecode e₀ indices q = some p)
    (hr : δ.canonicalPortDecode e₀ indices r = some p) :
    q = r := by
  classical
  cases hqv : indices.vertex.forward q.vertex with
  | inl oldQ =>
      cases hrv : indices.vertex.forward r.vertex with
      | inl oldR =>
          have hq' : (⟨oldQ.val, q.position⟩ :
              RayPort δ.diagram.presentation.graph) = p := by
            have hx := hq
            simp [DiagramOver.canonicalPortDecode, hqv] at hx
            exact hx
          have hr' : (⟨oldR.val, r.position⟩ :
              RayPort δ.diagram.presentation.graph) = p := by
            have hx := hr
            simp [DiagramOver.canonicalPortDecode, hrv] at hx
            exact hx
          have hov : oldQ.val = oldR.val :=
            congrArg RayPort.vertex (hq'.trans hr'.symm)
          have hsub : oldQ = oldR := Subtype.ext hov
          have hvr : q.vertex = r.vertex := by
            have hh : indices.vertex.forward q.vertex =
                indices.vertex.forward r.vertex := by
              rw [hqv, hrv, hsub]
            have hh' := congrArg indices.vertex.backward hh
            exact (indices.vertex.leftInv q.vertex).symm.trans
              (hh'.trans (indices.vertex.leftInv r.vertex))
          have hpos : q.position = r.position :=
            congrArg (fun z : RayPort δ.diagram.presentation.graph => z.position)
              (hq'.trans hr'.symm)
          exact rayPort_eq_parts q r hvr hpos
      | inr unitR =>
          cases unitR
          have hq' : (⟨oldQ.val, q.position⟩ :
              RayPort δ.diagram.presentation.graph) = p := by
            have hx := hq
            simp [DiagramOver.canonicalPortDecode, hqv] at hx
            exact hx
          by_cases hloop : δ.diagram.presentation.graph.source e₀ =
              δ.diagram.presentation.graph.target e₀
          · by_cases hj : r.position < δ.loopFusionRayCount e₀
            · have hr' :
                δ.loopFusedOriginalPort e₀ hloop
                  ((δ.loopFusionIndex e₀ hloop).forward ⟨r.position, hj⟩) = p := by
                have hx := hr
                simp [DiagramOver.canonicalPortDecode, hrv, hloop, hj] at hx
                exact hx
              have hv := congrArg RayPort.vertex (hq'.trans hr'.symm)
              exact False.elim (oldQ.property.1 (hv.trans
                (by rfl)))
            · have hx := hr
              simp [DiagramOver.canonicalPortDecode, hrv, hloop, hj] at hx
          · by_cases hj : r.position < δ.nonloopFusionRayCount e₀
            · have hr' :
                δ.fusedStarOriginalPort e₀
                  ((δ.nonloopFusionIndex e₀).forward ⟨r.position, hj⟩) = p := by
                have hx := hr
                simp [DiagramOver.canonicalPortDecode, hrv, hloop, hj] at hx
                exact hx
              have hs := δ.fusedStarOriginalPort_local e₀
                ((δ.nonloopFusionIndex e₀).forward ⟨r.position, hj⟩)
              rcases hs with ⟨hsrc, _, _⟩ | ⟨htgt, _, _⟩
              · exact False.elim (oldQ.property.1
                  ((congrArg RayPort.vertex (hq'.trans hr'.symm)).trans hsrc))
              · exact False.elim (oldQ.property.2
                  ((congrArg RayPort.vertex (hq'.trans hr'.symm)).trans htgt))
            · have hx := hr
              simp [DiagramOver.canonicalPortDecode, hrv, hloop, hj] at hx
  | inr unitQ =>
      cases unitQ
      cases hrv : indices.vertex.forward r.vertex with
      | inl oldR =>
          have hr' : (⟨oldR.val, r.position⟩ :
              RayPort δ.diagram.presentation.graph) = p := by
            have hx := hr
            simp [DiagramOver.canonicalPortDecode, hrv] at hx
            exact hx
          by_cases hloop : δ.diagram.presentation.graph.source e₀ =
              δ.diagram.presentation.graph.target e₀
          · by_cases hj : q.position < δ.loopFusionRayCount e₀
            · have hq' :
                δ.loopFusedOriginalPort e₀ hloop
                  ((δ.loopFusionIndex e₀ hloop).forward ⟨q.position, hj⟩) = p := by
                have hx := hq
                simp [DiagramOver.canonicalPortDecode, hqv, hloop, hj] at hx
                exact hx
              have hv := congrArg RayPort.vertex (hr'.trans hq'.symm)
              exact False.elim (oldR.property.1 (hv.trans (by rfl)))
            · have hx := hq
              simp [DiagramOver.canonicalPortDecode, hqv, hloop, hj] at hx
          · by_cases hj : q.position < δ.nonloopFusionRayCount e₀
            · have hq' :
                δ.fusedStarOriginalPort e₀
                  ((δ.nonloopFusionIndex e₀).forward ⟨q.position, hj⟩) = p := by
                have hx := hq
                simp [DiagramOver.canonicalPortDecode, hqv, hloop, hj] at hx
                exact hx
              have hs := δ.fusedStarOriginalPort_local e₀
                ((δ.nonloopFusionIndex e₀).forward ⟨q.position, hj⟩)
              rcases hs with ⟨hsrc, _, _⟩ | ⟨htgt, _, _⟩
              · exact False.elim (oldR.property.1
                  ((congrArg RayPort.vertex (hr'.trans hq'.symm)).trans hsrc))
              · exact False.elim (oldR.property.2
                  ((congrArg RayPort.vertex (hr'.trans hq'.symm)).trans htgt))
            · have hx := hq
              simp [DiagramOver.canonicalPortDecode, hqv, hloop, hj] at hx
      | inr unitR =>
          cases unitR
          have hvr : q.vertex = r.vertex := by
            have hh : indices.vertex.forward q.vertex =
                indices.vertex.forward r.vertex := by rw [hqv, hrv]
            have hh' := congrArg indices.vertex.backward hh
            exact (indices.vertex.leftInv q.vertex).symm.trans
              (hh'.trans (indices.vertex.leftInv r.vertex))
          by_cases hloop : δ.diagram.presentation.graph.source e₀ =
              δ.diagram.presentation.graph.target e₀
          · by_cases hjq : q.position < δ.loopFusionRayCount e₀
            · by_cases hjr : r.position < δ.loopFusionRayCount e₀
              · have hq' : δ.loopFusedOriginalPort e₀ hloop
                    ((δ.loopFusionIndex e₀ hloop).forward ⟨q.position, hjq⟩) = p := by
                  have hx := hq
                  simp [DiagramOver.canonicalPortDecode, hqv, hloop, hjq] at hx
                  exact hx
                have hr' : δ.loopFusedOriginalPort e₀ hloop
                    ((δ.loopFusionIndex e₀ hloop).forward ⟨r.position, hjr⟩) = p := by
                  have hx := hr
                  simp [DiagramOver.canonicalPortDecode, hrv, hloop, hjr] at hx
                  exact hx
                have hz := δ.loopFusedOriginalPort_injective e₀ hloop
                  (hq'.trans hr'.symm)
                have hfin : (⟨q.position, hjq⟩ : Fin (δ.loopFusionRayCount e₀)) =
                  ⟨r.position, hjr⟩ :=
                  by
                    have h := congrArg (δ.loopFusionIndex e₀ hloop).backward hz
                    simpa only [(δ.loopFusionIndex e₀ hloop).leftInv] using h
                exact rayPort_eq_parts q r hvr (congrArg Fin.val hfin)
              · have hx := hr
                simp [DiagramOver.canonicalPortDecode, hrv, hloop, hjr] at hx
            · have hx := hq
              simp [DiagramOver.canonicalPortDecode, hqv, hloop, hjq] at hx
          · by_cases hjq : q.position < δ.nonloopFusionRayCount e₀
            · by_cases hjr : r.position < δ.nonloopFusionRayCount e₀
              · have hq' : δ.fusedStarOriginalPort e₀
                    ((δ.nonloopFusionIndex e₀).forward ⟨q.position, hjq⟩) = p := by
                  have hx := hq
                  simp [DiagramOver.canonicalPortDecode, hqv, hloop, hjq] at hx
                  exact hx
                have hr' : δ.fusedStarOriginalPort e₀
                    ((δ.nonloopFusionIndex e₀).forward ⟨r.position, hjr⟩) = p := by
                  have hx := hr
                  simp [DiagramOver.canonicalPortDecode, hrv, hloop, hjr] at hx
                  exact hx
                have hz := δ.fusedStarOriginalPort_injective e₀ hloop
                  (hq'.trans hr'.symm)
                have hfin : (⟨q.position, hjq⟩ : Fin (δ.nonloopFusionRayCount e₀)) =
                  ⟨r.position, hjr⟩ :=
                  by
                    have h := congrArg (δ.nonloopFusionIndex e₀).backward hz
                    simpa only [(δ.nonloopFusionIndex e₀).leftInv] using h
                exact rayPort_eq_parts q r hvr (congrArg Fin.val hfin)
              · have hx := hr
                simp [DiagramOver.canonicalPortDecode, hrv, hloop, hjr] at hx
            · have hx := hq
              simp [DiagramOver.canonicalPortDecode, hqv, hloop, hjq] at hx

end TranscendentalSyntax.SourceStellar


/-!
## Source-valid canonical ray positions always have an old occurrence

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
      (δ.contractEdge hi ho hc e₀ u).diagram.presentation.graph)
    (hq : PortAvailable
      (δ.contractEdge hi ho hc e₀ u) q) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    ∃ p : RayPort δ.diagram.presentation.graph,
      PortAvailable δ p ∧
      δ.canonicalPortDecode e₀ indices q = some p := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.contractEdge hi ho hc e₀ u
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


/-!
## No canonical survivor position decodes to a consumed ray port

This is the substantive source-position safety condition needed for
the converse free-occurrence theorem: the partial port decoder may
only return positions outside the two deleted selected edge-end rays.

It handles the one-star self-loop case separately from the disjoint
two-star nonloop case and never identifies equal-coloured ray values.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Any old port satisfying the local fused-survivor bounds is disjoint
from BOTH selected ray occurrences when the original edge is nonloop. -/
theorem DiagramOver.fusionLocalSurvivor_not_selected
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (p : RayPort δ.diagram.presentation.graph)
    (hp : δ.FusionLocalSurvivor e₀ p) :
    ¬ PortUsedBy δ p e₀ := by
  rintro (hleft | hright)
  · have hselected : p.vertex =
        δ.diagram.presentation.graph.source e₀ :=
      (congrArg RayPort.vertex hleft).symm
    rcases hp with ⟨hv, _, hn⟩ | ⟨hv, _, _⟩
    · exact hn (congrArg RayPort.position hleft).symm
    · exact hne (hselected.symm.trans hv)
  · have hselected : p.vertex =
        δ.diagram.presentation.graph.target e₀ :=
      (congrArg RayPort.vertex hright).symm
    rcases hp with ⟨hv, _, _⟩ | ⟨hv, _, hn⟩
    · exact hne (hv.symm.trans hselected)
    · exact hn (congrArg RayPort.position hright).symm

/-- Same property for the self-loop's single surviving star.
Both selected positions are excluded, without duplicating the star. -/
theorem DiagramOver.loopLocalSurvivor_not_selected
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (p : RayPort δ.diagram.presentation.graph)
    (hp : δ.LoopLocalSurvivor e₀ hloop p) :
    ¬ PortUsedBy δ p e₀ := by
  rintro (hleft | hright)
  · exact hp.2.2.1 (congrArg RayPort.position hleft).symm
  · exact hp.2.2.2 (congrArg RayPort.position hright).symm

/-- The old port returned by the canonical source decoder can NEVER
be one of the two consumed endpoints of the selected edge, regardless
of whether the new queried ray is free or used. -/
theorem DiagramOver.canonicalPortDecode_not_selected
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (q : RayPort indices.toFiniteMultigraph)
    (p : RayPort δ.diagram.presentation.graph)
    (hdecode : δ.canonicalPortDecode e₀ indices q = some p) :
    ¬ PortUsedBy δ p e₀ := by
  classical
  cases hv : indices.vertex.forward q.vertex with
  | inl old =>
      have hport : (⟨old.val, q.position⟩ :
          RayPort δ.diagram.presentation.graph) = p := by
        have hh := hdecode
        simp [DiagramOver.canonicalPortDecode, hv] at hh
        exact hh
      intro hused
      rcases hused with hs | ht
      · have hvertex : old.val =
          δ.diagram.presentation.graph.source e₀ := by
          exact (congrArg RayPort.vertex hport).trans
            (congrArg RayPort.vertex hs).symm
        exact old.property.1 hvertex
      · have hvertex : old.val =
          δ.diagram.presentation.graph.target e₀ := by
          exact (congrArg RayPort.vertex hport).trans
            (congrArg RayPort.vertex ht).symm
        exact old.property.2 hvertex
  | inr unitV =>
      cases unitV
      by_cases hloop : δ.diagram.presentation.graph.source e₀ =
          δ.diagram.presentation.graph.target e₀
      · by_cases hj : q.position < δ.loopFusionRayCount e₀
        · let s := (δ.loopFusionIndex e₀ hloop).forward ⟨q.position, hj⟩
          have hport : δ.loopFusedOriginalPort e₀ hloop s = p := by
            have hh := hdecode
            simp [DiagramOver.canonicalPortDecode, hv, hloop, hj] at hh
            exact hh
          have hp := δ.loopFusedOriginalPort_local e₀ hloop s
          rw [hport] at hp
          exact δ.loopLocalSurvivor_not_selected e₀ hloop p hp
        · have hh := hdecode
          simp [DiagramOver.canonicalPortDecode, hv, hloop, hj] at hh
      · by_cases hj : q.position < δ.nonloopFusionRayCount e₀
        · let s := (δ.nonloopFusionIndex e₀).forward ⟨q.position, hj⟩
          have hport : δ.fusedStarOriginalPort e₀ s = p := by
            have hh := hdecode
            simp [DiagramOver.canonicalPortDecode, hv, hloop, hj] at hh
            exact hh
          have hp := δ.fusedStarOriginalPort_local e₀ s
          rw [hport] at hp
          exact δ.fusionLocalSurvivor_not_selected e₀ hloop p hp
        · have hh := hdecode
          simp [DiagramOver.canonicalPortDecode, hv, hloop, hj] at hh

end TranscendentalSyntax.SourceStellar
