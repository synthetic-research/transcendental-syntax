import TranscendentalSyntax.Paper2022FusedFreePort

/-!
# Untouched free occurrences in the literal 2022 Φ+φ

Originally Study 52.

PR #51 proved that every originally free selected-endpoint ray has an
actual FREE occurrence in the new source diagram, with full coloured
substitution value. Here we add every originally FREE occurrence at
an UNTOUCHED graph vertex. The old source star remains literally
unchanged at its shifted source template label; but proof of free
status still uses the exact residual edge-port decoder.

Repeated templates, self-loops and original graph multiplicities are
not quotiented away.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- For every originally FREE untouched-vertex ray, the actual
nondeleting Φ+φ residual has that exact same source ray (no selected
substitution applied at the retained raw template), at the SAME
finite position. It is genuinely FREE in the new diagram.

This is not an equality of original and new *scoped* actualisations:
the new vertex has a different scope, and the principal global
residual unifier is not yet constructed. -/
theorem DiagramOver.paper2022UntouchedFreeRay_is_free
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex ≠ δ.diagram.presentation.graph.source e₀ ∧
      p.val.vertex ≠ δ.diagram.presentation.graph.target e₀) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    ∃ q : {q : RayPort Δ.diagram.presentation.graph // FreePort Δ q},
      δ.canonicalPortDecode e₀ indices q.val = some p.val ∧
      ∃ r : IndexedRay (δ.paper2022FusionRaw
          (δ.canonicalResidualRawStar e₀ u.substitution))
          (Δ.diagram.presentation.map.vertex q.val.vertex),
        r.index.val = q.val.position ∧
        r.value =
          (Classical.choose
            (δ.rawRayAtAvailablePort p.val p.property.1)).value := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  let old : {v : Fin δ.diagram.presentation.graph.vertexCount //
      v ≠ δ.diagram.presentation.graph.source e₀ ∧
      v ≠ δ.diagram.presentation.graph.target e₀} :=
    ⟨p.val.vertex, hv⟩
  let v := indices.vertex.backward (.inl old)
  let q : RayPort Δ.diagram.presentation.graph := ⟨v, p.val.position⟩
  have hlabel :
      Δ.diagram.presentation.map.vertex v =
        δ.diagram.presentation.map.vertex p.val.vertex + 1 := by
    change δ.shiftedContractionVertexLabel e₀
        (indices.vertex.forward (indices.vertex.backward (.inl old))) =
          δ.diagram.presentation.map.vertex p.val.vertex + 1
    rw [indices.vertex.rightInv]
    rfl
  have havailable : PortAvailable Δ q := by
    obtain ⟨s, hs, hb⟩ := p.property.1
    refine ⟨s, ?_, hb⟩
    change (quotientOfRaw (δ.paper2022FusionRaw fused))
      (Δ.diagram.presentation.map.vertex v) = some s
    rw [hlabel]
    change (quotientOfRaw δ.raw)
      (δ.diagram.presentation.map.vertex p.val.vertex) = some s
    rw [δ.identifies]
    exact hs
  have hdecode : δ.canonicalPortDecode e₀ indices q = some p.val := by
    change δ.canonicalPortDecode e₀ indices
      ⟨indices.vertex.backward (.inl old), p.val.position⟩ = some p.val
    exact δ.canonicalPortDecode_untouched e₀ indices old p.val.position
  have hfree : FreePort Δ q :=
    δ.paper2022Residual_free_of_decodes hi ho hc e₀ u
      q havailable p hdecode
  let rOld := Classical.choose (δ.rawRayAtAvailablePort p.val p.property.1)
  have hrOld :
      δ.raw (δ.diagram.presentation.map.vertex p.val.vertex) =
        some (⟨rOld.count, rOld.star⟩ : RawStar σ) := rOld.found
  let rNew : IndexedRay (δ.paper2022FusionRaw fused)
      (Δ.diagram.presentation.map.vertex q.vertex) := {
    count := rOld.count
    star := rOld.star
    found := by
      rw [hlabel]
      change δ.raw (δ.diagram.presentation.map.vertex p.val.vertex) =
        some (⟨rOld.count, rOld.star⟩ : RawStar σ)
      exact hrOld
    index := rOld.index
  }
  refine ⟨⟨q, hfree⟩, hdecode, rNew, ?_, ?_⟩
  · exact (Classical.choose_spec
      (δ.rawRayAtAvailablePort p.val p.property.1))
  · rfl

/-- Every ORIGINAL free occurrence, whether at a fusion endpoint or
at a distinct untouched vertex, survives as a genuine FREE occurrence
of the exact #48 2022 Φ+φ source diagram.

The decoder preserves original OCCURRENCE identity, not merely
(source-template-label,position), so this does not collapse repeated
templates. This is a surjective-in-the-reverse-direction relation:
new free occurrences are not yet proven to have no extras. -/
theorem DiagramOver.paper2022_all_original_free_rays_survive
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    ∃ q : {q : RayPort Δ.diagram.presentation.graph // FreePort Δ q},
      δ.canonicalPortDecode e₀ indices q.val = some p.val := by
  by_cases h : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀
  · obtain ⟨q, hp, _⟩ :=
      δ.paper2022FusedFreeRay_is_free hi ho hc e₀ u p h
    exact ⟨q, hp⟩
  · have hv :
        p.val.vertex ≠ δ.diagram.presentation.graph.source e₀ ∧
        p.val.vertex ≠ δ.diagram.presentation.graph.target e₀ := by
      constructor
      · intro hs
        exact h (Or.inl hs)
      · intro ht
        exact h (Or.inr ht)
    obtain ⟨q, hp, _⟩ :=
      δ.paper2022UntouchedFreeRay_is_free hi ho hc e₀ u p hv
    exact ⟨q, hp⟩

end TranscendentalSyntax.SourceStellar
