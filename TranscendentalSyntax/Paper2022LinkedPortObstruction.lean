import TranscendentalSyntax.Paper2022FusionEmbedding
import TranscendentalSyntax.RetainedEdgeCertifiedValues

/-!
# Literal 2022 Φ+φ old-template rays: a strict-position obstruction

The old source template at index (i+1) in the paper's nondeleting
source Φ+φ is LITERALLY the original raw source star Φ[i].
Consequently its ray at old finite index j is still the old coloured
term. Merely changing the diagram-occurrence scope or renaming the
vertex label cannot mutate that retained template.

These theorems show a *necessary* local value agreement to transport
a surviving endpoint at its original finite position into the
paper-style source's old-template summand. They do NOT disprove any
more general descent that chooses other labels, different positions,
or allows additional per-occurrence instantiation semantics.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The actual old source IndexedRay also lives at the old-template
summand of paper-style Φ+φ, preserving exactly the same numeric
position and fully coloured value. -/
def DiagramOver.paper2022OldEdgeSideRay
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    IndexedRay (δ.paper2022FusionRaw fused)
      (δ.diagram.presentation.map.vertex
        (δ.portAtEdgeSide e side).vertex + 1) := by
  let r := δ.oldEdgeSideIndexedRay e side
  exact {
    count := r.count
    star := r.star
    index := r.index
    found := r.found
  }

@[simp] theorem DiagramOver.paper2022OldEdgeSideRay_value
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    (δ.paper2022OldEdgeSideRay fused e side).value =
      (δ.oldEdgeSideIndexedRay e side).value := rfl

@[simp] theorem DiagramOver.paper2022OldEdgeSideRay_position
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    (δ.paper2022OldEdgeSideRay fused e side).index.val =
      (δ.portAtEdgeSide e side).position :=
  δ.oldEdgeSideIndexedRay_position e side

/-- Every possible source-ray witness at the old-template label
with the same original finite position is forced to have the old
coloured value. There is NO freedom to pick a different ray with
the substituted value at that position. -/
theorem DiagramOver.paper2022_oldTemplate_forces_endpoint_value
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool)
    (r : IndexedRay (δ.paper2022FusionRaw fused)
      (δ.diagram.presentation.map.vertex
        (δ.portAtEdgeSide e side).vertex + 1))
    (hpos : r.index.val =
      (δ.portAtEdgeSide e side).position) :
    r.value = (δ.oldEdgeSideIndexedRay e side).value := by
  calc
    r.value = (δ.paper2022OldEdgeSideRay fused e side).value :=
      IndexedRay.value_eq_of_position r
        (δ.paper2022OldEdgeSideRay fused e side)
        (hpos.trans (δ.paper2022OldEdgeSideRay_position fused e side).symm)
    _ = (δ.oldEdgeSideIndexedRay e side).value := rfl

/-- A specified CHANGE in the coloured source-ray value after
scoped substitution rules out a port-preserving ray with that new
value at the original template's label in literal Φ+φ.

This is a precise obstruction to the *fixed old-label / old-port*
descent policy. It is not a universal refutation of the paper's
operation, because other source-label interpretations may exist. -/
theorem DiagramOver.paper2022_no_changed_endpoint_at_oldPort
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ)
    (hchanged :
      (ScopedTerm.subst θ
        (δ.oldEdgeSideScopedTerm e side)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ≠
        (δ.oldEdgeSideIndexedRay e side).value) :
    ¬ ∃ r : IndexedRay (δ.paper2022FusionRaw fused)
        (δ.diagram.presentation.map.vertex
          (δ.portAtEdgeSide e side).vertex + 1),
      r.index.val = (δ.portAtEdgeSide e side).position ∧
      r.value =
        (ScopedTerm.subst θ
          (δ.oldEdgeSideScopedTerm e side)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  rintro ⟨ray, hpos, hval⟩
  have hold := δ.paper2022_oldTemplate_forces_endpoint_value
    fused e side ray hpos
  exact hchanged (hval.symm.trans hold)

/-- The actual expanded-source ray at this old edge port has the
post-substitution value, while the literal paper-style old-template
ray has the unaltered old value. It makes the two carriers'
semantic distinction explicit without requiring a concrete graph
counterexample or claiming that all published fusion descents fail. -/
theorem DiagramOver.expanded_vs_paper_oldPort_value
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ) :
    (δ.expandedPortRay θ fused (δ.portAtEdgeSide e side)
      (δ.edgeSide_portAvailable e side)).value =
    (ScopedTerm.subst θ
      (δ.oldEdgeSideScopedTerm e side)).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
    (δ.paper2022OldEdgeSideRay fused e side).value =
      (δ.oldEdgeSideIndexedRay e side).value :=
  ⟨δ.expandedOldEdgeSideRay_value θ fused e side, rfl⟩

end TranscendentalSyntax.SourceStellar
