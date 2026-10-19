import TranscendentalSyntax.TrackBTemplateEdgeBound
import TranscendentalSyntax.TrackBSourceDomainSeparation

/-!
# Track B1.0 — maximality of the two-edge fan under 2022 template simplicity

The ground dependency graph admits only the two canonical unordered
template-ray links, and TemplateSimpleRayLinks forbids either link
from appearing twice. The two-edge fan already uses both links.
Consequently any template-simple source-diagram extension cannot
add a new edge. Connectivity forces all target vertices to be in the
old vertex image, and the embedding becomes an isomorphism.

This establishes maximality of one concrete 2022-style candidate,
NOT the full exact 2022 execution census or its output-occurrence
identity. The named domain is an existential representative predicate
on source-diagram classes, pending a separate direct invariance theorem.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- An injection from Fin 2 into a finite index set of cardinality at
    most two is necessarily surjective. No cardinality library assumed. -/
private theorem finTwoEmbedding_surjective {n : Nat}
    (f : IndexEmbedding (Fin 2) (Fin n))
    (hbound : n ≤ 2) :
    Function.Surjective f.forward := by
  have hdiff : (f.forward (0 : Fin 2)).val ≠
      (f.forward (1 : Fin 2)).val := by
    intro h
    have heq : f.forward (0 : Fin 2) = f.forward (1 : Fin 2) :=
      Fin.ext h
    exact (by decide : (0 : Fin 2) ≠ 1) (f.injective heq)
  have hb0 := (f.forward (0 : Fin 2)).isLt
  have hb1 := (f.forward (1 : Fin 2)).isLt
  have hn : n = 2 := by omega
  subst n
  intro e
  by_cases hz : e = f.forward (0 : Fin 2)
  · exact ⟨0, hz.symm⟩
  · have hnz : e.val ≠ (f.forward (0 : Fin 2)).val := by
      intro h
      exact hz (Fin.ext h)
    have he : f.forward (1 : Fin 2) = e := by
      apply Fin.ext
      have hbE := e.isLt
      omega
    exact ⟨1, he⟩

/-- Every embedding of the canonical two-edge fan into a valid
    template-simple ground source diagram is a labelled diagram
    isomorphism, independent of target vertex enumeration or edge
    orientation. -/
theorem templateSimple_fan_embedding_is_iso
    (ε : DiagramOver (quotientOfRaw Φ) C)
    (f : DiagramEmbedding templateFan ε)
    (ht : TemplateSimpleRayLinks ε.diagram.presentation) :
    Nonempty (DiagramOverIso templateFan ε) := by
  have hbound := templateSimple_edgeCount_le_two ε ht
  have hedges : Function.Surjective f.edge.forward :=
    finTwoEmbedding_surjective f.edge hbound
  exact incidence_complete_embedding_is_iso f
    (fun _ e _ => hedges e) (fun _ e _ => hedges e)

/-- Admissibility of a source diagram class in the selected 2022-style
    template-simple domain. The existential representation makes a
    quotient-level predicate; it does NOT assert direct invariance of
    every representative has been proved. -/
def TemplateSimpleGroundClass
    (d : SourceDiagram (quotientOfRaw Φ) C) : Prop :=
  ∃ δ : DiagramOver (quotientOfRaw Φ) C,
    sourceDiagramOf δ = d ∧
      TemplateSimpleRayLinks δ.diagram.presentation

/-- The checked fan is admissible under this 2022-style source-domain
    predicate and has a principal solution and a free neutral ray. -/
theorem templateFan_templateSimpleGroundClass :
    TemplateSimpleGroundClass (sourceDiagramOf templateFan) :=
  ⟨templateFan, rfl, fan_template_simple⟩

/-- The two-edge fan is maximal relative to *all* template-simple
    diagram classes over the original indexed ground constellation.
    Extension witnesses range over arbitrary graph presentations and
    independently alpha-equivalent raw representatives. -/
theorem templateFan_saturated_in_templateSimple :
    ∀ d : SourceDiagram (quotientOfRaw Φ) C,
      TemplateSimpleGroundClass d →
      SourceExtension (sourceDiagramOf templateFan) d →
      SourceExtension d (sourceDiagramOf templateFan) := by
  intro d hd hext
  obtain ⟨ε, hε, hsimple⟩ := hd
  obtain ⟨f⟩ := sourceExtension_all_presentations
    hext templateFan ε rfl hε
  obtain ⟨iso⟩ := templateSimple_fan_embedding_is_iso ε f hsimple
  have heq : sourceDiagramOf templateFan = sourceDiagramOf ε :=
    sourceDiagram_eq_of_iso iso
  have hdEq : d = sourceDiagramOf templateFan :=
    hε.symm.trans heq.symm
  rw [hdEq]
  exact sourceExtension_refl (sourceDiagramOf templateFan)

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
