import TranscendentalSyntax.TrackBTemplateFanFreePort
import TranscendentalSyntax.TrackBGroundSourceNormalization

/-!
Track B: output-value descent for every representative of the
unique saturated template-simple source class for [a,+c]+[-c]₁+[-c]₂.

All values below are source-calibrated; this does not define the
published Ex output-occurrence quotient.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Every source representative of the saturated template-simple
ground diagram class has a singleton occurrence-free port family. -/
theorem allTemplateRepresentativesOneFreePort
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hs : TemplateSimpleGroundSaturated (sourceDiagramOf δ)) :
    ∃ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
      ∀ q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        q = p := by
  have hc : sourceDiagramOf δ = sourceDiagramOf templateFan :=
    (ground_templateSimple_saturated_iff_fan _).mp hs
  obtain ⟨h⟩ : Nonempty (DiagramOverIsomorphism δ templateFan) :=
    Quotient.exact hc
  let root : RayPort δ.diagram.presentation.graph :=
    mapRayPort h.vertex.symm ⟨(0 : Fin 3), 0⟩
  have hfree : FreePort δ root :=
    (freePort_iso_iff h.symm _).mp template_fan_a_free
  refine ⟨⟨root, hfree⟩, ?_⟩
  intro q
  apply Subtype.ext
  have hp : FreePort templateFan (mapRayPort h.vertex q.val) :=
    (freePort_iso_iff h q.val).mp q.property
  have he : mapRayPort h.vertex q.val =
      (⟨(0 : Fin 3), 0⟩ :
        RayPort templateFan.diagram.presentation.graph) :=
    templateFan_only_free (mapRayPort h.vertex q.val) hp
  have he' := congrArg (mapRayPort h.vertex.symm) he
  simpa only [mapRayPort_symm] using he'

/-- In every saturated representative, every genuinely free ray is
the original uncoloured ground ray a, independent of raw lookup data. -/
theorem allTemplateRepresentativesFreeRayGroundA
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hs : TemplateSimpleGroundSaturated (sourceDiagramOf δ))
    (w : δ.FreeRayWitness) : w.ray.value = a := by
  have hc : sourceDiagramOf δ = sourceDiagramOf templateFan :=
    (ground_templateSimple_saturated_iff_fan _).mp hs
  obtain ⟨h⟩ : Nonempty (DiagramOverIsomorphism δ templateFan) :=
    Quotient.exact hc
  have hp : FreePort templateFan (mapRayPort h.vertex w.port) :=
    (freePort_iso_iff h w.port).mp w.free
  have he : mapRayPort h.vertex w.port =
      (⟨(0 : Fin 3), 0⟩ :
        RayPort templateFan.diagram.presentation.graph) :=
    templateFan_only_free (mapRayPort h.vertex w.port) hp
  have hv : h.vertex.forward w.port.vertex = (0 : Fin 3) :=
    congrArg RayPort.vertex he
  have hpos : w.port.position = 0 :=
    congrArg RayPort.position he
  have hlabel : δ.diagram.presentation.map.vertex w.port.vertex = 0 := by
    have hh := h.starLabel w.port.vertex
    change δ.diagram.presentation.map.vertex w.port.vertex =
      (h.vertex.forward w.port.vertex).val at hh
    rw [hv] at hh
    exact hh
  have hridx : w.ray.index.val = 0 := w.position_eq.trans hpos
  have hsource : δ.raw (δ.diagram.presentation.map.vertex w.port.vertex) =
      some (⟨2, centre⟩ : RawStar σ) := by
    rw [hlabel, raw_eq_phi δ]
    simp [Φ]
  let r0 : IndexedRay δ.raw (δ.diagram.presentation.map.vertex w.port.vertex) := {
    count := 2
    star := centre
    found := hsource
    index := 0
  }
  have hsame : w.ray.value = r0.value :=
    IndexedRay.value_eq_of_position w.ray r0 hridx
  simpa [r0, IndexedRay.value, centre] using hsame

/-- Every principal solver and every free-ray witness of every
source-diagram representative actualises to the same ground a value. -/
theorem allTemplateRepresentativesPrincipalGroundA
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hs : TemplateSimpleGroundSaturated (sourceDiagramOf δ))
    (u : δ.PrincipalProblemSolution) (w : δ.FreeRayWitness) :
    u.actualiseAt w =
      ScopedTerm.fromTerm w.port.vertex a := by
  have hg := allTemplateRepresentativesFreeRayGroundA δ hs w
  change ScopedTerm.subst u.substitution
    (ScopedTerm.fromTerm w.port.vertex w.ray.value) =
    ScopedTerm.fromTerm w.port.vertex a
  rw [hg]
  simp [a, ScopedTerm.fromTerm, ScopedTerm.subst]
  all_goals
    funext i
    exact Fin.elim0 i

/-- Every representative of a template-simple saturated ground class
is correct for the ES2022 whole-equation solvability predicate. This
guarantees actual unifiers exist, beyond a vacuous conditional result
about arbitrary principal substitutions. -/
theorem allTemplateRepresentativesCorrect2022
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hs : TemplateSimpleGroundSaturated (sourceDiagramOf δ)) :
    δ.correct2022 := by
  have hc : sourceDiagramOf δ = sourceDiagramOf templateFan :=
    (ground_templateSimple_saturated_iff_fan _).mp hs
  obtain ⟨h⟩ : Nonempty (DiagramOverIsomorphism δ templateFan) :=
    Quotient.exact hc
  exact (h.correct2022_iff).mpr template_fan_correct2022

/-- Complete global selected-source-class principal-output descent
certificate; no graph-size bound or canonical representative chosen. -/
theorem allTemplateRepresentativesGroundOutputCertificate :
    ∀ δ : DiagramOver (quotientOfRaw Φ) C,
      TemplateSimpleGroundSaturated (sourceDiagramOf δ) →
      δ.correct2022 ∧
      (∃ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        ∀ q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
          q = p) ∧
      ∀ (u : δ.PrincipalProblemSolution) (w : δ.FreeRayWitness),
        u.actualiseAt w =
          ScopedTerm.fromTerm w.port.vertex a := by
  intro δ hs
  exact ⟨allTemplateRepresentativesCorrect2022 δ hs,
    allTemplateRepresentativesOneFreePort δ hs,
    allTemplateRepresentativesPrincipalGroundA δ hs⟩

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
