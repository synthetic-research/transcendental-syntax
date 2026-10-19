import TranscendentalSyntax.TrackBWitnessMultiplicity
import TranscendentalSyntax.PermissiveSaturation

/-!
# Track B1.0 — source-level saturation obstruction

The repeated-output candidates from \`TrackBWitnessMultiplicity\` are
correct source diagrams, but are NOT saturated under the literal
ES2022-style simple ray-link graph and the existing source-extension
preorder. A fresh negative-star occurrence may be attached to the
already-linked positive ray. This extension is permitted by
\`SimpleRayLinks\` and forbidden by the selected 2020 ray-injective
restriction.

No theorem here asserts that these two diagrams exhaust source
execution, or that ray-injective saturation coincides with the
permissive 2022 source operation.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Both verified ground-output candidates fail saturation in the
    permissive 2022 source-diagram interpretation. Hence they
    cannot be counted as saturated execution outputs *there*. -/
theorem not_permissively_saturated (first : Bool) :
    ¬ StructurallySaturated (chosenDiagram first) := by
  exact not_structurallySaturated_of_edge (diagram first)
    ⟨0, by cases first <;> decide⟩

/-- A concrete proper permissive extension of each candidate:
    copy the negative endpoint of its only linking edge, obtaining
    a second link from the *same* positive source ray occurrence. -/
def duplicateNegative (first : Bool) :
    DiagramOver (quotientOfRaw Φ) C :=
  (diagram first).withFreshTargetCopy
    ⟨0, by cases first <;> decide⟩

theorem duplicate_negative_edge_count (first : Bool) :
    (duplicateNegative first).diagram.presentation.graph.edgeCount = 2 := by
  cases first <;> rfl

theorem duplicate_negative_vertex_count (first : Bool) :
    (duplicateNegative first).diagram.presentation.graph.vertexCount = 3 := by
  cases first <;> rfl

/-- The concrete extension remains a genuine permissive source
    diagram because withFreshTargetCopy preserves the simple ray-link
    and connectedness obligations by construction. -/
theorem candidate_extends_to_duplicate (first : Bool) :
    SourceExtension (chosenDiagram first)
      (sourceDiagramOf (duplicateNegative first)) := by
  exact ⟨diagram first, duplicateNegative first, rfl, rfl,
    ⟨(diagram first).embedWithFreshTargetCopy
      ⟨0, by cases first <;> decide⟩⟩⟩

/-- The fresh extension exhibits a repeated incident *port*, not a
    repeated unordered ray-link pair. Hence it is NOT ray-injective. -/
theorem duplicate_negative_not_ray_injective (first : Bool) :
    ¬ DiagramRayInjective (duplicateNegative first) := by
  intro hi
  let p : RayPort (duplicateNegative first).diagram.presentation.graph :=
    ⟨(0 : Fin 3), 1⟩
  have h0 : PortUsedBy (duplicateNegative first) p (0 : Fin 2) := by
    left
    cases first <;> decide
  have h1 : PortUsedBy (duplicateNegative first) p (1 : Fin 2) := by
    left
    cases first <;> decide
  have h := hi p (0 : Fin 2) (1 : Fin 2) h0 h1
  exact (by decide : (0 : Fin 2) ≠ (1 : Fin 2)) h

/-- Both candidate classes are *correct and non-saturated*
    in the permissive 2022 source interpretation, independently of
    any output-cardinality convention. -/
theorem correct_but_not_permissive_saturated (first : Bool) :
    (diagram first).correct2022 ∧
    ¬ StructurallySaturated (sourceDiagramOf (diagram first)) :=
  ⟨correct2022 first, not_permissively_saturated first⟩

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
