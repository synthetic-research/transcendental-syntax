import TranscendentalSyntax.FusionCanonical
import TranscendentalSyntax.ContractionReindex

/-!
# Occurrence-specific source stars under a scoped substitution

A source-template index can label multiple independent diagram
occurrences. They have separate variable scopes and a substitution can
specialise their otherwise equal source star templates differently.

Consequently simply preserving the original raw template for each
unaffected occurrence (as the earlier candidate
`sourceIndicesWithFusedStar` did) is not sufficient for post-fusion
dependency-edge fidelity.

This module constructs the genuine substituted source RawStar for
*each original diagram occurrence*, even when source templates repeat.
There is no assumption that the original constellation has unused
indices or finite support.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The actual original raw star represented at graph occurrence `v`.
The chosen source template is definitionally present because the
original graph homomorphism proves `vertexDefined`. -/
def DiagramOver.occurrenceRawStar
    (δ : DiagramOver Ψ A)
    (v : Fin δ.diagram.presentation.graph.vertexCount) : RawStar σ :=
  (δ.raw (δ.diagram.presentation.map.vertex v)).get
    (δ.diagram.presentation.map.vertexDefined v)

/-- The exact raw star lookup identity for each diagram occurrence,
even if two occurrences have the same template index. -/
theorem DiagramOver.occurrenceRawStar_found
    (δ : DiagramOver Ψ A)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    δ.raw (δ.diagram.presentation.map.vertex v) =
      some (δ.occurrenceRawStar v) := by
  unfold DiagramOver.occurrenceRawStar
  cases h : δ.raw (δ.diagram.presentation.map.vertex v) with
  | none =>
      have hh := δ.diagram.presentation.map.vertexDefined v
      simp [Occurs, h] at hh
  | some star => rfl

/-- Fully coloured source star after applying one common *scoped*
mathematical substitution, with all variable occurrences recoded into
the original diagram's collision-free global Nat variable supply.
The ray count and each original ray position are unchanged. -/
def DiagramOver.substitutedOccurrenceRawStar
    (δ : DiagramOver Ψ A)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawStar σ :=
  ⟨(δ.occurrenceRawStar v).1,
    fun j => (ScopedTerm.subst θ
      (ScopedTerm.fromTerm v ((δ.occurrenceRawStar v).2 j))).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)⟩

/-- No occurrence-local substitution changes the *number* of source
ray positions of that diagram occurrence. -/
@[simp] theorem DiagramOver.substitutedOccurrenceRawStar_count
    (δ : DiagramOver Ψ A)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    (δ.substitutedOccurrenceRawStar v θ).1 =
      (δ.occurrenceRawStar v).1 := rfl

/-- Every materialized source ray is literally the corresponding
original ray, occurrence-scoped, substituted and reified. -/
theorem DiagramOver.substitutedOccurrenceRawStar_ray
    (δ : DiagramOver Ψ A)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (j : Fin (δ.occurrenceRawStar v).1) :
    (δ.substitutedOccurrenceRawStar v θ).2 j =
      (ScopedTerm.subst θ
        (ScopedTerm.fromTerm v ((δ.occurrenceRawStar v).2 j))).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := rfl

/-- A canonical source-index inventory for a candidate contraction:
0 has the fused source star, indices 1..N hold individually
substituted *old diagram occurrences*, and indices N+1+i preserve
every original source template i. The map works even when the ambient
constellation has full Nat support. -/
def DiagramOver.occurrenceExpandedConstellation
    (δ : DiagramOver Ψ A)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ) : RawConstellation σ
  | 0 => some fused
  | k + 1 =>
      if hk : k < δ.diagram.presentation.graph.vertexCount then
        some (δ.substitutedOccurrenceRawStar ⟨k, hk⟩ θ)
      else δ.raw (k - δ.diagram.presentation.graph.vertexCount)

/-- Every old diagram occurrence has a separately materialized star
at index v+1; repeated old source template labels no longer force
equal substituted occurrence stars. -/
theorem DiagramOver.occurrenceExpanded_oldVertex
    (δ : DiagramOver Ψ A)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    δ.occurrenceExpandedConstellation θ fused (v.val + 1) =
      some (δ.substitutedOccurrenceRawStar v θ) := by
  unfold DiagramOver.occurrenceExpandedConstellation
  simp [v.isLt]

/-- The entire ambient old template inventory survives at a distinct
offset, regardless of its support or of duplicate old occurrences. -/
theorem DiagramOver.occurrenceExpanded_oldTemplate
    (δ : DiagramOver Ψ A)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ)
    (i : Nat) :
    δ.occurrenceExpandedConstellation θ fused
      (δ.diagram.presentation.graph.vertexCount + 1 + i) =
      δ.raw i := by
  have hnot : ¬ δ.diagram.presentation.graph.vertexCount + i <
      δ.diagram.presentation.graph.vertexCount := by omega
  have hadd : δ.diagram.presentation.graph.vertexCount + 1 + i =
      (δ.diagram.presentation.graph.vertexCount + i) + 1 := by omega
  rw [hadd]
  simp [DiagramOver.occurrenceExpandedConstellation, hnot]

/-- The fused vertex has label 0, and every untouched vertex has the
index of its own *individually substituted occurrence*, rather than
merely the original source template shared by other occurrences. -/
def DiagramOver.occurrenceContractedVertexLabel
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    δ.diagram.presentation.graph.ContractedVertices e₀ → Nat
  | .inr _ => 0
  | .inl v => v.val.val + 1

/-- The actual fused source star and all occurrence-specific
substituted source stars are defined at every contracted vertex. -/
theorem DiagramOver.occurrenceContractedVertex_defined
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ)
    (v : δ.diagram.presentation.graph.ContractedVertices e₀) :
    Occurs (δ.occurrenceExpandedConstellation θ fused)
      (δ.occurrenceContractedVertexLabel e₀ v) := by
  cases v with
  | inr u =>
      cases u
      change (some fused).isSome = true
      rfl
  | inl u =>
      change (δ.occurrenceExpandedConstellation θ fused
        (u.val.val + 1)).isSome = true
      rw [δ.occurrenceExpanded_oldVertex θ fused u.val]
      rfl

end TranscendentalSyntax.SourceStellar
