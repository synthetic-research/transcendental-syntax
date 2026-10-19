import TranscendentalSyntax.Paper2022StrictDescent
import TranscendentalSyntax.DiagramRenaming

/-!
# Coherent alpha-descent into the 2022 nondeleting source constellation

PR #45's descent theorem requires literal raw-star agreement on every
untouched graph occurrence. This file weakens that requirement in the
precise way allowed by the *existing* alpha-quotient of constellations:
one bijective variable renaming for each OLD SOURCE TEMPLATE index.

Two occurrences with the same original source-template label must use
the SAME permutation. Occurrence-independent renaming is stronger and
is NOT silently added to the source calculus.

The destination raw constellation is a renamed REPRESENTATIVE of
the printed 2022 Phi + phi (fused star at 0, retained templates at
i+1). Its quotient is provably the same 2022 constellation.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Identity changes no finite indexed source star, including its
indexed ray count and fully coloured terms. -/
theorem renameRawStar_identity (s : RawStar σ) :
    renameRawStar VariablePermutation.identity s = s := by
  cases s with
  | mk n star =>
      change (⟨n, renameStar id star⟩ : RawStar σ) = ⟨n, star⟩
      rw [renameStar_id]

/-- In a renamed representative of Phi + phi, the fused star stays
fixed, while each OLD template i has a single chosen permutation.
The family rho is indexed by source TEMPLATE labels, not occurrences. -/
def DiagramOver.paper2022AlphaFusionRaw
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (ρ : Nat → VariablePermutation) : RawConstellation σ :=
  renameRawConstellation
    (fun i => match i with
      | 0 => VariablePermutation.identity
      | j + 1 => ρ j)
    (δ.paper2022FusionRaw fused)

@[simp] theorem DiagramOver.paper2022AlphaFusionRaw_zero
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (ρ : Nat → VariablePermutation) :
    δ.paper2022AlphaFusionRaw fused ρ 0 = some fused := by
  simp [DiagramOver.paper2022AlphaFusionRaw, renameRawConstellation,
    DiagramOver.paper2022FusionRaw, sourceIndicesWithFusedStar,
    renameRawStar_identity]

@[simp] theorem DiagramOver.paper2022AlphaFusionRaw_succ
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (ρ : Nat → VariablePermutation) (i : Nat) :
    δ.paper2022AlphaFusionRaw fused ρ (i + 1) =
      (δ.raw i).map (renameRawStar (ρ i)) := rfl

/-- This is a *representative change*, not an enlargement or change
to the alpha-quotiented 2022 nondeleting constellation. -/
theorem DiagramOver.paper2022AlphaFusionRaw_sameQuotient
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (ρ : Nat → VariablePermutation) :
    quotientOfRaw (δ.paper2022AlphaFusionRaw fused ρ) =
      quotientOfRaw (δ.paper2022FusionRaw fused) := by
  exact quotientOfRaw_rename (δ.paper2022FusionRaw fused)
    (fun i => match i with
      | 0 => VariablePermutation.identity
      | j + 1 => ρ j)

/-- Every untouched occurrence is obtained from its original source
template by the *same* chosen permutation at that template index.
This is weaker than #45's raw equality, but stronger than independently
asserting alpha-equivalence for occurrences sharing a source label. -/
def DiagramOver.Paper2022UntouchedCoherentAlpha
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (ρ : Nat → VariablePermutation) : Prop :=
  ∀ (v : Fin δ.diagram.presentation.graph.vertexCount),
    v ≠ δ.diagram.presentation.graph.source e₀ →
    v ≠ δ.diagram.presentation.graph.target e₀ →
    δ.substitutedOccurrenceRawStar v θ =
      renameRawStar (ρ (δ.diagram.presentation.map.vertex v))
        (δ.occurrenceRawStar v)

/-- Raw-star agreement along the contracted graph's prescribed label
map follows from COHERENT alpha-stability, not literal equality.
The proof is local at graph occurrences and applies to any number
of repeated old source-template labels. -/
theorem DiagramOver.paper2022_coherentAlpha_agreement
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (ρ : Nat → VariablePermutation)
    (hcoherent : δ.Paper2022UntouchedCoherentAlpha e₀ θ ρ) :
    ∀ w : δ.diagram.presentation.graph.ContractedVertices e₀,
      δ.paper2022AlphaFusionRaw
        (δ.canonicalResidualRawStar e₀ θ) ρ
        (δ.shiftedContractionVertexLabel e₀ w) =
      δ.canonicalResidualConstellation e₀ θ
        (δ.occurrenceContractedVertexLabel e₀ w) := by
  intro w
  cases w with
  | inr u =>
      cases u
      change δ.paper2022AlphaFusionRaw
        (δ.canonicalResidualRawStar e₀ θ) ρ 0 =
        some (δ.canonicalResidualRawStar e₀ θ)
      exact δ.paper2022AlphaFusionRaw_zero _ _
  | inl old =>
      change
        δ.paper2022AlphaFusionRaw
          (δ.canonicalResidualRawStar e₀ θ) ρ
          (δ.diagram.presentation.map.vertex old.val + 1) =
        δ.occurrenceExpandedConstellation θ
          (δ.canonicalResidualRawStar e₀ θ) (old.val.val + 1)
      rw [δ.paper2022AlphaFusionRaw_succ,
        δ.occurrenceRawStar_found old.val,
        δ.occurrenceExpanded_oldVertex θ
          (δ.canonicalResidualRawStar e₀ θ) old.val]
      exact congrArg some
        (hcoherent old.val old.property.1 old.property.2).symm

/-- The coherent alpha-stability premise is EXACTLY the full raw-star
agreement property required by the strict canonical old-label policy,
after permitting one source-template renaming family. This iff does
not quantify over arbitrary other source labels or per-occurrence
instantiation. -/
theorem DiagramOver.paper2022_coherentAlpha_agreement_iff
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (ρ : Nat → VariablePermutation) :
    (∀ w : δ.diagram.presentation.graph.ContractedVertices e₀,
      δ.paper2022AlphaFusionRaw
        (δ.canonicalResidualRawStar e₀ θ) ρ
        (δ.shiftedContractionVertexLabel e₀ w) =
      δ.canonicalResidualConstellation e₀ θ
        (δ.occurrenceContractedVertexLabel e₀ w)) ↔
      δ.Paper2022UntouchedCoherentAlpha e₀ θ ρ := by
  constructor
  · intro hagree v hv hw
    have h := hagree (Sum.inl ⟨v, hv, hw⟩)
    change δ.paper2022AlphaFusionRaw
      (δ.canonicalResidualRawStar e₀ θ) ρ
        (δ.diagram.presentation.map.vertex v + 1) =
      δ.occurrenceExpandedConstellation θ
        (δ.canonicalResidualRawStar e₀ θ) (v.val + 1) at h
    rw [δ.paper2022AlphaFusionRaw_succ,
      δ.occurrenceRawStar_found v,
      δ.occurrenceExpanded_oldVertex θ
        (δ.canonicalResidualRawStar e₀ θ) v] at h
    exact (Option.some.inj h).symm
  · intro hcoherent
    exact δ.paper2022_coherentAlpha_agreement e₀ θ ρ hcoherent

/-- Coherence forces any two untouched vertices referencing the
SAME original source-template index to have literally EQUAL substituted
and reified raw stars. This is a consequence of using one permutation
per SOURCE TEMPLATE, and explains why separate occurrence scopes may
obstruct descent even when each star is alpha-equivalent to its template. -/
theorem DiagramOver.coherentAlpha_sameTemplate_sameSubstituted
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (ρ : Nat → VariablePermutation)
    (hcoherent : δ.Paper2022UntouchedCoherentAlpha e₀ θ ρ)
    (v w : Fin δ.diagram.presentation.graph.vertexCount)
    (hv₁ : v ≠ δ.diagram.presentation.graph.source e₀)
    (hv₂ : v ≠ δ.diagram.presentation.graph.target e₀)
    (hw₁ : w ≠ δ.diagram.presentation.graph.source e₀)
    (hw₂ : w ≠ δ.diagram.presentation.graph.target e₀)
    (hlabel : δ.diagram.presentation.map.vertex v =
      δ.diagram.presentation.map.vertex w) :
    δ.substitutedOccurrenceRawStar v θ =
      δ.substitutedOccurrenceRawStar w θ := by
  have hraw : δ.occurrenceRawStar v = δ.occurrenceRawStar w := by
    apply Option.some.inj
    calc
      some (δ.occurrenceRawStar v) =
          δ.raw (δ.diagram.presentation.map.vertex v) :=
        (δ.occurrenceRawStar_found v).symm
      _ = δ.raw (δ.diagram.presentation.map.vertex w) :=
        congrArg δ.raw hlabel
      _ = some (δ.occurrenceRawStar w) :=
        δ.occurrenceRawStar_found w
  calc
    δ.substitutedOccurrenceRawStar v θ =
        renameRawStar (ρ (δ.diagram.presentation.map.vertex v))
          (δ.occurrenceRawStar v) :=
      hcoherent v hv₁ hv₂
    _ = renameRawStar (ρ (δ.diagram.presentation.map.vertex w))
          (δ.occurrenceRawStar w) := by rw [hlabel, hraw]
    _ = δ.substitutedOccurrenceRawStar w θ :=
      (hcoherent w hw₁ hw₂).symm

/-- An explicit obstruction to coherent-template alpha-descent:
if two untouched occurrences of one old source template acquire
different fully reified stars, NO single coherent alpha family can
realise both in the strict canonical old-label policy. This does NOT
rule out a different descent based on occurrence-specific instantiation
or reconstruction of the residual Dual links. -/
theorem DiagramOver.no_coherentAlpha_of_divergentOccurrences
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (v w : Fin δ.diagram.presentation.graph.vertexCount)
    (hv₁ : v ≠ δ.diagram.presentation.graph.source e₀)
    (hv₂ : v ≠ δ.diagram.presentation.graph.target e₀)
    (hw₁ : w ≠ δ.diagram.presentation.graph.source e₀)
    (hw₂ : w ≠ δ.diagram.presentation.graph.target e₀)
    (hlabel : δ.diagram.presentation.map.vertex v =
      δ.diagram.presentation.map.vertex w)
    (hdifferent : δ.substitutedOccurrenceRawStar v θ ≠
      δ.substitutedOccurrenceRawStar w θ) :
    ¬ ∃ ρ : Nat → VariablePermutation,
      δ.Paper2022UntouchedCoherentAlpha e₀ θ ρ := by
  rintro ⟨ρ, hcoherent⟩
  exact hdifferent
    (δ.coherentAlpha_sameTemplate_sameSubstituted e₀ θ ρ
      hcoherent v w hv₁ hv₂ hw₁ hw₂ hlabel)

/-- Strict untouched stability from #45 is a special case of
coherent alpha-stability (identity permutation at every template). -/
theorem DiagramOver.paper2022_strict_implies_coherentAlpha
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (hstable : δ.Paper2022UntouchedStable e₀ θ) :
    δ.Paper2022UntouchedCoherentAlpha e₀ θ
      (fun _ => VariablePermutation.identity) := by
  intro v hv hw
  rw [renameRawStar_identity]
  exact hstable v hv hw

/-- Coherent alpha-descent of an ACTUAL connected residual source
diagram: all graph edges, real indexed ray positions, duality witnesses,
connectedness and simple-link proofs are transported, with no new
edge-duality assumption. The target is the renamed RAW representative
of the exact 2022 nondeleting Phi + phi inventory. -/
noncomputable def DiagramOver.objectivePaper2022AlphaResidualPresentedDiagram
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (ρ : Nat → VariablePermutation)
    (hcoherent : δ.Paper2022UntouchedCoherentAlpha e₀
      u.substitution ρ) :
    PresentedDiagram
      (δ.paper2022AlphaFusionRaw
        (δ.canonicalResidualRawStar e₀ u.substitution) ρ) A := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  let label : Fin indices.vertexCount → Nat :=
    fun v => δ.shiftedContractionVertexLabel e₀
      (indices.vertex.forward v)
  have hdlabel :
      ∀ v : Fin indices.vertexCount,
        d.presentation.map.vertex v =
        δ.occurrenceContractedVertexLabel e₀
          (indices.vertex.forward v) := by
    intro v
    rfl
  have hstar : ∀ v : Fin indices.vertexCount,
      (δ.paper2022AlphaFusionRaw
        (δ.canonicalResidualRawStar e₀ u.substitution) ρ) (label v) =
      (δ.canonicalResidualConstellation e₀ u.substitution)
        (d.presentation.map.vertex v) := by
    intro v
    rw [hdlabel v]
    exact δ.paper2022_coherentAlpha_agreement e₀ u.substitution
      ρ hcoherent (indices.vertex.forward v)
  exact d.relabelByRawStars label hstar

/-- Descent is into the SAME alpha-quotiented 2022 Phi + phi source
constellation, not a different alpha-constellation. No additional
occurrence-instantiation semantics are smuggled into DiagramOver. -/
noncomputable def DiagramOver.objectivePaper2022AlphaResidualDiagramOver
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (ρ : Nat → VariablePermutation)
    (hcoherent : δ.Paper2022UntouchedCoherentAlpha e₀
      u.substitution ρ) :
    DiagramOver
      (quotientOfRaw (δ.paper2022FusionRaw
        (δ.canonicalResidualRawStar e₀ u.substitution))) A where
  raw := δ.paper2022AlphaFusionRaw
    (δ.canonicalResidualRawStar e₀ u.substitution) ρ
  identifies := δ.paper2022AlphaFusionRaw_sameQuotient
    (δ.canonicalResidualRawStar e₀ u.substitution) ρ
  diagram := δ.objectivePaper2022AlphaResidualPresentedDiagram
    hi ho hc e₀ u ρ hcoherent

end TranscendentalSyntax.SourceStellar
