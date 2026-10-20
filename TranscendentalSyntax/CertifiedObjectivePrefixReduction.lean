import TranscendentalSyntax.CanonicalRayErasedProvenance
import TranscendentalSyntax.PrincipalPrefixSourcePreservation

/-!
# Principal unifiers preserve the objective prefix shape

The 2022 source's prefix-only working sublanguage has opposite signed
heads with identical underlying function symbol and *plain* arguments.
`DiagramOver.ObjectivePrefixOnly` (in `ObjectiveFragment`) expresses
that as a predicate on the ORIGINAL chosen diagram presentation; it
must not be silently inferred from the unrestricted internal-colour
model's Dual relation.

For every original source diagram in this objective fragment, a
principal selected-edge equation unifier necessarily preserves the
two heads, their original polarities and plain arguments. This is
proved on the actual value-certified canonical residual source rays.
Consequently neither the new source-ray prefix shape nor its erased
equation provenance must be supplied as post-fusion hypotheses.

Port reflection, once the last open condition, is now proved for the
traced rays (`canonicalTracedRetainedRay_reflectsOldPort`). #89 retired
the interface that requested it.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- For the SOURCE objective fragment, any principal selected-edge
MGU preserves the opposite prefix shape in every genuine NEW source
IndexedRay of the value-certified graph-end construction. -/
theorem DiagramOver.principal_certifiedResidual_prefixRays
    (δ : DiagramOver Ψ A)
    (ho : δ.ObjectivePrefixOnly)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    ∀ e : Fin indices.edgeCount,
      ∃ (pol : Bool) (f : Nat) (hf : σ.colourable f)
        (argsL argsR : Fin (σ.arity f) → Term σ),
        (δ.canonicalValueCertifiedRetainedRay hi e₀ indices
          u.substitution e false).value =
          Term.app (.colour pol f hf) argsL ∧
        (δ.canonicalValueCertifiedRetainedRay hi e₀ indices
          u.substitution e true).value =
          Term.app (.colour (!pol) f hf) argsR ∧
        (∀ i, PlainTerm (argsL i)) ∧
        (∀ i, PlainTerm (argsR i)) ∧
        A pol f ∧ A (!pol) f := by
  intro e
  let old := (indices.edge.forward e).val
  obtain ⟨pol, f, hf, left, right, hl, hr, hpl, hpr, ha, hb⟩ := ho old
  let code := ScopeCode.forFin δ.diagram.presentation.graph.vertexCount
  have hplain := δ.selectedEdgePrincipal_plain e₀ u
  obtain ⟨left', hleft', hpl'⟩ :=
    ScopedTerm.reified_prefix_after_plain_subst
      code u.substitution hplain
      (δ.diagram.presentation.graph.source old) pol f hf left hpl
  obtain ⟨right', hright', hpr'⟩ :=
    ScopedTerm.reified_prefix_after_plain_subst
      code u.substitution hplain
      (δ.diagram.presentation.graph.target old) (!pol) f hf right hpr
  refine ⟨pol, f, hf, left', right', ?_, ?_, hpl', hpr', ha, hb⟩
  · calc
      (δ.canonicalValueCertifiedRetainedRay hi e₀ indices
        u.substitution e false).value =
        (ScopedTerm.subst u.substitution
          (δ.oldEdgeSideScopedTerm old false)).toSource code :=
        δ.canonicalValueCertifiedRetainedRay_value hi e₀ indices
          u.substitution e false
      _ = (ScopedTerm.subst u.substitution
          (ScopedTerm.fromTerm
            (δ.diagram.presentation.graph.source old)
            (Term.app (.colour pol f hf) left))).toSource code := by
          rw [δ.oldEdgeSideScopedTerm_eq old false, hl]
          simp
      _ = Term.app (.colour pol f hf) left' := hleft'
  · calc
      (δ.canonicalValueCertifiedRetainedRay hi e₀ indices
        u.substitution e true).value =
        (ScopedTerm.subst u.substitution
          (δ.oldEdgeSideScopedTerm old true)).toSource code :=
        δ.canonicalValueCertifiedRetainedRay_value hi e₀ indices
          u.substitution e true
      _ = (ScopedTerm.subst u.substitution
          (ScopedTerm.fromTerm
            (δ.diagram.presentation.graph.target old)
            (Term.app (.colour (!pol) f hf) right))).toSource code := by
          rw [δ.oldEdgeSideScopedTerm_eq old true, hr]
          simp
      _ = Term.app (.colour (!pol) f hf) right' := hright'

end TranscendentalSyntax.SourceStellar
