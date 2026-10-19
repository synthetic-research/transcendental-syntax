import TranscendentalSyntax.CertifiedResidualTwoGates
import TranscendentalSyntax.PrincipalPrefixSourcePreservation

/-!
# Objective/prefix-only reduction: only port reflection remains

The 2022 source's prefix-only working sublanguage has opposite signed
heads with identical underlying function symbol and *plain* arguments.
We express that as a predicate on the ORIGINAL chosen diagram
presentation; it must not be silently inferred from the unrestricted
internal-colour model's Dual relation.

For every original source diagram in this objective fragment, a
principal selected-edge equation unifier necessarily preserves the
two heads, their original polarities and plain arguments. This is
proved on the actual value-certified canonical residual source rays.
Consequently neither the new source-ray prefix shape nor its erased
equation provenance must be supplied as post-fusion hypotheses.

The last obstruction to obtaining a complete actual source diagram
is the injectivity of new per-vertex PORT positions across all
surviving graph edge ends, not mathematical term unifiability.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- An actual source diagram restricted to the 2022 objective
prefix-only fragment. Every OLD linked pair has the same colourable
head with opposite outer polarities and entirely plain arguments.
This is source syntax on the original chosen raw diagram, not an
assumption about arbitrary new source rays or a new graph. -/
def DiagramOver.ObjectivePrefixOnly (δ : DiagramOver Ψ A) : Prop :=
  ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
    ∃ (pol : Bool) (f : Nat) (hf : σ.colourable f)
      (argsL argsR : Fin (σ.arity f) → Term σ),
      (δ.diagram.presentation.map.edge e).left.value =
        Term.app (.colour pol f hf) argsL ∧
      (δ.diagram.presentation.map.edge e).right.value =
        Term.app (.colour (!pol) f hf) argsR ∧
      (∀ i, PlainTerm (argsL i)) ∧
      (∀ i, PlainTerm (argsR i)) ∧
      A pol f ∧ A (!pol) f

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

/-- In the 2022 prefix-only fragment the ONLY post-fusion source
condition still requested is the reflection of coincident new ray
PORT positions to identical original occurrence ports. This is not
an assumption that surviving rays are Dual or have equal terms. -/
structure DiagramOver.CanonicalObjectivePortReflection
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) where
  reflectsOldPort :
    ∀ (e f : Fin indices.edgeCount) (s t : Bool),
      (⟨if s then indices.toFiniteMultigraph.target e
            else indices.toFiniteMultigraph.source e,
          (δ.canonicalValueCertifiedRetainedRay hi e₀ indices
            u.substitution e s).index.val⟩ :
        RayPort indices.toFiniteMultigraph) =
      (⟨if t then indices.toFiniteMultigraph.target f
            else indices.toFiniteMultigraph.source f,
          (δ.canonicalValueCertifiedRetainedRay hi e₀ indices
            u.substitution f t).index.val⟩ :
        RayPort indices.toFiniteMultigraph) →
      δ.portAtEdgeSide (indices.edge.forward e).val s =
        δ.portAtEdgeSide (indices.edge.forward f).val t

/-- In the explicitly prefix-only fragment, source correctness
and ray injectivity, together with port reflection, are now
sufficient for constructing the actual residual source carrier.
All other fields are DERIVED from original mathematical data. -/
noncomputable def DiagramOver.CanonicalObjectivePortReflection.toCarrier
    {δ : DiagramOver Ψ A} {hi : DiagramRayInjective δ}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)}
    (c : δ.CanonicalObjectivePortReflection hi e₀ indices u)
    (ho : δ.ObjectivePrefixOnly) :
    δ.PrincipalPrefixResidualCarrier e₀ indices
      (δ.canonicalResidualConstellation e₀ u.substitution) u :=
  ({
    prefixRays := δ.principal_certifiedResidual_prefixRays ho hi e₀ indices u
    reflectsOldPort := c.reflectsOldPort
  } : δ.CanonicalCertifiedResidualGates hi e₀ indices u).toCarrier

/-- The precise one-gate version of source diagram reconstruction
for 2022 objective-prefix source diagrams: residual source Duality,
solvability, ray memberships, vertices and prefix/plainness are
proved. Only port reflection remains supplied until derived from
canonical survivor index maps. -/
noncomputable def DiagramOver.CanonicalObjectivePortReflection.toPresentedDiagram
    {δ : DiagramOver Ψ A} {hi : DiagramRayInjective δ}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)}
    (c : δ.CanonicalObjectivePortReflection hi e₀ indices u)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022) :
    PresentedDiagram (δ.canonicalResidualConstellation e₀ u.substitution) A :=
  (c.toCarrier ho).toPresentedDiagram hc hi

end TranscendentalSyntax.SourceStellar
