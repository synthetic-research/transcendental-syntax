import TranscendentalSyntax.ContractionRayPorts
import TranscendentalSyntax.Actualisation

/-!
# Source-coloured ray terms on the contracted occurrence carrier

Every available old ray position identifies one actual ray from the
chosen raw representative of the quotient source constellation
(Actualisation.rawRayAtAvailablePort). The contracted graph retains its
old occurrence and original index as provenance.

This module lifts that existing, proof-independent lookup to *all*
surviving available ray ports. It also proves an exact equivalence of
the original and contracted families of occurrence-local **free rays**
and equality of their fully coloured source terms and substituted
values. The latter is not Eng's thesis §49.37, because no updated
source constellation / graph homomorphism has yet been constructed
and §49.21 uses a different global-dependency-degree formula.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- A contracted ray that is a *valid position of the actual source
star*, not just an arbitrary nonconsumed Nat position. -/
abbrev DiagramOver.ContractedAvailablePort (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :=
  {p : δ.ContractedRayPort e₀ //
    PortAvailable δ p.original.val}

/-- A genuinely free ray occurrence in the contracted carrier,
defined relative to its remaining indexed edge identities. -/
abbrev DiagramOver.ContractedFreePort (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :=
  {p : δ.ContractedAvailablePort e₀ //
    ¬ δ.ContractedPortIncident e₀ p.val}

/-- A free old ray cannot be an endpoint of the consumed edge and is
therefore canonically present in the contracted carrier. -/
def DiagramOver.transportFreePort
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    δ.ContractedFreePort e₀ := by
  have hn : ¬ PortUsedBy δ p.val e₀ := by
    intro hu
    exact p.property.2 ⟨e₀, hu⟩
  let old : δ.ResidualPort e₀ := ⟨p.val, hn⟩
  let newPort : δ.ContractedRayPort e₀ :=
    δ.transportResidualPort e₀ old
  refine ⟨⟨newPort, p.property.1⟩, ?_⟩
  intro hi
  have horig : PortIncident δ p.val :=
    (δ.contractedPortIncident_iff_original e₀ newPort).mp hi
  exact p.property.2 horig

/-- Recover an original free-ray occurrence from a free port in the
contracted graph; no new ray value or occurrence may have appeared. -/
def DiagramOver.originalFreePort
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ContractedFreePort e₀) :
    {p : RayPort δ.diagram.presentation.graph // FreePort δ p} := by
  let origin := p.val.val.original.val
  refine ⟨origin, p.val.property, ?_⟩
  intro hi
  exact p.property
    ((δ.contractedPortIncident_iff_original e₀ p.val.val).mpr hi)

/-- Exact occurrence-indexed preservation of every free ray under
deletion and contraction of any one selected graph edge, including
selected self-loops and untouched repeated source-star occurrences. -/
def DiagramOver.contractedFreePortIso
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    IndexIso
      {p : RayPort δ.diagram.presentation.graph // FreePort δ p}
      (δ.ContractedFreePort e₀) where
  forward := δ.transportFreePort e₀
  backward := δ.originalFreePort e₀
  leftInv := by
    intro p
    apply Subtype.ext
    rfl
  rightInv := by
    intro p
    apply Subtype.ext
    apply Subtype.ext
    exact (δ.contractedPortIso e₀).rightInv p.val.val

/-- Read a source ray from the original raw star indexed by the port's
specific *old occurrence* and position, retaining its full colours and
occurrence-scoped variables. The raw lookup witness is provided by the
already-checked quotient representative adequacy theorem. -/
noncomputable def DiagramOver.contractedSourceRay
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ContractedAvailablePort e₀) :
    ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) := by
  classical
  let r := Classical.choose
    (δ.rawRayAtAvailablePort p.val.original.val p.property)
  exact ScopedTerm.fromTerm p.val.original.val.vertex r.value

/-- On free rays, the contracted carrier reads exactly the same fully
coloured source term as the pre-contraction diagram. -/
theorem DiagramOver.contractedFreeSourceRay_eq
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    δ.contractedSourceRay e₀ (δ.transportFreePort e₀ p).val =
    δ.freeRayTerm p := by
  unfold DiagramOver.contractedSourceRay DiagramOver.freeRayTerm
  apply congrArg (ScopedTerm.fromTerm p.val.vertex)
  exact δ.rawRayValue_unique p.val
    (Classical.choose
      (δ.rawRayAtAvailablePort
        (δ.transportFreePort e₀ p).val.val.original.val
        (δ.transportFreePort e₀ p).val.property))
    (Classical.choose (δ.rawRayAtAvailablePort p.val p.property.1))
    (Classical.choose_spec
      (δ.rawRayAtAvailablePort
        (δ.transportFreePort e₀ p).val.val.original.val
        (δ.transportFreePort e₀ p).val.property))
    (Classical.choose_spec (δ.rawRayAtAvailablePort p.val p.property.1))

/-- Under any occurrence-scoped substitution, the indexed original
and contracted families have identical values at every free ray.
A source-level assertion about new scopes and the new source
constellation still requires constructing that diagram. -/
theorem DiagramOver.contractedFreeSourceRay_subst_eq
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    ScopedTerm.subst θ
      (δ.contractedSourceRay e₀ (δ.transportFreePort e₀ p).val) =
    ScopedTerm.subst θ (δ.freeRayTerm p) := by
  rw [δ.contractedFreeSourceRay_eq e₀ p]

end TranscendentalSyntax.SourceStellar
