import TranscendentalSyntax.ContractionGraph
import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.FusionLoop
import TranscendentalSyntax.ContractionOccurrenceStars
import TranscendentalSyntax.FusionStar
import TranscendentalSyntax.FusionCanonical

/-!
# Free rays on the contracted carrier

Free rays across one contraction step, on the contracted occurrence carrier.
The old and contracted free ray occurrences correspond exactly, with equal
coloured terms. Free rays at a fused endpoint have unique positions in the
fused star, and their values there are the substituted old values.

This module merges `ContractionStarTerms`, `FusionFreePositionBridge`, `FusionFreeRayValues`, `FusionFreeRayNaturality`, `FusionSourceRayBridge` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## Source-coloured ray terms on the contracted occurrence carrier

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
def DiagramOver.contractedFreePortBijection
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    IndexBijection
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
    exact (δ.contractedPortBijection e₀).rightInv p.val.val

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

/-- Every original linked edge end is a *real* source ray. This
reuses the original dependency-edge's indexed ray witness; it is not an
extra condition invented for the contracted graph. -/
theorem DiagramOver.edgeSide_portAvailable
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    PortAvailable δ (δ.portAtEdgeSide e side) := by
  cases side with
  | false =>
      change PortAvailable δ (δ.diagram.presentation.leftPort e)
      let r := (δ.diagram.presentation.map.edge e).left
      let i := δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e)
      have hs : δ.raw i = some (⟨r.count, r.star⟩ : RawStar σ) := by
        change δ.raw (δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e)) =
          some (⟨r.count, r.star⟩ : RawStar σ)
        rw [← δ.diagram.presentation.map.preservesSource e]
        exact r.found
      have hq : Ψ i = some (alphaClassOfRaw
          (⟨r.count, r.star⟩ : RawStar σ)) := by
        have hx : quotientOfRaw δ.raw i = some (alphaClassOfRaw
            (⟨r.count, r.star⟩ : RawStar σ)) := by
          simp [quotientOfRaw, hs]
        exact (congrArg (fun f : Constellation σ => f i)
          δ.identifies).symm.trans hx
      exact ⟨alphaClassOfRaw ⟨r.count, r.star⟩, hq,
        r.index.isLt⟩
  | true =>
      change PortAvailable δ (δ.diagram.presentation.rightPort e)
      let r := (δ.diagram.presentation.map.edge e).right
      let i := δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.target e)
      have hs : δ.raw i = some (⟨r.count, r.star⟩ : RawStar σ) := by
        change δ.raw (δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e)) =
          some (⟨r.count, r.star⟩ : RawStar σ)
        rw [← δ.diagram.presentation.map.preservesTarget e]
        exact r.found
      have hq : Ψ i = some (alphaClassOfRaw
          (⟨r.count, r.star⟩ : RawStar σ)) := by
        have hx : quotientOfRaw δ.raw i = some (alphaClassOfRaw
            (⟨r.count, r.star⟩ : RawStar σ)) := by
          simp [quotientOfRaw, hs]
        exact (congrArg (fun f : Constellation σ => f i)
          δ.identifies).symm.trans hx
      exact ⟨alphaClassOfRaw ⟨r.count, r.star⟩, hq,
        r.index.isLt⟩

/-- In a ray-injective diagram each retained edge end has a
well-defined source ray *on the contracted vertex carrier*, with both
availability and nonconsumption witnessed. -/
def DiagramOver.contractedEndpointAvailable
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (e : δ.diagram.presentation.graph.ContractedEdges e₀)
    (side : Bool) :
    δ.ContractedAvailablePort e₀ :=
  ⟨δ.contractedEndpointPort hi e₀ e side,
    δ.edgeSide_portAvailable e.val side⟩

/-- The picked raw source ray is independent of which indexed
membership witness is used. In particular, a retained graph edge
cannot change its coloured ray by changing representatives of its
position inside one fixed source star. -/
theorem DiagramOver.contractedSourceRay_witness
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : δ.ContractedAvailablePort e₀)
    (r : IndexedRay δ.raw
      (δ.diagram.presentation.map.vertex p.val.original.val.vertex))
    (hr : r.index.val = p.val.original.val.position) :
    δ.contractedSourceRay e₀ p =
    ScopedTerm.fromTerm p.val.original.val.vertex r.value := by
  unfold DiagramOver.contractedSourceRay
  apply congrArg (ScopedTerm.fromTerm p.val.original.val.vertex)
  exact δ.rawRayValue_unique p.val.original.val
    (Classical.choose
      (δ.rawRayAtAvailablePort p.val.original.val p.property))
    r
    (Classical.choose_spec
      (δ.rawRayAtAvailablePort p.val.original.val p.property))
    hr

end TranscendentalSyntax.SourceStellar


/-!
## Free occurrence rays have unique positions in the actual fused star

contractedFreePortBijection tracks OLD occurrence identities on the
contracted carrier; FusionStar and FusionLoop separately enumerate
the surviving positions of the NEW fused vertex. These theorems
connect the two inventories without identifying ray term values,
assuming a selected port is ray-free only if its own occurrence/position
is truly unused by every edge.

This is a positional theorem. No unjustified post-substitution Dual
witness for residual links is asserted.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

theorem rayPort_eq_parts
    {g : FiniteMultigraph} (p q : RayPort g)
    (hv : p.vertex = q.vertex)
    (hj : p.position = q.position) : p = q := by
  cases p with
  | mk v j =>
    cases q with
    | mk w k =>
      cases hv
      cases hj
      rfl

private theorem DiagramOver.freePort_not_leftEnd
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    p.val ≠ δ.diagram.presentation.leftPort e₀ := by
  intro h
  exact p.property.2 ⟨e₀, Or.inl h.symm⟩

private theorem DiagramOver.freePort_not_rightEnd
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    p.val ≠ δ.diagram.presentation.rightPort e₀ := by
  intro h
  exact p.property.2 ⟨e₀, Or.inr h.symm⟩

/-- Real raw-star membership shows that an arbitrary available old ray
at the selected edge's source vertex is in-bounds of the actual left
source star, even if source template names repeat elsewhere. -/
theorem DiagramOver.available_at_source_bound
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : RayPort δ.diagram.presentation.graph)
    (ha : PortAvailable δ p)
    (hv : p.vertex = δ.diagram.presentation.graph.source e₀) :
    p.position < (δ.diagram.presentation.map.edge e₀).left.count := by
  let left := (δ.diagram.presentation.map.edge e₀).left
  have hidx :
      δ.diagram.presentation.map.vertex p.vertex = (δ.diagram.presentation.map.edge e₀).source := by
    calc
      δ.diagram.presentation.map.vertex p.vertex =
        δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e₀) :=
        congrArg δ.diagram.presentation.map.vertex hv
      _ = (δ.diagram.presentation.map.edge e₀).source :=
        (δ.diagram.presentation.map.preservesSource e₀).symm
  have hstar : (δ.occurrenceRawStar p.vertex).1 = left.count := by
    have heq : some (δ.occurrenceRawStar p.vertex) =
        some (⟨left.count, left.star⟩ : RawStar σ) := by
      calc
        some (δ.occurrenceRawStar p.vertex) =
          δ.raw (δ.diagram.presentation.map.vertex p.vertex) :=
          (δ.occurrenceRawStar_found p.vertex).symm
        _ = δ.raw (δ.diagram.presentation.map.edge e₀).source := congrArg δ.raw hidx
        _ = some (⟨left.count, left.star⟩ : RawStar σ) :=
          left.found
    exact congrArg Sigma.fst (Option.some.inj heq)
  rw [← hstar]
  exact δ.port_lt_occurrenceRawStar p ha

/-- Symmetric valid finite-position bound on the selected right star. -/
theorem DiagramOver.available_at_target_bound
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (p : RayPort δ.diagram.presentation.graph)
    (ha : PortAvailable δ p)
    (hv : p.vertex = δ.diagram.presentation.graph.target e₀) :
    p.position < (δ.diagram.presentation.map.edge e₀).right.count := by
  let right := (δ.diagram.presentation.map.edge e₀).right
  have hidx :
      δ.diagram.presentation.map.vertex p.vertex = (δ.diagram.presentation.map.edge e₀).target := by
    calc
      δ.diagram.presentation.map.vertex p.vertex =
        δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e₀) :=
        congrArg δ.diagram.presentation.map.vertex hv
      _ = (δ.diagram.presentation.map.edge e₀).target :=
        (δ.diagram.presentation.map.preservesTarget e₀).symm
  have hstar : (δ.occurrenceRawStar p.vertex).1 = right.count := by
    have heq : some (δ.occurrenceRawStar p.vertex) =
        some (⟨right.count, right.star⟩ : RawStar σ) := by
      calc
        some (δ.occurrenceRawStar p.vertex) =
          δ.raw (δ.diagram.presentation.map.vertex p.vertex) :=
          (δ.occurrenceRawStar_found p.vertex).symm
        _ = δ.raw (δ.diagram.presentation.map.edge e₀).target := congrArg δ.raw hidx
        _ = some (⟨right.count, right.star⟩ : RawStar σ) :=
          right.found
    exact congrArg Sigma.fst (Option.some.inj heq)
  rw [← hstar]
  exact δ.port_lt_occurrenceRawStar p ha

/-- Every free ray on either selected endpoint of a NON-LOOP edge is
one of the local survivor positions of the two input source stars. -/
theorem DiagramOver.freeEndpoint_is_nonloopSurvivor
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (_hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    δ.FusionLocalSurvivor e₀ p.val := by
  rcases hv with hv | hv
  · refine Or.inl ⟨hv,
        δ.available_at_source_bound e₀ p.val p.property.1 hv, ?_⟩
    intro heq
    apply δ.freePort_not_leftEnd e₀ p
    exact rayPort_eq_parts p.val
      (δ.diagram.presentation.leftPort e₀) hv heq
  · refine Or.inr ⟨hv,
        δ.available_at_target_bound e₀ p.val p.property.1 hv, ?_⟩
    intro heq
    apply δ.freePort_not_rightEnd e₀ p
    exact rayPort_eq_parts p.val
      (δ.diagram.presentation.rightPort e₀) hv heq

/-- The canonical non-loop fused star has EXACTLY ONE new position
for any original free ray on either consumed edge endpoint. -/
theorem DiagramOver.freeEndpoint_unique_nonloopFusionPosition
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    ∃ q : δ.FusedStarPositions e₀,
      δ.fusedStarOriginalPort e₀ q = p.val ∧
      ∀ q' : δ.FusedStarPositions e₀,
        δ.fusedStarOriginalPort e₀ q' = p.val → q' = q := by
  exact (δ.fusionLocalSurvivor_iff_unique_position e₀ hne p.val).mp
    (δ.freeEndpoint_is_nonloopSurvivor e₀ hne p hv)

/-- Every old free ray on the vertex of a selected SELF-LOOP is a
surviving single-star position: neither selected occurrence position
is ever free. -/
theorem DiagramOver.freeLoopEndpoint_is_loopSurvivor
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀) :
    δ.LoopLocalSurvivor e₀ hloop p.val := by
  refine ⟨hv, δ.available_at_source_bound e₀ p.val p.property.1 hv,
    ?_, ?_⟩
  · intro heq
    apply δ.freePort_not_leftEnd e₀ p
    exact rayPort_eq_parts p.val
      (δ.diagram.presentation.leftPort e₀) hv heq
  · intro heq
    apply δ.freePort_not_rightEnd e₀ p
    have hvRight : p.val.vertex =
        δ.diagram.presentation.graph.target e₀ :=
      hv.trans hloop
    have hpRight : p.val.position =
        (δ.diagram.presentation.rightPort e₀).position := by
      change p.val.position =
        (δ.diagram.presentation.map.edge e₀).right.index.val
      exact heq
    exact rayPort_eq_parts p.val
      (δ.diagram.presentation.rightPort e₀) hvRight hpRight

/-- The canonical loop-fused star also retains exactly one new
position for each originally free ray on the fused vertex. -/
theorem DiagramOver.freeLoopEndpoint_uniqueFusionPosition
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀) :
    ∃ q : δ.LoopFusedPositions e₀ hloop,
      δ.loopFusedOriginalPort e₀ hloop q = p.val ∧
      ∀ q' : δ.LoopFusedPositions e₀ hloop,
        δ.loopFusedOriginalPort e₀ hloop q' = p.val → q' = q := by
  obtain ⟨q, hq⟩ := δ.loopLocalSurvivor_has_position e₀ hloop p.val
    (δ.freeLoopEndpoint_is_loopSurvivor e₀ hloop p hv)
  refine ⟨q, hq, ?_⟩
  intro q' hq'
  apply δ.loopFusedOriginalPort_injective e₀ hloop
  exact hq'.trans hq.symm

end TranscendentalSyntax.SourceStellar


/-!
## Actualised coloured value at the NEW canonical fused-star position

The earlier fusion study has separate verified results for
* the bijection of occurrence-level free ray ports under contraction,
* the unique position in the fused-star inventory of each free ray
  at a selected edge endpoint, and
* substitution and source reification.

Here we connect those facts directly to the actual RawStar at the
NEW fused vertex, not to an untouched old occurrence's reserved star.

Both distinct-vertex and self-loop fusion are handled, without
assuming that any residual edge preserves the source Dual judgment.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Read the same fully coloured source ray at a non-loop fused
position as at the original free ray occurrence. The selected edge
supplies its source-star membership proof even if the source-star
template occurs elsewhere in the diagram. -/
private theorem DiagramOver.nonloopFusedRay_freeTerm
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (q : δ.FusedStarPositions e₀)
    (hf : FreePort δ (δ.fusedStarOriginalPort e₀ q)) :
    δ.fusedStarRay e₀ θ q =
      ScopedTerm.subst θ
        (δ.freeRayTerm ⟨δ.fusedStarOriginalPort e₀ q, hf⟩) := by
  cases q with
  | inl j =>
      let rr : IndexedRay δ.raw
          (δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.source e₀)) := {
        count := (δ.diagram.presentation.map.edge e₀).left.count
        star := (δ.diagram.presentation.map.edge e₀).left.star
        found := by
          rw [← δ.diagram.presentation.map.preservesSource e₀]
          exact (δ.diagram.presentation.map.edge e₀).left.found
        index := j.val
      }
      let w : δ.FreeRayWitness := {
        port := δ.fusedStarOriginalPort e₀ (.inl j)
        ray := rr
        position_eq := rfl
        free := hf
      }
      have hterm := δ.freeRayTerm_witness w
      change δ.freeRayTerm
        ⟨δ.fusedStarOriginalPort e₀ (.inl j), hf⟩ =
        ScopedTerm.fromTerm
          (δ.diagram.presentation.graph.source e₀)
          ((δ.diagram.presentation.map.edge e₀).left.star j.val) at hterm
      change ScopedTerm.subst θ
          (ScopedTerm.fromTerm
            (δ.diagram.presentation.graph.source e₀)
            ((δ.diagram.presentation.map.edge e₀).left.star j.val)) =
        ScopedTerm.subst θ
          (δ.freeRayTerm ⟨δ.fusedStarOriginalPort e₀ (.inl j), hf⟩)
      rw [hterm]
  | inr j =>
      let rr : IndexedRay δ.raw
          (δ.diagram.presentation.map.vertex
            (δ.diagram.presentation.graph.target e₀)) := {
        count := (δ.diagram.presentation.map.edge e₀).right.count
        star := (δ.diagram.presentation.map.edge e₀).right.star
        found := by
          rw [← δ.diagram.presentation.map.preservesTarget e₀]
          exact (δ.diagram.presentation.map.edge e₀).right.found
        index := j.val
      }
      let w : δ.FreeRayWitness := {
        port := δ.fusedStarOriginalPort e₀ (.inr j)
        ray := rr
        position_eq := rfl
        free := hf
      }
      have hterm := δ.freeRayTerm_witness w
      change δ.freeRayTerm
        ⟨δ.fusedStarOriginalPort e₀ (.inr j), hf⟩ =
        ScopedTerm.fromTerm
          (δ.diagram.presentation.graph.target e₀)
          ((δ.diagram.presentation.map.edge e₀).right.star j.val) at hterm
      change ScopedTerm.subst θ
          (ScopedTerm.fromTerm
            (δ.diagram.presentation.graph.target e₀)
            ((δ.diagram.presentation.map.edge e₀).right.star j.val)) =
        ScopedTerm.subst θ
          (δ.freeRayTerm ⟨δ.fusedStarOriginalPort e₀ (.inr j), hf⟩)
      rw [hterm]

/-- The selected self-loop has ONE original star occurrence and two
deleted positions. Each remaining free position has exactly the
original source ray with the same occurrence variable scope. -/
private theorem DiagramOver.loopFusedRay_freeTerm
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (q : δ.LoopFusedPositions e₀ hloop)
    (hf : FreePort δ (δ.loopFusedOriginalPort e₀ hloop q)) :
    δ.loopFusedRay e₀ hloop θ q =
      ScopedTerm.subst θ
        (δ.freeRayTerm ⟨δ.loopFusedOriginalPort e₀ hloop q, hf⟩) := by
  let rr : IndexedRay δ.raw
      (δ.diagram.presentation.map.vertex
        (δ.diagram.presentation.graph.source e₀)) := {
    count := (δ.diagram.presentation.map.edge e₀).left.count
    star := (δ.diagram.presentation.map.edge e₀).left.star
    found := by
      rw [← δ.diagram.presentation.map.preservesSource e₀]
      exact (δ.diagram.presentation.map.edge e₀).left.found
    index := q.val
  }
  let w : δ.FreeRayWitness := {
    port := δ.loopFusedOriginalPort e₀ hloop q
    ray := rr
    position_eq := rfl
    free := hf
  }
  have hterm := δ.freeRayTerm_witness w
  change δ.freeRayTerm
      ⟨δ.loopFusedOriginalPort e₀ hloop q, hf⟩ =
    ScopedTerm.fromTerm
      (δ.diagram.presentation.graph.source e₀)
      ((δ.diagram.presentation.map.edge e₀).left.star q.val) at hterm
  change ScopedTerm.subst θ
      (ScopedTerm.fromTerm
        (δ.diagram.presentation.graph.source e₀)
        ((δ.diagram.presentation.map.edge e₀).left.star q.val)) =
    ScopedTerm.subst θ
      (δ.freeRayTerm ⟨δ.loopFusedOriginalPort e₀ hloop q, hf⟩)
  rw [hterm]

/-- Main source-level result for fusion of TWO distinct vertices.
At the UNIQUE canonical fused-star position corresponding to a free
ray at an old selected endpoint, the actual NEW source RawStar has
exactly the fully coloured, scope-encoded principal actualisation.
The uniqueness is not merely a cardinality assertion. -/
theorem DiagramOver.nonloopCanonicalFreeRay_value
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (u : δ.PrincipalProblemSolution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    ∃ q : δ.FusedStarPositions e₀,
      δ.fusedStarOriginalPort e₀ q = p.val ∧
      (δ.nonloopCanonicalRawStar e₀ u.substitution).2
        ((δ.nonloopFusionIndex e₀).backward q) =
        (u.actualisation p).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      (∀ q' : δ.FusedStarPositions e₀,
        δ.fusedStarOriginalPort e₀ q' = p.val → q' = q) := by
  obtain ⟨q, hport, huniq⟩ :=
    δ.freeEndpoint_unique_nonloopFusionPosition e₀ hne p hv
  have hf : FreePort δ (δ.fusedStarOriginalPort e₀ q) := by
    rw [hport]
    exact p.property
  refine ⟨q, hport, ?_, huniq⟩
  rw [δ.nonloopCanonicalRawStar_ray e₀ u.substitution q]
  rw [δ.nonloopFusedRay_freeTerm e₀ u.substitution q hf]
  have hsub :
      (⟨δ.fusedStarOriginalPort e₀ q, hf⟩ :
        {x : RayPort δ.diagram.presentation.graph // FreePort δ x})
        = p := Subtype.ext hport
  rw [hsub]
  rfl

/-- Same exact fused-position/value result for ONE vertex carrying
a selected self-loop, without inventing a second occurrence. -/
theorem DiagramOver.loopCanonicalFreeRay_value
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (u : δ.PrincipalProblemSolution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀) :
    ∃ q : δ.LoopFusedPositions e₀ hloop,
      δ.loopFusedOriginalPort e₀ hloop q = p.val ∧
      (δ.loopCanonicalRawStar e₀ hloop u.substitution).2
        ((δ.loopFusionIndex e₀ hloop).backward q) =
        (u.actualisation p).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      (∀ q' : δ.LoopFusedPositions e₀ hloop,
        δ.loopFusedOriginalPort e₀ hloop q' = p.val → q' = q) := by
  obtain ⟨q, hport, huniq⟩ :=
    δ.freeLoopEndpoint_uniqueFusionPosition e₀ hloop p hv
  have hf : FreePort δ (δ.loopFusedOriginalPort e₀ hloop q) := by
    rw [hport]
    exact p.property
  refine ⟨q, hport, ?_, huniq⟩
  rw [δ.loopCanonicalRawStar_ray e₀ hloop u.substitution q]
  rw [δ.loopFusedRay_freeTerm e₀ hloop u.substitution q hf]
  have hsub :
      (⟨δ.loopFusedOriginalPort e₀ hloop q, hf⟩ :
        {x : RayPort δ.diagram.presentation.graph // FreePort δ x})
        = p := Subtype.ext hport
  rw [hsub]
  rfl


/-!
## Complete principal selected-edge/remainder fusion at the new ray

Specializing the exact canonical fused-position theorem to the
principal solution produced by equation-family fusion yields a
big-step/small-step commuting square IN THE REAL canonical fused
RawStar. The source Dual edge-reconstruction obligation remains
separate.
-/

/-- For non-loop fusion, the actual new finite source star evaluated
under the global composed principal solution contains, at the UNIQUE
new position of any old free endpoint ray, precisely the result of
selected-edge MGU followed by principal remainder substitution. -/
theorem DiagramOver.nonloopCanonicalFreeRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    ∃ q : δ.FusedStarPositions e₀,
      δ.fusedStarOriginalPort e₀ q = p.val ∧
      (δ.nonloopCanonicalRawStar e₀
        (DiagramOver.PrincipalProblemSolution.afterEquationFusion
          δ e₀ u r).substitution).2
        ((δ.nonloopFusionIndex e₀).backward q) =
        (ScopedTerm.subst r.substitution
          (ScopedTerm.subst u.substitution
            (δ.freeRayTerm p))).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      (∀ q' : δ.FusedStarPositions e₀,
        δ.fusedStarOriginalPort e₀ q' = p.val → q' = q) := by
  obtain ⟨q, hport, hval, huniq⟩ :=
    δ.nonloopCanonicalFreeRay_value e₀ hne
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r)
      p hv
  refine ⟨q, hport, ?_, huniq⟩
  rw [hval]
  rw [DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation
    δ e₀ u r p]

/-- Identical small-step/big-step commuting result for self-loop
fusion: the selected edge deletes TWO positions of one original
star, with no invented second occurrence. -/
theorem DiagramOver.loopCanonicalFreeRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀) :
    ∃ q : δ.LoopFusedPositions e₀ hloop,
      δ.loopFusedOriginalPort e₀ hloop q = p.val ∧
      (δ.loopCanonicalRawStar e₀ hloop
        (DiagramOver.PrincipalProblemSolution.afterEquationFusion
          δ e₀ u r).substitution).2
        ((δ.loopFusionIndex e₀ hloop).backward q) =
        (ScopedTerm.subst r.substitution
          (ScopedTerm.subst u.substitution
            (δ.freeRayTerm p))).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      (∀ q' : δ.LoopFusedPositions e₀ hloop,
        δ.loopFusedOriginalPort e₀ hloop q' = p.val → q' = q) := by
  obtain ⟨q, hport, hval, huniq⟩ :=
    δ.loopCanonicalFreeRay_value e₀ hloop
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r)
      p hv
  refine ⟨q, hport, ?_, huniq⟩
  rw [hval]
  rw [DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation
    δ e₀ u r p]

/-!
## General selected-MGU stage, before the remainder principal solution

The previous named canonical-free-ray theorems instantiate the fused
source star with a PRINCIPAL GLOBAL solution. The literal 2022 Φ+φ
fusion, however, builds its new star using the principal solution
of JUST the SELECTED EDGE. This intermediate ray equality is the
actual first stage of the required actualisation square, and does
not imply the existence/principality of the residual global solver.
-/

/-- In the distinct-endpoint case, the genuine raw fused source star
contains the fully coloured selected-substitution instance of EVERY
originally free endpoint ray, at a unique surviving finite position.
The substitution need not solve the entire original equation family. -/
theorem DiagramOver.nonloopCanonicalFreeRay_subst
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    ∃ q : δ.FusedStarPositions e₀,
      δ.fusedStarOriginalPort e₀ q = p.val ∧
      (δ.nonloopCanonicalRawStar e₀ θ).2
        ((δ.nonloopFusionIndex e₀).backward q) =
          (ScopedTerm.subst θ (δ.freeRayTerm p)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      (∀ q' : δ.FusedStarPositions e₀,
        δ.fusedStarOriginalPort e₀ q' = p.val → q' = q) := by
  obtain ⟨q, hport, huniq⟩ :=
    δ.freeEndpoint_unique_nonloopFusionPosition e₀ hne p hv
  have hf : FreePort δ (δ.fusedStarOriginalPort e₀ q) := by
    rw [hport]
    exact p.property
  refine ⟨q, hport, ?_, huniq⟩
  rw [δ.nonloopCanonicalRawStar_ray e₀ θ q]
  rw [δ.nonloopFusedRay_freeTerm e₀ θ q hf]
  have hsub :
      (⟨δ.fusedStarOriginalPort e₀ q, hf⟩ :
        {x : RayPort δ.diagram.presentation.graph // FreePort δ x}) = p :=
    Subtype.ext hport
  rw [hsub]

/-- The selected SELF-LOOP deletes two ray positions of a SINGLE old
star. Every originally free ray of that star appears once in the raw
fused star as its selected-substitution instance. -/
theorem DiagramOver.loopCanonicalFreeRay_subst
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀) :
    ∃ q : δ.LoopFusedPositions e₀ hloop,
      δ.loopFusedOriginalPort e₀ hloop q = p.val ∧
      (δ.loopCanonicalRawStar e₀ hloop θ).2
        ((δ.loopFusionIndex e₀ hloop).backward q) =
          (ScopedTerm.subst θ (δ.freeRayTerm p)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
      (∀ q' : δ.LoopFusedPositions e₀ hloop,
        δ.loopFusedOriginalPort e₀ hloop q' = p.val → q' = q) := by
  obtain ⟨q, hport, huniq⟩ :=
    δ.freeLoopEndpoint_uniqueFusionPosition e₀ hloop p hv
  have hf : FreePort δ (δ.loopFusedOriginalPort e₀ hloop q) := by
    rw [hport]
    exact p.property
  refine ⟨q, hport, ?_, huniq⟩
  rw [δ.loopCanonicalRawStar_ray e₀ hloop θ q]
  rw [δ.loopFusedRay_freeTerm e₀ hloop θ q hf]
  have hsub :
      (⟨δ.loopFusedOriginalPort e₀ hloop q, hf⟩ :
        {x : RayPort δ.diagram.presentation.graph // FreePort δ x}) = p :=
    Subtype.ext hport
  rw [hsub]

end TranscendentalSyntax.SourceStellar


/-!
## Occurrence-local free-ray actualisation under edge contraction

This closes the exact free-ray inventory and substitution square on
the CONTRACTED OCCURRENCE CARRIER. It does not claim that a post-fusion
source constellation and dependency-edge map always exist.

Previous proofs separately established:
- contractedFreePortBijection : original free occurrences <-> contracted free
  occurrences, including self-loops and repeated source templates;
- contractedFreeSourceRay_eq : coloured source ray term is unchanged
  on a transported free occurrence in original vertex scopes;
- afterEquationFusion_actualisation : selected edge MGU followed by
  principal remainder solution agrees with the whole-equation MGU.

Here these three obligations are combined, in both directions of
the free-port index equivalence, so the same *actual* contracted free
ray is used on every side of the commuting diagram.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- For EVERY contracted free occurrence, the whole-diagram principal
actualisation at its recovered old free occurrence equals:
   (1) look up the actual coloured ray on the contracted carrier,
   (2) apply the selected edge's principal unifier,
   (3) apply the residual equation system's principal solution.

The theorem includes self-loops and repeated source templates,
and does not assume that all surviving linked rays remain Dual after
substitution.  This is therefore a theorem about the mathematically
defined contracted occurrence carrier, not an unproved source diagram.
-/
theorem DiagramOver.contractedFreePort_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : δ.ContractedFreePort e₀) :
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion
      δ e₀ u r).actualisation (δ.originalFreePort e₀ p) =
    ScopedTerm.subst r.substitution
      (ScopedTerm.subst u.substitution
        (δ.contractedSourceRay e₀ p.val)) := by
  let old := δ.originalFreePort e₀ p
  have hback : δ.transportFreePort e₀ old = p :=
    (δ.contractedFreePortBijection e₀).rightInv p
  have hterm := δ.contractedFreeSourceRay_eq e₀ old
  rw [hback] at hterm
  rw [hterm]
  exact DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation δ e₀ u r old

/-- Same commuting square indexed directly by the ORIGINAL free-ray
occurrence. The inverse statement above gives the full bijective
reindexing rather than only this easier forward direction. -/
theorem DiagramOver.originalFreePort_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion
      δ e₀ u r).actualisation p =
    ScopedTerm.subst r.substitution
      (ScopedTerm.subst u.substitution
        (δ.contractedSourceRay e₀
          (δ.transportFreePort e₀ p).val)) := by
  rw [δ.contractedFreeSourceRay_eq e₀ p]
  exact DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation δ e₀ u r p

/-- The contracted-carrier free-ray family is *exactly* reindexable
by the old occurrence-indexed family: no free occurrence is deleted
or duplicated by contraction, even when the fused endpoints originally
used the same source star template. -/
theorem DiagramOver.contractedFreePort_no_loss_no_duplication
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    (∀ p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
       δ.transportFreePort e₀ p = δ.transportFreePort e₀ q → p = q) ∧
    (∀ q : δ.ContractedFreePort e₀,
       ∃ p, δ.transportFreePort e₀ p = q) := by
  constructor
  · intro p q h
    have hh := congrArg (δ.contractedFreePortBijection e₀).backward h
    calc
      p = (δ.contractedFreePortBijection e₀).backward
          (δ.transportFreePort e₀ p) := ((δ.contractedFreePortBijection e₀).leftInv p).symm
      _ = (δ.contractedFreePortBijection e₀).backward
          (δ.transportFreePort e₀ q) := hh
      _ = q := (δ.contractedFreePortBijection e₀).leftInv q
  · intro q
    exact ⟨δ.originalFreePort e₀ q,
      (δ.contractedFreePortBijection e₀).rightInv q⟩

end TranscendentalSyntax.SourceStellar


/-!
## Indexed free-ray actualisation inside actual substituted RawStar source data

The contracted carrier is not a complete reconstructed source diagram.
Nevertheless ContractionOccurrenceStars constructs actual RawConstellation
objects with one independently substituted RawStar per original diagram
vertex occurrence and a fresh slot for the fused source star.

Here we show that at *each free ray occurrence* the actual IndexedRay
of this bona fide RawConstellation encodes precisely the principal
actualisation, with no loss of occurrence identity or internal colour.
This is a bridge from scoped abstract actualisation to actual indexed
source syntax, not a proof that all remaining links are Dual.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- On every free occurrence, reading the actual corresponding ray
from the occurrence-expanded raw constellation produces exactly the
source encoding of its principal actualisation. The fused star is
arbitrary because this ray belongs to a separately substituted
occurrence-indexed raw star, not to the fused star itself. -/
theorem DiagramOver.expandedFreeRay_principal_actualisation
    (δ : DiagramOver Ψ A)
    (u : δ.PrincipalProblemSolution)
    (fused : RawStar σ)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (δ.expandedPortRay u.substitution fused
      p.val p.property.1).value =
      (u.actualisation p).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  classical
  let r := Classical.choose
    (δ.rawRayAtAvailablePort p.val p.property.1)
  have hr : r.index.val = p.val.position :=
    Classical.choose_spec (δ.rawRayAtAvailablePort p.val p.property.1)
  have hw := δ.expandedPortRay_value u.substitution fused
    p.val p.property.1 r hr
  have ht : δ.freeRayTerm p =
      ScopedTerm.fromTerm p.val.vertex r.value := by
    let w : δ.FreeRayWitness := {
      port := p.val
      ray := r
      position_eq := hr
      free := p.property
    }
    exact δ.freeRayTerm_witness w
  change
    (δ.expandedPortRay u.substitution fused
      p.val p.property.1).value =
    (ScopedTerm.subst u.substitution (δ.freeRayTerm p)).toSource
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)
  rw [hw, ht]

/-- Selected-edge principal unification followed by a principal
remaining-equation solution, encoded into the concrete new
occurrence-specific RawConstellation, gives the same fully coloured
free-ray term as the whole-diagram principal solution. -/
theorem DiagramOver.expandedFreeRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (fused : RawStar σ)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (δ.expandedPortRay
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution fused
      p.val p.property.1).value =
    (ScopedTerm.subst r.substitution
      (ScopedTerm.subst u.substitution (δ.freeRayTerm p))).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  rw [δ.expandedFreeRay_principal_actualisation
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r)
    fused p]
  rw [DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation
    δ e₀ u r p]

/-- The square is also indexed directly by each CONTRACTED free
occurrence. The inverse old-port map is unique and verified, so this
does not merely state a correspondence of unindexed multisets. -/
theorem DiagramOver.expandedContractedFreeRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (fused : RawStar σ)
    (p : δ.ContractedFreePort e₀) :
    (δ.expandedPortRay
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution fused
      (δ.originalFreePort e₀ p).val
      (δ.originalFreePort e₀ p).property.1).value =
    ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).actualisation (δ.originalFreePort e₀ p)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
  δ.expandedFreeRay_principal_actualisation
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r)
    fused (δ.originalFreePort e₀ p)


/-!
## Canonical fused-star instances: non-loop and loop, respectively

The source-side star placed in the reserved constellation slot is
now the actual canonically indexed fused star, evaluated under the
SAME complete composed principal substitution as the individually
substituted old occurrence stars. These are real RawConstellation
indices, not a synthetic free-ray table.

A non-loop must not be reinterpreted as a self-loop: the source
produces a disjoint sum of two different source-star occurrences.
A loop retains one star occurrence with two ports deleted.
-/

/-- For a selected edge joining DISTINCT diagram vertices, each
original free occurrence remains at an actual indexed ray in the
canonical occurrence-expanded source constellation containing the
genuine non-loop fused star. -/
theorem DiagramOver.nonloopCanonicalExpandedFreeRay_afterFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (_hnonloop : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (δ.expandedPortRay
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution
      (δ.nonloopCanonicalRawStar e₀
        (DiagramOver.PrincipalProblemSolution.afterEquationFusion
          δ e₀ u r).substitution)
      p.val p.property.1).value =
    ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).actualisation p).toSource
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  exact δ.expandedFreeRay_principal_actualisation
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r)
    (δ.nonloopCanonicalRawStar e₀
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution) p

/-- For a selected SELF-LOOP, the canonical fused star deletes its
two linked positions on the SINGLE diagram occurrence, and every
free old occurrence still appears at its separately substituted
source-star position with the same principal actualisation value. -/
theorem DiagramOver.loopCanonicalExpandedFreeRay_afterFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (δ.expandedPortRay
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution
      (δ.loopCanonicalRawStar e₀ hloop
        (DiagramOver.PrincipalProblemSolution.afterEquationFusion
          δ e₀ u r).substitution)
      p.val p.property.1).value =
    ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).actualisation p).toSource
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  exact δ.expandedFreeRay_principal_actualisation
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r)
    (δ.loopCanonicalRawStar e₀ hloop
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution) p

end TranscendentalSyntax.SourceStellar
