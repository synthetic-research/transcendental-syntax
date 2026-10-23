import TranscendentalSyntax.ContractionFreePortValues

/-!
# The scopes of a contraction step

A contraction step (`contractEdge`, ES2022's nondeleting Φ+φ, Def 2.22; the thesis's
update is §49.33) moves the old
diagram's variables to new scopes. The fused star holds the selected unifier's
images of the two endpoints' variables, encoded by `ScopeCode.forFin`. An
untouched star keeps its rays and its names. Two maps record this, adapted
from #68:

- **Forward** (`contractEdgeForward`): an endpoint's variable goes to the
  encoded image of the unifier at the fused vertex, and an untouched variable
  to itself at its new vertex. It solves the selected equation
  (`contractEdgeForward_solves_selected`). It carries every surviving ray to
  its new ray: each free ray (`contractEdgeForward_freeRayTerm`), and both
  sides of every surviving equation (`contractEdgeForward_underlyingEquation`).
- **Back** (`contractEdgeBack`): it decodes the fused vertex's names, and
  applies the unifier at an untouched vertex. After the forward map it is the
  selected unifier (`contractEdgeBack_forward`).

The forward map is not a renaming: it applies the unifier at the endpoints.
The back map is not its inverse, since it applies the unifier at untouched
vertices. `ContractionActualisation` uses both to compare the actualisations
before and after the step.

Source scope and evidence: Lean-checked maps and lemmas, supporting
`ContractionActualisation`'s step theorem (thesis §49.37, ES2022 Lemma 2.24), taken
from #68 by parts in #139 (#135, Track A).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-! ## The forward map -/

/-- The old variables in the contracted diagram's scopes: an endpoint's
variable goes to the selected unifier's image, encoded at the fused vertex, and
an untouched variable to itself at its new vertex. -/
noncomputable def DiagramOver.contractEdgeForward
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ
        (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) :=
  fun v x =>
    if hv : v = δ.diagram.presentation.graph.source e₀ ∨
        v = δ.diagram.presentation.graph.target e₀ then
      ScopedTerm.fromTerm
        ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inr ()))
        ((u.substitution v x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
    else
      ScopedTerm.var
        ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inl ⟨v, fun h => hv (Or.inl h), fun h => hv (Or.inr h)⟩)) x

/-- At an endpoint, the forward map is the selected unifier, encoded at the
fused vertex. -/
theorem DiagramOver.contractEdgeForward_fromTerm_fused
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (hv : v = δ.diagram.presentation.graph.source e₀ ∨
      v = δ.diagram.presentation.graph.target e₀)
    (t : Term σ) :
    ScopedTerm.substAcross (δ.contractEdgeForward e₀ u) (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm
        ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inr ()))
        ((ScopedTerm.subst u.substitution (ScopedTerm.fromTerm v t)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) := by
  induction t with
  | var x =>
      change δ.contractEdgeForward e₀ u v x = _
      unfold DiagramOver.contractEdgeForward
      rw [dite_eq_left hv]
      rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.substAcross
          (δ.contractEdgeForward e₀ u) (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm _
          ((ScopedTerm.subst u.substitution (ScopedTerm.fromTerm v (args i))).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- At an untouched vertex, the forward map moves the term to the vertex's new
index and changes nothing else. -/
theorem DiagramOver.contractEdgeForward_fromTerm_untouched
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (old : {v : Fin δ.diagram.presentation.graph.vertexCount //
      v ≠ δ.diagram.presentation.graph.source e₀ ∧
      v ≠ δ.diagram.presentation.graph.target e₀})
    (t : Term σ) :
    ScopedTerm.substAcross (δ.contractEdgeForward e₀ u)
        (ScopedTerm.fromTerm old.val t) =
      ScopedTerm.fromTerm
        ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inl old)) t := by
  induction t with
  | var x =>
      change δ.contractEdgeForward e₀ u old.val x = _
      unfold DiagramOver.contractEdgeForward
      rw [dite_eq_right (fun h => h.elim old.property.1 old.property.2)]
      rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.substAcross
          (δ.contractEdgeForward e₀ u) (ScopedTerm.fromTerm old.val (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm _ (args i))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- The forward map solves the selected equation, since the unifier does. -/
theorem DiagramOver.contractEdgeForward_solves_selected
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    ScopedTerm.substAcross (δ.contractEdgeForward e₀ u)
        (δ.underlyingEquation e₀).lhs =
      ScopedTerm.substAcross (δ.contractEdgeForward e₀ u)
        (δ.underlyingEquation e₀).rhs := by
  change ScopedTerm.substAcross (δ.contractEdgeForward e₀ u)
      (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e₀) _) =
    ScopedTerm.substAcross (δ.contractEdgeForward e₀ u)
      (ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e₀) _)
  rw [δ.contractEdgeForward_fromTerm_fused e₀ u _ (Or.inl rfl),
    δ.contractEdgeForward_fromTerm_fused e₀ u _ (Or.inr rfl)]
  exact congrArg (fun t => ScopedTerm.fromTerm _
    (t.toSource (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))) u.solves

/-! ## The back map -/

/-- The new variables in the old diagram's scope: a fused-vertex name is
decoded, and an untouched variable takes the selected unifier's image. -/
noncomputable def DiagramOver.contractEdgeBack
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  fun w x =>
    match (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.forward w with
    | .inr _ =>
        .var (ScopeCode.forFinDecode _ (δ.diagram.presentation.graph.source e₀).pos x).1
          (ScopeCode.forFinDecode _ (δ.diagram.presentation.graph.source e₀).pos x).2
    | .inl old => u.substitution old.val x

/-- **The back map after the forward map is the selected unifier.** -/
theorem DiagramOver.contractEdgeBack_forward
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (v : Fin δ.diagram.presentation.graph.vertexCount) (x : Nat) :
    ScopedTerm.substAcross (δ.contractEdgeBack e₀ u)
        (δ.contractEdgeForward e₀ u v x) =
      u.substitution v x := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  by_cases hv : v = δ.diagram.presentation.graph.source e₀ ∨
      v = δ.diagram.presentation.graph.target e₀
  · have hF := δ.contractEdgeForward_fromTerm_fused e₀ u v hv (.var x)
    change δ.contractEdgeForward e₀ u v x = ScopedTerm.fromTerm _
      ((u.substitution v x).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) at hF
    rw [hF, ScopedTerm.substAcross_fromTerm_toSource]
    conv => rhs; rw [← ScopedTerm.substAcross_var (u.substitution v x)]
    congr 1
    funext v' y
    unfold DiagramOver.contractEdgeBack
    rw [indices.vertex.rightInv]
    simp only [ScopeCode.forFinDecode_encode]
  · let old : {v : Fin δ.diagram.presentation.graph.vertexCount //
        v ≠ δ.diagram.presentation.graph.source e₀ ∧
        v ≠ δ.diagram.presentation.graph.target e₀} :=
      ⟨v, fun h => hv (Or.inl h), fun h => hv (Or.inr h)⟩
    have hF := δ.contractEdgeForward_fromTerm_untouched e₀ u old (.var x)
    change δ.contractEdgeForward e₀ u v x = _ at hF
    rw [hF]
    change δ.contractEdgeBack e₀ u (indices.vertex.backward (.inl old)) x = _
    unfold DiagramOver.contractEdgeBack
    rw [indices.vertex.rightInv]

/-! ## Rays after the step -/

/-- **Free rays.** The forward map carries each old free ray to the new free
ray at its port (`contractEdgeFreePortBijection`). -/
theorem DiagramOver.contractEdgeForward_freeRayTerm
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    ScopedTerm.substAcross (δ.contractEdgeForward e₀ u) (δ.freeRayTerm p) =
      (δ.contractEdge hi ho hc e₀ u).freeRayTerm
        ((δ.contractEdgeFreePortBijection hi ho hc e₀ u).forward p) := by
  classical
  let g := δ.diagram.presentation.graph
  let indices := g.canonicalContractionFinIndex e₀
  let q := (δ.contractEdgeFreePortBijection hi ho hc e₀ u).forward p
  have hqdecode : δ.canonicalPortDecode e₀ indices q.val = some p.val :=
    Classical.choose_spec (δ.contractEdge_original_free_rays_survive hi ho hc e₀ u p)
  let raw := Classical.choose (δ.rawRayAtAvailablePort p.val p.property.1)
  have hp : δ.freeRayTerm p = ScopedTerm.fromTerm p.val.vertex raw.value := rfl
  by_cases hv : p.val.vertex = g.source e₀ ∨ p.val.vertex = g.target e₀
  · obtain ⟨j, hdecode, -⟩ := δ.fusedFreeRay_selectedPrincipal e₀ u p hv
    have hvertex : q.val.vertex = indices.vertex.backward (.inr ()) :=
      congrArg RayPort.vertex (δ.canonicalPortDecode_injective_on_some
        e₀ indices q.val _ p.val hqdecode hdecode)
    have hnew := δ.contractEdge_fusedForward_freeRayTerm hi ho hc e₀ u p hv
    dsimp only at hnew
    rw [hnew, hp, δ.contractEdgeForward_fromTerm_fused e₀ u _ hv]
    change _ = ScopedTerm.fromTerm q.val.vertex _
    rw [hvertex]
    rfl
  · let old : {v : Fin g.vertexCount // v ≠ g.source e₀ ∧ v ≠ g.target e₀} :=
      ⟨p.val.vertex, fun h => hv (Or.inl h), fun h => hv (Or.inr h)⟩
    have hvertex : q.val.vertex = indices.vertex.backward (.inl old) :=
      congrArg RayPort.vertex (δ.canonicalPortDecode_injective_on_some
        e₀ indices q.val _ p.val hqdecode
        (δ.canonicalPortDecode_untouched e₀ indices old p.val.position))
    have hnew := δ.contractEdge_untouchedForward_freeRayTerm hi ho hc e₀ u p old.property
    dsimp only at hnew
    rw [hnew, hp, δ.contractEdgeForward_fromTerm_untouched e₀ u old]
    change _ = ScopedTerm.fromTerm q.val.vertex _
    rw [hvertex]
    rfl

/-- One side of a surviving edge: the forward map carries the old side of its
equation to the new side. At a fused end, the new ray is the substituted old
ray (`contractEdgeRay_instance`). At an untouched end, it is the old ray: it
sits at the old ray's position in the old template (`contractEdgeRay_port`,
`retainedTemplateEdgeSideRay`). -/
private theorem DiagramOver.contractEdgeForward_edgeSide
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount)
    (side : Bool) :
    ScopedTerm.substAcross (δ.contractEdgeForward e₀ u)
        (if side then
          (δ.underlyingEquation
            ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edge.forward e).val).rhs
        else
          (δ.underlyingEquation
            ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edge.forward e).val).lhs) =
      if side then ((δ.contractEdge hi ho hc e₀ u).underlyingEquation e).rhs
      else ((δ.contractEdge hi ho hc e₀ u).underlyingEquation e).lhs := by
  classical
  let g := δ.diagram.presentation.graph
  let indices := g.canonicalContractionFinIndex e₀
  let oldEdge := (indices.edge.forward e).val
  let port := δ.portAtEdgeSide oldEdge side
  let r := δ.contractEdgeRay hi e₀ indices u.substitution e side
  let oldRay := δ.oldEdgeSideIndexedRay oldEdge side
  let w := if side then indices.toFiniteMultigraph.target e
    else indices.toFiniteMultigraph.source e
  have hold : (if side then (δ.underlyingEquation oldEdge).rhs
      else (δ.underlyingEquation oldEdge).lhs) =
      ScopedTerm.fromTerm port.vertex (Term.underlying oldRay.value) := by
    cases side <;> rfl
  have hnew : (if side then ((δ.contractEdge hi ho hc e₀ u).underlyingEquation e).rhs
      else ((δ.contractEdge hi ho hc e₀ u).underlyingEquation e).lhs) =
      ScopedTerm.fromTerm w (Term.underlying r.value) := by
    cases side <;> rfl
  have hw : w = indices.vertex.backward (g.contractVertex e₀ port.vertex) := by
    cases side <;> rfl
  change ScopedTerm.substAcross (δ.contractEdgeForward e₀ u)
      (if side then (δ.underlyingEquation oldEdge).rhs
        else (δ.underlyingEquation oldEdge).lhs) = _
  rw [hold, hnew]
  by_cases hv : port.vertex = g.source e₀ ∨ port.vertex = g.target e₀
  · -- A fused end: the new ray is the substituted old ray.
    have hroot : w = indices.vertex.backward (.inr ()) := by
      rw [hw]
      rcases hv with hs | ht
      · rw [hs, g.contractVertex_source]
      · rw [ht, g.contractVertex_target]
    have hinst := δ.contractEdgeRay_instance hi e₀ indices u.substitution e side
    change Term.subst (δ.contractionVertexInstance e₀ u.substitution
        (indices.vertex.forward w)) r.value =
      δ.substitutedEdgeSide u.substitution oldEdge side at hinst
    rw [hroot, indices.vertex.rightInv, DiagramOver.contractionVertexInstance_fused,
      Term.subst_var] at hinst
    have hsub : (if side then ((δ.underlyingEquation oldEdge).substitute u.substitution).rhs
        else ((δ.underlyingEquation oldEdge).substitute u.substitution).lhs) =
        ScopedTerm.subst u.substitution
          (ScopedTerm.fromTerm port.vertex (Term.underlying oldRay.value)) := by
      cases side <;> rfl
    rw [δ.contractEdgeForward_fromTerm_fused e₀ u _ hv, hroot, hinst,
      δ.substitutedEdgeSide_underlying e₀ u oldEdge side, hsub]
    rfl
  · -- An untouched end: the new ray is the old ray.
    let old : {v : Fin g.vertexCount // v ≠ g.source e₀ ∧ v ≠ g.target e₀} :=
      ⟨port.vertex, fun h => hv (Or.inl h), fun h => hv (Or.inr h)⟩
    have hold' : w = indices.vertex.backward (.inl old) := by
      rw [hw]
      exact congrArg indices.vertex.backward (g.contractVertex_untouched e₀ old)
    have hdecode := δ.contractEdgeRay_port hi e₀ indices u.substitution e side
    change δ.canonicalPortDecode e₀ indices ⟨w, r.index.val⟩ = some port at hdecode
    rw [hold', δ.canonicalPortDecode_untouched e₀ indices old r.index.val] at hdecode
    have hposition : r.index.val = port.position :=
      congrArg RayPort.position (Option.some.inj hdecode)
    have hlabel : δ.shiftedContractionVertexLabel e₀ (indices.vertex.forward w) =
        δ.diagram.presentation.map.vertex port.vertex + 1 := by
      rw [hold', indices.vertex.rightInv]
      rfl
    let rawOld := δ.retainedTemplateEdgeSideRay (δ.fusedRawStar e₀ u.substitution)
      oldEdge side
    let atLabel : IndexedRay (δ.withFusedStar (δ.fusedRawStar e₀ u.substitution))
        (δ.shiftedContractionVertexLabel e₀ (indices.vertex.forward w)) :=
      hlabel.symm ▸ rawOld
    have hvalue : r.value = oldRay.value :=
      calc r.value = atLabel.value :=
            IndexedRay.value_eq_of_position r atLabel (by
              rw [IndexedRay.transportSource_position hlabel.symm rawOld,
                δ.retainedTemplateEdgeSideRay_position]
              exact hposition)
        _ = rawOld.value := IndexedRay.transportSource_value hlabel.symm rawOld
    rw [δ.contractEdgeForward_fromTerm_untouched e₀ u old, hold', hvalue]
    rfl

/-- **Linked rays.** On each surviving edge, the forward map carries the old
equation to the new one, side by side. -/
theorem DiagramOver.contractEdgeForward_underlyingEquation
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount) :
    ScopedTerm.substAcross (δ.contractEdgeForward e₀ u)
        (δ.underlyingEquation
          ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edge.forward e).val).lhs =
      ((δ.contractEdge hi ho hc e₀ u).underlyingEquation e).lhs ∧
    ScopedTerm.substAcross (δ.contractEdgeForward e₀ u)
        (δ.underlyingEquation
          ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edge.forward e).val).rhs =
      ((δ.contractEdge hi ho hc e₀ u).underlyingEquation e).rhs :=
  ⟨δ.contractEdgeForward_edgeSide hi ho hc e₀ u e false,
    δ.contractEdgeForward_edgeSide hi ho hc e₀ u e true⟩

end TranscendentalSyntax.SourceStellar
