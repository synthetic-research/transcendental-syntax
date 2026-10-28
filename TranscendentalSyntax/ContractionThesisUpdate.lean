import TranscendentalSyntax.ContractionIteration
import TranscendentalSyntax.ContractionFreePorts

/-!
# The thesis's constellation update after a contraction step

Thesis §49.33 (v2, PDF p. 242) updates the constellation differently from
ES2022 Def 2.22:
- for a non-loop it deletes the templates `i` and `i′` of the two endpoints
  (`IΦ′ := IΦ − {i, i′}`) and puts the fused star at a fresh index `iw`;
- for a self-loop it rewrites the endpoint's template `i` in place.

In both cases every other vertex keeps its label. `contractEdge` instead
keeps every template, in ES2022's nondeleting Φ+φ.

**On the contracted diagram**, the two agree exactly when no untouched
occurrence uses a contracted template (`ContractedTemplatesUnshared`). Then
the thesis's constellation has the step's star at each label of the diagram,
and relabelling the step's diagram by the thesis's labels gives a diagram over
the thesis's constellation, with the same graph, rays and links
(`thesisContractEdge`). The step's correctness, ray-injectivity, objective
fragment and free-port bijection therefore hold for the thesis's update too.
The whole constellations still differ: the thesis deletes templates that
Φ+φ keeps. So no equivalence of constellations, of their dependency graphs, or
of other diagrams over them is claimed.

The agreement is up to the numbering of the merged vertex's rays. The thesis
keeps each surviving ray at its original index: a self-loop's star is indexed
by the positions other than the two consumed ones, and a merged star by the
tagged union of both stars' survivors (§49.30). The step's star numbers the
same rays `0, …, n − 1` (`loopCanonicalRawStar_eq_thesisLoopStar`,
`nonloopCanonicalRawStar_eq_thesisNonloopStar`).

`ContractedTemplatesUnshared` is a premise of each step, and it need not hold
at all. On a path of three occurrences of one template it fails for every
edge, so the printed update cannot take even a first step there
(`Calibration.ThesisUpdateRepeatedPath`). So the agreement does not make the
thesis's update iterable.

Without the condition, the thesis's update is not an update of the diagram,
because §49.18 allows repeated occurrences of a template:
- for a non-loop, it deletes the star of another occurrence
  (`thesisContraction_strands`);
- for a self-loop, it gives that occurrence the fused star
  (`thesisContraction_rewrites`), which for the step's star differs from its
  own (`thesisContraction_rewrites_changes`).

The thesis's own choices are kept. The index `iw` of a non-loop's fused star
is a parameter, rather than the shift by one that `withFusedStar` uses, and it
must be fresh only for a non-loop (`source e₀ ≠ target e₀ → δ.raw iw = none`),
as in §49.33. A self-loop's update keeps the index set, so `thesisContractEdge`
applies at a self-loop even when every index holds a star.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The constellation printed in thesis §49.33 after contracting `e₀` with
the fused star `fused`. For a non-loop, the templates of both endpoints are
deleted and `fused` is put at `iw`; for a self-loop, the endpoint's template
is replaced by `fused`, and `iw` is not used. For a non-loop the thesis takes
`iw` fresh (`δ.raw iw = none`). -/
def DiagramOver.thesisContractionConstellation
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (fused : RawStar σ) (iw : Nat) : RawConstellation σ :=
  fun k =>
    if δ.diagram.presentation.graph.source e₀ =
        δ.diagram.presentation.graph.target e₀ then
      if k = δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e₀) then some fused
      else δ.raw k
    else if k = iw then some fused
    else if k = δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e₀) ∨
        k = δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e₀) then none
    else δ.raw k

/-- The thesis's labels after the step (§49.33). The merged vertex gets `iw`
for a non-loop and keeps its template for a self-loop; every other vertex
keeps its label. -/
def DiagramOver.thesisContractionVertexLabel
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) (iw : Nat) :
    δ.diagram.presentation.graph.ContractedVertices e₀ → Nat
  | .inr _ =>
      if δ.diagram.presentation.graph.source e₀ =
          δ.diagram.presentation.graph.target e₀ then
        δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e₀)
      else iw
  | .inl v => δ.diagram.presentation.map.vertex v.val

/-- The star that thesis §49.33 puts in place of a self-loop's template, written
out from its formula `ϕ[j″] = θΦ[δ(v)][j″]`. It keeps each surviving ray at its
original index: it is indexed by the positions of the star other than the two
consumed ones. At each, the template's ray has its variables renamed by the
occurrence (the thesis's `αv`), then `θ` is applied.

This is `loopFusedRay` by definition. So `loopCanonicalRawStar_eq_thesisLoopStar`
is the positional renumbering, and the agreement of the step's star with the
printed formula is that definition, not an independent proof. -/
noncomputable def DiagramOver.thesisLoopStar
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    δ.LoopFusedPositions e₀ hloop → Term σ :=
  fun k => (ScopedTerm.subst θ
    (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e₀)
      ((δ.diagram.presentation.map.edge e₀).left.star k.val))).toSource
    (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)

/-- The step's self-loop star is the thesis's in-place star, renumbered: its ray
at `loopFusionIndex.backward k` is the thesis's ray at original index `k`.
`loopFusionIndex` is a bijection from `Fin (n − 2)` onto the surviving
original positions. -/
theorem DiagramOver.loopCanonicalRawStar_eq_thesisLoopStar
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (k : δ.LoopFusedPositions e₀ hloop) :
    (δ.loopCanonicalRawStar e₀ hloop θ).2 ((δ.loopFusionIndex e₀ hloop).backward k) =
      δ.thesisLoopStar e₀ hloop θ k :=
  δ.loopCanonicalRawStar_ray e₀ hloop θ k

/-- The star that thesis §49.33 puts at `iw` for a non-loop, `αv Φ[i] ▽ αv′ Φ[i′]`,
written out from §49.30's `θϕ′₁ ⊎ θϕ′₂`. It is indexed by the tagged union of
both stars' surviving positions. At each, the ray of `Φ[i]` or `Φ[i′]` has its
variables renamed by its occurrence (`αv` or `αv′`), then `θ` is applied.

This is `fusedStarRay` by definition, so
`nonloopCanonicalRawStar_eq_thesisNonloopStar` is the positional renumbering. -/
noncomputable def DiagramOver.thesisNonloopStar
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    δ.FusedStarPositions e₀ → Term σ :=
  fun k => (match k with
    | .inl a => ScopedTerm.subst θ
        (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e₀)
          ((δ.diagram.presentation.map.edge e₀).left.star a.val))
    | .inr b => ScopedTerm.subst θ
        (ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e₀)
          ((δ.diagram.presentation.map.edge e₀).right.star b.val))).toSource
    (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)

/-- The step's merged star is the thesis's, renumbered by `nonloopFusionIndex`. -/
theorem DiagramOver.nonloopCanonicalRawStar_eq_thesisNonloopStar
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (k : δ.FusedStarPositions e₀) :
    (δ.nonloopCanonicalRawStar e₀ θ).2 ((δ.nonloopFusionIndex e₀).backward k) =
      δ.thesisNonloopStar e₀ θ k := by
  rw [δ.nonloopCanonicalRawStar_ray e₀ θ k]
  cases k <;> rfl

/-- No untouched occurrence uses the template of a contracted vertex. Thesis
§49.33's update is an update of the diagram exactly under this condition. -/
def DiagramOver.ContractedTemplatesUnshared
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) : Prop :=
  ∀ v : Fin δ.diagram.presentation.graph.vertexCount,
    v ≠ δ.diagram.presentation.graph.source e₀ →
    v ≠ δ.diagram.presentation.graph.target e₀ →
    δ.diagram.presentation.map.vertex v ≠
        δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e₀) ∧
      δ.diagram.presentation.map.vertex v ≠
        δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.target e₀)

/-- A label of the diagram is never the fresh index. -/
theorem DiagramOver.vertex_ne_of_fresh
    (δ : DiagramOver Ψ A) {iw : Nat} (hfresh : δ.raw iw = none)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    δ.diagram.presentation.map.vertex v ≠ iw := by
  intro h
  have hv := δ.diagram.presentation.map.vertexDefined v
  rw [h] at hv
  simp [Occurs, hfresh] at hv

/-- Under the condition, the thesis's constellation has at each thesis label
the star that Φ+φ has at the step's label. The index `iw` must be fresh only
for a non-loop. -/
theorem DiagramOver.thesisContractionConstellation_agrees
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (fused : RawStar σ) {iw : Nat}
    (hfresh : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀ → δ.raw iw = none)
    (hun : δ.ContractedTemplatesUnshared e₀)
    (w : δ.diagram.presentation.graph.ContractedVertices e₀) :
    δ.thesisContractionConstellation e₀ fused iw
        (δ.thesisContractionVertexLabel e₀ iw w) =
      δ.withFusedStar fused (δ.shiftedContractionVertexLabel e₀ w) := by
  cases w with
  | inr _ =>
      by_cases hloop : δ.diagram.presentation.graph.source e₀ =
          δ.diagram.presentation.graph.target e₀
      · simp [DiagramOver.thesisContractionConstellation,
          DiagramOver.thesisContractionVertexLabel, hloop,
          DiagramOver.withFusedStar, DiagramOver.shiftedContractionVertexLabel]
      · simp [DiagramOver.thesisContractionConstellation,
          DiagramOver.thesisContractionVertexLabel, hloop,
          DiagramOver.withFusedStar, DiagramOver.shiftedContractionVertexLabel]
  | inl v =>
      obtain ⟨old, hs, ht⟩ := v
      obtain ⟨hi, hi'⟩ := hun old hs ht
      by_cases hloop : δ.diagram.presentation.graph.source e₀ =
          δ.diagram.presentation.graph.target e₀
      · simp [DiagramOver.thesisContractionConstellation,
          DiagramOver.thesisContractionVertexLabel, hloop, hi',
          DiagramOver.withFusedStar, DiagramOver.shiftedContractionVertexLabel]
      · have hw := δ.vertex_ne_of_fresh (hfresh hloop) old
        simp [DiagramOver.thesisContractionConstellation,
          DiagramOver.thesisContractionVertexLabel, hloop, hi, hi', hw,
          DiagramOver.withFusedStar, DiagramOver.shiftedContractionVertexLabel]

/-- **Thesis §49.33's step**, as a presented diagram: the step's diagram,
relabelled by the thesis's labels, over the thesis's updated constellation.
It has the same graph, rays and links as `contractEdgePresentedDiagram`. The
merged vertex's rays keep the step's numbering, a renumbering of the thesis's
original indices (`loopCanonicalRawStar_eq_thesisLoopStar`). -/
noncomputable def DiagramOver.thesisContractEdgePresentedDiagram
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    {iw : Nat}
    (hfresh : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀ → δ.raw iw = none)
    (hun : δ.ContractedTemplatesUnshared e₀) :
    PresentedDiagram
      (δ.thesisContractionConstellation e₀
        (δ.fusedRawStar e₀ u.substitution) iw) A :=
  (δ.contractEdgePresentedDiagram hi ho hc e₀ u).relabelByRawStars
    (fun w => δ.thesisContractionVertexLabel e₀ iw
      ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.forward w))
    (fun _ => δ.thesisContractionConstellation_agrees e₀ _ hfresh hun _)

/-- **Thesis §49.33's step**, over the α-quotient of the thesis's updated
constellation. -/
noncomputable def DiagramOver.thesisContractEdge
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    {iw : Nat}
    (hfresh : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀ → δ.raw iw = none)
    (hun : δ.ContractedTemplatesUnshared e₀) :
    DiagramOver
      (quotientOfRaw (δ.thesisContractionConstellation e₀
        (δ.fusedRawStar e₀ u.substitution) iw)) A :=
  presentedDiagramOver
    (δ.thesisContractEdgePresentedDiagram hi ho hc e₀ u hfresh hun)

/-- The thesis's step is correct (ES2022 Def 2.23), because its equations are
the step's. -/
theorem DiagramOver.thesisContractEdge_correct2022
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    {iw : Nat}
    (hfresh : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀ → δ.raw iw = none)
    (hun : δ.ContractedTemplatesUnshared e₀) :
    (δ.thesisContractEdge hi ho hc e₀ u hfresh hun).correct2022 :=
  δ.contractEdge_correct2022 hi ho hc e₀ u

/-- The thesis's step is ray-injective, because its ports are the step's. -/
theorem DiagramOver.thesisContractEdge_rayInjective
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    {iw : Nat}
    (hfresh : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀ → δ.raw iw = none)
    (hun : δ.ContractedTemplatesUnshared e₀) :
    DiagramRayInjective (δ.thesisContractEdge hi ho hc e₀ u hfresh hun) :=
  δ.contractEdge_rayInjective hi ho hc e₀ u

/-- The thesis's step stays in the objective fragment, because its rays are
the step's. -/
theorem DiagramOver.thesisContractEdge_prefixOnly
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    {iw : Nat}
    (hfresh : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀ → δ.raw iw = none)
    (hun : δ.ContractedTemplatesUnshared e₀) :
    (δ.thesisContractEdge hi ho hc e₀ u hfresh hun).ObjectivePrefixOnly :=
  δ.contractEdge_prefixOnly hi ho hc e₀ u

/-- A port is free after the thesis's step exactly when it is free after the
step: the links are the same, and each label names the same star. -/
theorem DiagramOver.thesisContractEdge_freePort_iff
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    {iw : Nat}
    (hfresh : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀ → δ.raw iw = none)
    (hun : δ.ContractedTemplatesUnshared e₀)
    (q : RayPort (δ.contractEdge hi ho hc e₀ u).diagram.presentation.graph) :
    FreePort (δ.contractEdge hi ho hc e₀ u) q ↔
      FreePort (δ.thesisContractEdge hi ho hc e₀ u hfresh hun) q := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let fused := δ.fusedRawStar e₀ u.substitution
  have hstar :
      quotientOfRaw (δ.thesisContractionConstellation e₀ fused iw)
          (δ.thesisContractionVertexLabel e₀ iw (indices.vertex.forward q.vertex)) =
        quotientOfRaw (δ.withFusedStar fused)
          (δ.shiftedContractionVertexLabel e₀ (indices.vertex.forward q.vertex)) := by
    change Option.map alphaClassOfRaw _ = Option.map alphaClassOfRaw _
    rw [δ.thesisContractionConstellation_agrees e₀ fused hfresh hun]
  constructor
  · rintro ⟨⟨s, hs, hlt⟩, hfree⟩
    exact ⟨⟨s, hstar.trans hs, hlt⟩, hfree⟩
  · rintro ⟨⟨s, hs, hlt⟩, hfree⟩
    exact ⟨⟨s, hstar.symm.trans hs, hlt⟩, hfree⟩

/-- The free ports of the old diagram correspond exactly to those of the
thesis's step, as they do for the step (`contractEdgeFreePortBijection`). -/
noncomputable def DiagramOver.thesisContractEdgeFreePortBijection
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    {iw : Nat}
    (hfresh : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀ → δ.raw iw = none)
    (hun : δ.ContractedTemplatesUnshared e₀) :
    IndexBijection
      {p : RayPort δ.diagram.presentation.graph // FreePort δ p}
      {q : RayPort
         (δ.thesisContractEdge hi ho hc e₀ u hfresh hun).diagram.presentation.graph //
       FreePort (δ.thesisContractEdge hi ho hc e₀ u hfresh hun) q} :=
  (δ.contractEdgeFreePortBijection hi ho hc e₀ u).trans
    ((IndexBijection.identity _).subtypeIff _ _
      (δ.thesisContractEdge_freePort_iff hi ho hc e₀ u hfresh hun))

/-- The thesis's step leaves a diagram ready for another `contractEdge` step.
This is not iterability of the thesis's own update: its premise
`ContractedTemplatesUnshared` must hold afresh at each step, and on a path of
three occurrences of one template no edge satisfies it
(`Calibration.ThesisUpdateRepeatedPath`). -/
theorem DiagramOver.ContractionReady.thesisContractEdge
    {δ : DiagramOver Ψ A}
    (h : δ.ContractionReady)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    {iw : Nat}
    (hfresh : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀ → δ.raw iw = none)
    (hun : δ.ContractedTemplatesUnshared e₀) :
    (δ.thesisContractEdge h.rayInjective h.prefixOnly h.correct e₀ u
      hfresh hun).ContractionReady :=
  { correct := δ.thesisContractEdge_correct2022 _ _ _ e₀ u hfresh hun
    rayInjective := δ.thesisContractEdge_rayInjective _ _ _ e₀ u hfresh hun
    prefixOnly := δ.thesisContractEdge_prefixOnly _ _ _ e₀ u hfresh hun }

/-- **Without the condition, a non-loop's update strands an occurrence.** If
an untouched occurrence shares a contracted template, the thesis's label for
it names no star of the updated constellation. -/
theorem DiagramOver.thesisContraction_strands
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (fused : RawStar σ) {iw : Nat} (hfresh : δ.raw iw = none)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (hvs : v ≠ δ.diagram.presentation.graph.source e₀)
    (hvt : v ≠ δ.diagram.presentation.graph.target e₀)
    (hshared : δ.diagram.presentation.map.vertex v =
        δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e₀) ∨
      δ.diagram.presentation.map.vertex v =
        δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.target e₀)) :
    ¬ Occurs (δ.thesisContractionConstellation e₀ fused iw)
      (δ.thesisContractionVertexLabel e₀ iw (.inl ⟨v, hvs, hvt⟩)) := by
  have hw := δ.vertex_ne_of_fresh hfresh v
  simp [Occurs, DiagramOver.thesisContractionConstellation,
    DiagramOver.thesisContractionVertexLabel, hne, hw, hshared]

/-- **Without the condition, a self-loop's update reassigns an occurrence.** If
an untouched occurrence shares the contracted template, the thesis's update
gives it the fused star. This holds for any `fused`; for the step's star the
result differs from the occurrence's own star
(`thesisContraction_rewrites_changes`). -/
theorem DiagramOver.thesisContraction_rewrites
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (fused : RawStar σ) (iw : Nat)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (hvs : v ≠ δ.diagram.presentation.graph.source e₀)
    (hvt : v ≠ δ.diagram.presentation.graph.target e₀)
    (hshared : δ.diagram.presentation.map.vertex v =
      δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e₀)) :
    δ.thesisContractionConstellation e₀ fused iw
        (δ.thesisContractionVertexLabel e₀ iw (.inl ⟨v, hvs, hvt⟩)) = some fused := by
  simp [DiagramOver.thesisContractionConstellation,
    DiagramOver.thesisContractionVertexLabel, hloop, hshared]

/-- **The self-loop rewrite changes a shared occurrence's star.** With the step's
fused star, the occurrence's new star has two rays fewer than its own, since a
self-loop consumes two distinct rays. -/
theorem DiagramOver.thesisContraction_rewrites_changes
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (iw : Nat)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (hvs : v ≠ δ.diagram.presentation.graph.source e₀)
    (hvt : v ≠ δ.diagram.presentation.graph.target e₀)
    (hshared : δ.diagram.presentation.map.vertex v =
      δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.source e₀)) :
    δ.thesisContractionConstellation e₀ (δ.fusedRawStar e₀ θ) iw
        (δ.thesisContractionVertexLabel e₀ iw (.inl ⟨v, hvs, hvt⟩)) ≠
      δ.raw (δ.diagram.presentation.map.vertex v) := by
  rw [δ.thesisContraction_rewrites e₀ _ iw hloop v hvs hvt hshared, hshared]
  let edge := δ.diagram.presentation.map.edge e₀
  have hfound : δ.raw (δ.diagram.presentation.map.vertex
      (δ.diagram.presentation.graph.source e₀)) = some ⟨edge.left.count, edge.left.star⟩ := by
    rw [← δ.diagram.presentation.map.preservesSource e₀]
    exact edge.left.found
  have hstar : δ.fusedRawStar e₀ θ = δ.loopCanonicalRawStar e₀ hloop θ :=
    dite_eq_left hloop
  rw [hfound, hstar]
  intro h
  have hcount := congrArg Sigma.fst (Option.some.inj h)
  change edge.left.count - 1 - 1 = edge.left.count at hcount
  have hdistinct := δ.loopSelectedPositionsDistinct e₀ hloop
  have hj := edge.left.index.isLt
  have hk := (δ.loopRightPosition e₀ hloop).isLt
  have hne : edge.left.index.val ≠ (δ.loopRightPosition e₀ hloop).val :=
    fun hv => hdistinct (Fin.ext hv)
  omega

end TranscendentalSyntax.SourceStellar
