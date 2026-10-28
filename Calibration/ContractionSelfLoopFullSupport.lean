import TranscendentalSyntax.ContractionActualisation

/-!
# Thesis §49.33's update at a self-loop, where no index is fresh

Source: Eng, *An exegesis of transcendental syntax*, HAL `tel-04179276v2`,
§49.33 (PDF p. 242). A calibration of `thesisContractEdge`
(`ContractionThesisUpdate`), asked for in the review of #270.

Thesis §49.33 takes a fresh index `iw ∉ IΦ` for the fused star only when the
contracted edge joins two different vertices. At a self-loop it keeps the index
set (`IΦ′ := IΦ`) and rewrites the endpoint's star in place. So
`thesisContractEdge` asks for `source e₀ ≠ target e₀ → δ.raw iw = none`, which
holds for every `iw` at a self-loop.

**Source scope.** This calibrates the library's reconstruction of §49.33's
self-loop branch, on diagrams whose two edge ends are separate incidences, so
that a self-loop can link two distinct rays of one star
(`DiagramOver.rayInjective_iff_incidencePortInjective`, `DiagramAdmissibility`).
It does not show that the thesis's printed diagrams admit such a loop. §49.16
(PDF p. 237) gives each incident edge one ray, `δ_v : Neigh(v) → IdRays(δ(v))`,
and asks `δ_v(e) ≠ δ_v′(e)` for the ends `v, v′` of `e`, which a self-loop
cannot meet as printed; that remains a separate source-fidelity question
(`docs/thesis-2023-fusion-audit.md`, issue (3)). Nor is this ES2022's step,
which fuses into the nondeleting Φ+φ and keeps every template (Def 2.22). Nor
does it show that the thesis's update applies to every diagram: it needs
`ContractedTemplatesUnshared`, which fails at every edge of a path of three
occurrences of one template (`ThesisUpdateRepeatedPath`).

**Fixture.** The constellation has the star `[+a(X), −a(X)]`, where `a` is a
colour, at every index (`full_support`), so no index is fresh
(`no_fresh_index`). The diagram has one occurrence of it, at index 0, and one
edge: a self-loop linking the star's two rays.
- The diagram is correct and ray-injective, and its link is objective
  (`inDomain`). Its equation is `a(X) = a(X)`, whose principal unifier is the
  identity (`unifier`). No other occurrence shares its template, since there is
  none (`unshared`).
- **The step applies with every index** (`thesisStep`), since the freshness
  premise holds at a self-loop whatever `iw` is (`fresh_of_loop`).
- **The update keeps the index set** (`thesisStep_constellation`). Index 0 holds
  the fused star, which is empty because the self-loop consumes both rays
  (`fusedStar_empty`). Every other index keeps `[+a(X), −a(X)]`, so every index
  still holds a star.
- **The result** has one vertex and no edge (`thesisStep_vertexCount`,
  `thesisStep_edgeCount`), so contraction stops there. It is still in
  `ContractionDomain`: correct and ray-injective, with no link left
  (`thesisStep_inDomain`). `selfLoop_step_without_fresh_index` collects the missing
  fresh index, the kept index set and the two counts.
- **Thesis §49.37's transfer applies** to the step
  (`thesisStep_actualisation`). The diagram and the result have no free ray
  (`closed`, `thesisStep_closed`), since the star's only rays are the linked
  ones, so both outputs are empty. This checks that the theorem applies, not
  what it computes.

Scope: the library's step on ray-injective, correct diagrams with objective
links (`ContractionDomain`), with the principal unifier supplied, so no
`hMGU` is used. Not shown: a step at a non-loop on a constellation with full
support. There the thesis needs a fresh index, and so does `thesisContractEdge`.
`ContractionRun` takes a non-loop step with a fresh index.
-/

namespace TranscendentalSyntax.SourceStellar.ContractionSelfLoopFullSupport

private def σ : Signature where
  arity := fun f => if f = 0 then 1 else 0
  colourable := fun f => f = 0

private def C : Bool → Nat → Prop := fun _ _ => True

private def posA : Term σ :=
  .app (.colour true 0 rfl) (fun _ => .var 0)

private def negA : Term σ :=
  .app (.colour false 0 rfl) (fun _ => .var 0)

/-- The star `[+a(X), −a(X)]`. -/
private def star : Star σ 2 :=
  fun j => if j.val = 0 then posA else negA

/-- The constellation: `[+a(X), −a(X)]` at every index. -/
private def Φ : RawConstellation σ :=
  fun _ => some ⟨2, star⟩

private def pos : IndexedRay Φ 0 where
  count := 2
  star := star
  found := rfl
  index := 0

private def neg : IndexedRay Φ 0 where
  count := 2
  star := star
  found := rfl
  index := 1

private theorem dualPosNeg : Dual C posA negA :=
  ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 0), rfl⟩

private def link : DependencyEdge Φ C where
  source := 0
  target := 0
  left := pos
  right := neg
  dual := dualPosNeg

/-- One vertex, with a self-loop. -/
private def graph : FiniteMultigraph where
  vertexCount := 1
  edgeCount := 1
  source := fun _ => 0
  target := fun _ => 0

private theorem vertex_eq_zero (v : Fin 1) : v = 0 :=
  Fin.ext (Nat.lt_one_iff.mp v.isLt)

private theorem connected : graph.Connected := by
  constructor
  · decide
  · intro u v
    rw [vertex_eq_zero u, vertex_eq_zero v]
    exact .refl _

private def graphMap : GraphHomomorphism Φ C graph where
  vertex := fun _ => 0
  vertexDefined := fun _ => rfl
  edge := fun _ => link
  preservesSource := fun _ => rfl
  preservesTarget := fun _ => rfl

private def presentation : DiagramPresentation Φ C :=
  ⟨graph, graphMap⟩

private theorem simple : SimpleRayLinks presentation := by
  unfold SimpleRayLinks
  decide

private def presented : PresentedDiagram Φ C where
  presentation := presentation
  connected := connected
  rayLinksSimple := simple

/-- One occurrence of `[+a(X), −a(X)]`, with a self-loop linking its two rays. -/
def δ : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver presented

/-- The self-loop. -/
abbrev e₀ : Fin δ.diagram.presentation.graph.edgeCount := (0 : Fin 1)

theorem loop : δ.diagram.presentation.graph.source e₀ =
    δ.diagram.presentation.graph.target e₀ := rfl

/-- **Every index holds a star.** -/
theorem full_support : ∀ i, δ.raw i ≠ none :=
  fun _ => Option.some_ne_none _

/-- **So no index is fresh**: no `iw` satisfies `δ.raw iw = none`, which a
non-loop's step needs. -/
theorem no_fresh_index : ¬ ∃ iw, δ.raw iw = none :=
  fun ⟨iw, h⟩ => full_support iw h

/-- **At a self-loop the freshness premise holds for every index.** -/
theorem fresh_of_loop (iw : Nat) :
    δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀ → δ.raw iw = none :=
  fun h => absurd loop h

/-- The two edge ends occupy two different ports. -/
theorem incidence_injective : δ.IncidencePortInjective := by
  intro ⟨e, side⟩ ⟨f, other⟩ h
  have he : e = e₀ := Fin.ext (by have b : e.val < 1 := e.isLt; change e.val = 0; omega)
  have hf : f = e₀ := Fin.ext (by have b : f.val < 1 := f.isLt; change f.val = 0; omega)
  subst he
  subst hf
  cases side <;> cases other
  all_goals first
    | rfl
    | (exfalso; revert h; decide)

/-- The link joins `+a(X)` with `−a(X)`: opposite heads, plain arguments. -/
theorem objectiveLinks : δ.ObjectiveLinks := by
  intro _
  exact ⟨true, 0, rfl, (fun _ => .var 0), (fun _ => .var 0), rfl, rfl,
    (fun _ => .var 0), (fun _ => .var 0), trivial, trivial⟩

/-- The identity solves the equation `a(X) = a(X)`, and every solution factors
through it. -/
def principal : δ.PrincipalProblemSolution where
  substitution := fun v x => .var v x
  solves := fun _ => rfl
  principal := fun η _ => ⟨η, fun _ _ => rfl⟩

/-- The diagram is in `ContractionDomain`: it is correct and ray-injective, and
its link is objective. -/
theorem inDomain : δ.ContractionDomain :=
  { correct := ⟨principal.substitution, principal.solves⟩
    rayInjective := δ.rayInjective_of_incidencePortInjective incidence_injective
    objectiveLinks := objectiveLinks }

/-- The self-loop's principal unifier: the identity. -/
def unifier : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀) where
  substitution := fun v x => .var v x
  solves := rfl
  principal := fun η _ => ⟨η, fun _ _ => rfl⟩

/-- No other occurrence shares the self-loop's template: there is no other
occurrence. -/
theorem unshared : δ.ContractedTemplatesUnshared e₀ :=
  fun v hs => absurd (vertex_eq_zero v) hs

/-- The fused star of the self-loop. -/
noncomputable abbrev fusedStar : RawStar σ :=
  δ.fusedRawStar e₀ unifier.substitution

/-- **The fused star is empty**: the self-loop consumes both rays. -/
theorem fusedStar_empty : fusedStar.1 = 0 := by
  have h : δ.fusedRawStar e₀ unifier.substitution =
      δ.loopCanonicalRawStar e₀ loop unifier.substitution :=
    dite_eq_left loop
  change (δ.fusedRawStar e₀ unifier.substitution).1 = 0
  rw [h]
  rfl

/-- **The thesis's step at the self-loop, with any index `iw`.** -/
noncomputable def thesisStep (iw : Nat) :
    DiagramOver (quotientOfRaw (δ.thesisContractionConstellation e₀ fusedStar iw)) C :=
  δ.thesisContractEdge inDomain.rayInjective inDomain.objectiveLinks inDomain.correct e₀ unifier
    (fresh_of_loop iw) unshared

/-- **The update keeps the index set** (thesis §49.33's `IΦ′ := IΦ`): index 0, the
self-loop's template, holds the fused star, and every other index keeps its star,
whatever `iw` is. -/
theorem thesisStep_constellation (iw k : Nat) :
    δ.thesisContractionConstellation e₀ fusedStar iw k =
      if k = 0 then some fusedStar else some ⟨2, star⟩ := by
  unfold DiagramOver.thesisContractionConstellation
  rw [ite_eq_left loop]
  rfl

/-- The result has one vertex: a self-loop's contraction keeps the vertices. -/
theorem thesisStep_vertexCount (iw : Nat) :
    (thesisStep iw).diagram.presentation.graph.vertexCount = 1 :=
  rfl

/-- The result has no edge. -/
theorem thesisStep_edgeCount (iw : Nat) :
    (thesisStep iw).diagram.presentation.graph.edgeCount = 0 :=
  δ.contractEdge_edgeCount inDomain.rayInjective inDomain.objectiveLinks inDomain.correct e₀ unifier

/-- The result is still in `ContractionDomain`. It has no edge
(`thesisStep_edgeCount`), so no further step applies. -/
theorem thesisStep_inDomain (iw : Nat) : (thesisStep iw).ContractionDomain :=
  inDomain.thesisContractEdge e₀ unifier (fresh_of_loop iw) unshared

/-- **The thesis's update takes the self-loop although no index is fresh.** No
index is fresh, and for every `iw` the step applies: every index still holds a
star, and the result has one vertex and no edge. -/
theorem selfLoop_step_without_fresh_index :
    (¬ ∃ iw, δ.raw iw = none) ∧
      ∀ iw : Nat,
        (∀ k, δ.thesisContractionConstellation e₀ fusedStar iw k ≠ none) ∧
          (thesisStep iw).diagram.presentation.graph.vertexCount = 1 ∧
          (thesisStep iw).diagram.presentation.graph.edgeCount = 0 := by
  refine ⟨no_fresh_index, fun iw => ⟨fun k => ?_, thesisStep_vertexCount iw,
    thesisStep_edgeCount iw⟩⟩
  rw [thesisStep_constellation iw k]
  by_cases hk : k = 0 <;> simp [hk]

/-- The diagram has no free ray: the self-loop uses both rays of its star. -/
theorem closed : DiagramClosed δ := by
  rintro ⟨⟨v, j⟩, ⟨s, hs, hj⟩, hfree⟩
  obtain rfl : v = (0 : Fin 1) := vertex_eq_zero v
  cases hs
  change j < 2 at hj
  apply hfree
  refine ⟨e₀, ?_⟩
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Nor has the result, whatever `iw` is: its free ports correspond to the
diagram's (`thesisContractEdgeFreePortBijection`). -/
theorem thesisStep_closed (iw : Nat) : DiagramClosed (thesisStep iw) :=
  fun ⟨q, hq⟩ => closed ⟨_, ((δ.thesisContractEdgeFreePortBijection inDomain.rayInjective
    inDomain.objectiveLinks inDomain.correct e₀ unifier (fresh_of_loop iw) unshared).backward
      ⟨q, hq⟩).property⟩

/-- **Thesis §49.37 for the thesis's update applies at the self-loop**
(`thesisContractEdge_actualisation_instances`): with the identity before the
step and the result's principal solution, which has no equation left, the
outputs are mutual instances along the free-port bijection. Both diagrams are
closed (`closed`, `thesisStep_closed`), so both outputs are empty families. -/
theorem thesisStep_actualisation (iw : Nat) :
    OutputEquivalentAlong
      (δ.thesisContractEdgeFreePortBijection inDomain.rayInjective inDomain.objectiveLinks
        inDomain.correct e₀ unifier (fresh_of_loop iw) unshared)
      principal.actualisation
      (DiagramOver.PrincipalProblemSolution.ofNoEdges (thesisStep iw)
        (thesisStep_edgeCount iw)).actualisation :=
  δ.thesisContractEdge_actualisation_instances _ _ _ e₀ unifier (fresh_of_loop iw)
    unshared principal _

end TranscendentalSyntax.SourceStellar.ContractionSelfLoopFullSupport
