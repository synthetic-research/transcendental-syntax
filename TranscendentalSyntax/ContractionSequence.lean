import TranscendentalSyntax.ContractionActualisation
import TranscendentalSyntax.ContractionStep

/-!
# Contraction down to the actualisation

ES2022 Theorem 2.25 and thesis §49.38: a correct diagram contracts, one step
per edge, to its actualisation.

A **stage** (`ContractionStage`) is a diagram in the contraction domain, over its
own constellation, with a principal solution. Each step lands in Φ+φ, so the
constellation changes from stage to stage. A **move** is a step with a
principal solution of its result, and `Reaches s t i n` says that `n` moves
lead from `s` to `t`, with `i` the composite free-port bijection.

- **Every sequence of moves preserves the actualisation**, along `i`
  (`Reaches.actualisation`), by #139's step theorem at each move.
- **A stage without edges** has one vertex (`vertexCount_eq_one`), and its
  actualisation is its free rays (`actualisation_of_edgeCount_zero`).
- So **every sequence of moves that removes every edge reaches the
  actualisation**, whatever the order of the moves. It has one move per edge,
  and the last stage's free rays are the first stage's actualisation, up to
  equivalence along `i` (`Reaches.actualisation_of_terminal`).
- **Such a sequence exists** when single equations have principal unifiers
  (`exists_terminal`, `contraction_reaches_actualisation`). The bridge proves
  this for every signature
  (`ContractionStage.contraction_reaches_actualisation_certified`).

**Source scope.**
- **Step:** ES2022's nondeleting Φ+φ, on diagrams in the contraction domain
  (ray-injective, with objective links, correct), as in
  `ContractionActualisation`. The thesis's own update is not covered (#135).
- **Count:** one move per edge, so `|Eδ|` moves, as thesis §49.38 counts.
  ES2022 writes `|P(δ)|`. With the equations indexed by edges, as here, that is
  the same number; read as a set of equations it can be smaller.
- **Equality:** equivalence along the composite free-port bijection, so the
  outputs are variants (`OutputEquivalent.variant`). Reified into stars, they
  are equal up to α-equivalence and reindexing, and in `AlphaStar` once their
  free ports are ordered compatibly (`outputVariant_iff_alphaStar`).
- **Evidence:** the principal solutions at each stage are part of the
  sequence. Their existence, and that of the steps' unifiers, needs
  `SingleEquationMGUExists`.

Adapted from #107, which states the theorem through joint observations and
#68's comparison. Here each move uses #139's theorem directly.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A **stage** of contraction: a diagram in the contraction domain, over its own
constellation, with a principal solution. A stage with no edge has no move. -/
structure ContractionStage (σ : Signature) (A : Bool → Nat → Prop) where
  constellation : Constellation σ
  diagram : DiagramOver constellation A
  inDomain : diagram.ContractionDomain
  principal : diagram.PrincipalProblemSolution

namespace ContractionStage

variable {σ : Signature} {A : Bool → Nat → Prop}

/-- The free ports of a stage's diagram. -/
abbrev FreePorts (s : ContractionStage σ A) : Type :=
  {p : RayPort s.diagram.diagram.presentation.graph // FreePort s.diagram p}

/-- The number of edges of a stage's diagram. -/
abbrev edgeCount (s : ContractionStage σ A) : Nat :=
  s.diagram.diagram.presentation.graph.edgeCount

/-- A **move**: a contraction step, with a principal solution of its result. -/
structure Move (s : ContractionStage σ A) where
  step : s.diagram.ContractionStep
  nextPrincipal : step.target.PrincipalProblemSolution

/-- The stage a move leads to. -/
noncomputable def Move.target {s : ContractionStage σ A} (m : s.Move) :
    ContractionStage σ A where
  constellation := _
  diagram := m.step.target
  inDomain := m.step.target_inDomain
  principal := m.nextPrincipal

/-- A move's free-port bijection (`ContractionStep.freePortBijection`). -/
noncomputable def Move.freePortBijection {s : ContractionStage σ A} (m : s.Move) :
    IndexBijection s.FreePorts m.target.FreePorts :=
  m.step.freePortBijection

/-- A move removes one edge. -/
theorem Move.edgeCount_target {s : ContractionStage σ A} (m : s.Move) :
    m.target.edgeCount + 1 = s.edgeCount := by
  have h := m.step.target_edgeCount
  have hpos := m.step.edge.pos
  change m.step.target.diagram.presentation.graph.edgeCount + 1 =
    s.diagram.diagram.presentation.graph.edgeCount
  omega

/-- **A move preserves the actualisation**, along its free-port bijection
(`DiagramOver.contractEdge_actualisation_instances`). -/
theorem Move.actualisation {s : ContractionStage σ A} (m : s.Move) :
    OutputEquivalentAlong m.freePortBijection s.principal.actualisation
      m.target.principal.actualisation :=
  s.diagram.contractEdge_actualisation_instances m.step.inDomain.rayInjective
    m.step.inDomain.objectiveLinks m.step.inDomain.correct m.step.edge m.step.unifier
    s.principal m.nextPrincipal

/-- **`n` moves lead from `s` to `t`**, with `i` the composite free-port
bijection. -/
inductive Reaches :
    (s t : ContractionStage σ A) → IndexBijection s.FreePorts t.FreePorts → Nat → Prop where
  | refl (s : ContractionStage σ A) : Reaches s s (IndexBijection.identity s.FreePorts) 0
  | cons {s : ContractionStage σ A} (m : s.Move) {t : ContractionStage σ A}
      {i : IndexBijection m.target.FreePorts t.FreePorts} {n : Nat}
      (tail : Reaches m.target t i n) :
      Reaches s t (m.freePortBijection.trans i) (n + 1)

/-- Each move removes one edge. -/
theorem Reaches.edgeCount {s t : ContractionStage σ A}
    {i : IndexBijection s.FreePorts t.FreePorts} {n : Nat} (h : s.Reaches t i n) :
    s.edgeCount = n + t.edgeCount := by
  induction h with
  | refl => omega
  | cons m _ ih =>
      have := m.edgeCount_target
      omega

/-- **A sequence of moves preserves the actualisation**, along its composite
free-port bijection. -/
theorem Reaches.actualisation {s t : ContractionStage σ A}
    {i : IndexBijection s.FreePorts t.FreePorts} {n : Nat} (h : s.Reaches t i n) :
    OutputEquivalentAlong i s.principal.actualisation t.principal.actualisation := by
  induction h with
  | refl s => exact OutputEquivalentAlong.refl _
  | cons m _ ih => exact m.actualisation.trans ih

/-- A stage without edges has one vertex, since diagrams are connected. -/
theorem vertexCount_eq_one (t : ContractionStage σ A) (hz : t.edgeCount = 0) :
    t.diagram.diagram.presentation.graph.vertexCount = 1 := by
  have hc := t.diagram.diagram.connected
  have hpos := hc.1
  refine Nat.le_antisymm (Nat.not_lt.mp fun h2 => ?_) hpos
  exact Nat.zero_ne_one (congrArg Fin.val (hc.vertex_eq_of_edgeless hz ⟨0, hpos⟩ ⟨1, h2⟩))

/-- At a stage without edges, the actualisation is the free rays, up to
equivalence along the identity (`PrincipalProblemSolution.ofNoEdges`). -/
theorem actualisation_of_edgeCount_zero (t : ContractionStage σ A)
    (hz : t.edgeCount = 0) :
    OutputEquivalentAlong (IndexBijection.identity t.FreePorts) t.principal.actualisation
      t.diagram.freeRayTerm := by
  obtain ⟨⟨μ, hμ⟩, ⟨κ, hκ⟩⟩ := t.principal.actualisations_mutual_instances
    (DiagramOver.PrincipalProblemSolution.ofNoEdges t.diagram hz)
  refine ⟨⟨μ, fun p => ?_⟩, ⟨κ, fun p => ?_⟩⟩
  · rw [ScopedTerm.substAcross_sameScope, hμ p]
    exact DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation t.diagram hz p
  · rw [← DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation t.diagram hz p,
      ScopedTerm.substAcross_sameScope, hκ p]
    rfl

/-- **Contraction reaches the actualisation** (ES2022 Theorem 2.25, thesis
§49.38), along every sequence of moves that removes every edge, in any order.
The sequence has one move per edge, the last stage has one vertex, and its
free rays are the first stage's actualisation, up to equivalence along the
composite free-port bijection. -/
theorem Reaches.actualisation_of_terminal {s t : ContractionStage σ A}
    {i : IndexBijection s.FreePorts t.FreePorts} {n : Nat}
    (h : s.Reaches t i n) (hz : t.edgeCount = 0) :
    n = s.edgeCount ∧ t.diagram.diagram.presentation.graph.vertexCount = 1 ∧
      OutputEquivalentAlong i s.principal.actualisation t.diagram.freeRayTerm := by
  refine ⟨?_, t.vertexCount_eq_one hz, ?_⟩
  · have := h.edgeCount
    omega
  · exact h.actualisation.trans (t.actualisation_of_edgeCount_zero hz)

/-- With principal unifiers for single equations, every stage with an edge has
a move. -/
theorem Move.exists_of_positive_edgeCount
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (s : ContractionStage σ A) (hpos : 0 < s.edgeCount) : Nonempty s.Move := by
  obtain ⟨step⟩ := DiagramOver.ContractionStep.exists_of_positive_edgeCount
    s.diagram s.inDomain (hMGU _) hpos
  obtain ⟨ν⟩ := step.target.principalProblemSolution_exists_of_singleMGU
    step.target_inDomain.correct (hMGU _)
  exact ⟨⟨step, ν⟩⟩

/-- With principal unifiers for single equations, every stage reaches a stage
without edges, in one move per edge. -/
theorem exists_terminal
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (s : ContractionStage σ A) :
    ∃ (t : ContractionStage σ A) (i : IndexBijection s.FreePorts t.FreePorts),
      s.Reaches t i s.edgeCount ∧ t.edgeCount = 0 := by
  suffices h : ∀ (n : Nat) (s : ContractionStage σ A), s.edgeCount = n →
      ∃ (t : ContractionStage σ A) (i : IndexBijection s.FreePorts t.FreePorts),
        s.Reaches t i n ∧ t.edgeCount = 0 from h _ s rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro s hn
      by_cases hz : n = 0
      · subst hz
        exact ⟨s, IndexBijection.identity _, Reaches.refl s, hn⟩
      · obtain ⟨m⟩ := Move.exists_of_positive_edgeCount hMGU s (by omega)
        have hm : m.target.edgeCount + 1 = n := hn ▸ m.edgeCount_target
        obtain ⟨t, i, path, ht⟩ := ih m.target.edgeCount (by omega) m.target rfl
        refine ⟨t, m.freePortBijection.trans i, ?_, ht⟩
        rw [← hm]
        exact Reaches.cons m path

/-- **ES2022 Theorem 2.25, thesis §49.38**, for ES2022's nondeleting step on
diagrams in the contraction domain. With principal unifiers for single
equations, a stage reaches, in one move per edge, a stage with no edges and one
vertex, whose free rays are its actualisation up to equivalence along the
composite free-port bijection. -/
theorem contraction_reaches_actualisation
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (s : ContractionStage σ A) :
    ∃ (t : ContractionStage σ A) (i : IndexBijection s.FreePorts t.FreePorts),
      s.Reaches t i s.edgeCount ∧ t.edgeCount = 0 ∧
      t.diagram.diagram.presentation.graph.vertexCount = 1 ∧
      OutputEquivalentAlong i s.principal.actualisation t.diagram.freeRayTerm := by
  obtain ⟨t, i, h, hz⟩ := exists_terminal hMGU s
  obtain ⟨-, hv, hact⟩ := h.actualisation_of_terminal hz
  exact ⟨t, i, h, hz, hv, hact⟩

end ContractionStage

end TranscendentalSyntax.SourceStellar
