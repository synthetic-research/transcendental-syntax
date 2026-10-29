import TranscendentalSyntax.ContractionThesisUpdate

/-!
# Thesis §49.33's update cannot contract a path of three occurrences

Source: Eng, *An exegesis of transcendental syntax*, HAL `tel-04179276v2`,
§49.33 (PDF p. 242) and §49.18 (repeated occurrences of a template).

The diagram has three occurrences of the one star `[+g(X), −g(X)]`, in a path.
Each edge links one occurrence's `+g(X)` with the next one's `−g(X)`. It is
correct and ray-injective, and its links are objective, so it is in the domain
of a contraction step (`inDomain`).

But each of its two edges leaves the third occurrence untouched, and that
occurrence has the same template. So no edge satisfies
`ContractedTemplatesUnshared` (`no_unshared_step`). Contracting either edge
with the printed update deletes the template, and the third occurrence's label
then names no star (`every_thesis_step_strands`).

So the printed update cannot take even the first of the `|Eδ|` steps that
§49.38 counts. `contractEdge`, which keeps every template, needs no condition
on templates.
-/

namespace TranscendentalSyntax.SourceStellar.ThesisUpdateRepeatedPath

private def σ : Signature where
  arity := fun f => if f = 0 then 1 else 0
  colourable := fun f => f = 0

private def C : Bool → Nat → Prop := fun _ _ => True

private def posG : Term σ :=
  .app (.colour true 0 rfl) (fun _ => .var 0)

private def negG : Term σ :=
  .app (.colour false 0 rfl) (fun _ => .var 0)

/-- The one template, used by all three occurrences. -/
private def template : Star σ 2 :=
  fun j => if j.val = 0 then posG else negG

private def Φ : RawConstellation σ :=
  fun i => if i = 0 then some ⟨2, template⟩ else none

private def pos : IndexedRay Φ 0 where
  count := 2
  star := template
  found := by simp [Φ]
  index := 0

private def neg : IndexedRay Φ 0 where
  count := 2
  star := template
  found := by simp [Φ]
  index := 1

private theorem dualPosNeg : Dual C posG negG := by
  refine ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 4), ?_⟩
  rfl

private def link : DependencyEdge Φ C where
  source := 0
  target := 0
  left := pos
  right := neg
  dual := by
    simpa [IndexedRay.value, pos, neg, template] using dualPosNeg

/-- The path `0 — 1 — 2`. -/
private def graph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun e => if e.val = 0 then 0 else 1
  target := fun e => if e.val = 0 then 1 else 2

private theorem allVertices (v : Fin 3) :
    v = 0 ∨ v = 1 ∨ v = 2 := by
  have b : v.val < 3 := v.isLt
  have cases : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
  rcases cases with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem allEdges (e : Fin 2) : e = 0 ∨ e = 1 := by
  have b : e.val < 2 := e.isLt
  have cases : e.val = 0 ∨ e.val = 1 := by omega
  rcases cases with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem toMiddle (v : Fin 3) :
    FiniteMultigraph.Walk graph v (1 : Fin 3) := by
  rcases allVertices v with hv | hv | hv
  · subst v
    exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
  · subst v
    exact .refl _
  · subst v
    exact .step (1 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)

private theorem connected : graph.Connected := by
  constructor
  · decide
  · intro u v
    exact (toMiddle u).trans (toMiddle v).symm

private def graphMap : GraphHomomorphism Φ C graph where
  vertex := fun _ => 0
  vertexDefined := by
    intro _
    simp [Occurs, Φ]
  edge := fun _ => link
  preservesSource := by intro _; rfl
  preservesTarget := by intro _; rfl

private def presentation : DiagramPresentation Φ C :=
  ⟨graph, graphMap⟩

private theorem simple : SimpleRayLinks presentation := by
  unfold SimpleRayLinks
  decide

private def presented : PresentedDiagram Φ C where
  presentation := presentation
  connected := connected
  rayLinksSimple := simple

/-- Three occurrences of the one template, in a path. -/
def δ : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver presented

/-- The four edge ends occupy four different ports. -/
theorem incidence_injective : δ.IncidencePortInjective := by
  intro ⟨e, side⟩ ⟨f, other⟩ h
  rcases allEdges e with he | he <;> rcases allEdges f with hf | hf
  all_goals subst e; subst f
  all_goals cases side <;> cases other
  all_goals first
    | rfl
    | (exfalso; revert h; decide)

theorem rayInjective : DiagramRayInjective δ :=
  δ.rayInjective_of_incidencePortInjective incidence_injective

/-- Both links join `+g(X)` with `−g(X)`: opposite heads, plain arguments. -/
theorem objectiveLinks : δ.ObjectiveLinks := by
  intro _
  exact ⟨true, 0, rfl, (fun _ => .var 0), (fun _ => .var 0), rfl, rfl,
    (fun _ => .var 0), (fun _ => .var 0), trivial, trivial⟩

/-- One substitution, sending every occurrence's `X` to the first one's, solves
both equations. -/
theorem correct2022 : δ.correct2022 :=
  ⟨fun _ x => ScopedTerm.var (0 : Fin 3) x, fun _ => rfl⟩

/-- The diagram is in the domain of a contraction step. -/
theorem inDomain : δ.ContractionDomain :=
  { correct := correct2022
    rayInjective := rayInjective
    objectiveLinks := objectiveLinks }

/-- **No edge satisfies the premise.** Each edge leaves the third occurrence
untouched, with the same template. -/
theorem no_unshared_step :
    ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
      ¬ δ.ContractedTemplatesUnshared e := by
  intro e h
  rcases allEdges e with he | he
  · subst e
    exact (h (2 : Fin 3) (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1)).1 rfl
  · subst e
    exact (h (0 : Fin 3) (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2)).1 rfl

/-- A fresh index for the thesis's fused star exists. -/
theorem fresh : δ.raw 1 = none := rfl

/-- **Every step of the printed update strands an occurrence.** Whichever edge
is contracted, with whatever fused star and fresh index, the untouched
occurrence's label names no star of the updated constellation. -/
theorem every_thesis_step_strands
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (fused : RawStar σ) {iw : Nat} (hfresh : δ.raw iw = none) :
    ∃ (v : Fin δ.diagram.presentation.graph.vertexCount)
      (hvs : v ≠ δ.diagram.presentation.graph.source e)
      (hvt : v ≠ δ.diagram.presentation.graph.target e),
      ¬ Occurs (δ.thesisContractionConstellation e fused iw)
        (δ.thesisContractionVertexLabel e iw (.inl ⟨v, hvs, hvt⟩)) := by
  rcases allEdges e with he | he
  · subst e
    exact ⟨(2 : Fin 3), (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
      δ.thesisContraction_strands (0 : Fin 2) fused hfresh
        (by decide : (0 : Fin 3) ≠ 1) (2 : Fin 3)
        (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (Or.inl rfl)⟩
  · subst e
    exact ⟨(0 : Fin 3), (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
      δ.thesisContraction_strands (1 : Fin 2) fused hfresh
        (by decide : (1 : Fin 3) ≠ 2) (0 : Fin 3)
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (Or.inl rfl)⟩

end TranscendentalSyntax.SourceStellar.ThesisUpdateRepeatedPath
