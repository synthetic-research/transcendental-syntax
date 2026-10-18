import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.RayInjectivity
import TranscendentalSyntax.RayLinkInterpretations

/-!
# Repeated star occurrences: diagram-local ray identity and source indexing

Source audit: Eng–Seiller 2022, Definition 2.16 and Notation 2.18.
IdRays(delta) is printed as {(delta(x), j) | x in V_Gdelta, j in I_delta(x)},
using source-template labels delta(x), rather than vertex occurrences x.

This file constructs a GENUINE connected and ray-injective diagram with
two distinct occurrences of the same source star, and proves that two
independently free ray occurrences project to the SAME displayed
(source-template-index, ray-position) pair.

No equivalence between that printed set and a repaired occurrence-level
ray linking graph is assumed.
-/

namespace TranscendentalSyntax.SourceStellar.RepeatedOccurrenceFreeRays

private def σ : Signature where
  arity := fun f => if f = 0 then 1 else 0
  colourable := fun f => f = 0

private def C : Bool → Nat → Prop := fun _ _ => True

private def posG : Term σ :=
  .app (.colour true 0 rfl) (fun _ => .var 0)

private def negG (x : Nat) : Term σ :=
  .app (.colour false 0 rfl) (fun _ => .var x)

/-- Both leaf occurrences share this ONE source template. Its
uncoloured X port (position 1) will be free in each occurrence. -/
private def leaf : Star σ 2 :=
  fun j => if j.val = 0 then posG else .var 0

/-- Two independently usable negative-g ports. -/
private def hub : Star σ 2 :=
  fun j => if j.val = 0 then negG 0 else negG 1

private def Φ : RawConstellation σ :=
  fun i => if i = 0 then some ⟨2, leaf⟩
    else if i = 1 then some ⟨2, hub⟩ else none

private def l : IndexedRay Φ 0 where
  count := 2
  star := leaf
  found := by simp [Φ]
  index := 0

private def h0 : IndexedRay Φ 1 where
  count := 2
  star := hub
  found := by simp [Φ]
  index := 0

private def h1 : IndexedRay Φ 1 where
  count := 2
  star := hub
  found := by simp [Φ]
  index := 1

private theorem dualG0 : Dual C posG (negG 0) := by
  refine ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 4), ?_⟩
  rfl

private theorem dualG1 : Dual C posG (negG 1) := by
  refine ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 4), ?_⟩
  rfl

private def edge0 : DependencyEdge Φ C where
  source := 0
  target := 1
  left := l
  right := h0
  dual := by
    simpa [IndexedRay.value, l, h0, leaf, hub] using dualG0

private def edge1 : DependencyEdge Φ C where
  source := 0
  target := 1
  left := l
  right := h1
  dual := by
    simpa [IndexedRay.value, l, h1, leaf, hub] using dualG1

/-- A three-vertex, two-edge path:
       leaf occurrence 0 -- hub occurrence 1 -- leaf occurrence 2.
Both leaves are labelled by *source template index 0*. -/
private def graph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun e => if e.val = 0 then 0 else 2
  target := fun _ => 1

private theorem allVertices (v : Fin 3) :
    v = 0 ∨ v = 1 ∨ v = 2 := by
  have b : v.val < 3 := v.isLt
  have cases : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
  rcases cases with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem toHub (v : Fin 3) :
    FiniteMultigraph.Walk graph v (1 : Fin 3) := by
  rcases allVertices v with hv | hv | hv
  · subst v
    exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
  · subst v
    exact .refl _
  · subst v
    exact .step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)

private theorem connected : graph.Connected := by
  constructor
  · decide
  · intro u v
    exact (toHub u).trans (toHub v).symm

private def graphMap : GraphHomomorphism Φ C graph where
  vertex := fun v => if v.val = 1 then 1 else 0
  vertexDefined := by
    intro v
    rcases allVertices v with hv | hv | hv
    · subst v; simp [Occurs, Φ]
    · subst v; simp [Occurs, Φ]
    · subst v; simp [Occurs, Φ]
  edge := fun e => if e.val = 0 then edge0 else edge1
  preservesSource := by
    intro e
    have b : e.val < 2 := by
      simpa [graph] using e.isLt
    have cases : e.val = 0 ∨ e.val = 1 := by omega
    rcases cases with h | h
    · have he : e = ⟨0, by decide⟩ := Fin.ext h
      subst e
      rfl
    · have he : e = ⟨1, by decide⟩ := Fin.ext h
      subst e
      rfl
  preservesTarget := by
    intro e
    have b : e.val < 2 := by
      simpa [graph] using e.isLt
    have cases : e.val = 0 ∨ e.val = 1 := by omega
    rcases cases with h | h
    · have he : e = ⟨0, by decide⟩ := Fin.ext h
      subst e
      rfl
    · have he : e = ⟨1, by decide⟩ := Fin.ext h
      subst e
      rfl

private def presentation : DiagramPresentation Φ C :=
  ⟨graph, graphMap⟩

private theorem simple : SimpleRayLinks presentation := by
  unfold SimpleRayLinks
  decide

/-- Even the stricter literal source-template-indexed RLG is a
simple graph: the two links share a template g ray but connect it
to DIFFERENT hub ray positions. There are no loops or parallel
pairs of template rays. -/
theorem template_simple : TemplateSimpleRayLinks presentation := by
  unfold TemplateSimpleRayLinks
  decide

private def presented : PresentedDiagram Φ C where
  presentation := presentation
  connected := connected
  rayLinksSimple := simple

/-- Real source-inspired diagram: two occurrences of template 0,
one of template 1, and TWO distinct g dependency links. -/
def δ : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver presented

def pLeft : RayPort δ.diagram.presentation.graph :=
  ⟨(0 : Fin 3), 1⟩

def pRight : RayPort δ.diagram.presentation.graph :=
  ⟨(2 : Fin 3), 1⟩

/-- Each leaf's X is locally unconnected, even though its g is used. -/
theorem left_free : FreePort δ pLeft := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨2, leaf⟩ : RawStar σ), ?_, by decide⟩
    rfl
  · rintro ⟨e, he⟩
    have absent :
      ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
        δ.diagram.presentation.leftPort e ≠ pLeft ∧
        δ.diagram.presentation.rightPort e ≠ pLeft := by decide
    rcases he with h | h
    · exact (absent e).1 h
    · exact (absent e).2 h

theorem right_free : FreePort δ pRight := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨2, leaf⟩ : RawStar σ), ?_, by decide⟩
    rfl
  · rintro ⟨e, he⟩
    have absent :
      ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
        δ.diagram.presentation.leftPort e ≠ pRight ∧
        δ.diagram.presentation.rightPort e ≠ pRight := by decide
    rcases he with h | h
    · exact (absent e).1 h
    · exact (absent e).2 h

theorem distinct_free_occurrences : pLeft ≠ pRight := by decide

/-- Literal projection used by the 2022 displayed set IdRays(delta):
(source-template-index, ray-position), NOT (diagram vertex, position). -/
def toTemplateRay (p : RayPort δ.diagram.presentation.graph) :
    Nat × Nat :=
  (δ.diagram.presentation.map.vertex p.vertex, p.position)

/-- Different free occurrences collapse to the SAME pair (0,1). -/
theorem two_free_rays_collide_under_source_index :
    toTemplateRay pLeft = toTemplateRay pRight := rfl

theorem source_ray_projection_not_injective :
    ¬ Function.Injective toTemplateRay := by
  intro hi
  exact distinct_free_occurrences
    (hi two_free_rays_collide_under_source_index)

/-- Source-local variable name X=0 has TWO distinct graph-vertex scopes.
Erasing the occurrence from the ray index does not identify these
scoped variables in the equation problem. -/
theorem distinct_free_variable_scopes :
    (ScopedTerm.fromTerm (0 : Fin 3) (.var 0 : Term σ)) ≠
    ScopedTerm.fromTerm (2 : Fin 3) (.var 0 : Term σ) := by
  change (ScopedTerm.var (0 : Fin 3) 0 : ScopedTerm σ (Fin 3)) ≠
    ScopedTerm.var (2 : Fin 3) 0
  apply ScopedTerm.variables_disjoint
  decide

end TranscendentalSyntax.SourceStellar.RepeatedOccurrenceFreeRays
