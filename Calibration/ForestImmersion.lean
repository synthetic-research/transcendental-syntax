import TranscendentalSyntax.AcyclicConstellation
import Calibration.RepeatedOccurrenceFreeRays

/-!
# The forest lemma: a forest, a shared ray, and parallel links

Calibrations of `DiagramOver.vertex_injective_of_acyclic` (ES2022 Lemma 3.11,
its first step; #124).

- **A forest.** The dependency graph of `[+a(X)] + [−a(X)]` has one link,
  joining the two stars by their only rays, so it is acyclic (`acyclic`), and
  every ray-injective diagram over the constellation is injective on its vertices
  (`vertex_injective`).
- **A shared ray.** Over the same forest, the path
  `[+a(X)] — [−a(X)] — [+a(X)]` links both occurrences of the first star to the
  one ray of the second. Its links are occurrence-simple (`SimpleRayLinks`, the
  library's own reading of ES2022 Def 2.16, which no source defines), so it is
  a diagram on that reading, but it is not ray-injective
  (`sharedRay_not_rayInjective`), and it uses the first star twice
  (`sharedRay_not_injective`). So on the occurrence-simple reading the lemma
  needs ray-injectivity. On the template-simple reading
  (`TemplateSimpleRayLinks`) the path is not a diagram, since its two links
  join the same two template ports, and there the forest step holds without
  ray-injectivity (#30, finding 13, by a Lean proof posted there, not in the
  library).
- **Parallel links.** The leaf — hub — leaf diagram of
  `RepeatedOccurrenceFreeRays` is ray-injective
  (`RepeatedOccurrenceFreeRays.rayInjective`) and uses the leaf twice
  (`repeated_not_injective`). Its dependency graph links the leaf's `+g(X)` to
  both rays of the hub `[−g(X), −g(Y)]`: going out along one link and back along
  the other is a closed non-backtracking walk (`repeated_not_acyclic`). So the
  lemma needs acyclicity.
-/

namespace TranscendentalSyntax.SourceStellar.ForestImmersion

/-- One unary colour `a`. -/
private def σ : Signature where
  arity := fun f => if f = 0 then 1 else 0
  colourable := fun f => f = 0

private def C : Bool → Nat → Prop := fun _ _ => True

/-- `+a(X)`. -/
private def posA : Term σ :=
  .app (.colour true 0 rfl) (fun _ => .var 0)

/-- `−a(X)`. -/
private def negA : Term σ :=
  .app (.colour false 0 rfl) (fun _ => .var 0)

/-- The constellation `[+a(X)] + [−a(X)]`. -/
private def Φ : RawConstellation σ :=
  fun i => if i = 0 then some ⟨1, fun _ => posA⟩
    else if i = 1 then some ⟨1, fun _ => negA⟩ else none

/-! ## The dependency graph is a forest -/

/-- Every ray is its star's only ray: `+a(X)` at star `0`, or `−a(X)` at star
`1`. -/
private theorem ray_cases {i : Nat} (r : IndexedRay Φ i) :
    ((i = 0 ∧ r.value = posA) ∨ (i = 1 ∧ r.value = negA)) ∧ r.index.val = 0 := by
  obtain ⟨count, star, found, index⟩ := r
  by_cases h0 : i = 0
  · subst h0
    have hs : (⟨1, fun _ => posA⟩ : RawStar σ) = ⟨count, star⟩ := Option.some.inj found
    cases hs
    exact ⟨Or.inl ⟨rfl, rfl⟩, show index.val = 0 by have := index.isLt; omega⟩
  · by_cases h1 : i = 1
    · subst h1
      have hs : (⟨1, fun _ => negA⟩ : RawStar σ) = ⟨count, star⟩ := Option.some.inj found
      cases hs
      exact ⟨Or.inr ⟨rfl, rfl⟩, show index.val = 0 by have := index.isLt; omega⟩
    · exfalso
      simp [Φ, h0, h1] at found

/-- The polarity of a coloured ray. -/
private def polarity : Term σ → Option Bool
  | .app (.colour p _ _) _ => some p
  | _ => none

/-- No ray of the constellation is dual to itself: duality needs opposite
polarities. -/
private theorem not_dual_self (p : Bool) :
    ¬ Dual C (Term.app (.colour p 0 rfl) (fun _ => .var 0) : Term σ)
      (Term.app (.colour p 0 rfl) (fun _ => .var 0) : Term σ) := by
  rintro ⟨-, -, θ, h⟩
  have hp : (some p : Option Bool) = some (!p) := congrArg polarity h
  cases p <;> cases hp

/-- Every link joins star `0` to star `1`, in one direction or the other, by
their only rays. -/
private theorem link_cases (d : DependencyEdge Φ C) :
    ((d.source = 0 ∧ d.target = 1) ∨ (d.source = 1 ∧ d.target = 0)) ∧
      d.left.index.val = 0 ∧ d.right.index.val = 0 := by
  obtain ⟨hl, hlpos⟩ := ray_cases d.left
  obtain ⟨hr, hrpos⟩ := ray_cases d.right
  refine ⟨?_, hlpos, hrpos⟩
  have hdual := d.dual
  rcases hl with ⟨hs, hlv⟩ | ⟨hs, hlv⟩ <;> rcases hr with ⟨ht, hrv⟩ | ⟨ht, hrv⟩
  · rw [hlv, hrv] at hdual
    exact absurd hdual (not_dual_self true)
  · exact Or.inl ⟨hs, ht⟩
  · exact Or.inr ⟨hs, ht⟩
  · rw [hlv, hrv] at hdual
    exact absurd hdual (not_dual_self false)

/-- Every traversal goes between the two stars, leaving and arriving by ray `0`. -/
private theorem dart_cases (t : DependencyDart Φ C) :
    ((t.tail = 0 ∧ t.head = 1) ∨ (t.tail = 1 ∧ t.head = 0)) ∧
      t.tailPosition = 0 ∧ t.headPosition = 0 := by
  obtain ⟨d, b⟩ := t
  obtain ⟨hends, hl, hr⟩ := link_cases d
  cases b
  · exact ⟨hends, hl, hr⟩
  · refine ⟨?_, hr, hl⟩
    rcases hends with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact Or.inr ⟨ht, hs⟩
    · exact Or.inl ⟨ht, hs⟩

/-- **The dependency graph of `[+a(X)] + [−a(X)]` is acyclic.** Every link joins
the two stars by their only rays, so any two traversals in a row traverse one
link and then back, and no single traversal is closed. -/
theorem acyclic : DependencyAcyclic Φ C := by
  intro t l hw
  cases hw with
  | single =>
      obtain ⟨h, -, -⟩ := dart_cases t
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  | @cons _ u _ chain forward _ =>
      exfalso
      apply forward
      obtain ⟨ht, htp, hth⟩ := dart_cases t
      obtain ⟨hu, hup, huh⟩ := dart_cases u
      refine ⟨chain, by rw [hup, hth], ?_, by rw [huh, htp]⟩
      rcases ht with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hu with ⟨c, e⟩ | ⟨c, e⟩ <;> omega

/-- **The lemma applies**: every ray-injective diagram over `[+a(X)] + [−a(X)]`
is injective on its vertices. -/
theorem vertex_injective (d : PresentedDiagram Φ C)
    (hi : DiagramRayInjective (presentedDiagramOver d)) :
    Function.Injective d.presentation.map.vertex :=
  (presentedDiagramOver d).vertex_injective_of_acyclic acyclic hi

/-! ## A shared ray: ray-injectivity is needed -/

/-- The link from star `0`'s `+a(X)` to star `1`'s `−a(X)`. -/
private def link : DependencyEdge Φ C where
  source := 0
  target := 1
  left := ⟨1, fun _ => posA, by simp [Φ], 0⟩
  right := ⟨1, fun _ => negA, by simp [Φ], 0⟩
  dual := by
    refine ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 0), ?_⟩
    rfl

/-- The path `0 — 1 — 2`, with both edges ending at vertex `1`. -/
private def sharedGraph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun e => if e.val = 0 then 0 else 2
  target := fun _ => 1

private theorem allVertices (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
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

private theorem toMiddle (v : Fin 3) : FiniteMultigraph.Walk sharedGraph v (1 : Fin 3) := by
  rcases allVertices v with hv | hv | hv
  · subst v
    exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
  · subst v
    exact .refl _
  · subst v
    exact .step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)

private theorem sharedConnected : sharedGraph.Connected :=
  ⟨by decide, fun u v => (toMiddle u).trans (toMiddle v).symm⟩

/-- Vertices `0` and `2` are occurrences of star `0`, and vertex `1` of star
`1`; both edges are the one link. -/
private def sharedMap : GraphHomomorphism Φ C sharedGraph where
  vertex := fun v => if v.val = 1 then 1 else 0
  vertexDefined := by
    intro v
    rcases allVertices v with hv | hv | hv
    all_goals (subst v; simp [Occurs, Φ])
  edge := fun _ => link
  preservesSource := by
    intro e
    rcases allEdges e with he | he
    all_goals (subst e; rfl)
  preservesTarget := fun _ => rfl

private def sharedPresented : PresentedDiagram Φ C where
  presentation := ⟨sharedGraph, sharedMap⟩
  connected := sharedConnected
  rayLinksSimple := by
    unfold SimpleRayLinks
    decide

/-- **A diagram that shares a ray**: `[+a(X)] — [−a(X)] — [+a(X)]`, with the one
ray of `[−a(X)]` linked to both occurrences of `[+a(X)]`. Its links are
occurrence-simple. -/
def sharedRay : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver sharedPresented

/-- It is not ray-injective: both edges use the middle vertex's ray. -/
theorem sharedRay_not_rayInjective : ¬ DiagramRayInjective sharedRay := by
  intro h
  have he := h ⟨(1 : Fin 3), 0⟩ (0 : Fin 2) (1 : Fin 2) (Or.inr rfl) (Or.inr rfl)
  exact absurd (congrArg Fin.val he) (by decide)

/-- **It uses star `0` twice**, although the dependency graph is a forest. -/
theorem sharedRay_not_injective :
    ¬ Function.Injective sharedRay.diagram.presentation.map.vertex := by
  intro h
  exact absurd (congrArg Fin.val (@h (0 : Fin 3) (2 : Fin 3) rfl)) (by decide)

/-! ## Parallel links: acyclicity is needed -/

/-- **The leaf — hub — leaf diagram uses the leaf twice**, and it is
ray-injective (`RepeatedOccurrenceFreeRays.rayInjective`). -/
theorem repeated_not_injective :
    ¬ Function.Injective RepeatedOccurrenceFreeRays.δ.diagram.presentation.map.vertex := by
  intro h
  exact absurd (congrArg Fin.val (@h (0 : Fin 3) (2 : Fin 3) rfl)) (by decide)

/-- **Its dependency graph is not acyclic**: the leaf's `+g(X)` is linked to the
hub's two rays, and going out along one link and back along the other is a
closed walk that does not backtrack, since it leaves the hub by a different ray
from the one it arrived by. -/
theorem repeated_not_acyclic :
    ¬ DependencyAcyclic RepeatedOccurrenceFreeRays.δ.raw (fun _ _ => True) := by
  intro h
  let δ := RepeatedOccurrenceFreeRays.δ
  let t : DependencyDart δ.raw (fun _ _ => True) :=
    ⟨δ.diagram.presentation.map.edge (0 : Fin 2), false⟩
  let u : DependencyDart δ.raw (fun _ _ => True) :=
    ⟨δ.diagram.presentation.map.edge (1 : Fin 2), true⟩
  refine h t u (.cons rfl ?_ (.single u)) rfl
  rintro ⟨-, hpos, -, -⟩
  exact absurd hpos (by decide)

end TranscendentalSyntax.SourceStellar.ForestImmersion
