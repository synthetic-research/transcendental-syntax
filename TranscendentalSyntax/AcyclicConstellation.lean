import TranscendentalSyntax.DiagramAdmissibility

/-!
# Acyclic constellations and the forest lemma

ES2022 Def 3.9 calls a constellation **acyclic** when its dependency graph
`D[Φ; A]` (Def 2.14) is acyclic. The proof of ES2022 Lemma 3.11 (termination
of acyclic constellations) opens with: a diagram over an acyclic constellation
"must be injective on the vertices", so no star is duplicated. #124 states and
proves this step as the forest immersion lemma, for ES2020's ray-injective
diagrams (`docs/two-hub-forest-alternative-witnesses.md`, §3).

- **Acyclicity** (`DependencyAcyclic`). A link of `D[Φ; A]` is a pair of dual
  rays (`DependencyEdge`), so loops and parallel links are representable. Here
  acyclic means that no closed walk of positive length in `D[Φ; A]` is
  non-backtracking: none traverses a link and then immediately traverses it back
  (`DependencyDart.Reverses`). Links are identified by their two rays, so this
  does not depend on which orientation represents a link. For a multigraph,
  with loops and parallel edges counting as cycles, having no such walk is the
  standard characterisation of having no cycle; that equivalence is not
  formalised here.
- **The lemma** (`DiagramOver.vertex_injective_of_acyclic`). Over a raw
  constellation whose dependency graph is acyclic, every ray-injective diagram
  (ES2020 Def 18; thesis §49.16) is injective on its vertices. Diagrams are
  connected by definition (ES2022 Def 2.16).
- **The proof** follows #124's. Two vertices with the same label are joined by a
  walk in the diagram; cancelling every immediate backtrack leaves a
  non-backtracking walk. Ray-injectivity makes its image in `D[Φ; A]`
  non-backtracking: at each vertex the walk arrives and leaves by different
  edge ends, so by different rays. The image is closed, which acyclicity
  forbids.

Scope:
- **Ray-injectivity is needed.** ES2022 Def 2.16 asks only for occurrence-simple
  links, which allow one ray occurrence to carry two links; then the lemma fails
  even over a forest (`Calibration.ForestImmersion.sharedRay_not_injective`).
  The proof of Lemma 3.11 says that rays "must be uniquely connected".
- **Acyclicity is needed**, as a ray-injective diagram over a dependency graph
  with parallel links can repeat a star
  (`Calibration.ForestImmersion.repeated_not_acyclic`).
- **Representative.** The hypothesis is on the diagram's raw presentation
  `δ.raw`. That acyclicity does not depend on the chosen presentation is not
  proved here.
- **Not formalised:** the rest of Lemma 3.11, that an acyclic constellation has
  finitely many correct saturated diagrams. As stated it needs a further
  hypothesis: ES2022 Def 2.6 allows a countably infinite support, and an
  infinite family of uncoloured one-ray stars is acyclic, with infinitely many
  saturated one-vertex diagram classes, each correct. A continuation needs finite
  support or another finiteness hypothesis.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Walks in the dependency graph -/

section Dependency

variable {σ : Signature} {Φ : RawConstellation σ} {A : Bool → Nat → Prop}

/-- A **traversal** of a link of the dependency graph `D[Φ; A]`: from its source
star to its target star, or back when `reverse` holds. -/
structure DependencyDart {σ : Signature} (Φ : RawConstellation σ)
    (A : Bool → Nat → Prop) where
  link : DependencyEdge Φ A
  reverse : Bool

namespace DependencyDart

/-- The star a traversal leaves. -/
def tail (t : DependencyDart Φ A) : Nat :=
  if t.reverse then t.link.target else t.link.source

/-- The star a traversal reaches. -/
def head (t : DependencyDart Φ A) : Nat :=
  if t.reverse then t.link.source else t.link.target

/-- The position of the ray a traversal leaves by. -/
def tailPosition (t : DependencyDart Φ A) : Nat :=
  if t.reverse then t.link.right.index.val else t.link.left.index.val

/-- The position of the ray a traversal arrives by. -/
def headPosition (t : DependencyDart Φ A) : Nat :=
  if t.reverse then t.link.left.index.val else t.link.right.index.val

/-- `u` **traverses back** the link that `t` traversed: it leaves by the ray that
`t` arrived by, and arrives by the ray that `t` left by. -/
def Reverses (t u : DependencyDart Φ A) : Prop :=
  u.tail = t.head ∧ u.tailPosition = t.headPosition ∧
    u.head = t.tail ∧ u.headPosition = t.tailPosition

end DependencyDart

/-- A **non-backtracking walk** in the dependency graph, from its first
traversal to its last: each traversal starts at the star where the previous one
ended, and does not traverse it back. -/
inductive DependencyWalk : DependencyDart Φ A → DependencyDart Φ A → Prop
  | single (t : DependencyDart Φ A) : DependencyWalk t t
  | cons {t u l : DependencyDart Φ A} (chain : u.tail = t.head)
      (forward : ¬ t.Reverses u) (rest : DependencyWalk u l) : DependencyWalk t l

end Dependency

/-- The dependency graph `D[Φ; A]` is **acyclic** (ES2022 Def 3.9, with respect to
the colours `A`): no non-backtracking walk of positive length returns to the
star it started from. -/
def DependencyAcyclic {σ : Signature} (Φ : RawConstellation σ)
    (A : Bool → Nat → Prop) : Prop :=
  ∀ t l : DependencyDart Φ A, DependencyWalk t l → l.head ≠ t.tail

/-! ## Walks in a diagram -/

section Diagram

/-- The vertex a traversal of an edge leaves: its source, or its target when the
edge is traversed backwards. -/
private def dartTail (g : FiniteMultigraph) (d : Fin g.edgeCount × Bool) :
    Fin g.vertexCount :=
  if d.2 then g.target d.1 else g.source d.1

/-- The vertex a traversal of an edge reaches. -/
private def dartHead (g : FiniteMultigraph) (d : Fin g.edgeCount × Bool) :
    Fin g.vertexCount :=
  if d.2 then g.source d.1 else g.target d.1

/-- A walk in a finite multigraph that never traverses an edge and then
immediately traverses it back. -/
private inductive DartWalk (g : FiniteMultigraph) :
    Fin g.edgeCount × Bool → Fin g.edgeCount × Bool → Prop
  | single (d : Fin g.edgeCount × Bool) : DartWalk g d d
  | cons {d d' l : Fin g.edgeCount × Bool} (chain : dartTail g d' = dartHead g d)
      (forward : d' ≠ (d.1, !d.2)) (rest : DartWalk g d' l) : DartWalk g d l

private theorem dartHead_reverse (g : FiniteMultigraph) (d : Fin g.edgeCount × Bool) :
    dartHead g (d.1, !d.2) = dartTail g d := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

/-- Prefixing one traversal to a walk, cancelling it if the walk starts by
traversing it back. -/
private theorem extendDartWalk {g : FiniteMultigraph} {u v w : Fin g.vertexCount}
    (d : Fin g.edgeCount × Bool) (hu : dartTail g d = u) (hv : dartHead g d = v)
    (ih : v = w ∨ ∃ t l, DartWalk g t l ∧ dartTail g t = v ∧ dartHead g l = w) :
    u = w ∨ ∃ t l, DartWalk g t l ∧ dartTail g t = u ∧ dartHead g l = w := by
  rcases ih with rfl | ⟨t, l, hw, ht, hl⟩
  · exact Or.inr ⟨d, d, .single d, hu, hv⟩
  · by_cases hback : t = (d.1, !d.2)
    · subst hback
      rcases hw with _ | ⟨chain, _, rest⟩
      · left
        rw [← hl, dartHead_reverse, hu]
      · right
        refine ⟨_, l, rest, ?_, hl⟩
        rw [chain, dartHead_reverse, hu]
    · exact Or.inr ⟨d, l, .cons (ht.trans hv.symm) hback hw, hu, hl⟩

/-- **Two vertices joined by a walk are equal or joined by a non-backtracking
walk.** -/
private theorem exists_dartWalk {g : FiniteMultigraph} {u w : Fin g.vertexCount}
    (walk : FiniteMultigraph.Walk g u w) :
    u = w ∨ ∃ t l, DartWalk g t l ∧ dartTail g t = u ∧ dartHead g l = w := by
  induction walk with
  | refl _ => exact Or.inl rfl
  | step e adjacent _ ih =>
      rcases adjacent with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · exact extendDartWalk (e, false) hs.symm ht.symm ih
      · exact extendDartWalk (e, true) ht.symm hs.symm ih

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The traversal of the dependency graph that a traversal of a diagram's edge
maps to. -/
private def imageDart (δ : DiagramOver Ψ A)
    (d : Fin δ.diagram.presentation.graph.edgeCount × Bool) :
    DependencyDart δ.raw A :=
  ⟨δ.diagram.presentation.map.edge d.1, d.2⟩

private theorem imageDart_tail (δ : DiagramOver Ψ A)
    (d : Fin δ.diagram.presentation.graph.edgeCount × Bool) :
    (imageDart δ d).tail =
      δ.diagram.presentation.map.vertex (dartTail δ.diagram.presentation.graph d) := by
  rcases d with ⟨e, b⟩
  cases b
  · exact δ.diagram.presentation.map.preservesSource e
  · exact δ.diagram.presentation.map.preservesTarget e

private theorem imageDart_head (δ : DiagramOver Ψ A)
    (d : Fin δ.diagram.presentation.graph.edgeCount × Bool) :
    (imageDart δ d).head =
      δ.diagram.presentation.map.vertex (dartHead δ.diagram.presentation.graph d) := by
  rcases d with ⟨e, b⟩
  cases b
  · exact δ.diagram.presentation.map.preservesTarget e
  · exact δ.diagram.presentation.map.preservesSource e

/-- The edge end a traversal leaves by is the port of its tail at the ray it
leaves by. -/
private theorem portAtEdgeSide_tail (δ : DiagramOver Ψ A)
    (d : Fin δ.diagram.presentation.graph.edgeCount × Bool) :
    δ.portAtEdgeSide d.1 d.2 =
      ⟨dartTail δ.diagram.presentation.graph d, (imageDart δ d).tailPosition⟩ := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

/-- The edge end a traversal arrives by is the port of its head at the ray it
arrives by. -/
private theorem portAtEdgeSide_head (δ : DiagramOver Ψ A)
    (d : Fin δ.diagram.presentation.graph.edgeCount × Bool) :
    δ.portAtEdgeSide d.1 (!d.2) =
      ⟨dartHead δ.diagram.presentation.graph d, (imageDart δ d).headPosition⟩ := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

/-- Under ray-injectivity, a traversal that does not take its predecessor's edge
back leaves by a different ray from the one its predecessor arrived by, so its
image does not traverse back its predecessor's image. -/
private theorem imageDart_forward (δ : DiagramOver Ψ A) (hinc : δ.IncidencePortInjective)
    {d d' : Fin δ.diagram.presentation.graph.edgeCount × Bool}
    (chain : dartTail δ.diagram.presentation.graph d' =
      dartHead δ.diagram.presentation.graph d)
    (forward : d' ≠ (d.1, !d.2)) :
    ¬ (imageDart δ d).Reverses (imageDart δ d') := by
  rintro ⟨-, hpos, -, -⟩
  apply forward
  have hport : δ.portAtEdgeSide d'.1 d'.2 = δ.portAtEdgeSide d.1 (!d.2) := by
    rw [portAtEdgeSide_tail, portAtEdgeSide_head, chain, hpos]
  exact hinc hport

/-- A non-backtracking walk in a ray-injective diagram maps to a
non-backtracking walk in the dependency graph. -/
private theorem imageDart_walk (δ : DiagramOver Ψ A) (hinc : δ.IncidencePortInjective)
    {d l : Fin δ.diagram.presentation.graph.edgeCount × Bool}
    (hw : DartWalk δ.diagram.presentation.graph d l) :
    DependencyWalk (imageDart δ d) (imageDart δ l) := by
  induction hw with
  | single _ => exact .single _
  | cons chain forward _ ih =>
      refine .cons ?_ (imageDart_forward δ hinc chain forward) ih
      rw [imageDart_tail, imageDart_head, chain]

/-- **The forest lemma** (ES2022 Lemma 3.11, its first step; #124): over a raw
constellation whose dependency graph is acyclic, every ray-injective diagram is
injective on its vertices, so it uses each star at most once. -/
theorem DiagramOver.vertex_injective_of_acyclic (δ : DiagramOver Ψ A)
    (hacyclic : DependencyAcyclic δ.raw A) (hi : DiagramRayInjective δ) :
    Function.Injective δ.diagram.presentation.map.vertex := by
  intro x y hxy
  rcases exists_dartWalk (δ.diagram.connected.2 x y) with h | ⟨t, l, hw, ht, hl⟩
  · exact h
  · exfalso
    apply hacyclic _ _ (imageDart_walk δ (δ.incidencePortInjective_of_rayInjective hi) hw)
    rw [imageDart_head, imageDart_tail, hl, ht]
    exact hxy.symm

end Diagram

end TranscendentalSyntax.SourceStellar
