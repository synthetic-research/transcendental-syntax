import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.PresentationTransport

/-!
# Acyclic constellations and the forest lemma

ES2022 Def 3.9 calls a constellation **acyclic** when its dependency graph
`D[Φ; A]` (Def 2.14) is acyclic. The proof of ES2022 Lemma 3.11 (termination
of acyclic constellations) opens with: a diagram over an acyclic constellation
"must be injective on the vertices", so no star is duplicated. #124 states and
proves this step as the forest immersion lemma, for ES2020's ray-injective
diagrams (`docs/two-hub-forest-alternative-witnesses.md`, §3). Thesis §62.12
states it as a proposition, for finite constellations and its own diagrams,
which are ray-injective (§49.16).

- **Acyclicity** (`DependencyAcyclic`). A link of `D[Φ; A]` is a pair of dual
  rays (`DependencyEdge`), so loops and parallel links are representable. Here
  acyclic means that no closed walk of positive length in `D[Φ; A]` is
  non-backtracking: none traverses a link and then immediately traverses it back
  (`DependencyDart.Reverses`). Links are identified by their two rays, so this
  does not depend on which orientation represents a link. For a multigraph,
  with loops and parallel edges counting as cycles, having no such walk is the
  standard characterisation of having no cycle; that equivalence is not
  formalised here. ES2022's wording leaves the notion of cycle open: Def B.5's
  paths need not have distinct vertices or edges, so Def B.8's cycles, any closed
  path, would read literally make every constellation with a link cyclic. Graph
  theory usually takes paths to be simple, and thesis §C.1.8 says so: distinct
  edges, and distinct vertices but for the two ends. That is a reading of
  ES2022's wording, not the authors' stated intent; the library's criterion is the
  one above, no non-backtracking closed walk of positive length.
- **The lemma** (`DiagramOver.vertex_injective_of_acyclic`). Over a raw
  constellation whose dependency graph is acyclic, every ray-injective diagram
  (ES2020 Def 18; thesis §49.16) is injective on its vertices: thesis §62.12,
  without its finiteness hypothesis. Diagrams are connected by definition
  (ES2022 Def 2.16).
- **The proof** follows #124's. Two vertices with the same label are joined by a
  walk in the diagram; cancelling every immediate backtrack leaves a walk that
  does not go back (`FiniteMultigraph.NonBacktracking`, through traversals of
  edges, `FiniteMultigraph.dartTail` and `FiniteMultigraph.dartHead`).
  Ray-injectivity makes its image in `D[Φ; A]` non-backtracking: at each vertex
  the walk arrives and leaves by different edge ends, so by different rays. The
  image is closed, which acyclicity forbids.

Scope:
- **Ray-injectivity is needed on the occurrence-simple reading.** The library reads
  ES2022 Def 2.16's simple ray-linking graph on ray occurrences (`SimpleRayLinks`),
  which lets one ray occurrence carry two links. That reading is the library's own: no
  source defines it. On it the lemma fails even over a forest
  (`ForestImmersion.sharedRay_not_injective`, `Calibration`). On the template-simple
  reading (`TemplateSimpleRayLinks`) it holds without ray-injectivity (#30, finding
  13, checked in Lean outside the library). The proof of Lemma 3.11 says that rays
  "must be uniquely connected".
- **Acyclicity is needed**, as a ray-injective diagram over a dependency graph
  with parallel links can repeat a star
  (`ForestImmersion.repeated_not_acyclic`, `Calibration`).
- **Representative.** The hypothesis is on the diagram's raw presentation
  `δ.raw`, but acyclicity does not depend on the presentation: an equivalence of
  presentations, which can reindex the occurrences, reorder each star's rays and
  rename its variables, carries non-backtracking walks to non-backtracking walks,
  both ways (`DependencyAcyclic.presentationEquiv_iff`). So it is a property of
  the constellation, unlike literal exactness
  (`ExactPresentations.renamed_not_exact`, `Calibration`), and the lemma applies to
  every diagram over a constellation with some acyclic presentation
  (`DiagramOver.vertex_injective_of_acyclicPresentation`).
- **The rest of Lemma 3.11**, that an acyclic constellation has finitely many
  correct saturated diagrams, fails as stated, with no finiteness hypothesis:
  ES2022 Def 2.6 allows a countably infinite support, and an infinite family of
  uncoloured one-ray stars is acyclic, with infinitely many correct saturated
  classes, among ray-injective diagrams and among all diagrams
  (`InfiniteAcyclic.classes_not_finite`, `InfiniteAcyclic.structural_classes_not_finite`,
  `Calibration`). Thesis §62.13 assumes the constellation finite. `DependencyCycles`
  proves the conclusion, counting classes, under bounded support, unique partners and
  correct diagrams
  (`RawConstellation.finiteClasses_of_dependencyAcyclic_of_diagramsCorrect`).
  Unique partners excludes ES2022's own Example 3.10(3), which is acyclic and
  non-deterministic, and §62.13's general statement, for every finite acyclic
  constellation, is not formalised.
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
star it started from. Def 3.9 takes its cycles from ES2022 Def B.8, where a cycle
is any closed path, and Def B.5's paths need not be simple: read literally, going
along a link and back is one, and every constellation with a link is cyclic. That
is an ambiguity of the wording, which this definition resolves as graph theory
usually does and as thesis §C.1.8 states: a cycle's edges are distinct, and
non-backtracking closed walks characterise such cycles (a standard fact, not
formalised here). Positive length excludes §C.1.8's paths of length 0, which are
cycles as printed. -/
def DependencyAcyclic {σ : Signature} (Φ : RawConstellation σ)
    (A : Bool → Nat → Prop) : Prop :=
  ∀ t l : DependencyDart Φ A, DependencyWalk t l → l.head ≠ t.tail

/-! ## Walks in a graph that do not go back -/

namespace FiniteMultigraph

variable {g : FiniteMultigraph}

/-- The vertex a traversal of an edge leaves: its source, or its target when the edge
is traversed backwards. -/
def dartTail (g : FiniteMultigraph) (d : Fin g.edgeCount × Bool) : Fin g.vertexCount :=
  if d.2 then g.target d.1 else g.source d.1

/-- The vertex a traversal of an edge reaches. -/
def dartHead (g : FiniteMultigraph) (d : Fin g.edgeCount × Bool) : Fin g.vertexCount :=
  if d.2 then g.source d.1 else g.target d.1

/-- A traversal goes from one end of its edge to the other. -/
theorem dart_ends (d : Fin g.edgeCount × Bool) :
    (g.dartTail d = g.source d.1 ∧ g.dartHead d = g.target d.1) ∨
      (g.dartTail d = g.target d.1 ∧ g.dartHead d = g.source d.1) := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Traversing an edge back leaves where the traversal arrived. -/
theorem dartTail_reverse (e : Fin g.edgeCount) (b : Bool) :
    g.dartTail (e, !b) = g.dartHead (e, b) := by
  cases b <;> rfl

/-- **A walk that does not go back**, from `u` to `v`, through the traversals `ds`: each
traversal leaves where the previous one arrived, and none traverses back the edge just
traversed. -/
def NonBacktracking (g : FiniteMultigraph) (u v : Fin g.vertexCount) :
    List (Fin g.edgeCount × Bool) → Prop
  | [] => False
  | [d] => g.dartTail d = u ∧ g.dartHead d = v
  | d :: d' :: ds => g.dartTail d = u ∧ g.dartTail d' = g.dartHead d ∧ d' ≠ (d.1, !d.2) ∧
      NonBacktracking g (g.dartHead d) v (d' :: ds)

/-- It leaves `u` by its first traversal. -/
theorem NonBacktracking.start {u v : Fin g.vertexCount} {d : Fin g.edgeCount × Bool}
    {ds : List (Fin g.edgeCount × Bool)} (h : g.NonBacktracking u v (d :: ds)) :
    g.dartTail d = u := by
  cases ds with
  | nil => exact h.1
  | cons _ _ => exact h.1

/-- Prefixing one traversal to a walk that does not go back, cancelling it if the walk
starts by traversing it back. -/
private theorem extendNonBacktracking {u v w : Fin g.vertexCount}
    (d : Fin g.edgeCount × Bool) (hu : g.dartTail d = u) (hv : g.dartHead d = v)
    (ih : v = w ∨ ∃ ds, g.NonBacktracking v w ds) :
    u = w ∨ ∃ ds, g.NonBacktracking u w ds := by
  rcases ih with rfl | ⟨ds, h⟩
  · exact Or.inr ⟨[d], hu, hv⟩
  · cases ds with
    | nil => exact h.elim
    | cons d' ds =>
        by_cases hback : d' = (d.1, !d.2)
        · subst hback
          have hrev : g.dartHead (d.1, !d.2) = u := by
            rw [← hu]
            obtain ⟨e, b⟩ := d
            cases b <;> rfl
          cases ds with
          | nil => exact Or.inl (hrev.symm.trans h.2)
          | cons d'' ds =>
              refine Or.inr ⟨d'' :: ds, ?_⟩
              rw [← hrev]
              exact h.2.2.2
        · refine Or.inr ⟨d :: d' :: ds, hu, h.start.trans hv.symm, hback, ?_⟩
          rw [hv]
          exact h

/-- **Two vertices joined by a walk are equal or joined by a walk that does not go
back**, by cancelling every immediate backtrack. -/
private theorem exists_nonBacktracking {u w : Fin g.vertexCount} (walk : g.Walk u w) :
    u = w ∨ ∃ ds, g.NonBacktracking u w ds := by
  induction walk with
  | refl _ => exact Or.inl rfl
  | step e adjacent _ ih =>
      rcases adjacent with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · exact extendNonBacktracking (e, false) hs.symm ht.symm ih
      · exact extendNonBacktracking (e, true) ht.symm hs.symm ih

end FiniteMultigraph

/-! ## Walks in a diagram -/

section Diagram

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
      δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.dartTail d) := by
  rcases d with ⟨e, b⟩
  cases b
  · exact δ.diagram.presentation.map.preservesSource e
  · exact δ.diagram.presentation.map.preservesTarget e

private theorem imageDart_head (δ : DiagramOver Ψ A)
    (d : Fin δ.diagram.presentation.graph.edgeCount × Bool) :
    (imageDart δ d).head =
      δ.diagram.presentation.map.vertex (δ.diagram.presentation.graph.dartHead d) := by
  rcases d with ⟨e, b⟩
  cases b
  · exact δ.diagram.presentation.map.preservesTarget e
  · exact δ.diagram.presentation.map.preservesSource e

/-- The edge end a traversal leaves by is the port of its tail at the ray it
leaves by. -/
private theorem portAtEdgeSide_tail (δ : DiagramOver Ψ A)
    (d : Fin δ.diagram.presentation.graph.edgeCount × Bool) :
    δ.portAtEdgeSide d.1 d.2 =
      ⟨δ.diagram.presentation.graph.dartTail d, (imageDart δ d).tailPosition⟩ := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

/-- The edge end a traversal arrives by is the port of its head at the ray it
arrives by. -/
private theorem portAtEdgeSide_head (δ : DiagramOver Ψ A)
    (d : Fin δ.diagram.presentation.graph.edgeCount × Bool) :
    δ.portAtEdgeSide d.1 (!d.2) =
      ⟨δ.diagram.presentation.graph.dartHead d, (imageDart δ d).headPosition⟩ := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

/-- Under ray-injectivity, a traversal that does not take its predecessor's edge
back leaves by a different ray from the one its predecessor arrived by, so its
image does not traverse back its predecessor's image. -/
private theorem imageDart_forward (δ : DiagramOver Ψ A) (hinc : δ.IncidencePortInjective)
    {d d' : Fin δ.diagram.presentation.graph.edgeCount × Bool}
    (chain : δ.diagram.presentation.graph.dartTail d' =
      δ.diagram.presentation.graph.dartHead d)
    (forward : d' ≠ (d.1, !d.2)) :
    ¬ (imageDart δ d).Reverses (imageDart δ d') := by
  rintro ⟨-, hpos, -, -⟩
  apply forward
  have hport : δ.portAtEdgeSide d'.1 d'.2 = δ.portAtEdgeSide d.1 (!d.2) := by
    rw [portAtEdgeSide_tail, portAtEdgeSide_head, chain, hpos]
  exact hinc hport

/-- A walk that does not go back, in a ray-injective diagram, maps to a
non-backtracking walk in the dependency graph, from the image of its first traversal
to a traversal that reaches the image of its end. -/
private theorem imageDart_walk (δ : DiagramOver Ψ A) (hinc : δ.IncidencePortInjective) :
    ∀ {u v : Fin δ.diagram.presentation.graph.vertexCount}
      (d : Fin δ.diagram.presentation.graph.edgeCount × Bool)
      (ds : List (Fin δ.diagram.presentation.graph.edgeCount × Bool)),
      δ.diagram.presentation.graph.NonBacktracking u v (d :: ds) →
        ∃ l, DependencyWalk (imageDart δ d) l ∧ l.head = δ.diagram.presentation.map.vertex v
  | _, _, d, [], h => ⟨imageDart δ d, .single _, by rw [imageDart_head, h.2]⟩
  | _, _, d, d' :: ds, h => by
      obtain ⟨l, hw, hl⟩ := imageDart_walk δ hinc d' ds h.2.2.2
      refine ⟨l, .cons ?_ (imageDart_forward δ hinc h.2.1 h.2.2.1) hw, hl⟩
      rw [imageDart_tail, imageDart_head, h.2.1]

/-- **The forest lemma** (ES2022 Lemma 3.11, its first step; thesis §62.12; #124):
over a raw constellation whose dependency graph is acyclic, every ray-injective
diagram is injective on its vertices, so it uses each star at most once. Unlike
§62.12, it does not assume the constellation finite. -/
theorem DiagramOver.vertex_injective_of_acyclic (δ : DiagramOver Ψ A)
    (hacyclic : DependencyAcyclic δ.raw A) (hi : DiagramRayInjective δ) :
    Function.Injective δ.diagram.presentation.map.vertex := by
  intro x y hxy
  rcases FiniteMultigraph.exists_nonBacktracking (δ.diagram.connected.2 x y) with
    h | ⟨_ | ⟨d, ds⟩, hw⟩
  · exact h
  · exact hw.elim
  · exfalso
    obtain ⟨l, hl, hhead⟩ :=
      imageDart_walk δ (δ.incidencePortInjective_of_rayInjective hi) d ds hw
    apply hacyclic _ _ hl
    rw [hhead, imageDart_tail, hw.start]
    exact hxy.symm

end Diagram

/-! ## Acyclicity does not depend on the presentation -/

section Presentations

variable {σ : Signature} {A : Bool → Nat → Prop} {Φ Φ' : RawConstellation σ}

namespace DependencyDart

/-- The ray a traversal leaves by, with its star's index. -/
def tailRay (t : DependencyDart Φ A) : Σ i, IndexedRay Φ i :=
  if t.reverse then ⟨_, t.link.right⟩ else ⟨_, t.link.left⟩

/-- The ray a traversal arrives by, with its star's index. -/
def headRay (t : DependencyDart Φ A) : Σ i, IndexedRay Φ i :=
  if t.reverse then ⟨_, t.link.left⟩ else ⟨_, t.link.right⟩

theorem tail_eq (t : DependencyDart Φ A) : t.tail = t.tailRay.1 := by
  unfold tail tailRay
  cases t.reverse <;> rfl

theorem head_eq (t : DependencyDart Φ A) : t.head = t.headRay.1 := by
  unfold head headRay
  cases t.reverse <;> rfl

theorem tailPosition_eq (t : DependencyDart Φ A) : t.tailPosition = t.tailRay.2.index.val := by
  unfold tailPosition tailRay
  cases t.reverse <;> rfl

theorem headPosition_eq (t : DependencyDart Φ A) : t.headPosition = t.headRay.2.index.val := by
  unfold headPosition headRay
  cases t.reverse <;> rfl

end DependencyDart

namespace RawConstellation.PresentationEquiv

variable (e : Φ.PresentationEquiv Φ')

/-- A ray with its star's index, transported. -/
def rayEnd (x : Σ i, IndexedRay Φ i) : Σ i, IndexedRay Φ' i :=
  ⟨_, e.ray x.2⟩

/-- **Transported rays lie in the same star exactly when the rays do.** -/
theorem rayEnd_index_eq_iff (x y : Σ i, IndexedRay Φ i) :
    (e.rayEnd x).1 = (e.rayEnd y).1 ↔ x.1 = y.1 := by
  constructor
  · intro h
    have hocc : e.occurrence.forward x.2.occurrence = e.occurrence.forward y.2.occurrence :=
      Subtype.ext h
    have := congrArg (fun o => (e.occurrence.backward o).val) hocc
    simp only [e.occurrence.leftInv] at this
    exact this
  · intro h
    change (e.occurrence.forward x.2.occurrence).val = (e.occurrence.forward y.2.occurrence).val
    rw [show x.2.occurrence = y.2.occurrence from Subtype.ext h]

/-- A ray bijection, at equal occurrences, matches positions exactly when it
matches their images. -/
private theorem rays_forward_val_iff {o o' : Φ.Occurrence} (h : o = o')
    (k : Fin (Φ.starAt o).1) (k' : Fin (Φ.starAt o').1) :
    ((e.star o).rays.forward k).val = ((e.star o').rays.forward k').val ↔ k.val = k'.val := by
  subst h
  constructor
  · intro hk
    exact congrArg Fin.val (((e.star o).rays.leftInv k).symm.trans
      ((congrArg (e.star o).rays.backward (Fin.ext hk)).trans ((e.star o).rays.leftInv k')))
  · intro hk
    rw [Fin.ext hk]

/-- **In one star, transported rays are at the same position exactly when the
rays are.** -/
theorem rayEnd_position_eq_iff (x y : Σ i, IndexedRay Φ i) (h : x.1 = y.1) :
    (e.rayEnd x).2.index.val = (e.rayEnd y).2.index.val ↔ x.2.index.val = y.2.index.val :=
  e.rays_forward_val_iff (Subtype.ext h) x.2.position y.2.position

/-- A traversal, transported. -/
def dart (t : DependencyDart Φ A) : DependencyDart Φ' A :=
  ⟨e.edge t.link, t.reverse⟩

theorem dart_tailRay (t : DependencyDart Φ A) : (e.dart t).tailRay = e.rayEnd t.tailRay := by
  obtain ⟨d, rev⟩ := t
  cases rev <;> rfl

theorem dart_headRay (t : DependencyDart Φ A) : (e.dart t).headRay = e.rayEnd t.headRay := by
  obtain ⟨d, rev⟩ := t
  cases rev <;> rfl

theorem dart_tail_head_iff (t u : DependencyDart Φ A) :
    (e.dart u).tail = (e.dart t).head ↔ u.tail = t.head := by
  rw [DependencyDart.tail_eq, DependencyDart.head_eq, DependencyDart.tail_eq,
    DependencyDart.head_eq, e.dart_tailRay, e.dart_headRay]
  exact e.rayEnd_index_eq_iff _ _

theorem dart_head_tail_iff (t u : DependencyDart Φ A) :
    (e.dart u).head = (e.dart t).tail ↔ u.head = t.tail := by
  rw [DependencyDart.tail_eq, DependencyDart.head_eq, DependencyDart.tail_eq,
    DependencyDart.head_eq, e.dart_tailRay, e.dart_headRay]
  exact e.rayEnd_index_eq_iff _ _

/-- **A traversal traverses another back exactly when their transports do.** -/
theorem dart_reverses_iff (t u : DependencyDart Φ A) :
    (e.dart t).Reverses (e.dart u) ↔ t.Reverses u := by
  unfold DependencyDart.Reverses
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' := (e.dart_tail_head_iff t u).mp h1
    have h3' := (e.dart_head_tail_iff t u).mp h3
    rw [DependencyDart.tailPosition_eq, DependencyDart.headPosition_eq, e.dart_tailRay,
      e.dart_headRay] at h2
    rw [DependencyDart.tailPosition_eq, DependencyDart.headPosition_eq, e.dart_tailRay,
      e.dart_headRay] at h4
    rw [DependencyDart.tail_eq, DependencyDart.head_eq] at h1'
    rw [DependencyDart.tail_eq, DependencyDart.head_eq] at h3'
    refine ⟨(e.dart_tail_head_iff t u).mp h1, ?_, (e.dart_head_tail_iff t u).mp h3, ?_⟩
    · rw [DependencyDart.tailPosition_eq, DependencyDart.headPosition_eq]
      exact (e.rayEnd_position_eq_iff _ _ h1').mp h2
    · rw [DependencyDart.tailPosition_eq, DependencyDart.headPosition_eq]
      exact (e.rayEnd_position_eq_iff _ _ h3').mp h4
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' := h1
    have h3' := h3
    rw [DependencyDart.tail_eq, DependencyDart.head_eq] at h1'
    rw [DependencyDart.tail_eq, DependencyDart.head_eq] at h3'
    refine ⟨(e.dart_tail_head_iff t u).mpr h1, ?_, (e.dart_head_tail_iff t u).mpr h3, ?_⟩
    · rw [DependencyDart.tailPosition_eq, DependencyDart.headPosition_eq, e.dart_tailRay,
        e.dart_headRay]
      rw [DependencyDart.tailPosition_eq, DependencyDart.headPosition_eq] at h2
      exact (e.rayEnd_position_eq_iff _ _ h1').mpr h2
    · rw [DependencyDart.tailPosition_eq, DependencyDart.headPosition_eq, e.dart_tailRay,
        e.dart_headRay]
      rw [DependencyDart.tailPosition_eq, DependencyDart.headPosition_eq] at h4
      exact (e.rayEnd_position_eq_iff _ _ h3').mpr h4

/-- **A non-backtracking walk, transported**, is one. -/
theorem dart_walk {t l : DependencyDart Φ A} (h : DependencyWalk t l) :
    DependencyWalk (e.dart t) (e.dart l) := by
  induction h with
  | single t => exact .single _
  | cons chain forward _ ih =>
      exact .cons ((e.dart_tail_head_iff _ _).mpr chain)
        (fun hrev => forward ((e.dart_reverses_iff _ _).mp hrev)) ih

end RawConstellation.PresentationEquiv

/-- **Acyclicity is reflected by an equivalence of presentations**: a cycle in
the original presentation is transported to one in the other. -/
theorem DependencyAcyclic.of_presentationEquiv (e : Φ.PresentationEquiv Φ')
    (h : DependencyAcyclic Φ' A) : DependencyAcyclic Φ A := by
  intro t l hw hcycle
  exact h _ _ (e.dart_walk hw) ((e.dart_head_tail_iff t l).mpr hcycle)

/-- **Acyclicity does not depend on the presentation** (ES2022 Def 3.9): it is
kept by every equivalence of presentations, which can reindex the occurrences,
reorder each star's rays and rename its variables. -/
theorem DependencyAcyclic.presentationEquiv_iff (e : Φ.PresentationEquiv Φ') :
    DependencyAcyclic Φ A ↔ DependencyAcyclic Φ' A :=
  ⟨DependencyAcyclic.of_presentationEquiv e.symm, DependencyAcyclic.of_presentationEquiv e⟩

/-- **Over a constellation**: if some presentation of a diagram's constellation
is acyclic, so is the diagram's own presentation. -/
theorem DiagramOver.raw_acyclic {Ψ : Constellation σ} (δ : DiagramOver Ψ A)
    (hΦ : quotientOfRaw Φ = Ψ) (h : DependencyAcyclic Φ A) : DependencyAcyclic δ.raw A :=
  let ⟨e⟩ := RawConstellation.presentationEquivalent_of_quotient_eq (hΦ.trans δ.identifies.symm)
  (DependencyAcyclic.presentationEquiv_iff e).mp h

/-- **The forest lemma over a constellation**: if some presentation of it is
acyclic, every ray-injective diagram over it is injective on its vertices, whatever
presentation the diagram is built on. -/
theorem DiagramOver.vertex_injective_of_acyclicPresentation {Ψ : Constellation σ}
    (δ : DiagramOver Ψ A) (hΦ : quotientOfRaw Φ = Ψ) (h : DependencyAcyclic Φ A)
    (hi : DiagramRayInjective δ) : Function.Injective δ.diagram.presentation.map.vertex :=
  δ.vertex_injective_of_acyclic (δ.raw_acyclic hΦ h) hi

end Presentations

end TranscendentalSyntax.SourceStellar
