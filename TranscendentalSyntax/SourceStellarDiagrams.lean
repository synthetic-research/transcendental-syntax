import TranscendentalSyntax.SourceStellarSyntax

/-!
# Source-first stellar dependency and diagram presentations

Eng–Seiller (2022), Definitions 2.11, 2.14 and 2.16. The graph
homomorphism is **primitive** and does not arise from \`StructuralStep\`.

A presented diagram chooses concrete alpha representatives of its
constellation. Independence of that choice, graph-isomorphism quotient,
and exact source saturation are separate proof obligations; this module
does not claim those theorems or a complete diagram API.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A ray containing a colour from a selected set of *signed* colours;
    colours below plain symbols count, as in Definition 2.2. -/
def HasSelectedColour {σ : Signature}
    (A : Bool → Nat → Prop) : Term σ → Prop
  | .var _ => False
  | .app (.plain _) args =>
      ∃ i, HasSelectedColour A (args i)
  | .app (.colour p f _) args =>
      A p f ∨ ∃ i, HasSelectedColour A (args i)

/-- The source-inspired duality judgment (Definition 2.11).
    The two variable sets are freshly renamed into disjoint even/odd
    namespaces *before* first-order unification; a solution is stated
    semantically rather than by appealing to the old executable solver.
    \`A\` can distinguish signed colours. -/
def Dual {σ : Signature} (A : Bool → Nat → Prop)
    (r s : Term σ) : Prop :=
  HasSelectedColour A r ∧
  HasSelectedColour A s ∧
  ∃ θ : Nat → Term σ,
    Term.subst θ (Term.rename (fun x => 2 * x) r) =
    Term.subst θ (Term.opposite
      (Term.rename (fun x => 2 * x + 1) s))

/-- Finite multigraph with independent edge identities: loops and
    parallel edges are representable (Definitions 2.14–2.16). -/
structure FiniteMultigraph where
  vertexCount : Nat
  edgeCount : Nat
  source : Fin edgeCount → Fin vertexCount
  target : Fin edgeCount → Fin vertexCount

namespace FiniteMultigraph

inductive Walk (g : FiniteMultigraph) :
    Fin g.vertexCount → Fin g.vertexCount → Prop where
  | refl (v : Fin g.vertexCount) : Walk g v v
  | step (e : Fin g.edgeCount)
      {u v w : Fin g.vertexCount}
      (adjacent :
        (u = g.source e ∧ v = g.target e) ∨
        (u = g.target e ∧ v = g.source e))
      (tail : Walk g v w) : Walk g u w

/-- Nonempty connected finite multigraph, as specified in Definition
    2.16. Unlike operational reachability, this is independent of any
    particular diagram-building grammar. -/
theorem Walk.trans {g : FiniteMultigraph}
    {u v w : Fin g.vertexCount}
    (p : Walk g u v) (q : Walk g v w) :
    Walk g u w := by
  induction p generalizing w with
  | refl _ => exact q
  | step e adjacent tail ih =>
      exact .step e adjacent (ih q)

theorem Walk.symm {g : FiniteMultigraph}
    {u v : Fin g.vertexCount}
    (p : Walk g u v) : Walk g v u := by
  induction p with
  | refl v => exact .refl v
  | step e adjacent tail ih =>
      apply Walk.trans ih
      refine .step e ?_ (.refl _)
      rcases adjacent with h | h
      · exact Or.inr ⟨h.2.symm, h.1.symm⟩
      · exact Or.inl ⟨h.2.symm, h.1.symm⟩

def Connected (g : FiniteMultigraph) : Prop :=
  0 < g.vertexCount ∧
  ∀ u v : Fin g.vertexCount, Walk g u v

/-- The single vertex graph is connected even with no edges. -/
theorem singleton_connected :
    Connected {
      vertexCount := 1
      edgeCount := 0
      source := Fin.elim0
      target := Fin.elim0
    } := by
  constructor
  · decide
  · intro u v
    have hu : u.val = 0 := by
      have hb : u.val < 1 := by simpa using u.isLt
      omega
    have hv : v.val = 0 := by
      have hb : v.val < 1 := by simpa using v.isLt
      omega
    have heq : u = v := Fin.ext (hu.trans hv.symm)
    subst v
    exact Walk.refl _

end FiniteMultigraph

/-- A ray at a named constellation index carries its actual finite
    position and its lookup witness. Equal rays at distinct positions
    remain distinct (Definitions 2.3 and 2.6). -/
structure IndexedRay {σ : Signature}
    (Φ : RawConstellation σ) (starIndex : Nat) where
  count : Nat
  star : Star σ count
  found : Φ starIndex = some ⟨count, star⟩
  index : Fin count

def IndexedRay.value {σ : Signature} {Φ : RawConstellation σ}
    {i : Nat} (r : IndexedRay Φ i) : Term σ :=
  r.star r.index

/-- One labelled edge of the (possibly infinite) dependency multigraph.
    The two rays and their duality witness are part of the edge data,
    so distinct ray-pairs yield distinct parallel edges. We do not
    collapse them to a Boolean adjacency test (Definition 2.14). -/
structure DependencyEdge {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) where
  source : Nat
  target : Nat
  left : IndexedRay Φ source
  right : IndexedRay Φ target
  dual : Dual A left.value right.value

/-- A finite graph homomorphism into the dependency multigraph. Mapping
    edge identities as well as vertices is essential: different edges
    between the same stars may select different rays (Definition 2.16). -/
structure GraphHomomorphism {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (g : FiniteMultigraph) where
  vertex : Fin g.vertexCount → Nat
  vertexDefined : ∀ v, Occurs Φ (vertex v)
  edge : Fin g.edgeCount → DependencyEdge Φ A
  preservesSource : ∀ e, (edge e).source = vertex (g.source e)
  preservesTarget : ∀ e, (edge e).target = vertex (g.target e)

/-- Presentation of a source diagram as a finite graph homomorphism,
    with no assumed generation schedule or implementation indexes. -/
structure DiagramPresentation {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) where
  graph : FiniteMultigraph
  map : GraphHomomorphism Φ A graph

/-- Ray vertices in the *diagram*, indexed by diagram occurrence rather
    than conflating two equal copies of one catalogue star. -/
structure RayPort (g : FiniteMultigraph) where
  vertex : Fin g.vertexCount
  position : Nat
  deriving DecidableEq

def DiagramPresentation.leftPort {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramPresentation Φ A)
    (e : Fin δ.graph.edgeCount) : RayPort δ.graph :=
  ⟨δ.graph.source e, (δ.map.edge e).left.index.val⟩

def DiagramPresentation.rightPort {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramPresentation Φ A)
    (e : Fin δ.graph.edgeCount) : RayPort δ.graph :=
  ⟨δ.graph.target e, (δ.map.edge e).right.index.val⟩

/-- The simple **ray-link graph** condition from Definition 2.16:
    no ray-vertex loop, no repeated unordered pair. This deliberately
    does NOT require port degree at most one. -/
def SimpleRayLinks {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramPresentation Φ A) : Prop :=
  (∀ e, δ.leftPort e ≠ δ.rightPort e) ∧
  ∀ e f, e ≠ f →
    ¬ ((δ.leftPort e = δ.leftPort f ∧
        δ.rightPort e = δ.rightPort f) ∨
       (δ.leftPort e = δ.rightPort f ∧
        δ.rightPort e = δ.leftPort f))

/-- Source-level diagram formation for a *chosen raw presentation*:
    graph homomorphism, nonempty connected domain, and simple ray-link
    graph. Its relationship to alpha-quotiented constellations awaits a
    representative-independence theorem. -/
structure PresentedDiagram {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) where
  presentation : DiagramPresentation Φ A
  connected : presentation.graph.Connected
  rayLinksSimple : SimpleRayLinks presentation

end TranscendentalSyntax.SourceStellar
