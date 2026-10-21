import TranscendentalSyntax.Diagrams
import TranscendentalSyntax.ConstellationIdentity
import TranscendentalSyntax.Indexing

/-!
# Diagram identity

When two diagram presentations denote the same diagram (ES2022 Def 2.16,
graphs up to renaming; thesis §49.20): transport along α-renaming of the raw
stars, labelled undirected graph isomorphism, and the induced action on
isomorphism classes.

This module merges `DiagramRenaming`, `DiagramIsomorphism`, `DiagramClassRenaming` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## Diagram transport across bijective changes of source-star representatives

The graph domain, occurrence map, edge identities, ray indices, and
simple-ray-link condition are unchanged by independent alpha-renaming
of the raw star presentation. This is a substantive descent theorem
under the explicitly chosen bijective interpretation of α-equivalence.

This is not yet invariance under graph isomorphism, arbitrary quotient
representatives, or the source's extension/saturation relation.
-/

namespace TranscendentalSyntax.SourceStellar

def IndexedRay.rename {σ : Signature}
    (Φ : RawConstellation σ) (ρ : Nat → VariablePermutation)
    {i : Nat} (r : IndexedRay Φ i) :
    IndexedRay (renameRawConstellation ρ Φ) i :=
  { count := r.count
    star := renameStar (ρ i).forward r.star
    found := by
      simp [renameRawConstellation, renameRawStar, r.found]
    index := r.index }

/-- The selected ray value is renamed without changing its index. -/
theorem IndexedRay.rename_value {σ : Signature}
    (Φ : RawConstellation σ) (ρ : Nat → VariablePermutation)
    {i : Nat} (r : IndexedRay Φ i) :
    (r.rename Φ ρ).value = Term.rename (ρ i).forward r.value := rfl

/-- Transport source dependency edges with their semantic duality
    certificates; the edge identity is not inferred from the unifier. -/
def DependencyEdge.rename {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    (e : DependencyEdge Φ A) :
    DependencyEdge (renameRawConstellation ρ Φ) A :=
  { source := e.source
    target := e.target
    left := e.left.rename Φ ρ
    right := e.right.rename Φ ρ
    dual := by
      change Dual A
        (Term.rename (ρ e.source).forward e.left.value)
        (Term.rename (ρ e.target).forward e.right.value)
      exact dual_rename A e.left.value e.right.value
        (ρ e.source) (ρ e.target) e.dual }

/-- A ray of a renamed constellation is a renamed ray of the original. -/
def IndexedRay.unrename {σ : Signature}
    (Φ : RawConstellation σ) (ρ : Nat → VariablePermutation)
    {i : Nat} (r : IndexedRay (renameRawConstellation ρ Φ) i) :
    IndexedRay Φ i :=
  { count := r.count
    star := renameStar (ρ i).backward r.star
    found := (congrFun (renameRawConstellation_symm ρ Φ) i).symm.trans
      (congrArg (Option.map (renameRawStar (ρ i).symm)) r.found)
    index := r.index }

/-- Renaming back renames the ray's value back. -/
theorem IndexedRay.unrename_value {σ : Signature}
    (Φ : RawConstellation σ) (ρ : Nat → VariablePermutation)
    {i : Nat} (r : IndexedRay (renameRawConstellation ρ Φ) i) :
    (r.unrename Φ ρ).value = Term.rename (ρ i).backward r.value := rfl

/-- A dependency edge of a renamed constellation is a renamed edge of the
    original, with its duality certificate transported back. -/
def DependencyEdge.unrename {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    (e : DependencyEdge (renameRawConstellation ρ Φ) A) :
    DependencyEdge Φ A :=
  { source := e.source
    target := e.target
    left := e.left.unrename Φ ρ
    right := e.right.unrename Φ ρ
    dual := by
      change Dual A
        (Term.rename (ρ e.source).backward e.left.value)
        (Term.rename (ρ e.target).backward e.right.value)
      exact dual_rename A e.left.value e.right.value
        (ρ e.source).symm (ρ e.target).symm e.dual }

/-- An independently defined graph homomorphism remains one when every
    source star changes its raw variable names bijectively. -/
def GraphHomomorphism.rename {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    {g : FiniteMultigraph} (m : GraphHomomorphism Φ A g) :
    GraphHomomorphism (renameRawConstellation ρ Φ) A g :=
  { vertex := m.vertex
    vertexDefined := by
      intro v
      exact (occurs_rename_iff Φ ρ (m.vertex v)).mpr
        (m.vertexDefined v)
    edge := fun e => (m.edge e).rename Φ A ρ
    preservesSource := m.preservesSource
    preservesTarget := m.preservesTarget }

def DiagramPresentation.rename {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    (δ : DiagramPresentation Φ A) :
    DiagramPresentation (renameRawConstellation ρ Φ) A :=
  { graph := δ.graph
    map := δ.map.rename Φ A ρ }

@[simp] theorem DiagramPresentation.rename_leftPort {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    (δ : DiagramPresentation Φ A)
    (e : Fin δ.graph.edgeCount) :
    (δ.rename Φ A ρ).leftPort e = δ.leftPort e := rfl

@[simp] theorem DiagramPresentation.rename_rightPort {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    (δ : DiagramPresentation Φ A)
    (e : Fin δ.graph.edgeCount) :
    (δ.rename Φ A ρ).rightPort e = δ.rightPort e := rfl

/-- The simple-ray-link condition is unaffected by changing variable
    names in the stars: it refers to diagram vertices and ray positions. -/
theorem simpleRayLinks_rename {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    (δ : DiagramPresentation Φ A)
    (hs : SimpleRayLinks δ) :
    SimpleRayLinks (δ.rename Φ A ρ) := by
  constructor
  · intro e
    exact hs.1 e
  · intro e f hef
    exact hs.2 e f hef

/-- Source formation is preserved: this transports the whole graph
    homomorphism and its proofs, not merely a finite equation result. -/
def PresentedDiagram.rename {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    (δ : PresentedDiagram Φ A) :
    PresentedDiagram (renameRawConstellation ρ Φ) A :=
  { presentation := δ.presentation.rename Φ A ρ
    connected := δ.connected
    rayLinksSimple :=
      simpleRayLinks_rename Φ A ρ δ.presentation δ.rayLinksSimple }

end TranscendentalSyntax.SourceStellar


/-!
## Diagram identity by source-labelled undirected graph isomorphism

Eng–Seiller 2022, Definition 2.16, p. 13 explicitly identifies a diagram's
finite graph up to renaming its vertices and edges. Crucially the dependency
multigraph is *undirected*: a renaming may reverse an edge presentation.
This definition preserves both indexed ray endpoints as an **unordered pair**,
instead of imposing an accidental orientation on the source calculus.

The equivalence below is
for a FIXED raw constellation presentation and set of colours. A separate
representative-independence construction is still required to descend to a
quotient-level constellation.
-/

namespace TranscendentalSyntax.SourceStellar



/-- Reindex diagram ray-occurrence vertices, but preserve *ray positions*. -/
def mapRayPort {g h : FiniteMultigraph}
    (f : IndexBijection (Fin g.vertexCount) (Fin h.vertexCount))
    (p : RayPort g) : RayPort h :=
  ⟨f.forward p.vertex, p.position⟩

@[simp] theorem mapRayPort_identity {g : FiniteMultigraph}
    (p : RayPort g) :
    mapRayPort (IndexBijection.identity (Fin g.vertexCount)) p = p := by
  cases p
  rfl

@[simp] theorem mapRayPort_symm {g h : FiniteMultigraph}
    (f : IndexBijection (Fin g.vertexCount) (Fin h.vertexCount))
    (p : RayPort g) :
    mapRayPort f.symm (mapRayPort f p) = p := by
  cases p with
  | mk v j =>
      exact congrArg (fun w : Fin g.vertexCount => (⟨w, j⟩ : RayPort g)) (f.leftInv v)

@[simp] theorem mapRayPort_comp {g h k : FiniteMultigraph}
    (f : IndexBijection (Fin g.vertexCount) (Fin h.vertexCount))
    (j : IndexBijection (Fin h.vertexCount) (Fin k.vertexCount))
    (p : RayPort g) :
    mapRayPort (f.trans j) p =
      mapRayPort j (mapRayPort f p) := rfl

/-- An unoriented link remembers its two ray ports with no chosen
    direction, exactly as required for labelled *undirected* graphs. -/
def SameUndirectedLink {α : Type} (a b c d : α) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

namespace SameUndirectedLink

theorem refl {α : Type} (a b : α) :
    SameUndirectedLink a b a b := Or.inl ⟨rfl, rfl⟩

theorem symm {α : Type} {a b c d : α}
    (h : SameUndirectedLink a b c d) :
    SameUndirectedLink c d a b := by
  rcases h with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · exact Or.inl ⟨hac.symm, hbd.symm⟩
  · exact Or.inr ⟨hbc.symm, had.symm⟩

theorem trans {α : Type} {a b c d e f : α}
    (h : SameUndirectedLink a b c d)
    (k : SameUndirectedLink c d e f) :
    SameUndirectedLink a b e f := by
  rcases h with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · rcases k with ⟨hce, hdf⟩ | ⟨hcf, hde⟩
    · exact Or.inl ⟨hac.trans hce, hbd.trans hdf⟩
    · exact Or.inr ⟨hac.trans hcf, hbd.trans hde⟩
  · rcases k with ⟨hce, hdf⟩ | ⟨hcf, hde⟩
    · exact Or.inr ⟨had.trans hdf, hbc.trans hce⟩
    · exact Or.inl ⟨had.trans hde, hbc.trans hcf⟩

theorem map {α β : Type} (f : α → β) {a b c d : α}
    (h : SameUndirectedLink a b c d) :
    SameUndirectedLink (f a) (f b) (f c) (f d) := by
  rcases h with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · exact Or.inl ⟨congrArg f hac, congrArg f hbd⟩
  · exact Or.inr ⟨congrArg f had, congrArg f hbc⟩

end SameUndirectedLink

/-- An isomorphism of source **labelled undirected diagrams**. This is
    independent of how the underlying finite graph happened to be
    represented by natural-number vertex and edge indices.

    \`vertex\` and \`edge\` are bijections. The star occurrence label
    (constellation index) is preserved. Each edge's two *ray ports*
    are preserved up to flipping orientation. Port labels include the
    ray index and the graph vertex, so graph incidence follows. -/
structure DiagramIsomorphism {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (δ ε : PresentedDiagram Φ A) where
  vertex : IndexBijection
    (Fin δ.presentation.graph.vertexCount)
    (Fin ε.presentation.graph.vertexCount)
  edge : IndexBijection
    (Fin δ.presentation.graph.edgeCount)
    (Fin ε.presentation.graph.edgeCount)
  starLabel : ∀ v,
    δ.presentation.map.vertex v =
    ε.presentation.map.vertex (vertex.forward v)
  rayLink : ∀ e,
    SameUndirectedLink
      (mapRayPort vertex (δ.presentation.leftPort e))
      (mapRayPort vertex (δ.presentation.rightPort e))
      (ε.presentation.leftPort (edge.forward e))
      (ε.presentation.rightPort (edge.forward e))

namespace DiagramIsomorphism

variable {σ : Signature}
  {Φ : RawConstellation σ} {A : Bool → Nat → Prop}

def refl (δ : PresentedDiagram Φ A) : DiagramIsomorphism δ δ where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel := by intro v; rfl
  rayLink := by intro e; exact SameUndirectedLink.refl _ _

def symm {δ ε : PresentedDiagram Φ A}
    (h : DiagramIsomorphism δ ε) : DiagramIsomorphism ε δ where
  vertex := h.vertex.symm
  edge := h.edge.symm
  starLabel := by
    intro v
    have k := h.starLabel (h.vertex.backward v)
    rw [h.vertex.rightInv] at k
    exact k.symm
  rayLink := by
    intro e
    have k := h.rayLink (h.edge.backward e)
    have k' := SameUndirectedLink.map
      (mapRayPort h.vertex.symm) k
    have k'' := SameUndirectedLink.symm k'
    simp [mapRayPort_symm, h.edge.rightInv] at k''
    exact k''

def trans {δ ε ζ : PresentedDiagram Φ A}
    (h : DiagramIsomorphism δ ε) (k : DiagramIsomorphism ε ζ) :
    DiagramIsomorphism δ ζ where
  vertex := h.vertex.trans k.vertex
  edge := h.edge.trans k.edge
  starLabel := by
    intro v
    exact (h.starLabel v).trans (k.starLabel (h.vertex.forward v))
  rayLink := by
    intro e
    have h' := SameUndirectedLink.map
      (mapRayPort k.vertex) (h.rayLink e)
    exact SameUndirectedLink.trans h'
      (k.rayLink (h.edge.forward e))

end DiagramIsomorphism

/-- Diagram identity under vertex and edge renaming, INCLUDING reversal
    of undirected edges; this relation is proved an equivalence, rather
    than assumed by treating diagrams as lists or edge schedules. -/
def diagramSetoid {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) :
    Setoid (PresentedDiagram Φ A) where
  r := fun δ ε => Nonempty (DiagramIsomorphism δ ε)
  iseqv := ⟨(fun δ => ⟨DiagramIsomorphism.refl δ⟩),
    (fun ⟨h⟩ => ⟨DiagramIsomorphism.symm h⟩),
    (fun ⟨h⟩ ⟨k⟩ => ⟨DiagramIsomorphism.trans h k⟩)⟩

/-- Diagram isomorphism classes for a *fixed raw* constellation. -/
abbrev DiagramClass {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) :=
  Quotient (diagramSetoid Φ A)

def diagramClassOf {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (δ : PresentedDiagram Φ A) : DiagramClass Φ A :=
  Quotient.mk (diagramSetoid Φ A) δ

theorem diagramClass_eq_of_iso {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    {δ ε : PresentedDiagram Φ A} (h : DiagramIsomorphism δ ε) :
    diagramClassOf δ = diagramClassOf ε :=
  Quotient.sound ⟨h⟩

end TranscendentalSyntax.SourceStellar


/-!
## Descent of source diagram isomorphism along α-representative changes

A bijective variable renaming can be chosen independently for every
source-star index. It preserves each dependency label's ray *index*,
the source graph homomorphism and link-incidence. Therefore changing the
raw representatives also acts on the diagram isomorphism quotient.

This is a mathematically defined action between quotients indexed by
raw constellation presentations. The remaining quotient over *all*
presentations of a fixed alpha-constellation is NOT constructed here.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Labelled, unoriented diagram isomorphism is stable under independent
    source-star α-renamings. No requirement for edge orientation is added. -/
def DiagramIsomorphism.rename {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    {δ ε : PresentedDiagram Φ A}
    (i : DiagramIsomorphism δ ε) :
    DiagramIsomorphism (δ.rename Φ A ρ) (ε.rename Φ A ρ) where
  vertex := i.vertex
  edge := i.edge
  starLabel := by
    intro v
    exact i.starLabel v
  rayLink := by
    intro e
    exact i.rayLink e

/-- A rigorously well-defined map on **isomorphism classes**, rather
    than a function defined on arbitrary representative edge lists. -/
def renameDiagramClass {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    (d : DiagramClass Φ A) :
    DiagramClass (renameRawConstellation ρ Φ) A :=
  Quotient.liftOn d
    (fun δ => diagramClassOf (δ.rename Φ A ρ))
    (by
      intro δ ε h
      obtain ⟨i⟩ := h
      exact diagramClass_eq_of_iso (i.rename Φ A ρ))

end TranscendentalSyntax.SourceStellar
