import TranscendentalSyntax.SourceStellarDiagramInvariance

/-!
# Diagram identity by source-labelled undirected graph isomorphism

Eng–Seiller 2022, Definition 2.16, p. 13 explicitly identifies a diagram's
finite graph up to renaming its vertices and edges. Crucially the dependency
multigraph is *undirected*: a renaming may reverse an edge presentation.
This definition preserves both indexed ray endpoints as an **unordered pair**,
instead of imposing an accidental orientation on the source calculus.

No operational finite-model module is imported. The equivalence below is
for a FIXED raw constellation presentation and set of colours. A separate
representative-independence construction is still required to descend to a
quotient-level constellation.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Explicit bijection without assumptions about cardinal equality. -/
structure IndexIso (α β : Type) where
  forward : α → β
  backward : β → α
  leftInv : ∀ x, backward (forward x) = x
  rightInv : ∀ y, forward (backward y) = y

namespace IndexIso

def identity (α : Type) : IndexIso α α where
  forward := id
  backward := id
  leftInv := by intro x; rfl
  rightInv := by intro x; rfl

def symm {α β : Type} (f : IndexIso α β) : IndexIso β α where
  forward := f.backward
  backward := f.forward
  leftInv := f.rightInv
  rightInv := f.leftInv

def trans {α β γ : Type} (f : IndexIso α β)
    (g : IndexIso β γ) : IndexIso α γ where
  forward := g.forward ∘ f.forward
  backward := f.backward ∘ g.backward
  leftInv := by
    intro x
    change f.backward (g.backward (g.forward (f.forward x))) = x
    rw [g.leftInv, f.leftInv]
  rightInv := by
    intro y
    change g.forward (f.forward (f.backward (g.backward y))) = y
    rw [f.rightInv, g.rightInv]

end IndexIso

/-- Reindex diagram ray-occurrence vertices, but preserve *ray positions*. -/
def mapRayPort {g h : FiniteMultigraph}
    (f : IndexIso (Fin g.vertexCount) (Fin h.vertexCount))
    (p : RayPort g) : RayPort h :=
  ⟨f.forward p.vertex, p.position⟩

@[simp] theorem mapRayPort_identity {g : FiniteMultigraph}
    (p : RayPort g) :
    mapRayPort (IndexIso.identity (Fin g.vertexCount)) p = p := by
  cases p
  rfl

@[simp] theorem mapRayPort_symm {g h : FiniteMultigraph}
    (f : IndexIso (Fin g.vertexCount) (Fin h.vertexCount))
    (p : RayPort g) :
    mapRayPort f.symm (mapRayPort f p) = p := by
  cases p with
  | mk v j =>
      simp [mapRayPort, IndexIso.symm, f.leftInv]

@[simp] theorem mapRayPort_comp {g h k : FiniteMultigraph}
    (f : IndexIso (Fin g.vertexCount) (Fin h.vertexCount))
    (j : IndexIso (Fin h.vertexCount) (Fin k.vertexCount))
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
structure DiagramIso {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (δ ε : PresentedDiagram Φ A) where
  vertex : IndexIso
    (Fin δ.presentation.graph.vertexCount)
    (Fin ε.presentation.graph.vertexCount)
  edge : IndexIso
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

namespace DiagramIso

variable {σ : Signature}
  {Φ : RawConstellation σ} {A : Bool → Nat → Prop}

def refl (δ : PresentedDiagram Φ A) : DiagramIso δ δ where
  vertex := IndexIso.identity _
  edge := IndexIso.identity _
  starLabel := by intro v; rfl
  rayLink := by intro e; exact SameUndirectedLink.refl _ _

def symm {δ ε : PresentedDiagram Φ A}
    (h : DiagramIso δ ε) : DiagramIso ε δ where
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
    simpa [mapRayPort_symm, h.edge.rightInv] using k''

def trans {δ ε ζ : PresentedDiagram Φ A}
    (h : DiagramIso δ ε) (k : DiagramIso ε ζ) :
    DiagramIso δ ζ where
  vertex := h.vertex.trans k.vertex
  edge := h.edge.trans k.edge
  starLabel := by
    intro v
    exact (h.starLabel v).trans (k.starLabel (h.vertex.forward v))
  rayLink := by
    intro e
    have h' := SameUndirectedLink.map
      (mapRayPort k.vertex) (h.rayLink e)
    have h'' := SameUndirectedLink.trans h'
      (k.rayLink (h.edge.forward e))
    simpa only [mapRayPort_comp] using h''

end DiagramIso

/-- Diagram identity under vertex and edge renaming, INCLUDING reversal
    of undirected edges; this relation is proved an equivalence, rather
    than assumed by treating diagrams as lists or edge schedules. -/
def diagramSetoid {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) :
    Setoid (PresentedDiagram Φ A) where
  r := fun δ ε => Nonempty (DiagramIso δ ε)
  iseqv := ⟨(fun δ => ⟨DiagramIso.refl δ⟩),
    (fun ⟨h⟩ => ⟨DiagramIso.symm h⟩),
    (fun ⟨h⟩ ⟨k⟩ => ⟨DiagramIso.trans h k⟩)⟩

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
    {δ ε : PresentedDiagram Φ A} (h : DiagramIso δ ε) :
    diagramClassOf δ = diagramClassOf ε :=
  Quotient.sound ⟨h⟩

end TranscendentalSyntax.SourceStellar
