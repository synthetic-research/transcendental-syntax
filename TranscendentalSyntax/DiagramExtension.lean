import TranscendentalSyntax.DiagramQuotient

/-!
# Source diagram extension preorder and structural saturation

Eng–Seiller 2022, Definition 2.19 and Proposition 2.20.

The source extension relation is an injective labelled subgraph
embedding (up to undirected orientation). It permits additional vertices
(repeated occurrences of source stars) and additional edges, and does
not presume a particular construction schedule. This is intentionally
not an operational structural-growth grammar.

Because source diagrams are quotient classes under graph isomorphism
and independent bijective alpha-renamings, we define extension using
representatives, prove that it is independent of those representatives,
and prove the reflexive and transitive laws *on the quotient itself*.
-/

namespace TranscendentalSyntax.SourceStellar

/-- An embedding, not necessarily surjective, of independent index
    sets. This permits proper graph extensions. -/
structure IndexEmbedding (α β : Type) where
  forward : α → β
  injective : Function.Injective forward

namespace IndexEmbedding

def identity (α : Type) : IndexEmbedding α α where
  forward := id
  injective := by intro a b h; exact h

def trans {α β γ : Type}
    (f : IndexEmbedding α β) (g : IndexEmbedding β γ) :
    IndexEmbedding α γ where
  forward := g.forward ∘ f.forward
  injective := by
    intro a b h
    exact f.injective (g.injective h)

def ofBijection {α β : Type}
    (f : IndexBijection α β) : IndexEmbedding α β where
  forward := f.forward
  injective := by
    intro a b h
    have k := congrArg f.backward h
    simpa only [f.leftInv] using k

end IndexEmbedding

/-- Transport ray-index occurrences along an injective map of graph
    vertices. Ray positions remain unchanged. -/
def mapPortBy {g h : FiniteMultigraph}
    (f : Fin g.vertexCount → Fin h.vertexCount)
    (p : RayPort g) : RayPort h :=
  ⟨f p.vertex, p.position⟩

@[simp] theorem mapPortBy_comp {g h k : FiniteMultigraph}
    (f : Fin g.vertexCount → Fin h.vertexCount)
    (j : Fin h.vertexCount → Fin k.vertexCount)
    (p : RayPort g) :
    mapPortBy (j ∘ f) p = mapPortBy j (mapPortBy f p) := rfl

/-- A source-labelled *subgraph* embedding. Vertex and edge maps are
    injective, rather than surjective, and ray links are preserved as
    unordered port pairs, allowing arbitrary edge orientation. -/
structure DiagramEmbedding {σ : Signature}
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ ε : DiagramOver Ψ A) where
  vertex : IndexEmbedding
    (Fin δ.diagram.presentation.graph.vertexCount)
    (Fin ε.diagram.presentation.graph.vertexCount)
  edge : IndexEmbedding
    (Fin δ.diagram.presentation.graph.edgeCount)
    (Fin ε.diagram.presentation.graph.edgeCount)
  starLabel : ∀ v,
    δ.diagram.presentation.map.vertex v =
    ε.diagram.presentation.map.vertex (vertex.forward v)
  rayLink : ∀ e,
    SameUndirectedLink
      (mapPortBy vertex.forward (δ.diagram.presentation.leftPort e))
      (mapPortBy vertex.forward (δ.diagram.presentation.rightPort e))
      (ε.diagram.presentation.leftPort (edge.forward e))
      (ε.diagram.presentation.rightPort (edge.forward e))

namespace DiagramEmbedding

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

def refl (δ : DiagramOver Ψ A) : DiagramEmbedding δ δ where
  vertex := IndexEmbedding.identity _
  edge := IndexEmbedding.identity _
  starLabel := by intro v; rfl
  rayLink := by intro e; exact SameUndirectedLink.refl _ _

def ofIsomorphism {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε) : DiagramEmbedding δ ε where
  vertex := IndexEmbedding.ofBijection h.vertex
  edge := IndexEmbedding.ofBijection h.edge
  starLabel := h.starLabel
  rayLink := h.rayLink

def trans {δ ε ζ : DiagramOver Ψ A}
    (f : DiagramEmbedding δ ε)
    (g : DiagramEmbedding ε ζ) :
    DiagramEmbedding δ ζ where
  vertex := f.vertex.trans g.vertex
  edge := f.edge.trans g.edge
  starLabel := by
    intro v
    exact (f.starLabel v).trans (g.starLabel (f.vertex.forward v))
  rayLink := by
    intro e
    have h1 := SameUndirectedLink.map
      (mapPortBy g.vertex.forward) (f.rayLink e)
    exact SameUndirectedLink.trans h1
      (g.rayLink (f.edge.forward e))

end DiagramEmbedding

/-- Definition 2.19 on the *combined quotient*: some (hence, by the
    next theorem, every) choices of source diagram representatives
    admit a labelled injective subgraph embedding. -/
def SourceExtension {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (d e : SourceDiagram Ψ A) : Prop :=
  ∃ δ ε : DiagramOver Ψ A,
    sourceDiagramOf δ = d ∧
    sourceDiagramOf ε = e ∧
    Nonempty (DiagramEmbedding δ ε)

/-- The existential definition of extension is **independent of any**
    chosen raw constellation or graph indexing representative. -/
theorem sourceExtension_all_presentations
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {d e : SourceDiagram Ψ A}
    (hext : SourceExtension d e)
    (δ ε : DiagramOver Ψ A)
    (hδ : sourceDiagramOf δ = d)
    (hε : sourceDiagramOf ε = e) :
    Nonempty (DiagramEmbedding δ ε) := by
  obtain ⟨δ', ε', hd', he', ⟨f⟩⟩ := hext
  have hid : sourceDiagramOf δ = sourceDiagramOf δ' :=
    hδ.trans hd'.symm
  have hie : sourceDiagramOf ε' = sourceDiagramOf ε :=
    he'.trans hε.symm
  obtain ⟨i⟩ : Nonempty (DiagramOverIsomorphism δ δ') :=
    Quotient.exact hid
  obtain ⟨j⟩ : Nonempty (DiagramOverIsomorphism ε' ε) :=
    Quotient.exact hie
  exact ⟨(DiagramEmbedding.ofIsomorphism i).trans
    (f.trans (DiagramEmbedding.ofIsomorphism j))⟩

theorem sourceExtension_refl
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (d : SourceDiagram Ψ A) :
    SourceExtension d d := by
  induction d using Quotient.inductionOn with
  | _ δ =>
      exact ⟨δ, δ, rfl, rfl, ⟨DiagramEmbedding.refl δ⟩⟩

theorem sourceExtension_trans
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {d e f : SourceDiagram Ψ A}
    (hde : SourceExtension d e)
    (hef : SourceExtension e f) :
    SourceExtension d f := by
  obtain ⟨δ, ε, hd, he, ⟨p⟩⟩ := hde
  obtain ⟨ε', ζ, he', hf, ⟨q⟩⟩ := hef
  have bridge : Nonempty (DiagramEmbedding ε ε') :=
    sourceExtension_all_presentations
      (d := e) (e := e)
      (sourceExtension_refl e) ε ε' he he'
  obtain ⟨b⟩ := bridge
  exact ⟨δ, ζ, hd, hf, ⟨p.trans (b.trans q)⟩⟩

/-- Proposition 2.20: source structural extension is reflexive and
    transitive *on the quotient*. No order-library or computational
    instance is needed to express the theorem. -/
theorem sourceExtension_preorder {σ : Signature}
    (Ψ : Constellation σ) (A : Bool → Nat → Prop) :
    (∀ d : SourceDiagram Ψ A, SourceExtension d d) ∧
    (∀ d e f : SourceDiagram Ψ A,
      SourceExtension d e → SourceExtension e f → SourceExtension d f) := by
  constructor
  · exact sourceExtension_refl
  · intro d e f hde hef
    exact sourceExtension_trans hde hef

/-- Definition 2.19: saturation is maximality under the **source**
    extension relation. No finite-bound search, decidability, or
    premature claim of algorithmic completeness is imposed.
    On this occurrence-indexed carrier it is degenerate: see
    `not_structurallySaturated_of_edge` in `PermissiveSaturation`. -/
def StructurallySaturated {σ : Signature}
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (d : SourceDiagram Ψ A) : Prop :=
  ∀ e, SourceExtension d e → SourceExtension e d

end TranscendentalSyntax.SourceStellar
