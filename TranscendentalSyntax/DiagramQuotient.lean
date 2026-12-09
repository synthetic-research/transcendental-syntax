import TranscendentalSyntax.ConstellationIdentity
import TranscendentalSyntax.DiagramIdentity

/-!
# Source diagram identity over an alpha-quotiented constellation

A diagram is presented using a raw representative of a *fixed* quotient
constellation; its chosen graph has finitely indexed vertices and edges.
Two such presentations denote the same diagram exactly when a labelled
undirected graph isomorphism preserves star-occurrence labels and ray
positions. Because both raw constellations represent the same alpha
family, the theorem `quotientOfRaw_eq_iff_renaming` ensures independent
bijective source-star renamings between them, and earlier theorems
transport dependency and diagram validity along those renamings.

An isomorphism that fixes every vertex and every edge is the identity
(`DiagramOverIsomorphism.eq_refl`), and an isomorphism keeps adjacency
(`DiagramOverIsomorphism.adjacent`); both were moved here from
`DiagramAutomorphisms` by #58 record 7552934197.

No specific representative is chosen to define the quotient itself.
No implementation semantics or FiniteModel imports occur here.

**Scope:** This formalises one explicit bijective interpretation of
Convention 2.5, which remains ambiguous in Eng–Seiller 2022.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A presentation of a source diagram *over* a specific quotient-level
    constellation. The raw representative is data, never a canonical
    representative chosen silently by the definition. -/
structure DiagramOver {σ : Signature}
    (Ψ : Constellation σ) (A : Bool → Nat → Prop) where
  raw : RawConstellation σ
  identifies : quotientOfRaw raw = Ψ
  diagram : PresentedDiagram raw A

/-- The graph of the diagram's chosen presentation, `δ.diagram.presentation.graph`. -/
abbrev DiagramOver.graph {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) : FiniteMultigraph :=
  δ.diagram.presentation.graph

/-- A labelled graph isomorphism between diagram presentations with
    potentially *different* raw representatives of the same α-constellation.
    The raw star-index equality is guaranteed by the ambient quotient
    constellation; the graph isomorphism need only preserve those indices
    and the two ray positions (up to reversing undirected edges). -/
structure DiagramOverIsomorphism {σ : Signature}
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ ε : DiagramOver Ψ A) where
  vertex : IndexBijection
    (Fin δ.graph.vertexCount)
    (Fin ε.graph.vertexCount)
  edge : IndexBijection
    (Fin δ.graph.edgeCount)
    (Fin ε.graph.edgeCount)
  starLabel : ∀ v,
    δ.diagram.presentation.map.vertex v =
    ε.diagram.presentation.map.vertex (vertex.forward v)
  rayLink : ∀ e,
    SameUndirectedLink
      (mapRayPort vertex (δ.diagram.presentation.leftPort e))
      (mapRayPort vertex (δ.diagram.presentation.rightPort e))
      (ε.diagram.presentation.leftPort (edge.forward e))
      (ε.diagram.presentation.rightPort (edge.forward e))

namespace DiagramOverIsomorphism

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

def refl (δ : DiagramOver Ψ A) : DiagramOverIsomorphism δ δ where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel := by intro v; rfl
  rayLink := by intro e; exact SameUndirectedLink.refl _ _

def symm {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε) : DiagramOverIsomorphism ε δ where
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

def trans {δ ε ζ : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε) (k : DiagramOverIsomorphism ε ζ) :
    DiagramOverIsomorphism δ ζ where
  vertex := h.vertex.trans k.vertex
  edge := h.edge.trans k.edge
  starLabel := by
    intro v
    exact (h.starLabel v).trans (k.starLabel (h.vertex.forward v))
  rayLink := by
    intro e
    have hk := SameUndirectedLink.map
      (mapRayPort k.vertex) (h.rayLink e)
    exact SameUndirectedLink.trans hk
      (k.rayLink (h.edge.forward e))

/-- **An isomorphism that fixes every vertex and every edge is the identity.** -/
theorem eq_refl {δ : DiagramOver Ψ A} (α : DiagramOverIsomorphism δ δ)
    (hv : ∀ v, α.vertex.forward v = v) (he : ∀ e, α.edge.forward e = e) :
    α = DiagramOverIsomorphism.refl δ := by
  cases α with
  | mk vertex edge starLabel rayLink =>
      have h1 : vertex = IndexBijection.identity _ := vertex.eq_identity hv
      have h2 : edge = IndexBijection.identity _ := edge.eq_identity he
      subst h1
      subst h2
      rfl

/-- **An isomorphism keeps adjacency**: it sends the ends of an edge to the ends of its
image, up to reversal. -/
theorem adjacent {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
    {u v : Fin δ.graph.vertexCount} (huv : δ.graph.Adjacent u v) :
    ε.graph.Adjacent (h.vertex.forward u) (h.vertex.forward v) := by
  obtain ⟨e, he⟩ := huv
  refine ⟨h.edge.forward e, ?_⟩
  rcases h.rayLink e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : h.vertex.forward (δ.graph.source e) = ε.graph.source (h.edge.forward e) :=
      congrArg RayPort.vertex h1
    have e2 : h.vertex.forward (δ.graph.target e) = ε.graph.target (h.edge.forward e) :=
      congrArg RayPort.vertex h2
    rcases he with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl ⟨(congrArg h.vertex.forward a1).trans e1, (congrArg h.vertex.forward a2).trans e2⟩
    · exact Or.inr ⟨(congrArg h.vertex.forward a1).trans e2, (congrArg h.vertex.forward a2).trans e1⟩
  · have e1 : h.vertex.forward (δ.graph.source e) = ε.graph.target (h.edge.forward e) :=
      congrArg RayPort.vertex h1
    have e2 : h.vertex.forward (δ.graph.target e) = ε.graph.source (h.edge.forward e) :=
      congrArg RayPort.vertex h2
    rcases he with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inr ⟨(congrArg h.vertex.forward a1).trans e1, (congrArg h.vertex.forward a2).trans e2⟩
    · exact Or.inl ⟨(congrArg h.vertex.forward a1).trans e2, (congrArg h.vertex.forward a2).trans e1⟩

end DiagramOverIsomorphism

/-- Genuine quotient by **both** choices:
    * different α-equivalent representatives of the ambient constellation;
    * different vertex/edge enumerations and orientations of the
      finite labelled undirected diagram.

    The `Nonempty` converts the Type of isomorphism certificates to
    a proposition, as required for a proof-irrelevant quotient setoid. -/
def diagramOverSetoid {σ : Signature}
    (Ψ : Constellation σ) (A : Bool → Nat → Prop) :
    Setoid (DiagramOver Ψ A) where
  r := fun δ ε => Nonempty (DiagramOverIsomorphism δ ε)
  iseqv := ⟨(fun δ => ⟨DiagramOverIsomorphism.refl δ⟩),
    (fun ⟨h⟩ => ⟨DiagramOverIsomorphism.symm h⟩),
    (fun ⟨h⟩ ⟨k⟩ => ⟨DiagramOverIsomorphism.trans h k⟩)⟩

/-- Source-diagram classes are defined directly over an α-constellation;
    constructing this type does not choose any raw representatives. -/
abbrev SourceDiagram {σ : Signature}
    (Ψ : Constellation σ) (A : Bool → Nat → Prop) :=
  Quotient (diagramOverSetoid Ψ A)

def sourceDiagramOf {σ : Signature}
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) : SourceDiagram Ψ A :=
  Quotient.mk (diagramOverSetoid Ψ A) δ

theorem sourceDiagram_eq_of_iso {σ : Signature}
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε) :
    sourceDiagramOf δ = sourceDiagramOf ε :=
  Quotient.sound ⟨h⟩

/-- A source diagram from any raw constellation is interpreted over
    precisely its α-quotient, without discarding its labelled graph. -/
def presentedDiagramOver {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (δ : PresentedDiagram Φ A) :
    DiagramOver (quotientOfRaw Φ) A where
  raw := Φ
  identifies := rfl
  diagram := δ

/-- Changing every source star's variables *independently* gives the
    same source diagram. This quotient equality is now a theorem,
    rather than an identification declared by fiat. -/
theorem renamedDiagram_eq {σ : Signature}
    {Φ : RawConstellation σ} (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    (δ : PresentedDiagram Φ A) :
    sourceDiagramOf
      ({ raw := renameRawConstellation ρ Φ
         identifies := quotientOfRaw_rename Φ ρ
         diagram := δ.rename Φ A ρ } :
         DiagramOver (quotientOfRaw Φ) A) =
    sourceDiagramOf (presentedDiagramOver δ) := by
  apply sourceDiagram_eq_of_iso
  exact {
    vertex := IndexBijection.identity _
    edge := IndexBijection.identity _
    starLabel := by intro v; rfl
    rayLink := by
      intro e
      exact SameUndirectedLink.refl _ _
  }

/-- For any two presentations over the same α-constellation, there
    exist independent bijective star renamings between the raw inputs.
    Thus `DiagramOverIsomorphism` cannot identify semantically unrelated star
    inventories merely by forgetting ray terms. -/
theorem diagramOver_raw_renaming {σ : Signature}
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ ε : DiagramOver Ψ A) :
    ∃ ρ : Nat → VariablePermutation,
      renameRawConstellation ρ δ.raw = ε.raw := by
  apply (quotientOfRaw_eq_iff_renaming δ.raw ε.raw).mp
  exact δ.identifies.trans ε.identifies.symm

end TranscendentalSyntax.SourceStellar
