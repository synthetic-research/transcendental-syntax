import TranscendentalSyntax.Diagrams
import TranscendentalSyntax.ConstellationRenaming

/-!
# Diagram transport across bijective changes of source-star representatives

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
