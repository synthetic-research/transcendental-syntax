import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.ContractionGraph

/-!
# Exactly which witnesses complete a residual source dependency map?

The previously proved graph contraction, numeric reindexing,
occurrence-specific source-star materialisation and edge-end provenance
do not automatically imply source `Dual` of substituted rays.
Indeed `DualitySubstitutionCounterexample` proves that source duality
can fail under an *arbitrary* substitution.

This file gives an honest **conditional assembly** of a complete new
source `PresentedDiagram`. Its input is:
  (1) a candidate new raw source constellation and a source label for
      each contracted and reindexed graph vertex;
  (2) a genuine `IndexedRay` in that source constellation at each end
      of every surviving graph edge;
  (3) a **new** duality witness for those two resulting source rays;
  (4) faithful ray-position tracing: if two new edge-end ports coincide,
      they came from the same original occurrence-ray port.

With old ray injectivity, (4) implies the new ray-link graph is simple.
All graph and homomorphism proofs are then constructed, not assumed.

Crucially, the input of this structure is **not** obtained by copying
the old source `DependencyEdge.dual`. `contractEdgeRealisation`
(`ContractionResidual`) constructs these witnesses for a principal
contraction step.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- A realisation of every surviving source dependency edge after
contraction into a candidate new source constellation. There is one
proof obligation per *indexed edge identity*, never just per distinct
underlying equation or per unordered star pair. -/
structure DiagramOver.ResidualEdgeRealisation
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (Φ' : RawConstellation σ) where
  vertexLabel : Fin indices.vertexCount → Nat
  vertexDefined : ∀ v, Occurs Φ' (vertexLabel v)
  selectedRay : (e : Fin indices.edgeCount) → (side : Bool) →
    IndexedRay Φ'
      (vertexLabel
        (if side then indices.toFiniteMultigraph.target e
          else indices.toFiniteMultigraph.source e))
  duality : ∀ e,
    Dual A (selectedRay e false).value (selectedRay e true).value
  reflectsOldPort :
    ∀ (e f : Fin indices.edgeCount) (s t : Bool),
      (⟨if s then indices.toFiniteMultigraph.target e
            else indices.toFiniteMultigraph.source e,
          (selectedRay e s).index.val⟩ :
        RayPort indices.toFiniteMultigraph) =
      (⟨if t then indices.toFiniteMultigraph.target f
            else indices.toFiniteMultigraph.source f,
          (selectedRay f t).index.val⟩ :
        RayPort indices.toFiniteMultigraph) →
      δ.portAtEdgeSide (indices.edge.forward e).val s =
        δ.portAtEdgeSide (indices.edge.forward f).val t

/-- The actual new source ray port at one surviving edge end. Its
vertex is the *new* graph vertex and its ray position is a valid
index of an actual new source star, witnessed by `selectedRay`. -/
def DiagramOver.ResidualEdgeRealisation.endPort
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (r : δ.ResidualEdgeRealisation e₀ indices Φ')
    (e : Fin indices.edgeCount) (side : Bool) :
    RayPort indices.toFiniteMultigraph :=
  ⟨if side then indices.toFiniteMultigraph.target e
      else indices.toFiniteMultigraph.source e,
    (r.selectedRay e side).index.val⟩

/-- The source graph's ray-injectivity, together with exact reflection
of new port coincidences to old occurrence ports, guarantees the
rewritten link endpoints are still injective, even if some remaining
edge has become a *graph self-loop*. -/
theorem DiagramOver.ResidualEdgeRealisation.endPort_injective
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (r : δ.ResidualEdgeRealisation e₀ indices Φ')
    (hi : DiagramRayInjective δ) :
    Function.Injective
      (fun es : Fin indices.edgeCount × Bool =>
        r.endPort es.1 es.2) := by
  intro x y h
  rcases x with ⟨e,s⟩
  rcases y with ⟨f,t⟩
  have hp : δ.portAtEdgeSide (indices.edge.forward e).val s =
      δ.portAtEdgeSide (indices.edge.forward f).val t :=
    r.reflectsOldPort e f s t h
  have hpairs :
      ((indices.edge.forward e).val, s) =
      ((indices.edge.forward f).val, t) := by
    apply δ.incidencePortInjective_of_rayInjective hi
    exact hp
  have heq : indices.edge.forward e = indices.edge.forward f :=
    Subtype.ext (congrArg Prod.fst hpairs)
  have he : e = f := by
    have hb := congrArg indices.edge.backward heq
    simpa [indices.edge.leftInv] using hb
  have hs : s = t := congrArg Prod.snd hpairs
  cases he
  cases hs
  rfl

/-- Build a genuine source multigraph homomorphism: every surviving
edge points into an *actual* source-star membership at both graph
endpoints, and its selected rays are *proven dual* in the new
constellation. -/
def DiagramOver.ResidualEdgeRealisation.toHomomorphism
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (r : δ.ResidualEdgeRealisation e₀ indices Φ') :
    GraphHomomorphism Φ' A indices.toFiniteMultigraph where
  vertex := r.vertexLabel
  vertexDefined := r.vertexDefined
  edge := fun e => {
    source := r.vertexLabel (indices.toFiniteMultigraph.source e)
    target := r.vertexLabel (indices.toFiniteMultigraph.target e)
    left := r.selectedRay e false
    right := r.selectedRay e true
    dual := r.duality e
  }
  preservesSource := by intro e; rfl
  preservesTarget := by intro e; rfl

/-- Once the *genuinely missing edge witnesses* have been supplied,
all remaining diagram formation conditions—connection, source/target
homomorphism and simple ray links—follow from the already proved
carrier and original ray-injectivity. This is a precise conditional
construction, not a theorem that those witnesses always exist. -/
def DiagramOver.ResidualEdgeRealisation.toPresentedDiagram
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (r : δ.ResidualEdgeRealisation e₀ indices Φ')
    (hi : DiagramRayInjective δ) :
    PresentedDiagram Φ' A where
  presentation := {
    graph := indices.toFiniteMultigraph
    map := r.toHomomorphism
  }
  connected := indices.connected δ.diagram.connected
  rayLinksSimple := by
    constructor
    · intro e hloop
      have hp : r.endPort e false = r.endPort e true := by
        exact hloop
      have hpairs : (e, false) = (e, true) := by
        apply r.endPort_injective hi
        exact hp
      have hs : false = true := congrArg Prod.snd hpairs
      cases hs
    · intro e f hne hboth
      rcases hboth with h | h
      · have hp : r.endPort e false = r.endPort f false := h.1
        have hh : (e, false) = (f, false) := by
          apply r.endPort_injective hi
          exact hp
        exact hne (congrArg Prod.fst hh)
      · have hp : r.endPort e false = r.endPort f true := h.1
        have hh : (e, false) = (f, true) := by
          apply r.endPort_injective hi
          exact hp
        exact hne (congrArg Prod.fst hh)

/-- Wrap the resulting *actual* new source diagram presentation in
the existing α-quotient, but only **after** the edge witnesses and
port-reflection proof are present. -/
def DiagramOver.ResidualEdgeRealisation.toDiagramOver
    {δ : DiagramOver Ψ A}
    {e₀ : Fin δ.diagram.presentation.graph.edgeCount}
    {indices : δ.diagram.presentation.graph.ContractionFinIndex e₀}
    {Φ' : RawConstellation σ}
    (r : δ.ResidualEdgeRealisation e₀ indices Φ')
    (hi : DiagramRayInjective δ) :
    DiagramOver (quotientOfRaw Φ') A :=
  presentedDiagramOver (r.toPresentedDiagram hi)

end TranscendentalSyntax.SourceStellar
