import TranscendentalSyntax.ContractionOccurrenceStars
import TranscendentalSyntax.ContractionConstellation
import TranscendentalSyntax.RetainedEdgeCertifiedValues
import TranscendentalSyntax.CanonicalTracedRetainedRays
import TranscendentalSyntax.CanonicalResidualConstellation
import TranscendentalSyntax.ContractionGraph
import TranscendentalSyntax.ObjectiveCanonicalResidualDiagram
import TranscendentalSyntax.ObjectiveFragment

/-!
# Descent of the residual to Φ+φ

The residual of a contraction step is first built over the occurrence-expanded
constellation and then relabelled into ES2022's Φ+φ. Duality descends from
substitution instances, a diagram transports along instance relabelling, and
every residual edge end finds its exact source ray in Φ+φ. The module also
keeps #45's descent criterion and its obstruction theorems.

This module merges `SourceDualDescent`, `SourceInstanceDiagramTransport`, `Paper2022LinkedPortObstruction`, `SourceInstancePortBridge`, `Paper2022StrictDescent`, `Paper2022InstanceEndpoints` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## Duality descends from substitution instances

Every substituted untouched ray of the occurrence-expanded
constellation is a substitution instance of its original template ray
(`substitutedOccurrence_ray_instance`). Once the original rays carry
selected colours, `Dual` is closed downward under substitution at
either endpoint (`dual_of_subst`). So relabelling untouched vertices
back to their templates keeps every residual edge `Dual`, with no
stability or α condition.
-/

namespace TranscendentalSyntax.SourceStellar.SourceDualDescent
open TranscendentalSyntax.SourceStellar

variable {σ : Signature}

theorem rename_subst (ρ : Nat → Nat) (μ : Nat → Term σ) (t : Term σ) :
    Term.rename ρ (Term.subst μ t) =
      Term.subst (fun x => Term.rename ρ (μ x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.rename ρ (Term.subst μ (args i))) =
        Term.app head (fun i => Term.subst (fun x => Term.rename ρ (μ x)) (args i))
      apply congrArg (Term.app head)
      funext i
      exact ih i

theorem subst_subst (θ μ : Nat → Term σ) (t : Term σ) :
    Term.subst θ (Term.subst μ t) =
      Term.subst (fun x => Term.subst θ (μ x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.subst θ (Term.subst μ (args i))) =
        Term.app head (fun i => Term.subst (fun x => Term.subst θ (μ x)) (args i))
      apply congrArg (Term.app head)
      funext i
      exact ih i

theorem opposite_subst (ν : Nat → Term σ) (t : Term σ) :
    Term.opposite (Term.subst ν t) =
      Term.subst (fun x => Term.opposite (ν x)) (Term.opposite t) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change
        Term.app head.opposite
          (fun i => Term.opposite (Term.subst ν
            (args (Fin.cast (Head.arity_opposite head) i)))) =
        Term.app head.opposite
          (fun i => Term.subst (fun x => Term.opposite (ν x))
            (Term.opposite (args (Fin.cast (Head.arity_opposite head) i))))
      apply congrArg (Term.app head.opposite)
      funext i
      exact ih _

/-- `Dual` survives undoing a substitution at either endpoint, provided
the uninstantiated rays still carry selected colours. -/
theorem dual_of_subst (A : Bool → Nat → Prop) (μ ν : Nat → Term σ)
    (r s : Term σ) (hr : HasSelectedColour A r) (hs : HasSelectedColour A s)
    (h : Dual A (Term.subst μ r) (Term.subst ν s)) : Dual A r s := by
  obtain ⟨_, _, θ, heq⟩ := h
  let θ' : Nat → Term σ := fun x =>
    if x % 2 = 0 then Term.subst θ (Term.rename (fun y => 2 * y) (μ (x / 2)))
    else Term.subst θ (Term.opposite (Term.rename (fun y => 2 * y + 1) (ν (x / 2))))
  refine ⟨hr, hs, θ', ?_⟩
  have hl : Term.subst θ' (Term.rename (fun x => 2 * x) r) =
      Term.subst θ (Term.rename (fun x => 2 * x) (Term.subst μ r)) := by
    rw [Term.subst_rename, rename_subst, subst_subst]
    congr 1
    funext x
    have h2 : (2 * x) % 2 = 0 := by omega
    have h3 : (2 * x) / 2 = x := by omega
    simp only [θ', h2, h3, ite_true]
  have hr' : Term.subst θ' (Term.opposite (Term.rename (fun x => 2 * x + 1) s)) =
      Term.subst θ (Term.opposite
        (Term.rename (fun x => 2 * x + 1) (Term.subst ν s))) := by
    rw [Term.opposite_rename, Term.subst_rename, rename_subst,
      opposite_subst, subst_subst]
    congr 1
    funext x
    have h2 : (2 * x + 1) % 2 ≠ 0 := by omega
    have h3 : (2 * x + 1) / 2 = x := by omega
    simp only [θ', h2, h3, ite_false]
  rw [hl, hr']
  exact heq

/-- Re-encoding a substituted scoped copy is a plain substitution
instance of the original source term. -/
theorem toSource_subst_fromTerm {ι : Type} (code : ScopeCode ι)
    (θ : ι → Nat → ScopedTerm σ ι) (v : ι) (u : Term σ) :
    (ScopedTerm.subst θ (ScopedTerm.fromTerm v u)).toSource code =
      Term.subst (fun x => (θ v x).toSource code) u := by
  induction u with
  | var x => rfl
  | app head args ih =>
      change Term.app head
          (fun i => (ScopedTerm.subst θ (ScopedTerm.fromTerm v (args i))).toSource code) =
        Term.app head (fun i => Term.subst (fun x => (θ v x).toSource code) (args i))
      apply congrArg (Term.app head)
      funext i
      exact ih i

/-- Every ray of the occurrence-expanded copy of a vertex is a
substitution instance of the vertex's original template ray, for any
scoped substitution θ (principal or not). -/
theorem substitutedOccurrence_ray_instance
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (j : Fin (δ.occurrenceRawStar v).1) :
    (δ.substitutedOccurrenceRawStar v θ).2 j =
      Term.subst (fun x => (θ v x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
        ((δ.occurrenceRawStar v).2 j) :=
  toSource_subst_fromTerm _ θ v _


end TranscendentalSyntax.SourceStellar.SourceDualDescent


/-!
## A source-diagram transport principle based on substitution instances

Unlike `PresentedDiagram.relabelByRawStars` from PR #45, this theorem
does NOT require equality of old and new stars. It keeps actual
individually indexed new source rays, assumes their values instantiate
to the OLD edge rays, and reflects the old Dual witnesses backwards.

Important scope:
- This is a generic sufficient carrier; it is not an automatic
  construction of the needed source membership / instance witnesses.
- The new graph has exactly the same labelled finite incidence and
  linked ray positions as the old graph.
- Dual is the explicitly formalised existential source Dual judgment.
- No per-template or per-occurrence alpha coherence is assumed.
- No correctness or principal substitution is assumed.
-/
namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Φ : RawConstellation σ}
variable {A : Bool → Nat → Prop}

/-- An actual new source carrier whose selected rays are individually
valid template/source members, with the OLD edge terms obtainable by
independently instantiating each new edge endpoint ray. The direction
of this instance equation is essential for the duality reflection. -/
structure PresentedDiagram.InstanceRelabelling
    (d : PresentedDiagram Φ A) (Φ' : RawConstellation σ) where
  label : Fin d.presentation.graph.vertexCount → Nat
  defined : ∀ v, Occurs Φ' (label v)
  selectedRay : (e : Fin d.presentation.graph.edgeCount) →
    (side : Bool) →
    IndexedRay Φ'
      (label (if side then d.presentation.graph.target e
        else d.presentation.graph.source e))
  instantiateRay : (e : Fin d.presentation.graph.edgeCount) →
    (side : Bool) → Nat → Term σ
  valueInstance : ∀ e side,
    (if side then (d.presentation.map.edge e).right.value
      else (d.presentation.map.edge e).left.value) =
      Term.subst (instantiateRay e side) (selectedRay e side).value
  selectedColour : ∀ e side,
    HasSelectedColour A (selectedRay e side).value
  samePosition : ∀ e side,
    (selectedRay e side).index.val =
      (if side then (d.presentation.map.edge e).right.index.val
       else (d.presentation.map.edge e).left.index.val)

/-- A genuine source dependency graph does not require equality of
fully substituted stars: genuine new indexed rays plus duality
reflection through endpoint substitutions suffice.

All connection, finite graph, edge identities and simple-link proofs
are transported (simple-link preservation uses actual finite ray
POSITIONS, not the equality of ray terms). -/
def PresentedDiagram.InstanceRelabelling.toPresentedDiagram
    {d : PresentedDiagram Φ A} {Φ' : RawConstellation σ}
    (c : d.InstanceRelabelling Φ') : PresentedDiagram Φ' A := by
  let g := d.presentation.graph
  let h : GraphHomomorphism Φ' A g := {
    vertex := c.label
    vertexDefined := c.defined
    edge := fun e => {
      source := c.label (g.source e)
      target := c.label (g.target e)
      left := c.selectedRay e false
      right := c.selectedRay e true
      dual := by
        have hd := (d.presentation.map.edge e).dual
        have hl := c.valueInstance e false
        have hr := c.valueInstance e true
        change (d.presentation.map.edge e).left.value =
          Term.subst (c.instantiateRay e false) (c.selectedRay e false).value at hl
        change (d.presentation.map.edge e).right.value =
          Term.subst (c.instantiateRay e true) (c.selectedRay e true).value at hr
        rw [hl, hr] at hd
        exact SourceDualDescent.dual_of_subst A
          (c.instantiateRay e false) (c.instantiateRay e true)
          (c.selectedRay e false).value (c.selectedRay e true).value
          (c.selectedColour e false) (c.selectedColour e true) hd
    }
    preservesSource := by intro e; rfl
    preservesTarget := by intro e; rfl
  }
  let p : DiagramPresentation Φ' A := {
    graph := g
    map := h
  }
  have hl : ∀ e : Fin g.edgeCount,
      p.leftPort e = d.presentation.leftPort e := by
    intro e
    change
      (⟨g.source e, (c.selectedRay e false).index.val⟩ : RayPort g) =
        ⟨g.source e, (d.presentation.map.edge e).left.index.val⟩
    exact congrArg (fun j : Nat => (⟨g.source e, j⟩ : RayPort g))
      (c.samePosition e false)
  have hr : ∀ e : Fin g.edgeCount,
      p.rightPort e = d.presentation.rightPort e := by
    intro e
    change
      (⟨g.target e, (c.selectedRay e true).index.val⟩ : RayPort g) =
        ⟨g.target e, (d.presentation.map.edge e).right.index.val⟩
    exact congrArg (fun j : Nat => (⟨g.target e, j⟩ : RayPort g))
      (c.samePosition e true)
  exact {
    presentation := p
    connected := d.connected
    rayLinksSimple := by
      constructor
      · intro e
        change p.leftPort e ≠ p.rightPort e
        rw [hl e, hr e]
        exact d.rayLinksSimple.1 e
      · intro e f hne
        change ¬ ((p.leftPort e = p.leftPort f ∧
          p.rightPort e = p.rightPort f) ∨
          (p.leftPort e = p.rightPort f ∧
           p.rightPort e = p.leftPort f))
        rw [hl e, hl f, hr e, hr f]
        exact d.rayLinksSimple.2 e f hne
  }


/-- The transported diagram is also a genuine diagram over the
alpha-quotient of the NEW source, without equating the old and new
constellation quotient or silently changing the source index policy. -/
def PresentedDiagram.InstanceRelabelling.toDiagramOver
    {d : PresentedDiagram Φ A} {Φ' : RawConstellation σ}
    (c : d.InstanceRelabelling Φ') :
    DiagramOver (quotientOfRaw Φ') A :=
  presentedDiagramOver c.toPresentedDiagram

end TranscendentalSyntax.SourceStellar


/-!
## Literal 2022 Φ+φ old-template rays: a strict-position obstruction

The old source template at index (i+1) in the paper's nondeleting
source Φ+φ is LITERALLY the original raw source star Φ[i].
Consequently its ray at old finite index j is still the old coloured
term. Merely changing the diagram-occurrence scope or renaming the
vertex label cannot mutate that retained template.

These theorems show a *necessary* local value agreement to transport
a surviving endpoint at its original finite position into the
paper-style source's old-template summand. They do NOT disprove any
more general descent that chooses other labels, different positions,
or allows additional per-occurrence instantiation semantics.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The actual old source IndexedRay also lives at the old-template
summand of paper-style Φ+φ, preserving exactly the same numeric
position and fully coloured value. -/
def DiagramOver.paper2022OldEdgeSideRay
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    IndexedRay (δ.withFusedStar fused)
      (δ.diagram.presentation.map.vertex
        (δ.portAtEdgeSide e side).vertex + 1) := by
  let r := δ.oldEdgeSideIndexedRay e side
  exact {
    count := r.count
    star := r.star
    index := r.index
    found := r.found
  }

@[simp] theorem DiagramOver.paper2022OldEdgeSideRay_value
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    (δ.paper2022OldEdgeSideRay fused e side).value =
      (δ.oldEdgeSideIndexedRay e side).value := rfl

@[simp] theorem DiagramOver.paper2022OldEdgeSideRay_position
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    (δ.paper2022OldEdgeSideRay fused e side).index.val =
      (δ.portAtEdgeSide e side).position :=
  δ.oldEdgeSideIndexedRay_position e side

/-- Every possible source-ray witness at the old-template label
with the same original finite position is forced to have the old
coloured value. There is NO freedom to pick a different ray with
the substituted value at that position. -/
theorem DiagramOver.paper2022_oldTemplate_forces_endpoint_value
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool)
    (r : IndexedRay (δ.withFusedStar fused)
      (δ.diagram.presentation.map.vertex
        (δ.portAtEdgeSide e side).vertex + 1))
    (hpos : r.index.val =
      (δ.portAtEdgeSide e side).position) :
    r.value = (δ.oldEdgeSideIndexedRay e side).value := by
  calc
    r.value = (δ.paper2022OldEdgeSideRay fused e side).value :=
      IndexedRay.value_eq_of_position r
        (δ.paper2022OldEdgeSideRay fused e side)
        (hpos.trans (δ.paper2022OldEdgeSideRay_position fused e side).symm)
    _ = (δ.oldEdgeSideIndexedRay e side).value := rfl

/-- A specified CHANGE in the coloured source-ray value after
scoped substitution rules out a port-preserving ray with that new
value at the original template's label in literal Φ+φ.

This is a precise obstruction to the *fixed old-label / old-port*
descent policy. It is not a universal refutation of the paper's
operation, because other source-label interpretations may exist. -/
theorem DiagramOver.paper2022_no_changed_endpoint_at_oldPort
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ)
    (hchanged :
      (ScopedTerm.subst θ
        (δ.oldEdgeSideScopedTerm e side)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ≠
        (δ.oldEdgeSideIndexedRay e side).value) :
    ¬ ∃ r : IndexedRay (δ.withFusedStar fused)
        (δ.diagram.presentation.map.vertex
          (δ.portAtEdgeSide e side).vertex + 1),
      r.index.val = (δ.portAtEdgeSide e side).position ∧
      r.value =
        (ScopedTerm.subst θ
          (δ.oldEdgeSideScopedTerm e side)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  rintro ⟨ray, hpos, hval⟩
  have hold := δ.paper2022_oldTemplate_forces_endpoint_value
    fused e side ray hpos
  exact hchanged (hval.symm.trans hold)

/-- The actual expanded-source ray at this old edge port has the
post-substitution value, while the literal paper-style old-template
ray has the unaltered old value. It makes the two carriers'
semantic distinction explicit without requiring a concrete graph
counterexample or claiming that all published fusion descents fail. -/
theorem DiagramOver.expanded_vs_paper_oldPort_value
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ) :
    (δ.expandedPortRay θ fused (δ.portAtEdgeSide e side)
      (δ.edgeSide_portAvailable e side)).value =
    (ScopedTerm.subst θ
      (δ.oldEdgeSideScopedTerm e side)).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) ∧
    (δ.paper2022OldEdgeSideRay fused e side).value =
      (δ.oldEdgeSideIndexedRay e side).value :=
  ⟨δ.expandedOldEdgeSideRay_value θ fused e side, rfl⟩

end TranscendentalSyntax.SourceStellar


/-!
## Old-template rays instantiate to the canonical objective residual rays

This is the concrete term bridge required for transporting a residual
link back into the 2022 nondeleting Phi + phi source inventory.

The old template ray is an ACTUAL source IndexedRay at original source
index and finite position. Its substituted occurrence instance agrees
exactly with the retained ray in the occurrence-expanded construction.

This theorem holds for arbitrary scoped substitutions; there is no
assumed raw-star equality or coherent alpha-renaming.

It does not yet construct all the finite source rays of the final
contracted *paper-style* graph, or discharge residual correctness.
-/
namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The chosen old template ray becomes the canonical expanded
old-occurrence ray by an explicit SOURCE substitution. The right side
has the unchanged raw old-template ray of the literal 2022 Phi + phi
summand (not an invented substituted source member). -/
theorem DiagramOver.paper2022_oldRay_expanded_instance
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ) :
    (δ.expandedPortRay θ fused (δ.portAtEdgeSide e side)
      (δ.edgeSide_portAvailable e side)).value =
    Term.subst
      (fun x => (θ (δ.portAtEdgeSide e side).vertex x).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
      (δ.paper2022OldEdgeSideRay fused e side).value := by
  rw [δ.expandedOldEdgeSideRay_value θ fused e side]
  change
    (ScopedTerm.subst θ
      (ScopedTerm.fromTerm (δ.portAtEdgeSide e side).vertex
        (δ.oldEdgeSideIndexedRay e side).value)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) =
      Term.subst
        (fun x => (θ (δ.portAtEdgeSide e side).vertex x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
        (δ.oldEdgeSideIndexedRay e side).value
  exact SourceDualDescent.toSource_subst_fromTerm _ θ _ _

/-- Concrete retained-link endpoint source value is a substitution
instance of a REAL old-template ray in the 2022 Phi + phi inventory.
This holds for any residual linked edge end (fused or untouched), any
original graph loop or parallel edge, and any scoped substitution.
The destination source ray is still in the occurrence-expanded family;
its descent to the 2022 inventory is a separate construction. -/
theorem DiagramOver.canonicalTracedRetainedRay_oldTemplate_instance
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (e : Fin indices.edgeCount) (side : Bool) :
    (δ.canonicalTracedRetainedRay hi e₀ indices θ e side).value =
      Term.subst
        (fun x => (θ
          (δ.portAtEdgeSide (indices.edge.forward e).val side).vertex x
            ).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
        (δ.paper2022OldEdgeSideRay
          (δ.canonicalResidualRawStar e₀ θ)
          (indices.edge.forward e).val side).value := by
  rw [δ.canonicalTracedRetainedRay_value]
  change
    (ScopedTerm.subst θ
      (ScopedTerm.fromTerm
        (δ.portAtEdgeSide (indices.edge.forward e).val side).vertex
        (δ.oldEdgeSideIndexedRay (indices.edge.forward e).val side).value)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) =
      Term.subst
        (fun x => (θ
          (δ.portAtEdgeSide (indices.edge.forward e).val side).vertex x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
        (δ.oldEdgeSideIndexedRay (indices.edge.forward e).val side).value
  exact SourceDualDescent.toSource_subst_fromTerm _ θ _ _

end TranscendentalSyntax.SourceStellar


/-!
## Exact source-star agreement criterion for descending a diagram

The 2022 paper's fusion target is D[Φ + φ; A], not the larger
occurrence-expanded raw constellation constructed in PR #42.

This file isolates a *sufficient* and, for this specific unchanged
old-template vertex-labelling policy, *necessary* source-star
agreement condition. A source diagram over the expanded family
descends through the prescribed labels if those labels address
LITERALLY the same raw stars as the expanded diagram uses.

This is a local-source-star condition: arbitrary raw constellations
need not be isomorphic or have equal dependency graphs. Consequently,
we transport the actual IndexedRays and their Dual witnesses on
each graph edge, not an assumed global constellation equivalence.

The restricted descent construction built on this criterion (#45) was
retired in #89 in favour of `DiagramOver.contractEdge`, which needs no
stability premise. The criterion itself stays, as a finding.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Move an actual indexed ray to another source family and label
provided the complete raw star at the two labels is equal. The
numerical source ray position and fully coloured value stay put.
No α-equivalence, substitution or quotient reasoning is hidden. -/
def IndexedRay.relocateByRawStar
    {Φ Φ' : RawConstellation σ} {i j : Nat}
    (r : IndexedRay Φ i) (hstar : Φ' j = Φ i) :
    IndexedRay Φ' j where
  count := r.count
  star := r.star
  found := hstar.trans r.found
  index := r.index

@[simp] theorem IndexedRay.relocateByRawStar_value
    {Φ Φ' : RawConstellation σ} {i j : Nat}
    (r : IndexedRay Φ i) (hstar : Φ' j = Φ i) :
    (r.relocateByRawStar hstar).value = r.value := rfl

@[simp] theorem IndexedRay.relocateByRawStar_position
    {Φ Φ' : RawConstellation σ} {i j : Nat}
    (r : IndexedRay Φ i) (hstar : Φ' j = Φ i) :
    (r.relocateByRawStar hstar).index.val = r.index.val := rfl

/-- Local source-family change for a genuine graph homomorphism.

The source and target families need only agree at the actual source
star labels of the finite graph, not at any unrelated ambient star.
The target vertex labels may identify different graph occurrences
when the raw stars genuinely agree. -/
def GraphHomomorphism.relabelByRawStars
    {Φ Φ' : RawConstellation σ} {g : FiniteMultigraph}
    (h : GraphHomomorphism Φ A g)
    (label : Fin g.vertexCount → Nat)
    (hstar : ∀ v, Φ' (label v) = Φ (h.vertex v)) :
    GraphHomomorphism Φ' A g where
  vertex := label
  vertexDefined := by
    intro v
    change (Φ' (label v)).isSome = true
    rw [hstar v]
    exact h.vertexDefined v
  edge := fun e =>
    let hleft : Φ' (label (g.source e)) = Φ ((h.edge e).source) := by
      calc
        Φ' (label (g.source e)) = Φ (h.vertex (g.source e)) :=
          hstar (g.source e)
        _ = Φ ((h.edge e).source) :=
          congrArg Φ (h.preservesSource e).symm
    let hright : Φ' (label (g.target e)) = Φ ((h.edge e).target) := by
      calc
        Φ' (label (g.target e)) = Φ (h.vertex (g.target e)) :=
          hstar (g.target e)
        _ = Φ ((h.edge e).target) :=
          congrArg Φ (h.preservesTarget e).symm
    {
      source := label (g.source e)
      target := label (g.target e)
      left := (h.edge e).left.relocateByRawStar hleft
      right := (h.edge e).right.relocateByRawStar hright
      dual := by
        simpa only [IndexedRay.relocateByRawStar_value] using (h.edge e).dual
    }
  preservesSource := by intro e; rfl
  preservesTarget := by intro e; rfl

/-- Local star agreement is enough to descend an entire connected
simple-link diagram into a smaller source family, with no new Dual,
edge-injectivity, or source-template index distinctness hypothesis. -/
def PresentedDiagram.relabelByRawStars
    {Φ Φ' : RawConstellation σ}
    (d : PresentedDiagram Φ A)
    (label : Fin d.presentation.graph.vertexCount → Nat)
    (hstar : ∀ v, Φ' (label v) =
      Φ (d.presentation.map.vertex v)) :
    PresentedDiagram Φ' A where
  presentation := {
    graph := d.presentation.graph
    map := d.presentation.map.relabelByRawStars label hstar
  }
  connected := d.connected
  rayLinksSimple := by
    change SimpleRayLinks d.presentation
    exact d.rayLinksSimple

/-- For each untouched original graph vertex, its entire coloured
source star, after scoped substitution and Nat reification, agrees
LITERALLY with the original template. This condition is not claimed
to follow from correctness or principal unification. -/
def DiagramOver.Paper2022UntouchedStable
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    Prop :=
  ∀ (v : Fin δ.diagram.presentation.graph.vertexCount),
    v ≠ δ.diagram.presentation.graph.source e₀ →
    v ≠ δ.diagram.presentation.graph.target e₀ →
    δ.substitutedOccurrenceRawStar v θ = δ.occurrenceRawStar v

/-- On the *canonical old-template label policy*, full literal
source-star agreement is equivalent to pointwise stability of all
untouched diagram occurrences. The fused star at label zero already
agrees by construction.

This equivalence is about specified indexed RAW STARS, not about all
possible (potentially different) graph labellings or α-quotients. -/
theorem DiagramOver.paper2022_rawStarAgreement_iff
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    (∀ w : δ.diagram.presentation.graph.ContractedVertices e₀,
      δ.withFusedStar (δ.canonicalResidualRawStar e₀ θ)
        (δ.shiftedContractionVertexLabel e₀ w) =
      δ.canonicalResidualConstellation e₀ θ
        (δ.occurrenceContractedVertexLabel e₀ w)) ↔
      δ.Paper2022UntouchedStable e₀ θ := by
  constructor
  · intro hagree v hs ht
    have h := hagree (Sum.inl ⟨v, hs, ht⟩)
    have hL :
        δ.raw (δ.diagram.presentation.map.vertex v) =
        some (δ.substitutedOccurrenceRawStar v θ) := by
      simpa [DiagramOver.withFusedStar,
        DiagramOver.canonicalResidualConstellation,
        DiagramOver.shiftedContractionVertexLabel,
        DiagramOver.occurrenceContractedVertexLabel,
        sourceIndicesWithFusedStar,
        δ.occurrenceExpanded_oldVertex θ
          (δ.canonicalResidualRawStar e₀ θ) v] using h
    rw [δ.occurrenceRawStar_found v] at hL
    exact (Option.some.inj hL).symm
  · intro hstable w
    cases w with
    | inr u =>
        cases u
        rfl
    | inl old =>
        change δ.raw (δ.diagram.presentation.map.vertex old.val) =
          δ.occurrenceExpandedConstellation θ
            (δ.canonicalResidualRawStar e₀ θ) (old.val.val + 1)
        rw [δ.occurrenceExpanded_oldVertex θ
          (δ.canonicalResidualRawStar e₀ θ) old.val]
        rw [hstable old.val old.property.1 old.property.2]
        exact δ.occurrenceRawStar_found old.val

end TranscendentalSyntax.SourceStellar


/-!
## Exact 2022 source rays at every canonical residual edge end

We transport the objective canonical contracted graph to the paper's
NONDELETING Φ+φ, not to an occurrence-expanded constellation.
At fused vertices the source ray is from the new fused template.
At untouched vertices the source ray is from the ORIGINAL unchanged
template, at exactly the same finite ray position.

Every source ray is a real IndexedRay, even when old templates repeat,
old edges turn into loops, or edge endpoint values coincide.
The old, substituted canonical ray is an instance of the selected
new ray. The selection does not assume untouched-star equality,
coherent alpha renaming, or even that the scoped substitution is
principal (except to obtain the original objective residual diagram).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Transport of the source label never alters a source ray's value
or its finite ray position. -/
theorem IndexedRay.transportSource_value
    {Φ : RawConstellation σ} {i j : Nat}
    (h : i = j) (r : IndexedRay Φ i) :
    (h ▸ r).value = r.value := by
  cases h
  rfl

theorem IndexedRay.transportSource_position
    {Φ : RawConstellation σ} {i j : Nat}
    (h : i = j) (r : IndexedRay Φ i) :
    (h ▸ r).index.val = r.index.val := by
  cases h
  rfl

/-- Every OLD linked edge-end ray contains a selected colour, by the
actual source dependency-edge Dual witness. -/
theorem DiagramOver.oldEdgeSide_selectedColour
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    HasSelectedColour A (δ.oldEdgeSideIndexedRay e side).value := by
  cases side with
  | false => exact (δ.diagram.presentation.map.edge e).dual.1
  | true => exact (δ.diagram.presentation.map.edge e).dual.2.1

/-- A genuine old-template/fused ray in the literal source Φ+φ can
represent each canonical residual linked endpoint as a substitution
instance, at exactly the same position in the contracted graph. -/
theorem DiagramOver.paper2022_endpoint_instance_exists
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (e : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount)
    (side : Bool) :
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let fused := δ.canonicalResidualRawStar e₀ u.substitution
    let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
    let newV := if side then indices.toFiniteMultigraph.target e
                else indices.toFiniteMultigraph.source e
    let label := δ.shiftedContractionVertexLabel e₀ (indices.vertex.forward newV)
    ∃ (r : IndexedRay (δ.withFusedStar fused) label)
      (μ : Nat → Term σ),
      (if side then (d.presentation.map.edge e).right.value
       else (d.presentation.map.edge e).left.value) =
          Term.subst μ r.value ∧
      r.index.val =
        (if side then (d.presentation.map.edge e).right.index.val
         else (d.presentation.map.edge e).left.index.val) ∧
      HasSelectedColour A r.value := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  let d := δ.objectiveCanonicalResidualPresentedDiagram hi ho hc e₀ u
  let newV := if side then indices.toFiniteMultigraph.target e
              else indices.toFiniteMultigraph.source e
  let label := δ.shiftedContractionVertexLabel e₀
    (indices.vertex.forward newV)
  let ray := δ.canonicalTracedRetainedRay hi e₀ indices u.substitution e side
  let p := δ.portAtEdgeSide (indices.edge.forward e).val side
  have hval : (if side then (d.presentation.map.edge e).right.value
      else (d.presentation.map.edge e).left.value) = ray.value := by
    cases side <;> rfl
  have hpos : (if side then (d.presentation.map.edge e).right.index.val
      else (d.presentation.map.edge e).left.index.val) = ray.index.val := by
    cases side <;> rfl
  have hcolour : HasSelectedColour A ray.value := by
    have hd := (d.presentation.map.edge e).dual
    cases side with
    | false => exact hd.1
    | true => exact hd.2.1
  have htrace := δ.canonicalTracedRetainedRay_port hi e₀
    indices u.substitution e side
  change δ.canonicalPortDecode e₀ indices
    ⟨newV, ray.index.val⟩ = some p at htrace
  cases hv : indices.vertex.forward newV with
  | inr unitVal =>
      cases unitVal
      have hs : label = 0 := by
        change δ.shiftedContractionVertexLabel e₀
          (indices.vertex.forward newV) = 0
        rw [hv]
        rfl
      have hx : δ.canonicalResidualVertexLabel e₀ indices newV = 0 := by
        change δ.occurrenceContractedVertexLabel e₀
          (indices.vertex.forward newV) = 0
        rw [hv]
        rfl
      have hstar : (δ.withFusedStar fused) label =
          (δ.canonicalResidualConstellation e₀ u.substitution)
            (δ.canonicalResidualVertexLabel e₀ indices newV) := by
        rw [hs, hx]
        rfl
      let newRay := ray.relocateByRawStar hstar
      have idSubst : Term.subst (fun x => Term.var x) ray.value = ray.value := by
        induction ray.value with
        | var x => rfl
        | app head args ih =>
            change Term.app head
              (fun i => Term.subst (fun x => Term.var x) (args i)) =
                Term.app head args
            apply congrArg (Term.app head)
            funext i
            exact ih i
      refine ⟨newRay, (fun x => Term.var x), ?_, ?_, ?_⟩
      · change (if side then (d.presentation.map.edge e).right.value
          else (d.presentation.map.edge e).left.value) =
          Term.subst (fun x => Term.var x) ray.value
        rw [hval]
        exact idSubst.symm
      · change ray.index.val =
          (if side then (d.presentation.map.edge e).right.index.val
           else (d.presentation.map.edge e).left.index.val)
        exact hpos.symm
      · change HasSelectedColour A ray.value
        exact hcolour
  | inl old =>
      have hvNew : indices.vertex.backward (.inl old) = newV := by
        rw [← hv]
        exact indices.vertex.leftInv newV
      have hdecode : δ.canonicalPortDecode e₀ indices
          ⟨indices.vertex.backward (.inl old), ray.index.val⟩ = some p := by
        rw [hvNew]
        exact htrace
      rw [δ.canonicalPortDecode_untouched e₀
        indices old ray.index.val] at hdecode
      have hp := Option.some.inj hdecode
      have hOldVertex : old.val = p.vertex :=
        congrArg RayPort.vertex hp
      have hOldPosition : ray.index.val = p.position :=
        congrArg RayPort.position hp
      have hlabel : label = δ.diagram.presentation.map.vertex p.vertex + 1 := by
        change δ.shiftedContractionVertexLabel e₀
          (indices.vertex.forward newV) =
          δ.diagram.presentation.map.vertex p.vertex + 1
        rw [hv]
        change δ.diagram.presentation.map.vertex old.val + 1 =
          δ.diagram.presentation.map.vertex p.vertex + 1
        rw [hOldVertex]
      let rawOld := δ.paper2022OldEdgeSideRay
        fused (indices.edge.forward e).val side
      let oldRay : IndexedRay (δ.withFusedStar fused) label :=
        hlabel.symm ▸ rawOld
      have hOldValue : oldRay.value = rawOld.value :=
        IndexedRay.transportSource_value hlabel.symm rawOld
      have hOldIndex : oldRay.index.val = rawOld.index.val :=
        IndexedRay.transportSource_position hlabel.symm rawOld
      let μ : Nat → Term σ := fun x =>
        (u.substitution p.vertex x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)
      refine ⟨oldRay, μ, ?_, ?_, ?_⟩
      · change (if side then (d.presentation.map.edge e).right.value
          else (d.presentation.map.edge e).left.value) =
            Term.subst μ oldRay.value
        rw [hval, hOldValue]
        have hsub := δ.canonicalTracedRetainedRay_oldTemplate_instance
          hi e₀ indices u.substitution e side
        change ray.value = Term.subst μ rawOld.value at hsub
        exact hsub
      · change oldRay.index.val =
          (if side then (d.presentation.map.edge e).right.index.val
           else (d.presentation.map.edge e).left.index.val)
        rw [hpos, hOldIndex, hOldPosition]
        exact δ.paper2022OldEdgeSideRay_position fused
          (indices.edge.forward e).val side
      · change HasSelectedColour A oldRay.value
        rw [hOldValue]
        exact δ.oldEdgeSide_selectedColour
          (indices.edge.forward e).val side

end TranscendentalSyntax.SourceStellar
