import TranscendentalSyntax.ContractionOccurrenceStars
import TranscendentalSyntax.ContractionConstellation
import TranscendentalSyntax.ContractionGraph
import TranscendentalSyntax.ContractionCarrierFreeRays
import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.FusionLoop
import TranscendentalSyntax.FusionStar
import TranscendentalSyntax.FusionCanonical

/-!
# Descent to Φ+φ

Duality descends from substitution instances (`SourceDualDescent`); the
contraction step uses this to build its links over Φ+φ. The module also
keeps a general transport of diagrams along instance relabelling (#48), the
old template rays of Φ+φ with their obstruction theorems, and #45's descent
criterion.

This module merges `SourceDualDescent`, `SourceInstanceDiagramTransport`, `Paper2022LinkedPortObstruction`, `SourceInstancePortBridge`, `Paper2022StrictDescent`, `Paper2022InstanceEndpoints` (batch 3 of the
ownership blueprint, #82), and `RetainedEdgeOldRayValues` and the
constellation of `CanonicalResidualConstellation` (batch 4, #123). Their
module docstrings follow as sections, and their declarations are unchanged.
-/

/-!
## Original occurrence witnesses of canonical retained source rays

For a source edge, a diagram-port position denotes an actual member
of its chosen source RawStar. The two local fusion families likewise
have genuine old IndexedRay membership at their original occurrence,
not just an untyped array lookup. By comparing indexed membership at
equal old ray ports we can prove *full coloured value* provenance,
prior to erasing source colours or applying a principal MGU.

All port equalities below compare graph-occurrence identities and
positions, never mere equality of source ray values.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The *old* source-indexed ray selected by an arbitrary graph-edge
end, transported across the original source graph homomorphism. -/
def DiagramOver.oldEdgeSideIndexedRay
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    IndexedRay δ.raw
      (δ.diagram.presentation.map.vertex
        (δ.portAtEdgeSide e side).vertex) := by
  cases side with
  | false =>
      let edge := δ.diagram.presentation.map.edge e
      change IndexedRay δ.raw
        (δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e))
      exact {
        count := edge.left.count
        star := edge.left.star
        index := edge.left.index
        found := by
          rw [← δ.diagram.presentation.map.preservesSource e]
          exact edge.left.found
      }
  | true =>
      let edge := δ.diagram.presentation.map.edge e
      change IndexedRay δ.raw
        (δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e))
      exact {
        count := edge.right.count
        star := edge.right.star
        index := edge.right.index
        found := by
          rw [← δ.diagram.presentation.map.preservesTarget e]
          exact edge.right.found
      }

/-- The old source ray at a graph edge end occupies exactly its
original local ray-port position, for both sides and graph loops. -/
theorem DiagramOver.oldEdgeSideIndexedRay_position
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    (δ.oldEdgeSideIndexedRay e side).index.val =
      (δ.portAtEdgeSide e side).position := by
  cases side <;> rfl

/-- Old coloured source term of the edge-end witness, with its
actual diagram-occurrence scope. -/
def DiagramOver.oldEdgeSideScopedTerm
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  ScopedTerm.fromTerm (δ.portAtEdgeSide e side).vertex
    (δ.oldEdgeSideIndexedRay e side).value

/-- The old source edge-end ScopedTerm agrees definitionally with
the original edge's exact source/target occurrence and fully coloured
indexed source ray, for both ends of any old graph loop. -/
theorem DiagramOver.oldEdgeSideScopedTerm_eq
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    δ.oldEdgeSideScopedTerm e side =
      if side then
        ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e)
          (δ.diagram.presentation.map.edge e).right.value
      else
        ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e)
          (δ.diagram.presentation.map.edge e).left.value := by
  cases side <;> rfl

/-- A local surviving ray of non-loop fusion is also an actual
old source ray, indexed at its exact ORIGINAL endpoint occurrence. -/
def DiagramOver.nonloopFusedOldIndexedRay
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (q : δ.FusedStarPositions e₀) :
    IndexedRay δ.raw
      (δ.diagram.presentation.map.vertex
        (δ.fusedStarOriginalPort e₀ q).vertex) := by
  cases q with
  | inl j =>
      let edge := δ.diagram.presentation.map.edge e₀
      change IndexedRay δ.raw
        (δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.source e₀))
      exact {
        count := edge.left.count
        star := edge.left.star
        index := j.val
        found := by
          rw [← δ.diagram.presentation.map.preservesSource e₀]
          exact edge.left.found
      }
  | inr k =>
      let edge := δ.diagram.presentation.map.edge e₀
      change IndexedRay δ.raw
        (δ.diagram.presentation.map.vertex
          (δ.diagram.presentation.graph.target e₀))
      exact {
        count := edge.right.count
        star := edge.right.star
        index := k.val
        found := by
          rw [← δ.diagram.presentation.map.preservesTarget e₀]
          exact edge.right.found
      }

/-- Substituted non-loop fused terms are exactly substitutions of
the real OLD IndexedRay at their original occurrence-scoped port. -/
theorem DiagramOver.fusedStarRay_from_oldIndexedRay
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (q : δ.FusedStarPositions e₀) :
    δ.fusedStarRay e₀ θ q =
      ScopedTerm.subst θ
        (ScopedTerm.fromTerm
          (δ.fusedStarOriginalPort e₀ q).vertex
          (δ.nonloopFusedOldIndexedRay e₀ q).value) := by
  cases q with
  | inl j => rfl
  | inr k => rfl

/-- Local original port index agrees with the explicit old source
IndexedRay index for each non-loop canonical fusion survivor. -/
theorem DiagramOver.nonloopFusedOldIndexedRay_position
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (q : δ.FusedStarPositions e₀) :
    (δ.nonloopFusedOldIndexedRay e₀ q).index.val =
      (δ.fusedStarOriginalPort e₀ q).position := by
  cases q with
  | inl j => rfl
  | inr k => rfl

/-- In a self-loop, both consumed ends are rays of ONE old
occurrence. Each survivor therefore also indexes the LEFT side's
old source star, without constructing a second input star. -/
def DiagramOver.loopFusedOldIndexedRay
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (q : δ.LoopFusedPositions e₀ hloop) :
    IndexedRay δ.raw
      (δ.diagram.presentation.map.vertex
        (δ.loopFusedOriginalPort e₀ hloop q).vertex) := by
  let edge := δ.diagram.presentation.map.edge e₀
  change IndexedRay δ.raw
    (δ.diagram.presentation.map.vertex
      (δ.diagram.presentation.graph.source e₀))
  exact {
    count := edge.left.count
    star := edge.left.star
    index := q.val
    found := by
      rw [← δ.diagram.presentation.map.preservesSource e₀]
      exact edge.left.found
  }

/-- Self-loop fused ray value is substitution of its exact
old source ray and original occurrence scope. -/
theorem DiagramOver.loopFusedRay_from_oldIndexedRay
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (q : δ.LoopFusedPositions e₀ hloop) :
    δ.loopFusedRay e₀ hloop θ q =
      ScopedTerm.subst θ
        (ScopedTerm.fromTerm
          (δ.loopFusedOriginalPort e₀ hloop q).vertex
          (δ.loopFusedOldIndexedRay e₀ hloop q).value) := rfl

theorem DiagramOver.loopFusedOldIndexedRay_position
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (q : δ.LoopFusedPositions e₀ hloop) :
    (δ.loopFusedOldIndexedRay e₀ hloop q).index.val =
      (δ.loopFusedOriginalPort e₀ hloop q).position := rfl

/-- Under equal OLD diagram ray ports, actual old source ray
memberships have the same value, independent of how those members
were obtained (from an old linked end, or from a fusion survivor). -/
theorem IndexedRay.value_eq_of_occurrencePort
    {Φ : RawConstellation σ} {g : FiniteMultigraph}
    (vertex : Fin g.vertexCount → Nat)
    (p q : RayPort g)
    (rp : IndexedRay Φ (vertex p.vertex))
    (rq : IndexedRay Φ (vertex q.vertex))
    (hp : rp.index.val = p.position)
    (hq : rq.index.val = q.position)
    (heq : p = q) :
    rp.value = rq.value := by
  cases heq
  exact IndexedRay.value_eq_of_position rp rq (hp.trans hq.symm)

/-- A local non-loop surviving fused ray reads precisely the
substituted old LINKED endpoint at any matching original occurrence
port. It is valid for arbitrary retained edges and arbitrary
occurrence-scoped substitutions, not just MGUs. -/
theorem DiagramOver.fusedStarRay_matches_oldEdgeEnd
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (q : δ.FusedStarPositions e₀)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool)
    (hp : δ.fusedStarOriginalPort e₀ q =
      δ.portAtEdgeSide e side) :
    δ.fusedStarRay e₀ θ q =
      ScopedTerm.subst θ (δ.oldEdgeSideScopedTerm e side) := by
  rw [δ.fusedStarRay_from_oldIndexedRay e₀ θ q]
  have hv := congrArg RayPort.vertex hp
  have hr : (δ.nonloopFusedOldIndexedRay e₀ q).value =
      (δ.oldEdgeSideIndexedRay e side).value :=
    IndexedRay.value_eq_of_occurrencePort
      δ.diagram.presentation.map.vertex
      (δ.fusedStarOriginalPort e₀ q)
      (δ.portAtEdgeSide e side)
      (δ.nonloopFusedOldIndexedRay e₀ q)
      (δ.oldEdgeSideIndexedRay e side)
      (δ.nonloopFusedOldIndexedRay_position e₀ q)
      (δ.oldEdgeSideIndexedRay_position e side) hp
  rw [hr, hv]
  rfl

/-- Matching original source ray ports also give identical fully
coloured reified values for canonical *self-loop* survivors. -/
theorem DiagramOver.loopFusedRay_matches_oldEdgeEnd
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (q : δ.LoopFusedPositions e₀ hloop)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool)
    (hp : δ.loopFusedOriginalPort e₀ hloop q =
      δ.portAtEdgeSide e side) :
    δ.loopFusedRay e₀ hloop θ q =
      ScopedTerm.subst θ (δ.oldEdgeSideScopedTerm e side) := by
  rw [δ.loopFusedRay_from_oldIndexedRay e₀ hloop θ q]
  have hv := congrArg RayPort.vertex hp
  have hr : (δ.loopFusedOldIndexedRay e₀ hloop q).value =
      (δ.oldEdgeSideIndexedRay e side).value :=
    IndexedRay.value_eq_of_occurrencePort
      δ.diagram.presentation.map.vertex
      (δ.loopFusedOriginalPort e₀ hloop q)
      (δ.portAtEdgeSide e side)
      (δ.loopFusedOldIndexedRay e₀ hloop q)
      (δ.oldEdgeSideIndexedRay e side)
      (δ.loopFusedOldIndexedRay_position e₀ hloop q)
      (δ.oldEdgeSideIndexedRay_position e side) hp
  rw [hr, hv]
  rfl

end TranscendentalSyntax.SourceStellar

/-!
## The occurrence-expanded constellation around the fused star

`fusedOccurrenceExpandedConstellation` is the occurrence-expanded
constellation around a step's fused star: the fused star, one separately
substituted star per original occurrence, and the untouched ambient
templates. #45's descent criterion below and `Paper2022AlphaDescent` compare
Φ+φ with it. The step over Φ+φ used to be built through a residual diagram
over this constellation; #104 retired that construction, not this model.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The actual residual constellation, with a canonical fused star,
independently substituted old graph occurrences and intact ambient
source templates. It is a deliberate candidate index policy. -/
noncomputable def DiagramOver.fusedOccurrenceExpandedConstellation
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    RawConstellation σ :=
  δ.occurrenceExpandedConstellation θ (δ.fusedRawStar e₀ θ)

end TranscendentalSyntax.SourceStellar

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
def DiagramOver.retainedTemplateEdgeSideRay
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

@[simp] theorem DiagramOver.retainedTemplateEdgeSideRay_value
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    (δ.retainedTemplateEdgeSideRay fused e side).value =
      (δ.oldEdgeSideIndexedRay e side).value := rfl

@[simp] theorem DiagramOver.retainedTemplateEdgeSideRay_position
    (δ : DiagramOver Ψ A) (fused : RawStar σ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    (δ.retainedTemplateEdgeSideRay fused e side).index.val =
      (δ.portAtEdgeSide e side).position :=
  δ.oldEdgeSideIndexedRay_position e side

/-- Every possible source-ray witness at the old-template label
with the same original finite position is forced to have the old
coloured value. There is NO freedom to pick a different ray with
the substituted value at that position. -/
theorem DiagramOver.retainedTemplate_forces_endpoint_value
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
    r.value = (δ.retainedTemplateEdgeSideRay fused e side).value :=
      IndexedRay.value_eq_of_position r
        (δ.retainedTemplateEdgeSideRay fused e side)
        (hpos.trans (δ.retainedTemplateEdgeSideRay_position fused e side).symm)
    _ = (δ.oldEdgeSideIndexedRay e side).value := rfl

/-- A specified CHANGE in the coloured source-ray value after
scoped substitution rules out a port-preserving ray with that new
value at the original template's label in literal Φ+φ.

This is a precise obstruction to the *fixed old-label / old-port*
descent policy. It is not a universal refutation of the paper's
operation, because other source-label interpretations may exist. -/
theorem DiagramOver.retainedTemplate_no_changed_endpoint_at_oldPort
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
  have hold := δ.retainedTemplate_forces_endpoint_value
    fused e side ray hpos
  exact hchanged (hval.symm.trans hold)

/-- At an old linked edge end, the individually substituted occurrence
source star contains exactly the fully coloured reified old edge term. -/
theorem DiagramOver.expandedOldEdgeSideRay_value
    (δ : DiagramOver Ψ A)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (fused : RawStar σ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (side : Bool) :
    (δ.expandedPortRay θ fused
      (δ.portAtEdgeSide e side)
      (δ.edgeSide_portAvailable e side)).value =
      (ScopedTerm.subst θ
        (δ.oldEdgeSideScopedTerm e side)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
  δ.expandedPortRay_value θ fused
    (δ.portAtEdgeSide e side)
    (δ.edgeSide_portAvailable e side)
    (δ.oldEdgeSideIndexedRay e side)
    (δ.oldEdgeSideIndexedRay_position e side)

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
    (δ.retainedTemplateEdgeSideRay fused e side).value =
      (δ.oldEdgeSideIndexedRay e side).value :=
  ⟨δ.expandedOldEdgeSideRay_value θ fused e side, rfl⟩

end TranscendentalSyntax.SourceStellar


/-!
## Old-template rays instantiate to the occurrence-expanded rays

The old template ray is an ACTUAL source IndexedRay at original source
index and finite position. Its substituted occurrence instance agrees
exactly with the ray of the occurrence-expanded constellation at that
port. This holds for arbitrary scoped substitutions; there is no assumed
raw-star equality or coherent alpha-renaming.
-/
namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The chosen old template ray becomes the canonical expanded
old-occurrence ray by an explicit SOURCE substitution. The right side
has the unchanged raw old-template ray of the literal 2022 Phi + phi
summand (not an invented substituted source member). -/
theorem DiagramOver.retainedTemplateRay_expanded_instance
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
      (δ.retainedTemplateEdgeSideRay fused e side).value := by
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
      δ.withFusedStar (δ.fusedRawStar e₀ θ)
        (δ.shiftedContractionVertexLabel e₀ w) =
      δ.fusedOccurrenceExpandedConstellation e₀ θ
        (δ.occurrenceContractedVertexLabel e₀ w)) ↔
      δ.Paper2022UntouchedStable e₀ θ := by
  constructor
  · intro hagree v hs ht
    have h := hagree (Sum.inl ⟨v, hs, ht⟩)
    have hL :
        δ.raw (δ.diagram.presentation.map.vertex v) =
        some (δ.substitutedOccurrenceRawStar v θ) := by
      simpa [DiagramOver.withFusedStar,
        DiagramOver.fusedOccurrenceExpandedConstellation,
        DiagramOver.shiftedContractionVertexLabel,
        DiagramOver.occurrenceContractedVertexLabel,
        sourceIndicesWithFusedStar,
        δ.occurrenceExpanded_oldVertex θ
          (δ.fusedRawStar e₀ θ) v] using h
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
            (δ.fusedRawStar e₀ θ) (old.val.val + 1)
        rw [δ.occurrenceExpanded_oldVertex θ
          (δ.fusedRawStar e₀ θ) old.val]
        rw [hstable old.val old.property.1 old.property.2]
        exact δ.occurrenceRawStar_found old.val

end TranscendentalSyntax.SourceStellar


/-!
## Moving indexed rays between source labels

Transport along an equality of source labels changes neither a ray's
value nor its position, and the ray at an old edge end carries a selected
colour. The contraction step (`ContractionResidual`) uses all three facts.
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

/-- Transport a proof-carrying IndexedRay existential across equality
of its SOURCE label. The predicate records only the ray's full
coloured value and natural finite position, both invariant under
the proof-irrelevant equality transport. -/
theorem IndexedRay.exists_sourceIndex_transport
    {Φ : RawConstellation σ} {i j : Nat}
    (h : i = j)
    (P : Term σ → Nat → Prop)
    (hex : ∃ r : IndexedRay Φ j, P r.value r.index.val) :
    ∃ r : IndexedRay Φ i, P r.value r.index.val := by
  cases h
  exact hex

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

end TranscendentalSyntax.SourceStellar
