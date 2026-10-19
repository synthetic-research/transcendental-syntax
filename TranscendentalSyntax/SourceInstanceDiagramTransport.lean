import TranscendentalSyntax.SourceDualDescent
import TranscendentalSyntax.Paper2022StrictDescent

/-!
# A source-diagram transport principle based on substitution instances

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
