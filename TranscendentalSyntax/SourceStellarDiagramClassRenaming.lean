import TranscendentalSyntax.SourceStellarDiagramIsomorphism

/-!
# Descent of source diagram isomorphism along α-representative changes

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
def DiagramIso.rename {σ : Signature}
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    {δ ε : PresentedDiagram Φ A}
    (i : DiagramIso δ ε) :
    DiagramIso (δ.rename Φ A ρ) (ε.rename Φ A ρ) where
  vertex := i.vertex
  edge := i.edge
  starLabel := by
    intro v
    exact i.starLabel v
  rayLink := by
    intro e
    simpa only [DiagramPresentation.rename_leftPort,
      DiagramPresentation.rename_rightPort] using i.rayLink e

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
