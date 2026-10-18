import TranscendentalSyntax.Diagrams

/-!
# Two precise readings of 2022's ray-link graph

Eng–Seiller 2022 Definition 2.16 writes
  IdRays(δ) = {(δ(x), j) | x ∈ V(Gδ), j ∈ I(δ(x))}
while its surrounding examples allow multiple occurrences of a star.
Here δ(x) is a *source-constellation star index* as a graph
homomorphism value, whereas a diagram vertex x is an occurrence.

Consequently a literal reading identifies (x, j) and (y, j)
whenever δ(x) = δ(y), whereas the current SimpleRayLinks in
Diagrams.lean distinguishes the two occurrences.

This module states the two different constraints explicitly.
It does not declare either to be the author's final intention,
nor assume the 2022 and 2020 diagram domains coincide.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A port indexed by the **source star template** rather than by
its occurrence in the diagram graph. -/
structure TemplateRayPort where
  starIndex : Nat
  position : Nat
  deriving DecidableEq

def DiagramPresentation.mapTemplatePort
    {σ : Signature} {Φ : RawConstellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramPresentation Φ A)
    (p : RayPort δ.graph) : TemplateRayPort :=
  ⟨δ.map.vertex p.vertex, p.position⟩

def DiagramPresentation.leftTemplatePort
    {σ : Signature} {Φ : RawConstellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramPresentation Φ A)
    (e : Fin δ.graph.edgeCount) : TemplateRayPort :=
  δ.mapTemplatePort (δ.leftPort e)

def DiagramPresentation.rightTemplatePort
    {σ : Signature} {Φ : RawConstellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramPresentation Φ A)
    (e : Fin δ.graph.edgeCount) : TemplateRayPort :=
  δ.mapTemplatePort (δ.rightPort e)

/-- Literal template-index interpretation of 2022's simple ray-link
graph: no loop and no repeated unordered pair of (source star, ray)
ports. It can be strictly stronger than the existing
occurrence-indexed SimpleRayLinks. -/
def TemplateSimpleRayLinks
    {σ : Signature} {Φ : RawConstellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramPresentation Φ A) : Prop :=
  (∀ e, δ.leftTemplatePort e ≠ δ.rightTemplatePort e) ∧
    ∀ e f, e ≠ f →
      ¬ ((δ.leftTemplatePort e = δ.leftTemplatePort f ∧
           δ.rightTemplatePort e = δ.rightTemplatePort f) ∨
         (δ.leftTemplatePort e = δ.rightTemplatePort f ∧
           δ.rightTemplatePort e = δ.leftTemplatePort f))

/-- The literal template-level graph condition implies
occurrence-level simplicity, since port equality at occurrences
always induces port equality after forgetting the occurrence. -/
theorem templateSimple_implies_occurrenceSimple
    {σ : Signature} {Φ : RawConstellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramPresentation Φ A)
    (h : TemplateSimpleRayLinks δ) :
    SimpleRayLinks δ := by
  rcases h with ⟨hloop, hparallel⟩
  constructor
  · intro e he
    exact hloop e (congrArg δ.mapTemplatePort he)
  · intro e f hne hsame
    apply hparallel e f hne
    rcases hsame with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl ⟨congrArg δ.mapTemplatePort hl,
        congrArg δ.mapTemplatePort hr⟩
    · exact Or.inr ⟨congrArg δ.mapTemplatePort hl,
        congrArg δ.mapTemplatePort hr⟩

end TranscendentalSyntax.SourceStellar
