import TranscendentalSyntax.TrackBContextEquivariance
import TranscendentalSyntax.Actualisation

/-!
# Track B — actual source-diagram observations under reindexing

The source-index equivariance of *all* connected diagrams over
the nondeleting Φ+φ context inventory goes beyond labelled graph
structure. Reindexing the raw source by a value-preserving map
preserves every indexed unification equation, correctness as in
Eng–Seiller 2020/2022, genuine free ports, principal whole-diagram
solutions and their selected principal actualisation values.

This is pointwise source-diagram equivariance, not an assertion
that either diagram is saturated in the extended inventory or
that the entire execution output carrier descends through a
source-index automorphism quotient.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- The same alpha-quotiented source, with the identical raw input
inventory and an actual new source-labelled connected presentation. -/
def DiagramOver.relabelAtPreservedSource
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (π : Nat → Nat)
    (hp : ∀ i, δ.raw (π i) = δ.raw i) :
    DiagramOver Ψ A where
  raw := δ.raw
  identifies := δ.identifies
  diagram := PresentedDiagram.relabelAtPreservedSource π hp δ.diagram

/-- Same actual equation for each unchanged GRAPH EDGE OCCURRENCE.
The raw dependency-edge source labels may differ, but both endpoint
terms and their variable occurrence scopes are unchanged. -/
theorem relabelAtPreservedSource_underlyingEquation
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (π : Nat → Nat)
    (hp : ∀ i, δ.raw (π i) = δ.raw i)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    (DiagramOver.relabelAtPreservedSource δ π hp).underlyingEquation e =
      δ.underlyingEquation e := rfl

theorem relabelAtPreservedSource_equationsSolvable_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (π : Nat → Nat)
    (hp : ∀ i, δ.raw (π i) = δ.raw i) :
    (DiagramOver.relabelAtPreservedSource δ π hp).equationsSolvable ↔
      δ.equationsSolvable := by
  exact Iff.rfl

/-- Ray incidence itself is untouched; star availability is
transported using lookup preservation rather than assuming that
new source labels literally equal old labels. -/
theorem relabelAtPreservedSource_portAvailable_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (π : Nat → Nat)
    (hp : ∀ i, δ.raw (π i) = δ.raw i)
    (p : RayPort δ.diagram.presentation.graph) :
    PortAvailable (DiagramOver.relabelAtPreservedSource δ π hp) p ↔
      PortAvailable δ p := by
  have hq : ∀ i, Ψ (π i) = Ψ i := by
    intro i
    have hr : (quotientOfRaw δ.raw) (π i) =
        (quotientOfRaw δ.raw) i := by
      change (δ.raw (π i)).map alphaClassOfRaw =
        (δ.raw i).map alphaClassOfRaw
      rw [hp i]
    have ha := congrArg (fun f : Constellation τ => f (π i))
      δ.identifies
    have hb := congrArg (fun f : Constellation τ => f i)
      δ.identifies
    exact ha.symm.trans (hr.trans hb)
  unfold PortAvailable
  change (∃ s : IndexedAlphaStar τ,
    Ψ (π (δ.diagram.presentation.map.vertex p.vertex)) =
      some s ∧ p.position < s.1) ↔
    (∃ s : IndexedAlphaStar τ,
      Ψ (δ.diagram.presentation.map.vertex p.vertex) =
        some s ∧ p.position < s.1)
  rw [hq]

theorem relabelAtPreservedSource_portIncident_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (π : Nat → Nat)
    (hp : ∀ i, δ.raw (π i) = δ.raw i)
    (p : RayPort δ.diagram.presentation.graph) :
    PortIncident (DiagramOver.relabelAtPreservedSource δ π hp) p ↔
      PortIncident δ p := Iff.rfl

theorem relabelAtPreservedSource_freePort_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (π : Nat → Nat)
    (hp : ∀ i, δ.raw (π i) = δ.raw i)
    (p : RayPort δ.diagram.presentation.graph) :
    FreePort (DiagramOver.relabelAtPreservedSource δ π hp) p ↔
      FreePort δ p := by
  unfold FreePort
  exact and_congr
    (relabelAtPreservedSource_portAvailable_iff δ π hp p)
    (not_congr (relabelAtPreservedSource_portIncident_iff δ π hp p))

theorem relabelAtPreservedSource_correct2020_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (π : Nat → Nat)
    (hp : ∀ i, δ.raw (π i) = δ.raw i) :
    (DiagramOver.relabelAtPreservedSource δ π hp).correct2020 ↔
      δ.correct2020 := by
  unfold DiagramOver.correct2020 HasFreePort
  exact and_congr
    (exists_congr (fun p =>
      relabelAtPreservedSource_freePort_iff δ π hp p))
    (relabelAtPreservedSource_equationsSolvable_iff δ π hp)

theorem relabelAtPreservedSource_correct2022_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (π : Nat → Nat)
    (hp : ∀ i, δ.raw (π i) = δ.raw i) :
    (DiagramOver.relabelAtPreservedSource δ π hp).correct2022 ↔
      δ.correct2022 :=
  relabelAtPreservedSource_equationsSolvable_iff δ π hp

/-- The *same* substitution remains a principal whole-problem
solution: not merely a solution selected for one independent edge. -/
def DiagramOver.PrincipalProblemSolution.relabelAtPreservedSource
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (π : Nat → Nat)
    (hp : ∀ i, δ.raw (π i) = δ.raw i)
    (u : δ.PrincipalProblemSolution) :
    (DiagramOver.relabelAtPreservedSource δ π hp).PrincipalProblemSolution where
  substitution := u.substitution
  solves := by
    intro e
    exact u.solves e
  principal := by
    intro η h
    exact u.principal η h

/-- Actual free-ray witness transport keeps the occurrence port and
the precise ray *position* but relabels the original source template. -/
def DiagramOver.FreeRayWitness.relabelAtPreservedSource
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (π : Nat → Nat)
    (hp : ∀ i, δ.raw (π i) = δ.raw i)
    (w : δ.FreeRayWitness) :
    (DiagramOver.relabelAtPreservedSource δ π hp).FreeRayWitness where
  port := w.port
  ray := IndexedRay.relabelAtPreservedSource π hp w.ray
  position_eq := w.position_eq
  free := (relabelAtPreservedSource_freePort_iff δ π hp w.port).mpr w.free

/-- The selected principal ACTUALISATION term is exactly unchanged
for every concrete correct/certified diagram in any enlarged raw
inventory invariant under a source-index relabelling. -/
theorem relabelAtPreservedSource_actualiseAt
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (π : Nat → Nat)
    (hp : ∀ i, δ.raw (π i) = δ.raw i)
    (u : δ.PrincipalProblemSolution)
    (w : δ.FreeRayWitness) :
    (DiagramOver.PrincipalProblemSolution.relabelAtPreservedSource π hp u).actualiseAt
      (DiagramOver.FreeRayWitness.relabelAtPreservedSource π hp w) = u.actualiseAt w := rfl

/-- For any added raw context star, even a diagram that uses the
new star can be relabelled under the extended negative-source swap.
We explicitly require the chosen raw representative to be the
literal adjoined inventory; an arbitrary alpha-quotient
representative need not be invariant under the same index map. -/
theorem context_star_correct2022_equivariant
    (context : RawStar σ)
    (d : DiagramOver
      (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) C)
    (hraw : d.raw = sourceIndicesWithFusedStar Φ context) :
    ∃ hp : ∀ i, d.raw (swapUnderContext i) = d.raw i,
      (DiagramOver.relabelAtPreservedSource d swapUnderContext hp).correct2022 ↔
        d.correct2022 := by
  have hp : ∀ i, d.raw (swapUnderContext i) = d.raw i := by
    intro i
    rw [hraw]
    exact swapUnderContext_preserves_raw context i
  exact ⟨hp, relabelAtPreservedSource_correct2022_iff d _ hp⟩

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
