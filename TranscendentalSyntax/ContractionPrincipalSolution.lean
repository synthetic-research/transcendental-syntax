import TranscendentalSyntax.FinitePrincipalMGUExistence
import TranscendentalSyntax.ContractionIteration
import TranscendentalSyntax.ContractionFreePorts

/-!
# Principal solutions of the contracted diagram over Φ+φ

Originally Study 53.

Study 49 constructs a COMMON equation-family solution for the
genuine nondeleting 2022 source, not necessarily a principal one.
The finite unification theorem reduces existence of a *principal*
whole residual-diagram solution to SINGLE-EQUATION MGU existence in
the new contracted graph's occurrence-variable supply.

We keep single-equation MGU existence as an explicit hypothesis, not a
new axiom or an assumption that the residual equation family itself has
a principal solution. The bridge proves it for every signature
(`ScopedEquation.singleMGUExists_fin_certified`, in
`BinaryUnifierCorrespondence`), which the main library does not import.

An edge-free terminal residual, in particular the contraction of a
one-edge original diagram, needs NO MGU-existence hypothesis:
its identity substitution is principal by direct proof.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Genuine principal solution of the actual #48 nondeleting 2022
Φ+φ diagram, assuming only a mathematical MGU-existence principle
for any *individual* solvable equation in the NEW contracted-scope
variable type.

This is not a circular global-MGU assumption: the existence of the
common residual solution follows from #49, and principality of
finite equation families follows from the induction in Study 53.
The hypothesis holds for every signature in the bridge
(`ScopedEquation.singleMGUExists_fin_certified`, `BinaryUnifierCorrespondence`),
and in the main library for nullary signatures
(`ScopedEquation.singleMGUExists_of_nullary`, which
`DiagramOver.contractEdge_principal_nullary` applies). -/
theorem DiagramOver.contractEdge_principal_of_singleMGU
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (hMGU : ScopedEquation.SingleEquationMGUExists σ
      (Fin (δ.contractEdge
        hi ho hc e₀ u).diagram.presentation.graph.vertexCount)) :
    Nonempty
      (δ.contractEdge
        hi ho hc e₀ u).PrincipalProblemSolution :=
  (δ.contractEdge
     hi ho hc e₀ u).principalProblemSolution_exists_of_singleMGU
      (δ.contractEdge_correct2022
        hi ho hc e₀ u) hMGU

/-- Contracting the only edge leaves a genuinely edge-FREE source
diagram, not merely a hypothetical empty equation remainder. Its
identity substitution is provably principal *unconditionally*,
without assuming single-equation MGU existence for arbitrary
equations in the new contracted occurrence scope. -/
noncomputable def DiagramOver.contractEdge_principal_of_one_edge
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (hcount : δ.diagram.presentation.graph.edgeCount = 1) :
    (δ.contractEdge
      hi ho hc e₀ u).PrincipalProblemSolution := by
  let Δ := δ.contractEdge hi ho hc e₀ u
  have hzero : Δ.diagram.presentation.graph.edgeCount = 0 := by
    rw [δ.contractEdge_edgeCount hi ho hc e₀ u, hcount]
  exact DiagramOver.PrincipalProblemSolution.ofNoEdges Δ hzero

/-- An exact one-edge terminal principal-actualisation equation on
EVERY genuine new free occurrence, paired with the original free
occurrence via Study 52's real source-port equivalence. The
actualisation at this terminal step is simply the coloured raw free
ray scoped at its NEW contracted vertex, because there are no
remaining equations to unify.

No literal equality between old-scope and new-scope terms is claimed:
such terms have different variable types, and the fused source ray
already contains the selected MGU's source-reified old names. -/
theorem DiagramOver.contractEdge_one_edge_actualisation
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (hcount : δ.diagram.presentation.graph.edgeCount = 1)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    let Δ := δ.contractEdge hi ho hc e₀ u
    let q := (δ.contractEdgeFreePortBijection hi ho hc e₀ u).forward p
    (δ.contractEdge_principal_of_one_edge
       hi ho hc e₀ u hcount).actualisation q =
      Δ.freeRayTerm q := by
  let Δ := δ.contractEdge hi ho hc e₀ u
  let q := (δ.contractEdgeFreePortBijection hi ho hc e₀ u).forward p
  change (DiagramOver.PrincipalProblemSolution.ofNoEdges
      Δ (by
        rw [δ.contractEdge_edgeCount hi ho hc e₀ u, hcount])).actualisation q = Δ.freeRayTerm q
  exact DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation Δ
    (by
      rw [δ.contractEdge_edgeCount hi ho hc e₀ u, hcount]) q

end TranscendentalSyntax.SourceStellar
