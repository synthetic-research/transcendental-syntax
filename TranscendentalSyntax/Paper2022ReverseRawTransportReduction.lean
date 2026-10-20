import TranscendentalSyntax.Paper2022ForwardScopeReconstruction

/-!
# Track A2 — source-local sufficient theorem for reverse principal outputs

The explicitly defined paper2022ForwardScope maps all original
variables to genuine new source scopes, without deleting raw
untouched stars. Composing it with ANY new diagram substitution
is a single coherent interpretation of every original variable.

The selected edge is solved outright by the source policy.
Surviving edges and actual free rays must be supplied as literal
source-transport identities, NOT as desired principal-output
equalities. These are exact independent obligations for the
2022 nondeleting Phi+phi source construction.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The original-to-new interpretation obtained by applying a
single genuine new residual substitution to the raw fusion policy.
This is one global map, never a per-edge or per-ray choice. -/
noncomputable def DiagramOver.paper2022ReconstructedSubstitution
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (ν : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
      Nat → ScopedTerm σ
        (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)) :
    Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ
        (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) :=
  fun v x => ScopedTerm.subst ν (δ.paper2022ForwardScope e₀ u v x)

/-- Applying the reconstructed old-variable interpretation to any
fully coloured term equals applying the literal raw forward map
and THEN the one genuine new solution. -/
theorem DiagramOver.paper2022ReconstructedSubstitution_term
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (ν : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
      Nat → ScopedTerm σ
        (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount))
    (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    ScopedTerm.substAcross
      (δ.paper2022ReconstructedSubstitution e₀ u ν) t =
    ScopedTerm.subst ν
      (ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u) t) := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.substAcross
            (δ.paper2022ReconstructedSubstitution e₀ u ν) (args i)) =
        ScopedTerm.app head
          (fun i => ScopedTerm.subst ν
            (ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u) (args i)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Selected edge always satisfies the reconstructed new-scope model,
without any assumption on the other edges or new global substitution. -/
theorem DiagramOver.paper2022ReconstructedSubstitution_solves_selected
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (ν : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
      Nat → ScopedTerm σ
        (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)) :
    ScopedTerm.substAcross (δ.paper2022ReconstructedSubstitution e₀ u ν)
        (δ.underlyingEquation e₀).lhs =
      ScopedTerm.substAcross (δ.paper2022ReconstructedSubstitution e₀ u ν)
        (δ.underlyingEquation e₀).rhs := by
  rw [δ.paper2022ReconstructedSubstitution_term e₀ u ν,
    δ.paper2022ReconstructedSubstitution_term e₀ u ν]
  exact congrArg (ScopedTerm.subst ν)
    (δ.paper2022ForwardScope_solves_selected e₀ u)

/-- A direct raw source transport condition for EVERY surviving link.
It relates real indexed edge equations, not any principal solution.
The chosen new edge is the actual certified contracted multigraph
edge; parallel edges and loops are still separately indexed. -/
def DiagramOver.Paper2022RetainedRawTransport
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) : Prop :=
  ∀ e : {e : Fin δ.diagram.presentation.graph.edgeCount // e ≠ e₀},
    let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    let e' := indices.edge.backward e
    ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
      (δ.underlyingEquation e.val).lhs =
        (Δ.underlyingEquation e').lhs ∧
    ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
      (δ.underlyingEquation e.val).rhs =
        (Δ.underlyingEquation e').rhs

/-- Direct raw source transport for each ACTUAL free-ray occurrence.
Port identity is established by the genuine 2022 free-port isomorphism;
a family of syntactically equal template rays is not collapsed. -/
def DiagramOver.Paper2022FreeRawTransport
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) : Prop :=
  ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
      (δ.freeRayTerm p) =
      Δ.freeRayTerm ((δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p)

/-- The missing reverse principal-output implication now depends on
only TWO precise source-local raw-transport properties:
  • all surviving linked equation sides have their TRUE raw values;
  • every surviving free occurrence has its TRUE raw value.

The selected-edge equation is already proved unconditionally from
the principal selected MGU. No principal equality is assumed, no
global scope-back inverse exists, and no further diagram equation
condition is hidden in the hypothesis.

The conclusion is an instance equality for EVERY actual new free ray,
with ONE common substitution across the entire old principal family.
-/
theorem DiagramOver.paper2022Principal_reverseInstance_of_raw_source_transport
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (ν : (δ.objectivePaper2022InstanceResidualDiagramOver
      hi ho hc e₀ u).PrincipalProblemSolution)
    (hlinked : δ.Paper2022RetainedRawTransport hi ho hc e₀ u)
    (hfree : δ.Paper2022FreeRawTransport hi ho hc e₀ u) :
    ∃ μ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ
          (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount),
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
        ScopedTerm.subst μ
          (δ.paper2022OldReembed e₀
            ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
              δ e₀ u r).actualisation p)) =
          ν.actualisation q := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let β := δ.paper2022ReconstructedSubstitution e₀ u ν.substitution
  have hβEq : ∀ e,
      ScopedTerm.substAcross β (δ.underlyingEquation e).lhs =
      ScopedTerm.substAcross β (δ.underlyingEquation e).rhs := by
    intro e
    by_cases he : e = e₀
    · subst e
      exact δ.paper2022ReconstructedSubstitution_solves_selected
        e₀ u ν.substitution
    · let retained : {e : Fin δ.diagram.presentation.graph.edgeCount //
        e ≠ e₀} := ⟨e, he⟩
      have hparts := hlinked retained
      let newEdge := indices.edge.backward retained
      change ScopedTerm.substAcross β (δ.underlyingEquation e).lhs =
        ScopedTerm.substAcross β (δ.underlyingEquation e).rhs
      rw [δ.paper2022ReconstructedSubstitution_term e₀ u ν.substitution,
        δ.paper2022ReconstructedSubstitution_term e₀ u ν.substitution]
      calc
        _ = ScopedTerm.subst ν.substitution (Δ.underlyingEquation newEdge).lhs :=
          congrArg (ScopedTerm.subst ν.substitution) hparts.1
        _ = ScopedTerm.subst ν.substitution (Δ.underlyingEquation newEdge).rhs :=
          ν.solves newEdge
        _ = _ :=
          congrArg (ScopedTerm.subst ν.substitution) hparts.2.symm
  have hβActual : ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
      ScopedTerm.substAcross β (δ.freeRayTerm p) =
        ν.actualisation
          ((δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p) := by
    intro p
    let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
    rw [δ.paper2022ReconstructedSubstitution_term e₀ u ν.substitution]
    change ScopedTerm.subst ν.substitution
      (ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
        (δ.freeRayTerm p)) = ScopedTerm.subst ν.substitution (Δ.freeRayTerm q)
    exact congrArg (ScopedTerm.subst ν.substitution) (hfree p)
  exact δ.paper2022Principal_reverseInstance_of_actualised_reconstruction
    hi ho hc e₀ u r ν β hβEq hβActual

end TranscendentalSyntax.SourceStellar
