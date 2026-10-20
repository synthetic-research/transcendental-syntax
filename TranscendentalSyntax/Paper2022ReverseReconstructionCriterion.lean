import TranscendentalSyntax.Paper2022ReverseCrossScopeFactor

/-!
# Track A2 — reverse source-output reconstruction gate

A reverse joint output instance follows from ONE source-level map
from all ORIGINAL diagram variables to the ACTUAL NEW contracted
variable supply, provided that map:
  (i) is a model of EVERY original underlying link equation;
  (ii) maps EVERY original raw, fully coloured FREE ray occurrence
       to its actual new free-ray value under the known port isomorphism.

These are statements about edge/raw source syntax. They do not
assume any desired equality of final principal actualisations, nor
that the 2022 backward scope map admits an inverse. The proof
transports principality across finite scope supplies using the
independent theorem in Paper2022ReverseCrossScopeFactor.

Proving the existence of the source map for all genuine objective
nondeleting contractions is the remaining concrete Gate A2 task;
this file carefully does not assert that it has already been done.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Reembedding S is universal for evaluating an OLD term into
an arbitrary NEW term algebra: precompose any old-to-new substitution
with the concrete scope-back τ, and applying it to S(t) gives exactly
the old-to-new substitution of t. No global inverse of τ is used. -/
theorem DiagramOver.paper2022Reembed_evalAcross
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (θ : Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ
        (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount))
    (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    ScopedTerm.subst
      (fun w x => ScopedTerm.substAcross θ (δ.paper2022ScopeBack e₀ u w x))
      (δ.paper2022OldReembed e₀ t) =
        ScopedTerm.substAcross θ t := by
  rw [← ScopedTerm.substAcross_self
      (fun w x => ScopedTerm.substAcross θ (δ.paper2022ScopeBack e₀ u w x))
      (δ.paper2022OldReembed e₀ t)]
  rw [← ScopedTerm.substAcross_hetero_comp
    (δ.paper2022ScopeBack e₀ u) θ (δ.paper2022OldReembed e₀ t)]
  exact congrArg (ScopedTerm.substAcross θ)
    (δ.paper2022OldReembed_scopeBack e₀ u t)

/-- Precise sufficient condition for REVERSE principal actualisation
factorization on EVERY genuine occurrence-indexed free ray.

Unlike earlier one-way results, this constructs a common substitution
FROM canonical fused old principal outputs TO unspecialized NEW
principal outputs. It needs a source-level β that:
  1. solves all old actual link equations in the NEW variable supply;
  2. sends the old raw free-ray terms to the real residual raw terms.

Neither condition mentions arbitrary selected-edge MGUs beyond the
explicit old principal solution, and neither identifies differently
scoped principal representatives by a raw equality. -/
theorem DiagramOver.paper2022Principal_reverseInstance_of_reconstruction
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
    (β : Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ
        (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount))
    (hβEq : ∀ e,
      ScopedTerm.substAcross β (δ.underlyingEquation e).lhs =
      ScopedTerm.substAcross β (δ.underlyingEquation e).rhs)
    (hβFree : ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
      ScopedTerm.substAcross β (δ.freeRayTerm p) =
      (δ.objectivePaper2022InstanceResidualDiagramOver
        hi ho hc e₀ u).freeRayTerm
        ((δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p)) :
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
  let oldWhole := DiagramOver.PrincipalProblemSolution.afterEquationFusion
    δ e₀ u r
  let oldFamily : ScopedEquation.PrincipalFamilySolution
      (fun e => δ.underlyingEquation e) := {
    substitution := oldWhole.substitution
    solves := oldWhole.solves
    principal := oldWhole.principal
  }
  have hn : 0 < indices.vertexCount :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (indices.vertex.backward (.inr ())).isLt
  obtain ⟨θ, hθ⟩ :=
    ScopedEquation.PrincipalFamilySolution.factorAcrossFinite_term
      (fun e => δ.underlyingEquation e) oldFamily
      (δ.diagram.presentation.graph.source e₀)
      indices.vertexCount hn β hβEq
  let θpost : Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin indices.vertexCount) :=
    fun v x => ScopedTerm.subst ν.substitution (θ v x)
  let μ : Fin indices.vertexCount → Nat → ScopedTerm σ (Fin indices.vertexCount) :=
    fun w x => ScopedTerm.substAcross θpost (δ.paper2022ScopeBack e₀ u w x)
  refine ⟨μ, ?_⟩
  intro p
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  have hfact := hθ (δ.freeRayTerm p)
  have hcomp (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
      ScopedTerm.substAcross θpost t =
        ScopedTerm.subst ν.substitution (ScopedTerm.substAcross θ t) := by
    induction t with
    | var v x => rfl
    | app head args ih =>
        change ScopedTerm.app head
            (fun i => ScopedTerm.substAcross θpost (args i)) =
          ScopedTerm.app head
            (fun i => ScopedTerm.subst ν.substitution
              (ScopedTerm.substAcross θ (args i)))
        apply congrArg (ScopedTerm.app head)
        funext i
        exact ih i
  change ScopedTerm.subst μ
      (δ.paper2022OldReembed e₀ (oldWhole.actualisation p)) =
    ν.actualisation q
  calc
    _ = ScopedTerm.substAcross θpost (oldWhole.actualisation p) :=
          δ.paper2022Reembed_evalAcross e₀ u θpost (oldWhole.actualisation p)
    _ = ScopedTerm.subst ν.substitution
          (ScopedTerm.substAcross θ (oldWhole.actualisation p)) :=
          hcomp (oldWhole.actualisation p)
    _ = ScopedTerm.subst ν.substitution
          (ScopedTerm.substAcross β (δ.freeRayTerm p)) := by
          exact congrArg (ScopedTerm.subst ν.substitution) hfact.symm
    _ = ScopedTerm.subst ν.substitution (Δ.freeRayTerm q) :=
          congrArg (ScopedTerm.subst ν.substitution) (hβFree p)
    _ = ν.actualisation q := rfl


/-- The optimally scoped reverse criterion: ONE old-variable map into
the actual new-variable supply must solve every original equation
and must reproduce each *ACTUALISED* residual output under the
genuine free-occurrence correspondence.

This is strictly weaker than demanding equality to residual RAW ray
terms before applying the new diagram's global principal substitution.

The proof does not assume any new-principal/old-principal equality;
it derives a common reverse instance from the universal property
of the original principal solution in a different variable scope.
There is still a real source-level existence obligation for β. -/
theorem DiagramOver.paper2022Principal_reverseInstance_of_actualised_reconstruction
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
    (β : Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ
        (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount))
    (hβEq : ∀ e,
      ScopedTerm.substAcross β (δ.underlyingEquation e).lhs =
      ScopedTerm.substAcross β (δ.underlyingEquation e).rhs)
    (hβActual : ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
      ScopedTerm.substAcross β (δ.freeRayTerm p) =
        ν.actualisation
          ((δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p)) :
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
  let oldWhole := DiagramOver.PrincipalProblemSolution.afterEquationFusion
    δ e₀ u r
  let oldFamily : ScopedEquation.PrincipalFamilySolution
      (fun e => δ.underlyingEquation e) := {
    substitution := oldWhole.substitution
    solves := oldWhole.solves
    principal := oldWhole.principal
  }
  have hn : 0 < indices.vertexCount :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (indices.vertex.backward (.inr ())).isLt
  obtain ⟨θ, hθ⟩ :=
    ScopedEquation.PrincipalFamilySolution.factorAcrossFinite_term
      (fun e => δ.underlyingEquation e) oldFamily
      (δ.diagram.presentation.graph.source e₀)
      indices.vertexCount hn β hβEq
  let μ : Fin indices.vertexCount → Nat → ScopedTerm σ (Fin indices.vertexCount) :=
    fun w x => ScopedTerm.substAcross θ (δ.paper2022ScopeBack e₀ u w x)
  refine ⟨μ, ?_⟩
  intro p
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  change ScopedTerm.subst μ
      (δ.paper2022OldReembed e₀ (oldWhole.actualisation p)) =
    ν.actualisation q
  have hEval := δ.paper2022Reembed_evalAcross e₀ u θ
    (oldWhole.actualisation p)
  exact hEval.trans ((hθ (δ.freeRayTerm p)).symm.trans (hβActual p))

end TranscendentalSyntax.SourceStellar
