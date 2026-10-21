import TranscendentalSyntax.Paper2022ForwardRetainedRawTransport
import TranscendentalSyntax.Paper2022OutputNormalForm

/-!
# Track A2 — joint external observations from source-derived reverse map

The paper-style contraction has different occurrence variable supplies
before and after fusion. The correct common observer therefore chooses
ANY external variable scope W and ONE substitution for the COMPLETE
family of actual free rays, not independent substitutions per output.

The source-derived two-way principal instance theorems transport these
observations in both directions, respecting arbitrary variable sharing.
All evidence is conditional solely on the explicitly stated source,
selected-edge and two principal-family-solution hypotheses.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The two common principal-family instance directions in the
canonical fused output scope. Neither direction depends on treating
the noninjective scope-back map as a global variable renaming. -/
theorem DiagramOver.paper2022Principal_actualisations_mutual_fusedInstances_source
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (ν : (δ.contractEdge
      hi ho hc e₀ u).PrincipalProblemSolution) :
    (∃ μ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ
          (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount),
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        let q := (δ.contractEdgeFreePortBijection hi ho hc e₀ u).forward p
        ScopedTerm.subst μ (ν.actualisation q) =
          δ.paper2022OldReembed e₀
            ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
              δ e₀ u r).actualisation p)) ∧
    (∃ κ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ
          (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount),
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        let q := (δ.contractEdgeFreePortBijection hi ho hc e₀ u).forward p
        ScopedTerm.subst κ
          (δ.paper2022OldReembed e₀
            ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
              δ e₀ u r).actualisation p)) =
          ν.actualisation q) :=
  ⟨δ.paper2022Principal_actualisation_fusedNormalForm hi ho hc e₀ u r ν,
   δ.paper2022Principal_reverseInstance_source hi ho hc e₀ u r ν⟩

/-- Full source-qualified, joint external observational equivalence
of the ORIGINAL completed principal output family with the ACTUAL
nondeleting 2022 Phi+phi residual's separately chosen principal family.

W is arbitrary; both sides use a *single* substitution shared across
ALL real corresponding free occurrence ports. We never identify
original diagram vertex variables with contracted vertex variables
or silently quotient duplicated free-ray templates.

This is strictly about principal actualisation output substitution
closures. It does not establish execution witness multiplicities,
the unrestricted Eng-Seiller Theorem 2.25, or existence of MGUs
where none has explicitly been supplied. -/
theorem DiagramOver.paper2022Principal_externalJointBehaviour_iff_source
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (ν : (δ.contractEdge
      hi ho hc e₀ u).PrincipalProblemSolution)
    {W : Type}
    (goal : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ W) :
    (∃ ξ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ W,
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        ScopedTerm.substAcross ξ
          (ν.actualisation
            ((δ.contractEdgeFreePortBijection hi ho hc e₀ u).forward p)) = goal p) ↔
    (∃ η : Fin δ.diagram.presentation.graph.vertexCount →
        Nat → ScopedTerm σ W,
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        ScopedTerm.substAcross η
          ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
            δ e₀ u r).actualisation p) = goal p) := by
  let τ := δ.paper2022ScopeBack e₀ u
  let oldWhole := DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r
  obtain ⟨⟨μ, hμ⟩, ⟨κ, hκ⟩⟩ :=
    δ.paper2022Principal_actualisations_mutual_fusedInstances_source
      hi ho hc e₀ u r ν
  constructor
  · rintro ⟨ξ, hξ⟩
    let post : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ W :=
      fun w x => ScopedTerm.substAcross ξ (κ w x)
    let η : Fin δ.diagram.presentation.graph.vertexCount → Nat →
        ScopedTerm σ W :=
      fun v x => ScopedTerm.substAcross post
        (δ.paper2022OldReembed e₀ (ScopedTerm.var v x))
    refine ⟨η, ?_⟩
    intro p
    let q := (δ.contractEdgeFreePortBijection hi ho hc e₀ u).forward p
    have hη (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
        ScopedTerm.substAcross η t =
          ScopedTerm.substAcross post (δ.paper2022OldReembed e₀ t) := by
      induction t with
      | var v x => rfl
      | app head args ih =>
          change ScopedTerm.app head (fun i => ScopedTerm.substAcross η (args i)) =
            ScopedTerm.app head
              (fun i => ScopedTerm.substAcross post
                (δ.paper2022OldReembed e₀ (args i)))
          apply congrArg (ScopedTerm.app head)
          funext i
          exact ih i
    calc
      ScopedTerm.substAcross η (oldWhole.actualisation p) =
        ScopedTerm.substAcross post
          (δ.paper2022OldReembed e₀ (oldWhole.actualisation p)) :=
          hη _
      _ = ScopedTerm.substAcross ξ
          (ScopedTerm.subst κ
            (δ.paper2022OldReembed e₀ (oldWhole.actualisation p))) := by
          exact (ScopedTerm.substAcross_comp κ ξ _).symm
      _ = ScopedTerm.substAcross ξ (ν.actualisation q) :=
          congrArg (ScopedTerm.substAcross ξ) (hκ p)
      _ = goal p := hξ p
  · rintro ⟨η, hη⟩
    let decode : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ W :=
      fun w x => ScopedTerm.substAcross η (τ w x)
    let ξ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
        Nat → ScopedTerm σ W :=
      fun w x => ScopedTerm.substAcross decode (μ w x)
    refine ⟨ξ, ?_⟩
    intro p
    let q := (δ.contractEdgeFreePortBijection hi ho hc e₀ u).forward p
    have hdecode (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
        ScopedTerm.substAcross decode (δ.paper2022OldReembed e₀ t) =
          ScopedTerm.substAcross η t := by
      change ScopedTerm.substAcross
        (fun w x => ScopedTerm.substAcross η (τ w x))
        (δ.paper2022OldReembed e₀ t) = ScopedTerm.substAcross η t
      rw [← ScopedTerm.substAcross_hetero_comp τ η
        (δ.paper2022OldReembed e₀ t)]
      exact congrArg (ScopedTerm.substAcross η)
        (δ.paper2022OldReembed_scopeBack e₀ u t)
    calc
      ScopedTerm.substAcross ξ (ν.actualisation q) =
        ScopedTerm.substAcross decode
          (ScopedTerm.subst μ (ν.actualisation q)) :=
          (ScopedTerm.substAcross_comp μ decode _).symm
      _ = ScopedTerm.substAcross decode
          (δ.paper2022OldReembed e₀ (oldWhole.actualisation p)) :=
          congrArg (ScopedTerm.substAcross decode) (hμ p)
      _ = ScopedTerm.substAcross η (oldWhole.actualisation p) :=
          hdecode _
      _ = goal p := hη p

end TranscendentalSyntax.SourceStellar
