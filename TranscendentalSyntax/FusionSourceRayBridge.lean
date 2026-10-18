import TranscendentalSyntax.FusionFreeRayNaturality
import TranscendentalSyntax.ContractionOccurrenceStars

/-!
# Indexed free-ray actualisation inside actual substituted RawStar source data

The contracted carrier is not a complete reconstructed source diagram.
Nevertheless ContractionOccurrenceStars constructs actual RawConstellation
objects with one independently substituted RawStar per original diagram
vertex occurrence and a fresh slot for the fused source star.

Here we show that at *each free ray occurrence* the actual IndexedRay
of this bona fide RawConstellation encodes precisely the principal
actualisation, with no loss of occurrence identity or internal colour.
This is a bridge from scoped abstract actualisation to actual indexed
source syntax, not a proof that all remaining links are Dual.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- On every free occurrence, reading the actual corresponding ray
from the occurrence-expanded raw constellation produces exactly the
source encoding of its principal actualisation. The fused star is
arbitrary because this ray belongs to a separately substituted
occurrence-indexed raw star, not to the fused star itself. -/
theorem DiagramOver.expandedFreeRay_principal_actualisation
    (δ : DiagramOver Ψ A)
    (u : δ.PrincipalProblemSolution)
    (fused : RawStar σ)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (δ.expandedPortRay u.substitution fused
      p.val p.property.1).value =
      (u.actualisation p).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  classical
  let r := Classical.choose
    (δ.rawRayAtAvailablePort p.val p.property.1)
  have hr : r.index.val = p.val.position :=
    Classical.choose_spec (δ.rawRayAtAvailablePort p.val p.property.1)
  have hw := δ.expandedPortRay_value u.substitution fused
    p.val p.property.1 r hr
  have ht : δ.freeRayTerm p =
      ScopedTerm.fromTerm p.val.vertex r.value := by
    let w : δ.FreeRayWitness := {
      port := p.val
      ray := r
      position_eq := hr
      free := p.property
    }
    exact δ.freeRayTerm_witness w
  change
    (δ.expandedPortRay u.substitution fused
      p.val p.property.1).value =
    (ScopedTerm.subst u.substitution (δ.freeRayTerm p)).toSource
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)
  rw [hw, ht]

/-- Selected-edge principal unification followed by a principal
remaining-equation solution, encoded into the concrete new
occurrence-specific RawConstellation, gives the same fully coloured
free-ray term as the whole-diagram principal solution. -/
theorem DiagramOver.expandedFreeRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (fused : RawStar σ)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (δ.expandedPortRay
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution fused
      p.val p.property.1).value =
    (ScopedTerm.subst r.substitution
      (ScopedTerm.subst u.substitution (δ.freeRayTerm p))).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  rw [δ.expandedFreeRay_principal_actualisation
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r)
    fused p]
  rw [DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation
    δ e₀ u r p]

/-- The square is also indexed directly by each CONTRACTED free
occurrence. The inverse old-port map is unique and verified, so this
does not merely state a correspondence of unindexed multisets. -/
theorem DiagramOver.expandedContractedFreeRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (fused : RawStar σ)
    (p : δ.ContractedFreePort e₀) :
    (δ.expandedPortRay
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution fused
      (δ.originalFreePort e₀ p).val
      (δ.originalFreePort e₀ p).property.1).value =
    ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).actualisation (δ.originalFreePort e₀ p)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) :=
  δ.expandedFreeRay_principal_actualisation
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r)
    fused (δ.originalFreePort e₀ p)

end TranscendentalSyntax.SourceStellar
