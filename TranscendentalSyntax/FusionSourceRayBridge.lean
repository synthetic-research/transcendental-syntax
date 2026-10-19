import TranscendentalSyntax.ContractionOccurrenceStars
import TranscendentalSyntax.ContractionStarTerms
import TranscendentalSyntax.FusionCanonical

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


/-!
## Canonical fused-star instances: non-loop and loop, respectively

The source-side star placed in the reserved constellation slot is
now the actual canonically indexed fused star, evaluated under the
SAME complete composed principal substitution as the individually
substituted old occurrence stars. These are real RawConstellation
indices, not a synthetic free-ray table.

A non-loop must not be reinterpreted as a self-loop: the source
produces a disjoint sum of two different source-star occurrences.
A loop retains one star occurrence with two ports deleted.
-/

/-- For a selected edge joining DISTINCT diagram vertices, each
original free occurrence remains at an actual indexed ray in the
canonical occurrence-expanded source constellation containing the
genuine non-loop fused star. -/
theorem DiagramOver.nonloopCanonicalExpandedFreeRay_afterFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (_hnonloop : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (δ.expandedPortRay
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution
      (δ.nonloopCanonicalRawStar e₀
        (DiagramOver.PrincipalProblemSolution.afterEquationFusion
          δ e₀ u r).substitution)
      p.val p.property.1).value =
    ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).actualisation p).toSource
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  exact δ.expandedFreeRay_principal_actualisation
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r)
    (δ.nonloopCanonicalRawStar e₀
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution) p

/-- For a selected SELF-LOOP, the canonical fused star deletes its
two linked positions on the SINGLE diagram occurrence, and every
free old occurrence still appears at its separately substituted
source-star position with the same principal actualisation value. -/
theorem DiagramOver.loopCanonicalExpandedFreeRay_afterFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (δ.expandedPortRay
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution
      (δ.loopCanonicalRawStar e₀ hloop
        (DiagramOver.PrincipalProblemSolution.afterEquationFusion
          δ e₀ u r).substitution)
      p.val p.property.1).value =
    ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).actualisation p).toSource
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  exact δ.expandedFreeRay_principal_actualisation
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion δ e₀ u r)
    (δ.loopCanonicalRawStar e₀ hloop
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).substitution) p

end TranscendentalSyntax.SourceStellar
