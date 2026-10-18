import TranscendentalSyntax.ContractionStarTerms
import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.ContractionFinIndexTotal

/-!
# Occurrence-local free-ray actualisation under edge contraction

This closes the exact free-ray inventory and substitution square on
the CONTRACTED OCCURRENCE CARRIER. It does not claim that a post-fusion
source constellation and dependency-edge map always exist.

Previous proofs separately established:
- contractedFreePortIso : original free occurrences <-> contracted free
  occurrences, including self-loops and repeated source templates;
- contractedFreeSourceRay_eq : coloured source ray term is unchanged
  on a transported free occurrence in original vertex scopes;
- afterEquationFusion_actualisation : selected edge MGU followed by
  principal remainder solution agrees with the whole-equation MGU.

Here these three obligations are combined, in both directions of
the free-port index equivalence, so the same *actual* contracted free
ray is used on every side of the commuting diagram.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- For EVERY contracted free occurrence, the whole-diagram principal
actualisation at its recovered old free occurrence equals:
   (1) look up the actual coloured ray on the contracted carrier,
   (2) apply the selected edge's principal unifier,
   (3) apply the residual equation system's principal solution.

The theorem includes self-loops and repeated source templates,
and does not assume that all surviving linked rays remain Dual after
substitution.  This is therefore a theorem about the mathematically
defined contracted occurrence carrier, not an unproved source diagram.
-/
theorem DiagramOver.contractedFreePort_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : δ.ContractedFreePort e₀) :
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion
      δ e₀ u r).actualisation (δ.originalFreePort e₀ p) =
    ScopedTerm.subst r.substitution
      (ScopedTerm.subst u.substitution
        (δ.contractedSourceRay e₀ p.val)) := by
  let old := δ.originalFreePort e₀ p
  have hback : δ.transportFreePort e₀ old = p :=
    (δ.contractedFreePortIso e₀).rightInv p
  have hterm := δ.contractedFreeSourceRay_eq e₀ old
  rw [hback] at hterm
  rw [hterm]
  exact DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation δ e₀ u r old

/-- Same commuting square indexed directly by the ORIGINAL free-ray
occurrence. The inverse statement above gives the full bijective
reindexing rather than only this easier forward direction. -/
theorem DiagramOver.originalFreePort_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion
      δ e₀ u r).actualisation p =
    ScopedTerm.subst r.substitution
      (ScopedTerm.subst u.substitution
        (δ.contractedSourceRay e₀
          (δ.transportFreePort e₀ p).val)) := by
  rw [δ.contractedFreeSourceRay_eq e₀ p]
  exact DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation δ e₀ u r p

/-- The contracted-carrier free-ray family is *exactly* reindexable
by the old occurrence-indexed family: no free occurrence is deleted
or duplicated by contraction, even when the fused endpoints originally
used the same source star template. -/
theorem DiagramOver.contractedFreePort_no_loss_no_duplication
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount) :
    (∀ p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
       δ.transportFreePort e₀ p = δ.transportFreePort e₀ q → p = q) ∧
    (∀ q : δ.ContractedFreePort e₀,
       ∃ p, δ.transportFreePort e₀ p = q) := by
  constructor
  · intro p q h
    have hh := congrArg (δ.contractedFreePortIso e₀).backward h
    calc
      p = (δ.contractedFreePortIso e₀).backward
          (δ.transportFreePort e₀ p) := ((δ.contractedFreePortIso e₀).leftInv p).symm
      _ = (δ.contractedFreePortIso e₀).backward
          (δ.transportFreePort e₀ q) := hh
      _ = q := (δ.contractedFreePortIso e₀).leftInv q
  · intro q
    exact ⟨δ.originalFreePort e₀ q,
      (δ.contractedFreePortIso e₀).rightInv q⟩

end TranscendentalSyntax.SourceStellar
