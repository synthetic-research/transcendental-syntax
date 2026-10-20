import TranscendentalSyntax.FusionFreeRayValues
import TranscendentalSyntax.CanonicalPortDecoder
import TranscendentalSyntax.CanonicalResidualConstellation
import TranscendentalSyntax.ContractionFinIndexTotal
import TranscendentalSyntax.ContractionConstellation
import TranscendentalSyntax.ScopedUnifierReification

/-!
# An actualisation square at the literal 2022 Φ+φ source

Originally Study 51.

There is an important distinction between the new fused star's
SELECTED-EDGE substitution and the PRINCIPAL GLOBAL solution of the
residual equation family. The 2022 nondeleting source actually stores
the former. We identify every old free ray at a fused endpoint with
one genuine, position-traced ray of that actual new source star.

The result holds for any selected substitution, and specializes to
the principal selected-edge substitution in the objective fragment.
It is intentionally NOT yet an equality of global principal
actualisations (Lemma 2.24), because that additionally requires
transporting a principal remainder solution across the NEW
occurrence-variable scopes and preserving all free-ray indices.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- A real source ray of the nondeleting 2022 Φ+φ at the freshly
allocated fused source-star index zero. In particular, it is NOT a
ray of the artificial occurrence-expanded constellation. -/
def DiagramOver.paper2022FusedIndexedRay
    (δ : DiagramOver Ψ A)
    (fused : RawStar σ)
    (j : Fin fused.1) :
    IndexedRay (δ.withFusedStar fused) 0 where
  count := fused.1
  star := fused.2
  found := rfl
  index := j

@[simp] theorem DiagramOver.paper2022FusedIndexedRay_value
    (δ : DiagramOver Ψ A)
    (fused : RawStar σ)
    (j : Fin fused.1) :
    (δ.paper2022FusedIndexedRay fused j).value = fused.2 j := rfl

@[simp] theorem DiagramOver.paper2022FusedIndexedRay_position
    (δ : DiagramOver Ψ A)
    (fused : RawStar σ)
    (j : Fin fused.1) :
    (δ.paper2022FusedIndexedRay fused j).index.val = j.val := rfl

/-- Every old free occurrence at an endpoint of the selected edge is
present in the actual new fused star's Fin-indexed ray inventory,
at a position decoded back to that VERY SAME original occurrence.
Its full coloured value is exactly the source Nat reification of
the selected substitution applied to the old free ray.

No principal SOLUTION of the residual problem, source ray term
equality on untouched templates, or output equivalence is assumed.
This covers both loops and nonloops, and does not count duplicated
raw ray VALUES as one occurrence. -/
theorem DiagramOver.paper2022FusedFreeRay_subst
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    ∃ j : Fin (δ.canonicalResidualRawStar e₀ θ).1,
      δ.canonicalPortDecode e₀ indices
        ⟨indices.vertex.backward (.inr ()), j.val⟩ = some p.val ∧
      (δ.paper2022FusedIndexedRay
        (δ.canonicalResidualRawStar e₀ θ) j).value =
        (ScopedTerm.subst θ (δ.freeRayTerm p)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  classical
  simp only [DiagramOver.paper2022FusedIndexedRay_value]
  by_cases hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀
  · have hvsource : p.val.vertex =
        δ.diagram.presentation.graph.source e₀ := by
      rcases hv with h | h
      · exact h
      · exact h.trans hloop.symm
    obtain ⟨q, hport, hvalue, _⟩ :=
      δ.loopCanonicalFreeRay_subst e₀ hloop θ p hvsource
    have hstar : δ.canonicalResidualRawStar e₀ θ =
        δ.loopCanonicalRawStar e₀ hloop θ := by
      simp [DiagramOver.canonicalResidualRawStar, hloop]
    rw [hstar]
    refine ⟨(δ.loopFusionIndex e₀ hloop).backward q, ?_, ?_⟩
    · calc
        δ.canonicalPortDecode e₀ indices
            ⟨indices.vertex.backward (.inr ()),
              ((δ.loopFusionIndex e₀ hloop).backward q).val⟩ =
          some (δ.loopFusedOriginalPort e₀ hloop q) :=
            δ.canonicalPortDecode_loopFusion e₀ indices hloop q
        _ = some p.val := congrArg Option.some hport
    · exact hvalue
  · obtain ⟨q, hport, hvalue, _⟩ :=
      δ.nonloopCanonicalFreeRay_subst e₀ hloop θ p hv
    have hstar : δ.canonicalResidualRawStar e₀ θ =
        δ.nonloopCanonicalRawStar e₀ θ := by
      simp [DiagramOver.canonicalResidualRawStar, hloop]
    rw [hstar]
    refine ⟨(δ.nonloopFusionIndex e₀).backward q, ?_, ?_⟩
    · calc
        δ.canonicalPortDecode e₀ indices
            ⟨indices.vertex.backward (.inr ()),
              ((δ.nonloopFusionIndex e₀).backward q).val⟩ =
          some (δ.fusedStarOriginalPort e₀ q) :=
            δ.canonicalPortDecode_nonloopFusion e₀ indices hloop q
        _ = some p.val := congrArg Option.some hport
    · exact hvalue

/-- The exact first stage of principal fusion as an equality of
genuine source-indexed, fully coloured rays at 2022 Φ+φ index zero.
The only difference from the previous theorem is specializing the
selected substitution to the given mathematical principal unifier. -/
theorem DiagramOver.paper2022FusedFreeRay_selectedPrincipal
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    ∃ j : Fin (δ.canonicalResidualRawStar e₀ u.substitution).1,
      δ.canonicalPortDecode e₀
        (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀)
        ⟨(δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inr ()), j.val⟩ = some p.val ∧
      (δ.paper2022FusedIndexedRay
        (δ.canonicalResidualRawStar e₀ u.substitution) j).value =
        (ScopedTerm.subst u.substitution (δ.freeRayTerm p)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  exact δ.paper2022FusedFreeRay_subst e₀
    (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀)
    u.substitution p hv


/-- The principal selected-edge MGU followed by a principal solution
of the remaining OLD-scoped equation family commutes with evaluating
each actual indexed free ray of the 2022 fused source star.

This is an exact **fully coloured, source-Nat-variable** instance
identity at a unique old-port-decoded position. It uses the existing
verified source reification of substitutions and the original
principal equation-family fusion theorem.

Important: the composed substitution is expressed in the ORIGINAL
diagram's collision-free variable scope. This does not establish
that it is a principal solution for the newly constructed residual
diagram's different occurrence scopes. -/
theorem DiagramOver.paper2022FusedFreeRay_afterEquationFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    let code := ScopeCode.forFin δ.diagram.presentation.graph.vertexCount
    ∃ j : Fin (δ.canonicalResidualRawStar e₀ u.substitution).1,
      δ.canonicalPortDecode e₀
        (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀)
        ⟨(δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inr ()), j.val⟩ = some p.val ∧
      Term.subst (ScopedTerm.sourceSubstitution code r.substitution)
        (δ.paper2022FusedIndexedRay
          (δ.canonicalResidualRawStar e₀ u.substitution) j).value =
        ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
            δ e₀ u r).actualisation p).toSource code := by
  classical
  let code := ScopeCode.forFin δ.diagram.presentation.graph.vertexCount
  obtain ⟨j, hdecode, hvalue⟩ :=
    δ.paper2022FusedFreeRay_selectedPrincipal e₀ u p hv
  refine ⟨j, hdecode, ?_⟩
  calc
    Term.subst (ScopedTerm.sourceSubstitution code r.substitution)
        (δ.paper2022FusedIndexedRay
          (δ.canonicalResidualRawStar e₀ u.substitution) j).value =
      Term.subst (ScopedTerm.sourceSubstitution code r.substitution)
        ((ScopedTerm.subst u.substitution (δ.freeRayTerm p)).toSource code) := by
          rw [hvalue]
    _ = (ScopedTerm.subst r.substitution
          (ScopedTerm.subst u.substitution (δ.freeRayTerm p))).toSource code :=
      (ScopedTerm.toSource_subst code r.substitution
        (ScopedTerm.subst u.substitution (δ.freeRayTerm p))).symm
    _ = ((DiagramOver.PrincipalProblemSolution.afterEquationFusion
          δ e₀ u r).actualisation p).toSource code := by
      rw [DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation
        δ e₀ u r p]

end TranscendentalSyntax.SourceStellar
