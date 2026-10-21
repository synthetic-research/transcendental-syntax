import TranscendentalSyntax.ContractionFiniteTrace

/-!
# Track A3: principal actualisation versus terminal zero-edge rays

The finite source contraction theorem is combined with the precise
no-edge principal actualisation equation. The theorem states equality
of JOINT external substitution observations, rather than literal
cross-scope term equality or equality of counted stellar executions.

This is a source-qualified objective fragment of ES2022 Theorem 2.25,
not a claim about the permissive or subjective source calculus.
-/

namespace TranscendentalSyntax.SourceStellar

namespace SourceStage

variable {σ : Signature} {A : Bool → Nat → Prop}

/-- The terminal source problem has zero equations; its canonical
identity principal solution returns the actual free-ray terms unchanged.
Any other principal solution gives exactly the same joint external
observations, without claiming equality of chosen representatives. -/
theorem terminalObserves_iff
    (t : SourceStage σ A)
    (hz : t.edgeCount = 0)
    {W : Type}
    (goal : t.FreePorts → ScopedTerm σ W) :
    t.Observes goal ↔
      ∃ ξ : Fin t.diagram.diagram.presentation.graph.vertexCount →
          Nat → ScopedTerm σ W,
        ∀ q : t.FreePorts,
          ScopedTerm.substAcross ξ (t.diagram.freeRayTerm q) = goal q := by
  have h := t.principal.externalJoint_iff
    (DiagramOver.PrincipalProblemSolution.ofNoEdges t.diagram hz) goal
  constructor
  · intro hobs
    obtain ⟨ξ, hξ⟩ := h.mp hobs
    refine ⟨ξ, ?_⟩
    intro q
    have hterm :=
      DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation t.diagram hz q
    have hq := hξ q
    rw [hterm] at hq
    exact hq
  · rintro ⟨ξ, hξ⟩
    apply h.mpr
    refine ⟨ξ, ?_⟩
    intro q
    have hterm :=
      DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation t.diagram hz q
    change ScopedTerm.substAcross ξ
      ((DiagramOver.PrincipalProblemSolution.ofNoEdges t.diagram hz).actualisation q) =
      goal q
    rw [hterm]
    exact hξ q

/-- **Gate A3:** Under an explicit single-equation MGU existence
principle for each finite vertex scope, every admissible correct
ray-injective objective-prefix source diagram with a principal
solution contracts by finitely many genuine nondeleting ES2022
steps to a zero-edge source diagram.

For EVERY external variable scope W and EVERY target family indexed
by the ORIGINAL actual free-ray occurrences, the original principal
actualisation jointly realises the family iff ONE substitution of the
terminal source diagram's raw free rays realises the same family.
The occurrence correspondence is the composite of actual free-port
isomorphisms; no per-output independent renaming is permitted. -/
theorem exists_terminal_jointActualisation
    (hMGU : ∀ n : Nat,
      ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (s : SourceStage σ A) :
    ∃ (t : SourceStage σ A)
      (i : IndexBijection s.FreePorts t.FreePorts),
      t.edgeCount = 0 ∧
      ∀ {W : Type} (goal : s.FreePorts → ScopedTerm σ W),
        s.Observes goal ↔
          ∃ ξ : Fin t.diagram.diagram.presentation.graph.vertexCount →
              Nat → ScopedTerm σ W,
            ∀ p : s.FreePorts,
              ScopedTerm.substAcross ξ
                (t.diagram.freeRayTerm (i.forward p)) = goal p := by
  obtain ⟨t, i, path, hz⟩ := exists_terminal hMGU s
  refine ⟨t, i, hz, ?_⟩
  intro W goal
  have htrace := path.observes_iff goal
  have hterminal :=
    terminalObserves_iff t hz (fun q => goal (i.backward q))
  constructor
  · intro hobs
    obtain ⟨ξ, hξ⟩ := hterminal.mp (htrace.mp hobs)
    refine ⟨ξ, ?_⟩
    intro p
    have hp := hξ (i.forward p)
    simpa only [i.leftInv] using hp
  · rintro ⟨ξ, hξ⟩
    apply htrace.mpr
    apply hterminal.mpr
    refine ⟨ξ, ?_⟩
    intro q
    have hq := hξ (i.backward q)
    simpa only [i.rightInv] using hq

end SourceStage

end TranscendentalSyntax.SourceStellar
