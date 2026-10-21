import TranscendentalSyntax.ContractionJointObservation

/-!
# Track A3 — finite ES2022 nondeleting contraction traces

The source-qualified induction state includes the REAL source
constellation, a ready occurrence-indexed diagram, and a principal
solution. The constellation, graph and variable scope are permitted
to change at each contraction. A move carries:
* an indexed selected edge and its principal unifier;
* a principal solution of the old substituted remainder;
* a principal solution of the actual new source diagram.

No global equality of variable supplies is assumed. The universal
single-equation MGU existence property remains an explicit hypothesis
for constructing a trace. Execution witness multiplicity is not
considered here.
-/

namespace TranscendentalSyntax.SourceStellar

/-- One admissible mathematical source diagram with an explicit
principal solution, allowing different constellations at later stages. -/
structure SourceStage (σ : Signature) (A : Bool → Nat → Prop) where
  constellation : Constellation σ
  diagram : DiagramOver constellation A
  ready : diagram.ContractionReady
  principal : diagram.PrincipalProblemSolution

namespace SourceStage

variable {σ : Signature} {A : Bool → Nat → Prop}

def FreePorts (s : SourceStage σ A) : Type :=
  {p : RayPort s.diagram.diagram.presentation.graph // FreePort s.diagram p}

def edgeCount (s : SourceStage σ A) : Nat :=
  s.diagram.diagram.presentation.graph.edgeCount

/-- Joint external realizability at ALL free occurrences of a stage. -/
def Observes (s : SourceStage σ A) {W : Type}
    (goal : s.FreePorts → ScopedTerm σ W) : Prop :=
  s.principal.ExternalJoint goal

/-- An admissible, mathematical contraction with its principal witnesses.
The next source diagram is computed from the selected concrete edge. -/
structure Move (s : SourceStage σ A) where
  step : s.diagram.ContractionStep
  remainder : ScopedEquation.PrincipalFamilySolution
    (ScopedEquation.fusionRemainder
      (fun e => s.diagram.underlyingEquation e) step.edge step.unifier)
  nextPrincipal : step.target.PrincipalProblemSolution

noncomputable def Move.target {s : SourceStage σ A}
    (m : s.Move) : SourceStage σ A where
  constellation := _
  diagram := m.step.target
  ready := m.step.target_ready
  principal := m.nextPrincipal

noncomputable def Move.freePortBijection {s : SourceStage σ A}
    (m : s.Move) : IndexBijection s.FreePorts m.target.FreePorts :=
  m.step.freePortBijection

theorem Move.edgeCount_lt {s : SourceStage σ A} (m : s.Move) :
    m.target.edgeCount < s.edgeCount :=
  m.step.target_edgeCount_lt

/-- A2, now independent of the stage's chosen principal representative,
and stated on the actual NEW occurrence-indexed free-port family. -/
theorem Move.observes_iff {s : SourceStage σ A}
    (m : s.Move) {W : Type}
    (goal : s.FreePorts → ScopedTerm σ W) :
    s.Observes goal ↔
      m.target.Observes (fun q => goal (m.freePortBijection.backward q)) := by
  have h := m.step.externalJoint_iff
    m.remainder m.nextPrincipal s.principal goal
  constructor
  · intro hold
    obtain ⟨ξ, hξ⟩ := h.mpr hold
    refine ⟨ξ, ?_⟩
    intro q
    have hq := hξ (m.freePortBijection.backward q)
    change ScopedTerm.substAcross ξ
      (m.target.principal.actualisation
        (m.freePortBijection.forward (m.freePortBijection.backward q))) =
      goal (m.freePortBijection.backward q) at hq
    have hcancel := m.freePortBijection.rightInv q
    rw [hcancel] at hq
    exact hq
  · rintro ⟨ξ, hξ⟩
    apply h.mp
    refine ⟨ξ, ?_⟩
    intro p
    have hp := hξ (m.freePortBijection.forward p)
    change ScopedTerm.substAcross ξ
      (m.nextPrincipal.actualisation (m.step.freePortBijection.forward p)) =
      goal (m.freePortBijection.backward (m.freePortBijection.forward p)) at hp
    have hcancel := m.freePortBijection.leftInv p
    rw [hcancel] at hp
    exact hp

/-- The original scope's explicit single-MGU hypothesis is enough to
construct the old substituted-remainder principal family. The
existence theorem for the genuine NEW residual is invoked separately
at its own vertex scope. -/
theorem Move.exists_of_positive_edgeCount
    (s : SourceStage σ A)
    (hMGU : ∀ n : Nat,
      ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hpos : 0 < s.edgeCount) :
    Nonempty s.Move := by
  classical
  let e : Fin s.edgeCount := ⟨0, hpos⟩
  obtain ⟨step⟩ := DiagramOver.ContractionStep.exists_for_edge
    s.diagram s.ready (hMGU _) e
  let R := ScopedEquation.fusionRemainder
    (fun k => s.diagram.underlyingEquation k) step.edge step.unifier
  have hR : ScopedEquation.FamilySolvable R :=
    (ScopedEquation.familySolvable_fusionRemainder_iff
      (fun k => s.diagram.underlyingEquation k)
      step.edge step.unifier).mpr
        ⟨s.principal.substitution, s.principal.solves⟩
  let index := omitFinPosition step.edge
  let Q := fun i => R (index.forward i)
  obtain ⟨θ, hθ⟩ := hR
  have hQ : ScopedEquation.FamilySolvable Q :=
    ⟨θ, fun i => hθ (index.forward i)⟩
  obtain ⟨q⟩ := ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU
    (hMGU _) _ Q hQ
  let remainder : ScopedEquation.PrincipalFamilySolution R :=
    ScopedEquation.PrincipalFamilySolution.reindex R index q
  obtain ⟨ν⟩ := step.target.principalProblemSolution_exists_of_singleMGU
    step.target_ready.correct (hMGU _)
  exact ⟨{ step := step, remainder := remainder, nextPrincipal := ν }⟩

/-- A finite ordered path of ACTUAL source contractions and the
composite bijection on FREE RAY OCCURRENCES. The induction does not
identify intermediate scoped variable types. -/
inductive Reaches :
    (s t : SourceStage σ A) → IndexBijection s.FreePorts t.FreePorts → Prop where
  | refl (s : SourceStage σ A) :
      Reaches s s (IndexBijection.identity s.FreePorts)
  | cons {s : SourceStage σ A} (m : s.Move) {t : SourceStage σ A}
      {i : IndexBijection m.target.FreePorts t.FreePorts}
      (tail : Reaches m.target t i) :
      Reaches s t (m.freePortBijection.trans i)

/-- Every concrete finite sequence of source contractions preserves
the joint external output observations, composed along its genuine
occurrence-level free-port bijections. -/
theorem Reaches.observes_iff
    {s t : SourceStage σ A} {i : IndexBijection s.FreePorts t.FreePorts}
    (h : s.Reaches t i) {W : Type}
    (goal : s.FreePorts → ScopedTerm σ W) :
    s.Observes goal ↔
      t.Observes (fun q => goal (i.backward q)) := by
  induction h generalizing W with
  | refl => rfl
  | cons m tail ih =>
      exact (m.observes_iff goal).trans
        (ih (fun q => goal (m.freePortBijection.backward q)))

/-- The measure used for induction is the EXACT number of graph-edge
occurrences, not the cardinality of the unification equation set. -/
theorem Move.edgeCount_eq_sub_one {s : SourceStage σ A} (m : s.Move) :
    m.target.edgeCount = s.edgeCount - 1 :=
  m.step.target_edgeCount

/-- Under the explicit singleton MGU assumption in EVERY finite
variable scope, finitely many actual ES2022 nondeleting contractions
reach a zero-edge stage, carrying a complete free-occurrence bijection.
No unproved execution witness or output equivalence is built into the
trace: the latter follows from Reaches.observes_iff. -/
theorem exists_terminal
    (hMGU : ∀ n : Nat,
      ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (s : SourceStage σ A) :
    ∃ (t : SourceStage σ A) (i : IndexBijection s.FreePorts t.FreePorts),
      s.Reaches t i ∧ t.edgeCount = 0 := by
  have ih : ∀ n : Nat, ∀ s : SourceStage σ A, s.edgeCount = n →
      ∃ (t : SourceStage σ A) (i : IndexBijection s.FreePorts t.FreePorts),
        s.Reaches t i ∧ t.edgeCount = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      intro s hn
      by_cases hz : s.edgeCount = 0
      · exact ⟨s, IndexBijection.identity s.FreePorts, Reaches.refl s, hz⟩
      · obtain ⟨m⟩ := Move.exists_of_positive_edgeCount s hMGU
          (Nat.pos_of_ne_zero hz)
        have hm : m.target.edgeCount < n := by
          rw [← hn]
          exact m.edgeCount_lt
        obtain ⟨t, i, path, terminal⟩ :=
          smaller m.target.edgeCount hm m.target rfl
        exact ⟨t, m.freePortBijection.trans i, Reaches.cons m path, terminal⟩
  exact ih s.edgeCount s rfl

end SourceStage

end TranscendentalSyntax.SourceStellar
