import TranscendentalSyntax.BinaryUnifierGrammar
import TranscendentalSyntax.FinitePrincipalMGUExistence
import TranscendentalSyntax.ContractionStep
import TranscendentalSyntax.Execution
import TranscendentalSyntax.ContractionSequence

/-!
# The permitted bridge to the certified binary unifier

Stage 8 of the bridge, and its public results: principal unifiers exist for every
solvable equation, every finite solvable family and every correct diagram, for
any signature. So the main library's results that assume
`SingleEquationMGUExists` hold here without it: a contraction step exists at every
edge of a diagram in the contraction domain (`ContractionDomain`), and every
correct saturated class has a presentation, so the output of every class of the
ray-injective execution is defined. The stages that prove them are
`BinaryUnifierEncoding`, `BinaryUnifierDecoding`, `BinaryUnifierReflection` and
`BinaryUnifierGrammar`.

The bridge modules are the only ones allowed to import `FiniteModel`, and no
primary module may import them.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {V : Type}

/-- Full source-level single-equation MGU existence for arbitrary
ranked signatures, nested colours and occurrence-scoped variables,
derived from the actual total binary solver and its sorted-derivation
invariant. No source grammar or factorization assumption remains. -/
theorem ScopedEquation.singleMGUExists_fromCertifiedBinary
    (code : ScopeCode V) :
    ScopedEquation.SingleEquationMGUExists σ V := by
  classical
  exact ScopedEquation.singleMGUExists_of_binarySolverGrammar code
    (ScopedEquation.certifiedBinaryMGU_grammar code)



/-- Every finite jointly solvable family of genuine scoped source
equations has a principal solution, including duplicate equations
indexed by distinct diagram edges. This instantiates the existing
finite-family induction with the now-established singleton theorem. -/
theorem ScopedEquation.principalFamily_exists_certified
    (code : ScopeCode V) (n : Nat)
    (P : Fin n → ScopedEquation σ V)
    (h : ScopedEquation.FamilySolvable P) :
    Nonempty (ScopedEquation.PrincipalFamilySolution P) := by
  classical
  exact ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU
    (ScopedEquation.singleMGUExists_fromCertifiedBinary code) n P h

/-- Every correct 2022-style source diagram has a principal solution
of its complete occurrence-scoped, edge-indexed underlying problem,
without the earlier standalone single-equation MGU hypothesis.
This is a unification theorem, not an unrestricted fusion theorem. -/
theorem DiagramOver.principalProblemSolution_exists_certified
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) (hc : δ.correct2022) :
    Nonempty δ.PrincipalProblemSolution := by
  classical
  let code : ScopeCode (Fin δ.diagram.presentation.graph.vertexCount) :=
    ScopeCode.forFin δ.diagram.presentation.graph.vertexCount
  exact δ.principalProblemSolution_exists_of_singleMGU hc
    (ScopedEquation.singleMGUExists_fromCertifiedBinary code)

/-- Principal unifiers of single equations exist in every finite vertex
scope. This is the hypothesis that the main library's existence results take. -/
theorem ScopedEquation.singleMGUExists_fin_certified (n : Nat) :
    ScopedEquation.SingleEquationMGUExists σ (Fin n) :=
  ScopedEquation.singleMGUExists_fromCertifiedBinary (ScopeCode.forFin n)

/-- A contraction step at any chosen edge of a correct, ray-injective diagram
with objective links: a step whose edge is the chosen one
(`DiagramOver.ContractionStep.exists_for_edge`), for any signature. -/
theorem DiagramOver.ContractionStep.exists_for_edge_certified
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) (h : δ.ContractionDomain)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ∃ s : δ.ContractionStep, s.edge = e :=
  DiagramOver.ContractionStep.exists_for_edge δ h
    (ScopedEquation.singleMGUExists_fin_certified _) e

/-- Every correct saturated class has a presentation, for any signature, with
no separate MGU hypothesis. To choose one, pass `singleMGUExists_fin_certified`
to `RayInjectiveCorrectSaturatedDiagram.chosenPresentation`. -/
theorem RayInjectiveCorrectSaturatedDiagram.presentation_nonempty_certified
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (d : RayInjectiveCorrectSaturatedDiagram Ψ A) : Nonempty d.Presentation :=
  d.presentation_nonempty ScopedEquation.singleMGUExists_fin_certified

/-- **ES2022 Theorem 2.25, thesis §49.38**, on diagrams in the contraction domain
(ray-injective, with objective links, and correct, as `ContractionStage`
requires) and with ES2022's nondeleting step, for any signature, with no
separate MGU hypothesis (`ContractionStage.contraction_reaches_actualisation`). -/
theorem ContractionStage.contraction_reaches_actualisation_certified
    {A : Bool → Nat → Prop} (s : ContractionStage σ A) :
    ∃ (t : ContractionStage σ A) (i : IndexBijection s.FreePorts t.FreePorts),
      s.Reaches t i s.edgeCount ∧ t.edgeCount = 0 ∧
      t.diagram.diagram.presentation.graph.vertexCount = 1 ∧
      OutputEquivalentAlong i s.principal.actualisation t.diagram.freeRayTerm :=
  ContractionStage.contraction_reaches_actualisation
    ScopedEquation.singleMGUExists_fin_certified s

end TranscendentalSyntax.SourceStellar
