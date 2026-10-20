import TranscendentalSyntax.DiagramQuotient
import TranscendentalSyntax.RayDuality
import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.DiagramCorrectness

/-!
# ES2022 Example 2.9 / Figures 11(b) and 14: source 2+2 diagram

Independent concrete source-grammar fixture, not a finite-model proxy.
The source consists of exactly THREE templates:
  base  [+add(0,Y,Y)]
  rule  [-add(X,Y,Z), +add(s(X),Y,s(Z))]
  query [-add(2,2,R), R]
The rule occurs twice at DIFFERENT diagram vertices.

Four diagram vertices form a three-link path:
  base(0) -- rule(1) -- rule(2) -- query(3).

Figure 14 is consistent with Figure 11(b): two recursive-rule OCCURRENCES
and one recursive CALL between them in the paper's counting convention.
Figure 11(c) has three rule occurrences and four links.
-/

namespace TranscendentalSyntax.SourceStellar.Paper2022Addition

private def σ : Signature where
  arity := fun f => if f = 0 then 3 else if f = 1 then 1 else 0
  colourable := fun f => f = 0

private def C : Bool → Nat → Prop := fun _ _ => True

private def zero : Term σ := .app (.plain 2) Fin.elim0
private def suc (t : Term σ) : Term σ :=
  .app (.plain 1) (fun _ => t)
private def one : Term σ := suc zero
private def two : Term σ := suc one
private def three : Term σ := suc two
private def four : Term σ := suc three

private def add (pol : Bool) (x y z : Term σ) : Term σ :=
  .app (.colour pol 0 rfl)
    (fun j => if j.val = 0 then x else if j.val = 1 then y else z)

private def factStar : Star σ 1 :=
  fun _ => add true zero (.var 0) (.var 0)

private def recursionStar : Star σ 2 :=
  fun j => if j.val = 0 then
    add false (.var 0) (.var 1) (.var 2)
  else
    add true (suc (.var 0)) (.var 1) (suc (.var 2))

private def queryStar : Star σ 2 :=
  fun j => if j.val = 0 then
    add false two two (.var 0)
  else .var 0

/-- All instances use the same THREE source templates; the two recursion
vertices below map to the SAME source-template index 1. -/
def Φ : RawConstellation σ :=
  fun k => if k = 0 then some ⟨1, factStar⟩
    else if k = 1 then some ⟨2, recursionStar⟩
    else if k = 2 then some ⟨2, queryStar⟩
    else none

private def factRay : IndexedRay Φ 0 where
  count := 1
  star := factStar
  found := by simp [Φ]
  index := 0

private def ruleInput : IndexedRay Φ 1 where
  count := 2
  star := recursionStar
  found := by simp [Φ]
  index := 0

private def ruleOutput : IndexedRay Φ 1 where
  count := 2
  star := recursionStar
  found := by simp [Φ]
  index := 1

private def queryInput : IndexedRay Φ 2 where
  count := 2
  star := queryStar
  found := by simp [Φ]
  index := 0

private def θbase : Nat → Term σ := fun _ => zero

private def θrec (n : Nat) : Term σ :=
  if n = 1 ∨ n = 5 then one else zero

private def θquery (n : Nat) : Term σ :=
  if n = 0 then one
  else if n = 2 then two
  else if n = 4 then three
  else if n = 1 then four
  else zero

/-- Numeric ground terms have no variables; substitutions and renamings
do not affect the empty-arity zero constructor. -/
@[simp] private theorem zero_rename (ρ : Nat → Nat) :
    Term.rename ρ zero = zero := by
  change Term.app (.plain 2 : Head σ)
      (fun j : Fin 0 => Term.rename ρ (Fin.elim0 j)) =
    Term.app (.plain 2 : Head σ) (fun j : Fin 0 => Fin.elim0 j)
  apply congrArg (Term.app (.plain 2 : Head σ))
  funext j
  exact Fin.elim0 j

@[simp] private theorem zero_subst (θ : Nat → Term σ) :
    Term.subst θ zero = zero := by
  change Term.app (.plain 2 : Head σ)
      (fun j : Fin 0 => Term.subst θ (Fin.elim0 j)) =
    Term.app (.plain 2 : Head σ) (fun j : Fin 0 => Fin.elim0 j)
  apply congrArg (Term.app (.plain 2 : Head σ))
  funext j
  exact Fin.elim0 j

@[simp] private theorem zero_opposite : Term.opposite zero = zero := by
  unfold zero
  simp only [Term.opposite]
  apply congrArg (Term.app (.plain 2 : Head σ))
  funext j
  change Fin 0 at j
  exact Fin.elim0 j

@[simp] private theorem suc_rename (ρ : Nat → Nat) (t : Term σ) :
    Term.rename ρ (suc t) = suc (Term.rename ρ t) := rfl

@[simp] private theorem suc_subst (θ : Nat → Term σ) (t : Term σ) :
    Term.subst θ (suc t) = suc (Term.subst θ t) := rfl

@[simp] private theorem suc_opposite (t : Term σ) :
    Term.opposite (suc t) = suc (Term.opposite t) := by
  unfold suc
  simp only [Term.opposite]
  apply congrArg (Term.app (.plain 1))
  funext j
  rfl

private theorem fin3_cases (i : Fin 3) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  have hi : i.val < 3 := i.isLt
  have hs : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hs with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- Polarity reversal distributes across the arity-three addition ray,
including its argument positions (rather than relying on cast reduction). -/
private theorem opposite_add (pol : Bool) (x y z : Term σ) :
    Term.opposite (add pol x y z) =
      add (!pol) (Term.opposite x) (Term.opposite y) (Term.opposite z) := by
  unfold add
  simp only [Term.opposite]
  apply congrArg (Term.app (.colour (!pol) 0 rfl))
  funext j
  rcases fin3_cases j with hj | hj | hj
  all_goals subst j
  all_goals rfl

set_option linter.unusedSimpArgs false in
private theorem baseDual :
    Dual C (add true zero (.var 0) (.var 0))
      (add false (.var 0) (.var 1) (.var 2)) := by
  refine ⟨Or.inl trivial, Or.inl trivial, θbase, ?_⟩
  rw [Term.opposite_rename, opposite_add]
  simp only [zero_opposite, suc_opposite, Term.opposite]
  simp only [Term.subst_rename]
  unfold add
  apply congrArg (Term.app (.colour true 0 rfl))
  funext j
  rcases fin3_cases j with hj | hj | hj
  all_goals subst j
  all_goals simp only [zero_rename, zero_subst, suc_rename, suc_subst]
  all_goals simp [θbase, θrec, θquery, zero_rename, zero_subst,
    suc_rename, suc_subst, Term.rename, Term.subst]

set_option linter.unusedSimpArgs false in
private theorem recursionDual :
    Dual C (add true (suc (.var 0)) (.var 1) (suc (.var 2)))
      (add false (.var 0) (.var 1) (.var 2)) := by
  refine ⟨Or.inl trivial, Or.inl trivial, θrec, ?_⟩
  rw [Term.opposite_rename, opposite_add]
  simp only [zero_opposite, suc_opposite, Term.opposite]
  simp only [Term.subst_rename]
  unfold add
  apply congrArg (Term.app (.colour true 0 rfl))
  funext j
  rcases fin3_cases j with hj | hj | hj
  all_goals subst j
  all_goals simp only [zero_rename, zero_subst, suc_rename, suc_subst]
  all_goals simp [θbase, θrec, θquery, zero_rename, zero_subst,
    suc_rename, suc_subst, Term.rename, Term.subst]
  all_goals simp [one, two, three, four, zero_opposite, suc_opposite,
    zero_subst, suc_subst]

set_option linter.unusedSimpArgs false in
private theorem queryDual :
    Dual C (add true (suc (.var 0)) (.var 1) (suc (.var 2)))
      (add false two two (.var 0)) := by
  refine ⟨Or.inl trivial, Or.inl trivial, θquery, ?_⟩
  rw [Term.opposite_rename, opposite_add]
  simp only [zero_opposite, suc_opposite, Term.opposite]
  simp only [Term.subst_rename]
  unfold add
  apply congrArg (Term.app (.colour true 0 rfl))
  funext j
  rcases fin3_cases j with hj | hj | hj
  all_goals subst j
  all_goals simp only [zero_rename, zero_subst, suc_rename, suc_subst]
  all_goals simp [θbase, θrec, θquery, zero_rename, zero_subst,
    suc_rename, suc_subst, Term.rename, Term.subst]
  all_goals simp [one, two, three, four, zero_opposite, suc_opposite,
    zero_subst, suc_subst]

private def baseLink : DependencyEdge Φ C where
  source := 0
  target := 1
  left := factRay
  right := ruleInput
  dual := by
    simpa [IndexedRay.value, factRay, ruleInput,
      factStar, recursionStar] using baseDual

private def recursiveLink : DependencyEdge Φ C where
  source := 1
  target := 1
  left := ruleOutput
  right := ruleInput
  dual := by
    simpa [IndexedRay.value, ruleOutput, ruleInput,
      recursionStar] using recursionDual

private def queryLink : DependencyEdge Φ C where
  source := 1
  target := 2
  left := ruleOutput
  right := queryInput
  dual := by
    simpa [IndexedRay.value, ruleOutput, queryInput,
      recursionStar, queryStar] using queryDual

/-- Exactly three EDGE OCCURRENCES, including both uses of the
recursion source template. -/
private def graph : FiniteMultigraph where
  vertexCount := 4
  edgeCount := 3
  source := fun e => if e.val = 0 then 0 else if e.val = 1 then 1 else 2
  target := fun e => if e.val = 0 then 1 else if e.val = 1 then 2 else 3

private theorem allVertices (v : Fin 4) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  have h : v.val < 4 := v.isLt
  have k : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 := by omega
  rcases k with k | k | k | k
  · exact Or.inl (Fin.ext k)
  · exact Or.inr (Or.inl (Fin.ext k))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext k)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext k)))

private theorem toRoot (v : Fin 4) :
    FiniteMultigraph.Walk graph v (0 : Fin 4) := by
  have h10 : FiniteMultigraph.Walk graph (1 : Fin 4) (0 : Fin 4) :=
    .step (0 : Fin 3) (Or.inr ⟨rfl, rfl⟩) (.refl _)
  have h20 : FiniteMultigraph.Walk graph (2 : Fin 4) (0 : Fin 4) :=
    .step (1 : Fin 3) (Or.inr ⟨rfl, rfl⟩) (by simpa [graph] using h10)
  have h30 : FiniteMultigraph.Walk graph (3 : Fin 4) (0 : Fin 4) :=
    .step (2 : Fin 3) (Or.inr ⟨rfl, rfl⟩) (by simpa [graph] using h20)
  rcases allVertices v with hv | hv | hv | hv
  · subst v; exact .refl _
  · subst v; exact h10
  · subst v; exact h20
  · subst v; exact h30

private theorem connected : graph.Connected := by
  constructor
  · decide
  · intro u v
    exact (toRoot u).trans (toRoot v).symm

private theorem allEdges (e : Fin 3) :
    e = 0 ∨ e = 1 ∨ e = 2 := by
  have h : e.val < 3 := e.isLt
  have k : e.val = 0 ∨ e.val = 1 ∨ e.val = 2 := by omega
  rcases k with k | k | k
  · exact Or.inl (Fin.ext k)
  · exact Or.inr (Or.inl (Fin.ext k))
  · exact Or.inr (Or.inr (Fin.ext k))

private def graphMap : GraphHomomorphism Φ C graph where
  vertex := fun v => if v.val = 0 then 0 else if v.val = 3 then 2 else 1
  vertexDefined := by
    intro v
    rcases allVertices v with h | h | h | h
    all_goals (subst v; rfl)
  edge := fun e => if e.val = 0 then baseLink
    else if e.val = 1 then recursiveLink else queryLink
  preservesSource := by
    intro e
    rcases allEdges e with h | h | h
    all_goals subst e
    all_goals rfl
  preservesTarget := by
    intro e
    rcases allEdges e with h | h | h
    all_goals subst e
    all_goals rfl

private def presentation : DiagramPresentation Φ C :=
  ⟨graph, graphMap⟩

/-- The exact path also satisfies the literal template-indexed reading
of ES2022 Definition 2.16, not only occurrence-indexed simplicity. -/
private theorem templateSimple : TemplateSimpleRayLinks presentation := by
  unfold TemplateSimpleRayLinks
  decide

private theorem simple : SimpleRayLinks presentation :=
  templateSimple_implies_occurrenceSimple presentation templateSimple

private def presented : PresentedDiagram Φ C where
  presentation := presentation
  connected := connected
  rayLinksSimple := simple

/-- The FOUR-VERTEX two-rule-occurrence diagram from ES2022 Figure 11(b).
No source template is duplicated in the source constellation itself;
the recursion template is reused through two occurrence vertices. -/
def δ : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver presented

theorem literal_template_simple : TemplateSimpleRayLinks presentation :=
  templateSimple

theorem three_links :
    δ.diagram.presentation.graph.edgeCount = 3 := rfl

theorem four_occurrences :
    δ.diagram.presentation.graph.vertexCount = 4 := rfl

theorem two_distinct_recursion_occurrences :
    δ.diagram.presentation.map.vertex (1 : Fin 4) =
      δ.diagram.presentation.map.vertex (2 : Fin 4) ∧
    (1 : Fin 4) ≠ (2 : Fin 4) := by
  constructor
  · rfl
  · decide

/-!
## Full occurrence-scoped arithmetic equation witness

This witness uses the actual four diagram-vertex variable scopes.
The source has TWO independently renamed recursion instances, so
the intermediate values at vertices 1 and 2 must be kept distinct.
-/

private abbrev V := Fin 4

private def closed (t : Term σ) : ScopedTerm σ V :=
  ScopedTerm.fromTerm (0 : V) t

/-- A satisfying substitution for all THREE indexed source links.
It does not, by itself, certify principality: that is a separate
universal-factorization obligation. -/
private def arithmeticSolution : V → Nat → ScopedTerm σ V :=
  fun v x =>
    if v = 0 ∧ x = 0 then closed two
    else if v = 1 ∧ x = 0 then closed zero
    else if v = 1 ∧ x = 1 then closed two
    else if v = 1 ∧ x = 2 then closed two
    else if v = 2 ∧ x = 0 then closed one
    else if v = 2 ∧ x = 1 then closed two
    else if v = 2 ∧ x = 2 then closed three
    else if v = 3 ∧ x = 0 then closed four
    else .var v x

/-- Check each actual source-occurrence equation; the proof uses the
graph's true linked rays, not a substituted external equation list. -/
set_option linter.unusedSimpArgs false

theorem arithmeticSolution_solves :
    ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
      ScopedEquation.Satisfied arithmeticSolution (δ.underlyingEquation e) := by
  intro e
  have he : e = (0 : Fin 3) ∨ e = (1 : Fin 3) ∨ e = (2 : Fin 3) :=
    allEdges e
  rcases he with h | h | h
  all_goals subst e
  all_goals first
    | rfl
    | simp [ScopedEquation.Satisfied, DiagramOver.underlyingEquation,
        ScopedTerm.subst, ScopedTerm.fromTerm, Term.underlying,
        arithmeticSolution, closed, δ, presentedDiagramOver, presented, presentation, graphMap,
        graph, factStar, recursionStar, queryStar, baseLink,
        recursiveLink, queryLink, add,
        zero, suc, one, two, three, four]
  all_goals
    apply congrArg (ScopedTerm.app (.plain 0 : Head σ))
    funext j
    rcases fin3_cases j with hj | hj | hj
    all_goals subst j
    all_goals simp [IndexedRay.value, factRay, ruleInput, ruleOutput,
      queryInput, factStar, recursionStar, queryStar, add,
      ScopedTerm.fromTerm, Term.underlying, ScopedTerm.subst,
      arithmeticSolution, closed, zero, suc, one, two, three, four]
    all_goals
      repeat (first
        | rfl
        | constructor
        | apply heq_of_eq
        | apply congrArg (ScopedTerm.app (.plain 1 : Head σ))
        | apply congrArg (ScopedTerm.app (.plain 2 : Head σ))
        | funext i
        | exact Fin.elim0 i)

set_option linter.unusedSimpArgs true

/-- The concrete paper addition diagram has a genuine whole-problem
solution and is 2022-correct under its source definition. -/
theorem correct2022 : δ.correct2022 :=
  ⟨arithmeticSolution, arithmeticSolution_solves⟩

/-- The unlinked query answer is the actual terminal-free occurrence
of the source diagram, not a source-template-indexed approximation. -/
private def queryResult : RayPort δ.diagram.presentation.graph :=
  ⟨(3 : Fin 4), 1⟩

theorem queryResult_free : FreePort δ queryResult := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨2, queryStar⟩ : RawStar σ), ?_, by decide⟩
    rfl
  · rintro ⟨e, he⟩
    have hnot :
        ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
          δ.diagram.presentation.leftPort e ≠ queryResult ∧
          δ.diagram.presentation.rightPort e ≠ queryResult := by decide
    rcases he with h | h
    · exact (hnot e).1 h
    · exact (hnot e).2 h

/-- Applying the complete equation solution to the genuine free query
occurrence yields the source numeral four. This is a concrete instance
of the source problem, not yet a universal principal-output theorem. -/
private def resultWitness : δ.FreeRayWitness where
  port := queryResult
  ray := {
    count := 2
    star := queryStar
    found := by rfl
    index := 1
  }
  position_eq := rfl
  free := queryResult_free

theorem queryResult_is_four :
    ScopedTerm.subst arithmeticSolution
      (δ.freeRayTerm ⟨queryResult, queryResult_free⟩) = closed four := by
  have hterm : δ.freeRayTerm ⟨queryResult, queryResult_free⟩ =
      (ScopedTerm.var (3 : Fin 4) 0 : ScopedTerm σ (Fin 4)) :=
    (δ.freeRayTerm_witness resultWitness).trans (by rfl)
  rw [hterm]
  rfl

end TranscendentalSyntax.SourceStellar.Paper2022Addition
