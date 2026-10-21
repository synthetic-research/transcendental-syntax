import TranscendentalSyntax.ContractionSequence

/-!
# ES2022 Example 2.9: 2 + 2 = 4

A calibration of the actualisation, and of `ContractionSequence`, on ES2022's
addition example: Example 2.9, with the diagram of Figure 11(b) and the fusion
of Figure 14. The diagram, and the values that solve its equations, come from
#113 and #126.

**Fixture.** The constellation has three stars:
- the fact `[+add(0, Y, Y)]`;
- the rule `[−add(X, Y, Z), +add(s(X), Y, s(Z))]`;
- the query `[−add(2, 2, R), R]`.

Figure 11(b)'s diagram `δ` is the path fact — rule — rule — query, with the rule
at two vertices (`two_rule_occurrences`). It is ray-injective, objective and
correct (`ready`), and template-simple too (`template_simple`), so it lies in the
literal reading of ES2022 Def 2.16 as well.

- **Every solution sends `R` to `4`** (`every_solution_sends_R_to_four`). The
  three equations force it, through `Y = 2` at the query.
- **Every principal actualisation is `[4]`.** The query's `R` is the only free
  ray (`freePort_eq_query`), and it actualises to `4`
  (`principal_actualisation_eq_four`). A principal solution is given explicitly
  (`principal`).
- **Every contraction sequence ends at `[4]`**, as Figure 14's does
  (`every_sequence_ends_at_four`). Whatever the order of the moves, a sequence
  that removes every edge has three moves and ends at one vertex with one free
  ray, `4`. This applies `ContractionStage.Reaches.actualisation_of_terminal`.

The output is ground, so here it is equal, not only a variant.

**Figures 11(a) and 11(c) are not correct** (ES2022 Def 2.23: their equations
have no solution). ES2022 draws them as the same path with the rule at one
vertex (11(a), "0 recursive call") and at three (11(c), "2 recursive calls");
11(b) has it at two. The fact gives the first rule `X = 0` and each further
rule adds one, so the last rule's head is `add(k, …)` for `k` rules, and the
query `add(2, …)` matches it only for `k = 2` (`not_correct2022_A`,
`not_correct2022_C`). Both are diagrams over the same constellation, with
occurrence-simple links; nothing here says whether they are saturated.

The two readings of the simple ray-link graph of ES2022 Def 2.16 part here.
Figure 11(a) is template-simple too (`templateSimple_A`), but 11(c) is not
(`not_templateSimple_C`): its two recursion links join the same template ports,
the rule's `+add` and `−add`. So under the literal template-indexed reading
11(c) is not a diagram at all, although ES2022 draws it as one. Its
unsolvability is a result in the occurrence-simple reading, which
`SimpleRayLinks` formalises.

**Not here:** saturation and the class census of `Φ^{2+2}_N`, so its whole
execution; Figure 14's three steps as an explicit run.
-/

namespace TranscendentalSyntax.SourceStellar.TwoPlusTwo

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

/-- Figure 11(b)'s diagram: fact — rule — rule — query, with the rule's one
template at two vertices. -/
def δ : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver presented

/-- The rule is used at two vertices, both labelled by its one template. -/
theorem two_rule_occurrences :
    δ.diagram.presentation.map.vertex (1 : Fin 4) =
      δ.diagram.presentation.map.vertex (2 : Fin 4) ∧
    (1 : Fin 4) ≠ (2 : Fin 4) :=
  ⟨rfl, by decide⟩

/-- The links are simple even with ray ports read per template, the literal
reading of ES2022 Def 2.16. -/
theorem template_simple : TemplateSimpleRayLinks δ.diagram.presentation :=
  templateSimple

/-! ## Every solution sends `R` to `4` -/

/-- The numeral `n`, scoped: `s(…s(0)…)`. -/
private def num {ι : Type} : Nat → ScopedTerm σ ι
  | 0 => .app (.plain 2) Fin.elim0
  | n + 1 => .app (.plain 1) (fun _ => num n)

private theorem substAcross_num {ι κ : Type} (η : ι → Nat → ScopedTerm σ κ) (n : Nat) :
    ScopedTerm.substAcross η (num n) = num n := by
  induction n with
  | zero => exact congrArg (ScopedTerm.app (.plain 2)) (funext fun i => Fin.elim0 i)
  | succ n ih => exact congrArg (ScopedTerm.app (.plain 1)) (funext fun _ => ih)

private theorem subst_num {ι : Type} (η : ι → Nat → ScopedTerm σ ι) (n : Nat) :
    ScopedTerm.subst η (num n) = num n := by
  rw [← ScopedTerm.substAcross_sameScope]
  exact substAcross_num η n

/-- The source's `0`, erased and scoped, under any substitution. -/
private theorem scoped_zero {ι : Type} (η : ι → Nat → ScopedTerm σ ι) (v : ι) :
    ScopedTerm.subst η (ScopedTerm.fromTerm v (Term.underlying zero)) = num 0 :=
  congrArg (ScopedTerm.app (.plain 2)) (funext fun i => Fin.elim0 i)

/-- The source's `2`, erased and scoped, under any substitution. -/
private theorem scoped_two {ι : Type} (η : ι → Nat → ScopedTerm σ ι) (v : ι) :
    ScopedTerm.subst η (ScopedTerm.fromTerm v (Term.underlying two)) = num 2 :=
  congrArg (ScopedTerm.app (.plain 1)) (funext fun _ =>
    congrArg (ScopedTerm.app (.plain 1)) (funext fun _ => scoped_zero η v))

/-- One argument of an equation between two `add` terms. -/
private theorem component {ι : Type} {f g : Fin 3 → ScopedTerm σ ι}
    (h : ScopedTerm.app (Head.plain 0 : Head σ) f = ScopedTerm.app (Head.plain 0 : Head σ) g)
    (j : Fin 3) : f j = g j :=
  congrFun (eq_of_heq (ScopedTerm.app.inj h).2) j

/-- What the three equations say, argument by argument. -/
private theorem forced (η : Fin 4 → Nat → ScopedTerm σ (Fin 4))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) :
    η 1 0 = num 0 ∧ η 0 0 = η 1 1 ∧ η 0 0 = η 1 2 ∧
      η 2 0 = num 1 ∧ η 1 1 = η 2 1 ∧ η 2 2 = .app (.plain 1) (fun _ => η 1 2) ∧
      η 2 1 = num 2 ∧ η 3 0 = .app (.plain 1) (fun _ => η 2 2) := by
  have h0 := hη (0 : Fin 3)
  have h1 := hη (1 : Fin 3)
  have h2 := hη (2 : Fin 3)
  have a0 : ScopedTerm.subst η (ScopedTerm.fromTerm 0 (Term.underlying zero)) = η 1 0 :=
    component h0 0
  have a1 : η 0 0 = η 1 1 := component h0 1
  have a2 : η 0 0 = η 1 2 := component h0 2
  have b0 : (.app (.plain 1) (fun _ => η 1 0) : ScopedTerm σ (Fin 4)) = η 2 0 :=
    component h1 0
  have b1 : η 1 1 = η 2 1 := component h1 1
  have b2 : (.app (.plain 1) (fun _ => η 1 2) : ScopedTerm σ (Fin 4)) = η 2 2 :=
    component h1 2
  have c1 : η 2 1 = ScopedTerm.subst η (ScopedTerm.fromTerm 3 (Term.underlying two)) :=
    component h2 1
  have c2 : (.app (.plain 1) (fun _ => η 2 2) : ScopedTerm σ (Fin 4)) = η 3 0 :=
    component h2 2
  rw [scoped_zero] at a0
  rw [scoped_two] at c1
  refine ⟨a0.symm, a1, a2, ?_, b1, b2.symm, c1, c2.symm⟩
  rw [← b0, ← a0]
  rfl

/-- **Every solution sends the query's `R` to `4`.** -/
theorem every_solution_sends_R_to_four (η : Fin 4 → Nat → ScopedTerm σ (Fin 4))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) :
    η 3 0 = num 4 := by
  obtain ⟨-, a1, a2, -, b1, b2, c1, c2⟩ := forced η hη
  rw [c2, b2, ← a2, a1, b1, c1]
  rfl

/-! ## Every principal actualisation is `[4]` -/

private def θsub : Fin 4 → Nat → ScopedTerm σ (Fin 4) := fun v x =>
  match v.val, x with
  | 0, 0 => num 2
  | 1, 0 => num 0
  | 1, 1 => num 2
  | 1, 2 => num 2
  | 2, 0 => num 1
  | 2, 1 => num 2
  | 2, 2 => num 3
  | 3, 0 => num 4
  | _, _ => .var v x

/-- A principal solution: it sends every variable that occurs to its forced
value, `Y = 2` at the fact, `X = 0, Y = Z = 2` and `X = 1, Y = 2, Z = 3` at the two
rule vertices, and `R = 4` at the query. -/
def principal : δ.PrincipalProblemSolution where
  substitution := θsub
  solves := by
    intro e
    rcases allEdges e with h | h | h
    all_goals subst e
    all_goals refine congrArg (ScopedTerm.app (.plain 0)) (funext fun j => ?_)
    all_goals rcases fin3_cases j with h | h | h
    all_goals subst j
    · exact scoped_zero θsub 0
    all_goals first
      | rfl
      | exact (scoped_two θsub 3).symm
  principal := by
    intro η hη
    obtain ⟨h10, h00, h00', h20, h11, h22, h21, h30⟩ := forced η hη
    have v00 : η (0 : Fin 4) 0 = num 2 := h00.trans (h11.trans h21)
    have v12 : η (1 : Fin 4) 2 = num 2 := h00'.symm.trans v00
    have v22 : η (2 : Fin 4) 2 = num 3 := by rw [h22, v12]; rfl
    have v30 : η (3 : Fin 4) 0 = num 4 := by rw [h30, v22]; rfl
    refine ⟨η, fun v x => ?_⟩
    rcases allVertices v with h | h | h | h <;> subst v <;> rcases x with _ | _ | _ | x
    all_goals first
      | rfl
      | exact v00.trans (subst_num η 2).symm
      | exact h10.trans (subst_num η 0).symm
      | exact (h11.trans h21).trans (subst_num η 2).symm
      | exact v12.trans (subst_num η 2).symm
      | exact h20.trans (subst_num η 1).symm
      | exact h21.trans (subst_num η 2).symm
      | exact v22.trans (subst_num η 3).symm
      | exact v30.trans (subst_num η 4).symm

theorem correct2022 : δ.correct2022 :=
  ⟨principal.substitution, principal.solves⟩

private theorem plain_zero : PlainTerm zero :=
  PlainTerm.app 2 _ (fun i => Fin.elim0 i)

private theorem plain_suc {t : Term σ} (h : PlainTerm t) : PlainTerm (suc t) :=
  PlainTerm.app 1 _ (fun _ => h)

theorem objectivePrefixOnly : δ.ObjectivePrefixOnly := by
  intro e
  rcases allEdges e with h | h | h
  all_goals subst e
  · refine ⟨true, 0, rfl, _, _, rfl, rfl, fun j => ?_, fun j => ?_, trivial, trivial⟩
    all_goals rcases fin3_cases j with h | h | h
    all_goals subst j
    all_goals first
      | exact plain_zero
      | exact PlainTerm.var 0
      | exact PlainTerm.var 1
      | exact PlainTerm.var 2
  · refine ⟨true, 0, rfl, _, _, rfl, rfl, fun j => ?_, fun j => ?_, trivial, trivial⟩
    all_goals rcases fin3_cases j with h | h | h
    all_goals subst j
    all_goals first
      | exact PlainTerm.var 0
      | exact PlainTerm.var 1
      | exact PlainTerm.var 2
      | exact plain_suc (PlainTerm.var 0)
      | exact plain_suc (PlainTerm.var 2)
  · refine ⟨true, 0, rfl, _, _, rfl, rfl, fun j => ?_, fun j => ?_, trivial, trivial⟩
    all_goals rcases fin3_cases j with h | h | h
    all_goals subst j
    all_goals first
      | exact PlainTerm.var 0
      | exact PlainTerm.var 1
      | exact plain_suc (PlainTerm.var 0)
      | exact plain_suc (PlainTerm.var 2)
      | exact plain_suc (plain_suc plain_zero)

private theorem incidence_injective : δ.IncidencePortInjective := by
  intro ⟨e, side⟩ ⟨f, other⟩ h
  rcases allEdges e with he | he | he <;> rcases allEdges f with hf | hf | hf
  all_goals subst e; subst f
  all_goals cases side <;> cases other
  all_goals first
    | rfl
    | (exfalso; revert h; decide)

theorem ready : δ.ContractionReady :=
  ⟨correct2022, δ.rayInjective_of_incidencePortInjective incidence_injective,
    objectivePrefixOnly⟩

/-- The query's `R`: vertex 3, position 1. -/
def queryResult : RayPort δ.diagram.presentation.graph :=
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

/-- The query's `R` is the only free ray: every other ray carries a link. -/
theorem freePort_eq_query (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    p.val = queryResult := by
  obtain ⟨⟨v, j⟩, havail, hinc⟩ := p
  obtain ⟨r, hr⟩ := δ.rawRayAtAvailablePort ⟨v, j⟩ havail
  have hj : j < r.count := by
    have := r.index.isLt
    change r.index.val = j at hr
    omega
  have used : ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
      δ.diagram.presentation.leftPort e = ⟨v, j⟩ ∨
        δ.diagram.presentation.rightPort e = ⟨v, j⟩ → False :=
    fun e h => hinc ⟨e, h⟩
  rcases allVertices v with h | h | h | h <;> subst v
  · have hc : r.count = 1 := by
      have h := r.found
      change some (⟨1, factStar⟩ : RawStar σ) = some ⟨r.count, r.star⟩ at h
      exact (congrArg Sigma.fst (Option.some.inj h)).symm
    obtain rfl : j = 0 := by omega
    exact (used (0 : Fin 3) (Or.inl rfl)).elim
  · have hc : r.count = 2 := by
      have h := r.found
      change some (⟨2, recursionStar⟩ : RawStar σ) = some ⟨r.count, r.star⟩ at h
      exact (congrArg Sigma.fst (Option.some.inj h)).symm
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (used (0 : Fin 3) (Or.inr rfl)).elim
    · exact (used (1 : Fin 3) (Or.inl rfl)).elim
  · have hc : r.count = 2 := by
      have h := r.found
      change some (⟨2, recursionStar⟩ : RawStar σ) = some ⟨r.count, r.star⟩ at h
      exact (congrArg Sigma.fst (Option.some.inj h)).symm
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (used (1 : Fin 3) (Or.inr rfl)).elim
    · exact (used (2 : Fin 3) (Or.inl rfl)).elim
  · have hc : r.count = 2 := by
      have h := r.found
      change some (⟨2, queryStar⟩ : RawStar σ) = some ⟨r.count, r.star⟩ at h
      exact (congrArg Sigma.fst (Option.some.inj h)).symm
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (used (2 : Fin 3) (Or.inr rfl)).elim
    · rfl

private def resultWitness : δ.FreeRayWitness where
  port := queryResult
  ray := { count := 2, star := queryStar, found := by rfl, index := 1 }
  position_eq := rfl
  free := queryResult_free

/-- **Every principal actualisation is `[4]`**: its only ray, the query's `R`,
is `4`. -/
theorem principal_actualisation_eq_four (θ : δ.PrincipalProblemSolution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    θ.actualisation p = num 4 := by
  obtain rfl : p = ⟨queryResult, queryResult_free⟩ := Subtype.ext (freePort_eq_query p)
  exact (θ.actualisation_witness resultWitness).trans
    (every_solution_sends_R_to_four θ.substitution θ.solves)

/-! ## Every contraction sequence ends at `[4]` -/

/-- **Every contraction sequence ends at `[4]`** (ES2022 Figure 14). For any
principal solution and any order of the moves, a sequence that removes every
edge has three moves and ends at one vertex with one free ray, which is `4`. -/
theorem every_sequence_ends_at_four (θ : δ.PrincipalProblemSolution)
    {t : ContractionStage σ C}
    {i : IndexBijection (⟨_, δ, ready, θ⟩ : ContractionStage σ C).FreePorts t.FreePorts}
    {n : Nat} (h : (⟨_, δ, ready, θ⟩ : ContractionStage σ C).Reaches t i n)
    (hz : t.edgeCount = 0) :
    n = 3 ∧ t.diagram.diagram.presentation.graph.vertexCount = 1 ∧
      (∃ q : t.FreePorts, ∀ q' : t.FreePorts, q' = q) ∧
      ∀ q : t.FreePorts, t.diagram.freeRayTerm q = num 4 := by
  obtain ⟨hn, hv, ⟨μ, hμ⟩, -⟩ := h.actualisation_of_terminal hz
  refine ⟨hn, hv, ⟨i.forward ⟨queryResult, queryResult_free⟩, fun q' => ?_⟩, fun q => ?_⟩
  · rw [← i.rightInv q']
    exact congrArg i.forward (Subtype.ext (freePort_eq_query (i.backward q')))
  · have hq := hμ (i.backward q)
    rw [i.rightInv, principal_actualisation_eq_four θ, substAcross_num] at hq
    exact hq.symm

/-! ## Figures 11(a) and 11(c) are not correct -/

/-- The scoped numerals are distinct: `n + 1` is never `0`. -/
private theorem num_succ_ne_zero {ι : Type} (n : Nat) : (num (n + 1) : ScopedTerm σ ι) ≠ num 0 := by
  intro h
  have hh := (ScopedTerm.app.inj h).1
  injection hh with h'
  exact absurd h' (by decide)

/-- Peeling one successor off both sides. -/
private theorem num_succ_inj {ι : Type} {n m : Nat}
    (h : (num (n + 1) : ScopedTerm σ ι) = num (m + 1)) : (num n : ScopedTerm σ ι) = num m :=
  congrFun (eq_of_heq (ScopedTerm.app.inj h).2) ⟨0, by decide⟩

/-- Figure 11(a)'s graph: fact — rule — query. -/
private def graphA : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun e => if e.val = 0 then 0 else 1
  target := fun e => if e.val = 0 then 1 else 2

private theorem allVerticesA (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := fin3_cases v

private theorem allEdgesA (e : Fin 2) : e = 0 ∨ e = 1 := by
  have h : e.val < 2 := e.isLt
  have k : e.val = 0 ∨ e.val = 1 := by omega
  rcases k with k | k
  · exact Or.inl (Fin.ext k)
  · exact Or.inr (Fin.ext k)

private theorem connectedA : graphA.Connected := by
  have h10 : FiniteMultigraph.Walk graphA (1 : Fin 3) (0 : Fin 3) :=
    .step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
  have h20 : FiniteMultigraph.Walk graphA (2 : Fin 3) (0 : Fin 3) :=
    .step (v := (1 : Fin 3)) (1 : Fin 2) (Or.inr ⟨rfl, rfl⟩) h10
  have toRoot : ∀ v : Fin 3, FiniteMultigraph.Walk graphA v (0 : Fin 3) := by
    intro v
    rcases allVerticesA v with hv | hv | hv
    · subst v; exact .refl _
    · subst v; exact h10
    · subst v; exact h20
  exact ⟨by decide, fun u v => (toRoot u).trans (toRoot v).symm⟩

private def graphMapA : GraphHomomorphism Φ C graphA where
  vertex := fun v => if v.val = 0 then 0 else if v.val = 2 then 2 else 1
  vertexDefined := by
    intro v
    rcases allVerticesA v with h | h | h
    all_goals (subst v; rfl)
  edge := fun e => if e.val = 0 then baseLink else queryLink
  preservesSource := by
    intro e
    rcases allEdgesA e with h | h
    all_goals subst e
    all_goals rfl
  preservesTarget := by
    intro e
    rcases allEdgesA e with h | h
    all_goals subst e
    all_goals rfl

private def presentationA : DiagramPresentation Φ C := ⟨graphA, graphMapA⟩

private theorem simpleA : SimpleRayLinks presentationA := by
  unfold SimpleRayLinks
  decide

/-- **Figure 11(a)**: fact — rule — query, with the rule at one vertex. -/
def δA : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver ⟨presentationA, connectedA, simpleA⟩

/-- Figure 11(a)'s equations have no solution. -/
private theorem unsolvableA (η : Fin 3 → Nat → ScopedTerm σ (Fin 3))
    (hη : ∀ e, ScopedEquation.Satisfied η (δA.underlyingEquation e)) : False := by
  have a0 : ScopedTerm.subst η (ScopedTerm.fromTerm 0 (Term.underlying zero)) = η 1 0 :=
    component (hη (0 : Fin 2)) 0
  have c0 : (.app (.plain 1) (fun _ => η 1 0) : ScopedTerm σ (Fin 3)) =
      ScopedTerm.subst η (ScopedTerm.fromTerm 2 (Term.underlying two)) :=
    component (hη (1 : Fin 2)) 0
  rw [scoped_zero] at a0
  rw [scoped_two, ← a0] at c0
  exact num_succ_ne_zero 0 (num_succ_inj c0).symm

/-- **Figure 11(a) is not correct.** The fact gives the rule `X = 0`, so the
rule's head is `add(1, …)`, which does not match the query's `add(2, …)`. -/
theorem not_correct2022_A : ¬ δA.correct2022 := fun ⟨η, hη⟩ => unsolvableA η hη

/-- Figure 11(a) is template-simple too: its two links join different template
ports. -/
theorem templateSimple_A : TemplateSimpleRayLinks δA.diagram.presentation := by
  show TemplateSimpleRayLinks presentationA
  unfold TemplateSimpleRayLinks
  decide

/-- Figure 11(c)'s graph: fact — rule — rule — rule — query. -/
private def graphC : FiniteMultigraph where
  vertexCount := 5
  edgeCount := 4
  source := fun e => if e.val = 0 then 0 else if e.val = 1 then 1 else if e.val = 2 then 2 else 3
  target := fun e => if e.val = 0 then 1 else if e.val = 1 then 2 else if e.val = 2 then 3 else 4

private theorem allVerticesC (v : Fin 5) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by
  have h : v.val < 5 := v.isLt
  have k : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 := by omega
  rcases k with k | k | k | k | k
  · exact Or.inl (Fin.ext k)
  · exact Or.inr (Or.inl (Fin.ext k))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext k)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext k))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext k))))

private theorem allEdgesC (e : Fin 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  have h : e.val < 4 := e.isLt
  have k : e.val = 0 ∨ e.val = 1 ∨ e.val = 2 ∨ e.val = 3 := by omega
  rcases k with k | k | k | k
  · exact Or.inl (Fin.ext k)
  · exact Or.inr (Or.inl (Fin.ext k))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext k)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext k)))

private theorem connectedC : graphC.Connected := by
  have h10 : FiniteMultigraph.Walk graphC (1 : Fin 5) (0 : Fin 5) :=
    .step (0 : Fin 4) (Or.inr ⟨rfl, rfl⟩) (.refl _)
  have h20 : FiniteMultigraph.Walk graphC (2 : Fin 5) (0 : Fin 5) :=
    .step (v := (1 : Fin 5)) (1 : Fin 4) (Or.inr ⟨rfl, rfl⟩) h10
  have h30 : FiniteMultigraph.Walk graphC (3 : Fin 5) (0 : Fin 5) :=
    .step (v := (2 : Fin 5)) (2 : Fin 4) (Or.inr ⟨rfl, rfl⟩) h20
  have h40 : FiniteMultigraph.Walk graphC (4 : Fin 5) (0 : Fin 5) :=
    .step (v := (3 : Fin 5)) (3 : Fin 4) (Or.inr ⟨rfl, rfl⟩) h30
  have toRoot : ∀ v : Fin 5, FiniteMultigraph.Walk graphC v (0 : Fin 5) := by
    intro v
    rcases allVerticesC v with hv | hv | hv | hv | hv
    · subst v; exact .refl _
    · subst v; exact h10
    · subst v; exact h20
    · subst v; exact h30
    · subst v; exact h40
  exact ⟨by decide, fun u v => (toRoot u).trans (toRoot v).symm⟩

private def graphMapC : GraphHomomorphism Φ C graphC where
  vertex := fun v => if v.val = 0 then 0 else if v.val = 4 then 2 else 1
  vertexDefined := by
    intro v
    rcases allVerticesC v with h | h | h | h | h
    all_goals (subst v; rfl)
  edge := fun e => if e.val = 0 then baseLink else if e.val = 3 then queryLink
    else recursiveLink
  preservesSource := by
    intro e
    rcases allEdgesC e with h | h | h | h
    all_goals subst e
    all_goals rfl
  preservesTarget := by
    intro e
    rcases allEdgesC e with h | h | h | h
    all_goals subst e
    all_goals rfl

private def presentationC : DiagramPresentation Φ C := ⟨graphC, graphMapC⟩

private theorem simpleC : SimpleRayLinks presentationC := by
  unfold SimpleRayLinks
  decide

/-- **Figure 11(c)**: fact — rule — rule — rule — query, with the rule at three
vertices. -/
def δC : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver ⟨presentationC, connectedC, simpleC⟩

/-- Figure 11(c)'s equations have no solution. -/
private theorem unsolvableC (η : Fin 5 → Nat → ScopedTerm σ (Fin 5))
    (hη : ∀ e, ScopedEquation.Satisfied η (δC.underlyingEquation e)) : False := by
  have a0 : ScopedTerm.subst η (ScopedTerm.fromTerm 0 (Term.underlying zero)) = η 1 0 :=
    component (hη (0 : Fin 4)) 0
  have b0 : (.app (.plain 1) (fun _ => η 1 0) : ScopedTerm σ (Fin 5)) = η 2 0 :=
    component (hη (1 : Fin 4)) 0
  have b0' : (.app (.plain 1) (fun _ => η 2 0) : ScopedTerm σ (Fin 5)) = η 3 0 :=
    component (hη (2 : Fin 4)) 0
  have c0 : (.app (.plain 1) (fun _ => η 3 0) : ScopedTerm σ (Fin 5)) =
      ScopedTerm.subst η (ScopedTerm.fromTerm 4 (Term.underlying two)) :=
    component (hη (3 : Fin 4)) 0
  rw [scoped_zero] at a0
  rw [scoped_two, ← b0', ← b0, ← a0] at c0
  exact num_succ_ne_zero 0 (num_succ_inj (num_succ_inj c0))

/-- **Figure 11(c) is not correct.** The fact gives the first rule `X = 0`, so
the rules' heads are `add(1, …)`, `add(2, …)` and `add(3, …)`; the last does not
match the query's `add(2, …)`. -/
theorem not_correct2022_C : ¬ δC.correct2022 := fun ⟨η, hη⟩ => unsolvableC η hη

/-- **Figure 11(c) is not template-simple**: its two recursion links join the
same template ports, the rule's `+add` and `−add`. It is a diagram only in the
occurrence-simple reading of ES2022 Def 2.16. -/
theorem not_templateSimple_C : ¬ TemplateSimpleRayLinks δC.diagram.presentation := by
  show ¬ TemplateSimpleRayLinks presentationC
  unfold TemplateSimpleRayLinks
  decide

end TranscendentalSyntax.SourceStellar.TwoPlusTwo
