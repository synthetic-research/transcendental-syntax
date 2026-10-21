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
- **Figure 14's own run** (`figure14_run`): its three fusions, in its order
  and with its unifiers. The fact fuses with the first rule (`X ↦ 0`, `Y ↦ Y`,
  `Z ↦ Y`), the result with the second rule (`X′ ↦ s(0)`, `Y′ ↦ Y`,
  `Z′ ↦ s(Y)`), and the result with the query (`Y ↦ 2`, `R ↦ 4`; Figure 14
  prints `R ↦ 4` only). Each unifier is proved principal. The equations in
  between are the ones Figure 14 prints: `add(s(0), Y, s(Y)) = add(X′, Y′, Z′)`
  and `add(s(X′), Y′, s(Z′)) = add(2, 2, R)` after the first step, and
  `add(2, Y, s(s(Y))) = add(2, 2, R)` after the second. Each stage carries an
  explicit principal solution. The run ends at one vertex with one free ray,
  `4` (`figure14_ends_at_four`).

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
execution.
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

/-! ## Figure 14's run -/

/-- `s(t)`, scoped. -/
private abbrev sS {ι : Type} (t : ScopedTerm σ ι) : ScopedTerm σ ι :=
  .app (.plain 1) (fun _ => t)

/-- A numeral reified, read back in a scope and substituted is the numeral. -/
private theorem subst_fromTerm_toSource_num {ι κ : Type} (η : κ → Nat → ScopedTerm σ κ)
    (v : κ) (code : ScopeCode ι) (n : Nat) :
    ScopedTerm.subst η (ScopedTerm.fromTerm v ((num n : ScopedTerm σ ι).toSource code)) =
      num n := by
  induction n with
  | zero => exact congrArg (ScopedTerm.app (.plain 2)) (funext fun i => Fin.elim0 i)
  | succ n ih => exact congrArg (ScopedTerm.app (.plain 1)) (funext fun _ => ih)

/-! ### Figure 14(b): the fact and the first rule -/

/-- Figure 14(b)'s unifier: the rule's `X ↦ 0`, `Y ↦ Y` and `Z ↦ Y`, with `Y`
the fact's. -/
private def θ₁ : Fin 4 → Nat → ScopedTerm σ (Fin 4) := fun v x =>
  match v.val, x with
  | 1, 0 => num 0
  | 1, 1 => .var 0 0
  | 1, 2 => .var 0 0
  | _, _ => .var v x

/-- What the fact's link says, argument by argument. -/
private theorem forced₀ (η : Fin 4 → Nat → ScopedTerm σ (Fin 4))
    (hη : ScopedEquation.Satisfied η (δ.underlyingEquation (0 : Fin 3))) :
    η 1 0 = num 0 ∧ η 0 0 = η 1 1 ∧ η 0 0 = η 1 2 := by
  have a0 : ScopedTerm.subst η (ScopedTerm.fromTerm 0 (Term.underlying zero)) = η 1 0 :=
    component hη 0
  have a1 : η 0 0 = η 1 1 := component hη 1
  have a2 : η 0 0 = η 1 2 := component hη 2
  rw [scoped_zero] at a0
  exact ⟨a0.symm, a1, a2⟩

private def unifier₁ : ScopedEquation.PrincipalUnifier (δ.underlyingEquation (0 : Fin 3)) where
  substitution := θ₁
  solves := by
    refine congrArg (ScopedTerm.app (.plain 0)) (funext fun j => ?_)
    rcases fin3_cases j with h | h | h
    all_goals subst j
    · exact scoped_zero θ₁ 0
    all_goals rfl
  principal := by
    intro η hη
    obtain ⟨a0, a1, a2⟩ := forced₀ η hη
    refine ⟨η, fun v x => ?_⟩
    rcases allVertices v with h | h | h | h <;> subst v <;> rcases x with _ | _ | _ | x
    all_goals first
      | rfl
      | exact a0.trans (subst_num η 0).symm
      | exact a1.symm
      | exact a2.symm

private def firstStep : δ.ContractionStep := ⟨ready, (0 : Fin 3), unifier₁⟩

private noncomputable abbrev indices₁ :=
  δ.diagram.presentation.graph.canonicalContractionFinIndex (0 : Fin 3)

/-- The diagram after Figure 14(b)'s step. -/
private noncomputable abbrev Δ₁ := firstStep.target

private def ruleOld : {v : Fin δ.diagram.presentation.graph.vertexCount //
    v ≠ δ.diagram.presentation.graph.source (0 : Fin 3) ∧
    v ≠ δ.diagram.presentation.graph.target (0 : Fin 3)} :=
  ⟨(2 : Fin 4), fun h => absurd (congrArg Fin.val h) (by decide),
    fun h => absurd (congrArg Fin.val h) (by decide)⟩

private def queryOld : {v : Fin δ.diagram.presentation.graph.vertexCount //
    v ≠ δ.diagram.presentation.graph.source (0 : Fin 3) ∧
    v ≠ δ.diagram.presentation.graph.target (0 : Fin 3)} :=
  ⟨(3 : Fin 4), fun h => absurd (congrArg Fin.val h) (by decide),
    fun h => absurd (congrArg Fin.val h) (by decide)⟩

/-- The fused vertex `φ1,2`. -/
private noncomputable abbrev root₁ : Fin Δ₁.diagram.presentation.graph.vertexCount :=
  indices₁.vertex.backward (.inr ())

/-- The second rule `φ′2`, untouched. -/
private noncomputable abbrev rule₁ : Fin Δ₁.diagram.presentation.graph.vertexCount :=
  indices₁.vertex.backward (.inl ruleOld)

/-- The query `φ3`, untouched. -/
private noncomputable abbrev query₁ : Fin Δ₁.diagram.presentation.graph.vertexCount :=
  indices₁.vertex.backward (.inl queryOld)

private def recursionOld : δ.diagram.presentation.graph.ContractedEdges (0 : Fin 3) :=
  ⟨(1 : Fin 3), fun h => absurd (congrArg Fin.val h) (by decide)⟩

private def queryEdgeOld : δ.diagram.presentation.graph.ContractedEdges (0 : Fin 3) :=
  ⟨(2 : Fin 3), fun h => absurd (congrArg Fin.val h) (by decide)⟩

/-- The link `φ1,2` — `φ′2`. -/
private noncomputable abbrev e₁ : Fin Δ₁.diagram.presentation.graph.edgeCount :=
  indices₁.edge.backward recursionOld

/-- The link `φ′2` — `φ3`. -/
private noncomputable abbrev e₂ : Fin Δ₁.diagram.presentation.graph.edgeCount :=
  indices₁.edge.backward queryEdgeOld

/-- The fused star's one ray, `add(s(0), Y, s(Y))`, as a source term. -/
private noncomputable abbrev fusedRay₁ : Term σ :=
  (ScopedTerm.subst θ₁ (ScopedTerm.fromTerm (1 : Fin 4) (Term.underlying (recursionStar 1)))).toSource
    (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)

private theorem equation_e₁ :
    (Δ₁.underlyingEquation e₁).lhs = ScopedTerm.fromTerm root₁ fusedRay₁ ∧
    (Δ₁.underlyingEquation e₁).rhs =
      ScopedTerm.fromTerm rule₁ (Term.underlying (recursionStar 0)) := by
  obtain ⟨hl, hr⟩ := δ.contractEdgeForward_underlyingEquation ready.rayInjective
    ready.prefixOnly ready.correct (0 : Fin 3) unifier₁ e₁
  have hf : indices₁.edge.forward e₁ = recursionOld := indices₁.edge.rightInv _
  rw [hf] at hl hr
  refine ⟨hl.symm.trans ?_, hr.symm.trans ?_⟩
  · exact δ.contractEdgeForward_fromTerm_fused (0 : Fin 3) unifier₁ (1 : Fin 4) (Or.inr rfl)
      (Term.underlying (recursionStar 1))
  · exact δ.contractEdgeForward_fromTerm_untouched (0 : Fin 3) unifier₁ ruleOld
      (Term.underlying (recursionStar 0))

private theorem equation_e₂ :
    (Δ₁.underlyingEquation e₂).lhs =
      ScopedTerm.fromTerm rule₁ (Term.underlying (recursionStar 1)) ∧
    (Δ₁.underlyingEquation e₂).rhs =
      ScopedTerm.fromTerm query₁ (Term.underlying (queryStar 0)) := by
  obtain ⟨hl, hr⟩ := δ.contractEdgeForward_underlyingEquation ready.rayInjective
    ready.prefixOnly ready.correct (0 : Fin 3) unifier₁ e₂
  have hf : indices₁.edge.forward e₂ = queryEdgeOld := indices₁.edge.rightInv _
  rw [hf] at hl hr
  refine ⟨hl.symm.trans ?_, hr.symm.trans ?_⟩
  · exact δ.contractEdgeForward_fromTerm_untouched (0 : Fin 3) unifier₁ ruleOld
      (Term.underlying (recursionStar 1))
  · exact δ.contractEdgeForward_fromTerm_untouched (0 : Fin 3) unifier₁ queryOld
      (Term.underlying (queryStar 0))

/-- After the first step only the two kept links remain. -/
private theorem edges₁ (e : Fin Δ₁.diagram.presentation.graph.edgeCount) : e = e₁ ∨ e = e₂ := by
  have he := indices₁.edge.leftInv e
  rcases h : indices₁.edge.forward e with ⟨k, hk⟩
  have hk' : k.val = 1 ∨ k.val = 2 := by
    have hlt := k.isLt
    have h0 : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
    change k.val < 3 at hlt
    omega
  rw [h] at he
  rcases hk' with h1 | h2
  · left
    have hc : (⟨k, hk⟩ : δ.diagram.presentation.graph.ContractedEdges (0 : Fin 3)) =
        recursionOld := Subtype.ext (Fin.ext h1)
    rw [hc] at he
    exact he.symm
  · right
    have hc : (⟨k, hk⟩ : δ.diagram.presentation.graph.ContractedEdges (0 : Fin 3)) =
        queryEdgeOld := Subtype.ext (Fin.ext h2)
    rw [hc] at he
    exact he.symm

/-- What the first equation after the first step says, argument by argument. -/
private theorem forced_e₁ (η : Fin Δ₁.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin Δ₁.diagram.presentation.graph.vertexCount))
    (h₁ : ScopedEquation.Satisfied η (Δ₁.underlyingEquation e₁)) :
    η rule₁ 0 = num 1 ∧ η root₁ 0 = η rule₁ 1 ∧ η rule₁ 2 = sS (η root₁ 0) := by
  unfold ScopedEquation.Satisfied at h₁
  rw [equation_e₁.1, equation_e₁.2] at h₁
  have a0 : sS (ScopedTerm.subst η (ScopedTerm.fromTerm root₁
      ((num 0 : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)))) = η rule₁ 0 :=
    component h₁ 0
  have a1 : η root₁ 0 = η rule₁ 1 := component h₁ 1
  have a2 : sS (η root₁ 0) = η rule₁ 2 := component h₁ 2
  rw [subst_fromTerm_toSource_num] at a0
  exact ⟨a0.symm, a1, a2.symm⟩

/-- What the second equation after the first step says, argument by argument. -/
private theorem forced_e₂ (η : Fin Δ₁.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin Δ₁.diagram.presentation.graph.vertexCount))
    (h₂ : ScopedEquation.Satisfied η (Δ₁.underlyingEquation e₂)) :
    η rule₁ 1 = num 2 ∧ η query₁ 0 = sS (η rule₁ 2) := by
  unfold ScopedEquation.Satisfied at h₂
  rw [equation_e₂.1, equation_e₂.2] at h₂
  have b1 : η rule₁ 1 = ScopedTerm.subst η (ScopedTerm.fromTerm query₁ (Term.underlying two)) :=
    component h₂ 1
  have b2 : sS (η rule₁ 2) = η query₁ 0 := component h₂ 2
  rw [scoped_two] at b1
  exact ⟨b1, b2.symm⟩

/-- A principal solution after the first step: the fused star's `Y ↦ 2`, the
second rule's `X ↦ 1`, `Y ↦ 2` and `Z ↦ 3`, and the query's `R ↦ 4`. -/
private noncomputable def θΔ₁ (w : Fin Δ₁.diagram.presentation.graph.vertexCount) (x : Nat) :
    ScopedTerm σ (Fin Δ₁.diagram.presentation.graph.vertexCount) :=
  match indices₁.vertex.forward w, x with
  | .inr _, 0 => num 2
  | .inl v, 0 => if v.val.val = 2 then num 1 else if v.val.val = 3 then num 4 else .var w 0
  | .inl v, 1 => if v.val.val = 2 then num 2 else .var w 1
  | .inl v, 2 => if v.val.val = 2 then num 3 else .var w 2
  | _, x => .var w x

private theorem θΔ₁_root : θΔ₁ root₁ 0 = num 2 := by
  unfold θΔ₁
  rw [indices₁.vertex.rightInv]
  rfl

private theorem θΔ₁_rule0 : θΔ₁ rule₁ 0 = num 1 := by
  unfold θΔ₁
  rw [indices₁.vertex.rightInv]
  rfl

private theorem θΔ₁_rule1 : θΔ₁ rule₁ 1 = num 2 := by
  unfold θΔ₁
  rw [indices₁.vertex.rightInv]
  rfl

private theorem θΔ₁_rule2 : θΔ₁ rule₁ 2 = num 3 := by
  unfold θΔ₁
  rw [indices₁.vertex.rightInv]
  rfl

private theorem θΔ₁_query : θΔ₁ query₁ 0 = num 4 := by
  unfold θΔ₁
  rw [indices₁.vertex.rightInv]
  rfl

/-- The untouched vertices are the second rule and the query. -/
private theorem untouched₁ (v : {v : Fin δ.diagram.presentation.graph.vertexCount //
    v ≠ δ.diagram.presentation.graph.source (0 : Fin 3) ∧
    v ≠ δ.diagram.presentation.graph.target (0 : Fin 3)}) : v = ruleOld ∨ v = queryOld := by
  obtain ⟨v, hv0, hv1⟩ := v
  have h0 : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
  have h1 : v.val ≠ 1 := fun h => hv1 (Fin.ext h)
  have hlt := v.isLt
  change v.val < 4 at hlt
  have hv : v.val = 2 ∨ v.val = 3 := by omega
  rcases hv with h | h
  · exact Or.inl (Subtype.ext (Fin.ext h))
  · exact Or.inr (Subtype.ext (Fin.ext h))

/-- Every vertex after the first step is the fused vertex, the second rule or
the query. -/
private theorem vertices₁ (w : Fin Δ₁.diagram.presentation.graph.vertexCount) :
    w = root₁ ∨ w = rule₁ ∨ w = query₁ := by
  have hw := indices₁.vertex.leftInv w
  rcases h : indices₁.vertex.forward w with v | u
  · rw [h] at hw
    rcases untouched₁ v with rfl | rfl
    · exact Or.inr (Or.inl hw.symm)
    · exact Or.inr (Or.inr hw.symm)
  · rw [h] at hw
    exact Or.inl hw.symm

private noncomputable def principal₁ : Δ₁.PrincipalProblemSolution where
  substitution := θΔ₁
  solves := by
    intro e
    unfold ScopedEquation.Satisfied
    rcases edges₁ e with rfl | rfl
    · rw [equation_e₁.1, equation_e₁.2]
      refine congrArg (ScopedTerm.app (.plain 0)) (funext fun j => ?_)
      rcases fin3_cases j with h | h | h <;> subst j
      · change sS (ScopedTerm.subst θΔ₁ (ScopedTerm.fromTerm root₁
            ((num 0 : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)).toSource
              (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)))) = θΔ₁ rule₁ 0
        rw [subst_fromTerm_toSource_num, θΔ₁_rule0]
        rfl
      · change θΔ₁ root₁ 0 = θΔ₁ rule₁ 1
        rw [θΔ₁_root, θΔ₁_rule1]
      · change sS (θΔ₁ root₁ 0) = θΔ₁ rule₁ 2
        rw [θΔ₁_root, θΔ₁_rule2]
        rfl
    · rw [equation_e₂.1, equation_e₂.2]
      refine congrArg (ScopedTerm.app (.plain 0)) (funext fun j => ?_)
      rcases fin3_cases j with h | h | h <;> subst j
      · change sS (θΔ₁ rule₁ 0) =
          ScopedTerm.subst θΔ₁ (ScopedTerm.fromTerm query₁ (Term.underlying two))
        rw [θΔ₁_rule0, scoped_two]
        rfl
      · change θΔ₁ rule₁ 1 =
          ScopedTerm.subst θΔ₁ (ScopedTerm.fromTerm query₁ (Term.underlying two))
        rw [θΔ₁_rule1, scoped_two]
      · change sS (θΔ₁ rule₁ 2) = θΔ₁ query₁ 0
        rw [θΔ₁_rule2, θΔ₁_query]
        rfl
  principal := by
    intro η hη
    obtain ⟨r0, a1, a2⟩ := forced_e₁ η (hη e₁)
    obtain ⟨r1, q0⟩ := forced_e₂ η (hη e₂)
    have v2 : η root₁ 0 = num 2 := a1.trans r1
    have v3 : η rule₁ 2 = num 3 := by rw [a2, v2]; rfl
    have v4 : η query₁ 0 = num 4 := by rw [q0, v3]; rfl
    refine ⟨η, fun w x => ?_⟩
    have hother : ∀ c y, θΔ₁ (indices₁.vertex.backward c) y =
        match c, y with
        | .inr _, 0 => num 2
        | .inl v, 0 => if v.val.val = 2 then num 1 else if v.val.val = 3 then num 4
            else .var (indices₁.vertex.backward c) 0
        | .inl v, 1 => if v.val.val = 2 then num 2 else .var (indices₁.vertex.backward c) 1
        | .inl v, 2 => if v.val.val = 2 then num 3 else .var (indices₁.vertex.backward c) 2
        | _, y => .var (indices₁.vertex.backward c) y := by
      intro c y
      unfold θΔ₁
      rw [indices₁.vertex.rightInv]
    rcases vertices₁ w with rfl | rfl | rfl
    · rcases x with _ | x
      · rw [θΔ₁_root]
        exact v2.trans (subst_num η 2).symm
      · rw [hother]
        rfl
    · rcases x with _ | _ | _ | x
      · rw [θΔ₁_rule0]
        exact r0.trans (subst_num η 1).symm
      · rw [θΔ₁_rule1]
        exact r1.trans (subst_num η 2).symm
      · rw [θΔ₁_rule2]
        exact v3.trans (subst_num η 3).symm
      · rw [hother]
        rfl
    · rcases x with _ | _ | _ | x
      · rw [θΔ₁_query]
        exact v4.trans (subst_num η 4).symm
      · rw [hother]
        rfl
      · rw [hother]
        rfl
      · rw [hother]
        rfl

/-! ### Figure 14(c): the fused star and the second rule -/

/-- Figure 14(c)'s unifier: the second rule's `X ↦ s(0)`, `Y ↦ Y` and
`Z ↦ s(Y)`, with `Y` the fused star's. -/
private noncomputable def θ₂ (w : Fin Δ₁.diagram.presentation.graph.vertexCount) (x : Nat) :
    ScopedTerm σ (Fin Δ₁.diagram.presentation.graph.vertexCount) :=
  match indices₁.vertex.forward w, x with
  | .inl v, 0 => if v.val.val = 2 then num 1 else .var w 0
  | .inl v, 1 => if v.val.val = 2 then .var root₁ 0 else .var w 1
  | .inl v, 2 => if v.val.val = 2 then sS (.var root₁ 0) else .var w 2
  | _, x => .var w x

/-- `θ₂` at a vertex named by its contraction tag. -/
private theorem θ₂_tag (c : δ.diagram.presentation.graph.ContractedVertices (0 : Fin 3))
    (x : Nat) :
    θ₂ (indices₁.vertex.backward c) x =
      match c, x with
      | .inl v, 0 => if v.val.val = 2 then num 1 else .var (indices₁.vertex.backward c) 0
      | .inl v, 1 => if v.val.val = 2 then .var root₁ 0 else .var (indices₁.vertex.backward c) 1
      | .inl v, 2 => if v.val.val = 2 then sS (.var root₁ 0)
          else .var (indices₁.vertex.backward c) 2
      | _, x => .var (indices₁.vertex.backward c) x := by
  unfold θ₂
  rw [indices₁.vertex.rightInv]

private theorem θ₂_rule0 : θ₂ rule₁ 0 = num 1 := by rw [θ₂_tag]; rfl
private theorem θ₂_rule1 : θ₂ rule₁ 1 = .var root₁ 0 := by rw [θ₂_tag]; rfl
private theorem θ₂_rule2 : θ₂ rule₁ 2 = sS (.var root₁ 0) := by rw [θ₂_tag]; rfl
private theorem θ₂_root (x : Nat) : θ₂ root₁ x = .var root₁ x := by
  rw [θ₂_tag]

private noncomputable def unifier₂ : ScopedEquation.PrincipalUnifier (Δ₁.underlyingEquation e₁) where
  substitution := θ₂
  solves := by
    unfold ScopedEquation.Satisfied
    rw [equation_e₁.1, equation_e₁.2]
    refine congrArg (ScopedTerm.app (.plain 0)) (funext fun j => ?_)
    rcases fin3_cases j with h | h | h <;> subst j
    · change sS (ScopedTerm.subst θ₂ (ScopedTerm.fromTerm root₁
          ((num 0 : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)))) = θ₂ rule₁ 0
      rw [subst_fromTerm_toSource_num, θ₂_rule0]
      rfl
    · change θ₂ root₁ 0 = θ₂ rule₁ 1
      rw [θ₂_root, θ₂_rule1]
    · change sS (θ₂ root₁ 0) = θ₂ rule₁ 2
      rw [θ₂_root, θ₂_rule2]
  principal := by
    intro η hη
    obtain ⟨r0, a1, a2⟩ := forced_e₁ η hη
    refine ⟨η, fun w x => ?_⟩
    rcases vertices₁ w with rfl | rfl | rfl
    · rw [θ₂_root]
      rfl
    · rcases x with _ | _ | _ | x
      · rw [θ₂_rule0]
        exact r0.trans (subst_num η 1).symm
      · rw [θ₂_rule1]
        exact a1.symm
      · rw [θ₂_rule2]
        exact a2
      · rw [θ₂_tag]
        rfl
    · rw [θ₂_tag]
      rcases x with _ | _ | _ | x <;> rfl

private noncomputable def secondStep : Δ₁.ContractionStep :=
  ⟨firstStep.target_ready, e₁, unifier₂⟩

/-- The kept links' ends after the first step. -/
private theorem ends₁ :
    Δ₁.diagram.presentation.graph.source e₁ = root₁ ∧
      Δ₁.diagram.presentation.graph.target e₁ = rule₁ ∧
      Δ₁.diagram.presentation.graph.source e₂ = rule₁ ∧
      Δ₁.diagram.presentation.graph.target e₂ = query₁ :=
  ⟨(indices₁.source_eq recursionOld).trans (congrArg indices₁.vertex.backward
      (δ.diagram.presentation.graph.contractVertex_target (0 : Fin 3))),
    (indices₁.target_eq recursionOld).trans (congrArg indices₁.vertex.backward
      (δ.diagram.presentation.graph.contractVertex_untouched (0 : Fin 3) ruleOld)),
    (indices₁.source_eq queryEdgeOld).trans (congrArg indices₁.vertex.backward
      (δ.diagram.presentation.graph.contractVertex_untouched (0 : Fin 3) ruleOld)),
    (indices₁.target_eq queryEdgeOld).trans (congrArg indices₁.vertex.backward
      (δ.diagram.presentation.graph.contractVertex_untouched (0 : Fin 3) queryOld))⟩

/-- Distinct contraction tags name distinct vertices. -/
private theorem backward₁_ne {c d : δ.diagram.presentation.graph.ContractedVertices (0 : Fin 3)}
    (h : c ≠ d) : indices₁.vertex.backward c ≠ indices₁.vertex.backward d := fun heq => h (by
  have := congrArg indices₁.vertex.forward heq
  rwa [indices₁.vertex.rightInv, indices₁.vertex.rightInv] at this)

private theorem query_ne_root : query₁ ≠ root₁ := backward₁_ne (fun h => by cases h)

private theorem query_ne_rule : query₁ ≠ rule₁ := backward₁_ne (fun h => by
  injection h with h
  exact absurd (congrArg (fun v => v.val.val) h) (by decide))

private theorem e₂_ne_e₁ : e₂ ≠ e₁ := fun heq => by
  have := congrArg indices₁.edge.forward heq
  rw [indices₁.edge.rightInv, indices₁.edge.rightInv] at this
  exact absurd (congrArg (fun e => e.val.val) this) (by decide)

private noncomputable abbrev indices₂ :=
  Δ₁.diagram.presentation.graph.canonicalContractionFinIndex e₁

/-- The diagram after Figure 14(c)'s step. -/
private noncomputable abbrev Δ₂ := secondStep.target

private noncomputable def queryUntouched : {w : Fin Δ₁.diagram.presentation.graph.vertexCount //
    w ≠ Δ₁.diagram.presentation.graph.source e₁ ∧ w ≠ Δ₁.diagram.presentation.graph.target e₁} :=
  ⟨query₁, by rw [ends₁.1]; exact query_ne_root, by rw [ends₁.2.1]; exact query_ne_rule⟩

/-- The fused vertex `φ1,2,2′`. -/
private noncomputable abbrev root₂ : Fin Δ₂.diagram.presentation.graph.vertexCount :=
  indices₂.vertex.backward (.inr ())

/-- The query, untouched. -/
private noncomputable abbrev query₂ : Fin Δ₂.diagram.presentation.graph.vertexCount :=
  indices₂.vertex.backward (.inl queryUntouched)

private noncomputable def queryLinkKept : Δ₁.diagram.presentation.graph.ContractedEdges e₁ :=
  ⟨e₂, e₂_ne_e₁⟩

/-- The last link, `φ1,2,2′` — `φ3`. -/
private noncomputable abbrev e₃ : Fin Δ₂.diagram.presentation.graph.edgeCount :=
  indices₂.edge.backward queryLinkKept

/-- The name the fused star's `Y` gets in the second step's reification. -/
private noncomputable abbrev kY : Nat :=
  (ScopeCode.forFin Δ₁.diagram.presentation.graph.vertexCount).encode root₁ 0

/-- The fused star's one ray after the second step, `add(s(s(0)), Y, s(s(Y)))`,
as a source term. -/
private noncomputable abbrev fusedRay₂ : Term σ :=
  (ScopedTerm.subst θ₂ (ScopedTerm.fromTerm rule₁ (Term.underlying (recursionStar 1)))).toSource
    (ScopeCode.forFin Δ₁.diagram.presentation.graph.vertexCount)

/-- After the second step the last link remains, with Figure 14(c)'s equation
`add(2, Y, s(s(Y))) = add(2, 2, R)`. -/
private theorem equation_Δ₂ (e : Fin Δ₂.diagram.presentation.graph.edgeCount) :
    (Δ₂.underlyingEquation e).lhs = ScopedTerm.fromTerm root₂ fusedRay₂ ∧
    (Δ₂.underlyingEquation e).rhs =
      ScopedTerm.fromTerm query₂ (Term.underlying (queryStar 0)) := by
  obtain ⟨hl, hr⟩ := Δ₁.contractEdgeForward_underlyingEquation
    firstStep.target_ready.rayInjective firstStep.target_ready.prefixOnly
    firstStep.target_ready.correct e₁ unifier₂ e
  have hf : (indices₂.edge.forward e).val = e₂ := by
    rcases edges₁ (indices₂.edge.forward e).val with h | h
    · exact absurd h (indices₂.edge.forward e).property
    · exact h
  rw [hf, equation_e₂.1] at hl
  rw [hf, equation_e₂.2] at hr
  refine ⟨hl.symm.trans ?_, hr.symm.trans ?_⟩
  · exact Δ₁.contractEdgeForward_fromTerm_fused e₁ unifier₂ rule₁ (Or.inr ends₁.2.1.symm)
      (Term.underlying (recursionStar 1))
  · exact Δ₁.contractEdgeForward_fromTerm_untouched e₁ unifier₂ queryUntouched
      (Term.underlying (queryStar 0))

/-- What the last equation says, argument by argument. -/
private theorem forced₂ (η : Fin Δ₂.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin Δ₂.diagram.presentation.graph.vertexCount))
    (h : ScopedEquation.Satisfied η (Δ₂.underlyingEquation e₃)) :
    η root₂ kY = num 2 ∧ η query₂ 0 = sS (sS (η root₂ kY)) := by
  unfold ScopedEquation.Satisfied at h
  rw [(equation_Δ₂ e₃).1, (equation_Δ₂ e₃).2] at h
  have c1 : ScopedTerm.subst η (ScopedTerm.fromTerm root₂ ((θ₂ rule₁ 1).toSource
      (ScopeCode.forFin Δ₁.diagram.presentation.graph.vertexCount))) =
      ScopedTerm.subst η (ScopedTerm.fromTerm query₂ (Term.underlying two)) :=
    component h 1
  have c2 : sS (ScopedTerm.subst η (ScopedTerm.fromTerm root₂ ((θ₂ rule₁ 2).toSource
      (ScopeCode.forFin Δ₁.diagram.presentation.graph.vertexCount)))) = η query₂ 0 :=
    component h 2
  rw [θ₂_rule1, scoped_two] at c1
  rw [θ₂_rule2] at c2
  exact ⟨c1, c2.symm⟩

/-- Every vertex after the second step is the fused vertex or the query. -/
private theorem vertices₂ (w : Fin Δ₂.diagram.presentation.graph.vertexCount) :
    w = root₂ ∨ w = query₂ := by
  have hw := indices₂.vertex.leftInv w
  rcases h : indices₂.vertex.forward w with ⟨v, hv0, hv1⟩ | u
  · rw [h] at hw
    have hq : (⟨v, hv0, hv1⟩ : {w : Fin Δ₁.diagram.presentation.graph.vertexCount //
        w ≠ Δ₁.diagram.presentation.graph.source e₁ ∧
        w ≠ Δ₁.diagram.presentation.graph.target e₁}) = queryUntouched := by
      apply Subtype.ext
      rcases vertices₁ v with h' | h' | h'
      · exact absurd (h'.trans ends₁.1.symm) hv0
      · exact absurd (h'.trans ends₁.2.1.symm) hv1
      · exact h'
    rw [hq] at hw
    exact Or.inr hw.symm
  · rw [h] at hw
    exact Or.inl hw.symm

/-- After the second step only the last link remains. -/
private theorem edges₂ (e : Fin Δ₂.diagram.presentation.graph.edgeCount) : e = e₃ := by
  have he := indices₂.edge.leftInv e
  have hk : indices₂.edge.forward e = queryLinkKept := by
    apply Subtype.ext
    rcases edges₁ (indices₂.edge.forward e).val with h | h
    · exact absurd h (indices₂.edge.forward e).property
    · exact h
  rw [hk] at he
  exact he.symm

/-! ### Figure 14(d): the last two stars -/

/-- Figure 14(d)'s unifier: the fused star's `Y ↦ 2` and the query's `R ↦ 4`
(Figure 14 prints `R ↦ 4`). -/
private noncomputable def θ₃ (w : Fin Δ₂.diagram.presentation.graph.vertexCount) (x : Nat) :
    ScopedTerm σ (Fin Δ₂.diagram.presentation.graph.vertexCount) :=
  match indices₂.vertex.forward w with
  | .inr _ => if x = kY then num 2 else .var w x
  | .inl _ => if x = 0 then num 4 else .var w x

private theorem θ₃_root (x : Nat) :
    θ₃ root₂ x = if x = kY then num 2 else .var root₂ x := by
  unfold θ₃
  rw [indices₂.vertex.rightInv]

private theorem θ₃_query (x : Nat) :
    θ₃ query₂ x = if x = 0 then num 4 else .var query₂ x := by
  unfold θ₃
  rw [indices₂.vertex.rightInv]

private noncomputable def unifier₃ : ScopedEquation.PrincipalUnifier (Δ₂.underlyingEquation e₃) where
  substitution := θ₃
  solves := by
    unfold ScopedEquation.Satisfied
    rw [(equation_Δ₂ e₃).1, (equation_Δ₂ e₃).2]
    refine congrArg (ScopedTerm.app (.plain 0)) (funext fun j => ?_)
    rcases fin3_cases j with h | h | h <;> subst j
    · change sS (ScopedTerm.subst θ₃ (ScopedTerm.fromTerm root₂ ((θ₂ rule₁ 0).toSource
          (ScopeCode.forFin Δ₁.diagram.presentation.graph.vertexCount)))) =
        ScopedTerm.subst θ₃ (ScopedTerm.fromTerm query₂ (Term.underlying two))
      rw [θ₂_rule0, subst_fromTerm_toSource_num, scoped_two]
      rfl
    · change ScopedTerm.subst θ₃ (ScopedTerm.fromTerm root₂ ((θ₂ rule₁ 1).toSource
          (ScopeCode.forFin Δ₁.diagram.presentation.graph.vertexCount))) =
        ScopedTerm.subst θ₃ (ScopedTerm.fromTerm query₂ (Term.underlying two))
      rw [θ₂_rule1, scoped_two]
      change θ₃ root₂ kY = num 2
      rw [θ₃_root, ite_eq_left rfl]
    · change sS (ScopedTerm.subst θ₃ (ScopedTerm.fromTerm root₂ ((θ₂ rule₁ 2).toSource
          (ScopeCode.forFin Δ₁.diagram.presentation.graph.vertexCount)))) = θ₃ query₂ 0
      rw [θ₂_rule2]
      change sS (sS (θ₃ root₂ kY)) = θ₃ query₂ 0
      rw [θ₃_root, θ₃_query, ite_eq_left rfl, ite_eq_left rfl]
      rfl
  principal := by
    intro η hη
    obtain ⟨y2, r4⟩ := forced₂ η hη
    refine ⟨η, fun w x => ?_⟩
    rcases vertices₂ w with rfl | rfl
    · rw [θ₃_root]
      by_cases hx : x = kY
      · subst hx
        rw [ite_eq_left rfl]
        exact y2.trans (subst_num η 2).symm
      · rw [ite_eq_right hx]
        rfl
    · rw [θ₃_query]
      by_cases hx : x = 0
      · subst hx
        rw [ite_eq_left rfl, r4, y2]
        exact (subst_num η 4).symm
      · rw [ite_eq_right hx]
        rfl

private noncomputable def principal₂ : Δ₂.PrincipalProblemSolution where
  substitution := θ₃
  solves := fun e => by
    obtain rfl := edges₂ e
    exact unifier₃.solves
  principal := fun η hη => unifier₃.principal η (hη e₃)

private noncomputable def thirdStep : Δ₂.ContractionStep :=
  ⟨secondStep.target_ready, e₃, unifier₃⟩

private theorem terminal_edgeCount :
    thirdStep.target.diagram.presentation.graph.edgeCount = 0 := by
  have h₁ : Δ₁.diagram.presentation.graph.edgeCount = 2 := firstStep.target_edgeCount
  have h₂ : Δ₂.diagram.presentation.graph.edgeCount = 1 := by
    rw [secondStep.target_edgeCount, h₁]
  rw [thirdStep.target_edgeCount, h₂]

/-! ### The run -/

/-- Figure 11(b)'s diagram as a stage, with its principal solution. -/
noncomputable def figure14Stage : ContractionStage σ C := ⟨_, δ, ready, principal⟩

/-- Figure 14(b): the fact and the first rule fuse, with `X ↦ 0`, `Y ↦ Y` and
`Z ↦ Y`. -/
noncomputable def figure14FirstMove : figure14Stage.Move := ⟨firstStep, principal₁⟩

/-- Figure 14(c): the fused star and the second rule fuse, with `X′ ↦ s(0)`,
`Y′ ↦ Y` and `Z′ ↦ s(Y)`. -/
noncomputable def figure14SecondMove : figure14FirstMove.target.Move :=
  ⟨secondStep, principal₂⟩

/-- Figure 14(d): the last two stars fuse, with `Y ↦ 2` and `R ↦ 4`. -/
noncomputable def figure14ThirdMove : figure14SecondMove.target.Move :=
  ⟨thirdStep, DiagramOver.PrincipalProblemSolution.ofNoEdges _ terminal_edgeCount⟩

/-- **Figure 14's run**: three moves, in Figure 14's order and with its
unifiers. -/
theorem figure14_run :
    figure14Stage.Reaches figure14ThirdMove.target
      (figure14FirstMove.freePortBijection.trans
        (figure14SecondMove.freePortBijection.trans
          (figure14ThirdMove.freePortBijection.trans (IndexBijection.identity _)))) 3 :=
  .cons figure14FirstMove (.cons figure14SecondMove (.cons figure14ThirdMove (.refl _)))

/-- **Figure 14's run ends at `[4]`**: one vertex remains, without links, and
its one free ray is `4` (`every_sequence_ends_at_four`). -/
theorem figure14_ends_at_four :
    figure14ThirdMove.target.edgeCount = 0 ∧
      figure14ThirdMove.target.diagram.diagram.presentation.graph.vertexCount = 1 ∧
      (∃ q : figure14ThirdMove.target.FreePorts, ∀ q', q' = q) ∧
      ∀ q : figure14ThirdMove.target.FreePorts,
        figure14ThirdMove.target.diagram.freeRayTerm q = num 4 :=
  let h := every_sequence_ends_at_four principal figure14_run terminal_edgeCount
  ⟨terminal_edgeCount, h.2.1, h.2.2.1, h.2.2.2⟩

end TranscendentalSyntax.SourceStellar.TwoPlusTwo
