import TranscendentalSyntax.DualitySubstitutionCounterexample
import TranscendentalSyntax.Fusion
import TranscendentalSyntax.Correctness
import TranscendentalSyntax.DiagramIncidence
import TranscendentalSyntax.FusionCanonical

/-!
# Principal equation unification does not automatically preserve Dual

An exact two-link experiment in the current 2022 source-inspired
mathematical definitions. Both right link endpoints have internally
negative g; both erased equations require the left X to be plain g.
Both original links are simultaneously Dual under X := positive g.

The selected equation has an explicit *principal* unifier, the entire
underlying equation family is satisfiable by that same substitution,
and both original coloured links have independent Dual witnesses.
Nevertheless either first-edge principal substitution destroys
Dual at the other link; the free source ray witnesses 2020 correctness.

The algebraic two-link obstruction is embedded below into a connected,
ray-injective source-diagram presentation with a free ray, and the
selected edge's scoped principal unifier is proved. Membership in the
thesis's *exact* diagram syntax and contraction conventions is a
separate source-fidelity obligation.
-/

namespace TranscendentalSyntax.SourceStellar.PrincipalDualityCounterexample

private def σ : Signature where
  arity := fun f => if f = 0 ∨ f = 2 then 1 else 0
  colourable := fun f => f = 0 ∨ f = 1 ∨ f = 2

private def A : Bool → Nat → Prop :=
  fun _ f => f = 0 ∨ f = 1 ∨ f = 2

private def g : Term σ := .app (.plain 1) Fin.elim0

private def positiveG : Term σ :=
  .app (.colour true 1 (Or.inr (Or.inl rfl))) Fin.elim0

private def negativeG : Term σ :=
  .app (.colour false 1 (Or.inr (Or.inl rfl))) Fin.elim0

private def leftSelected : Term σ :=
  .app (.colour true 0 (Or.inl rfl)) (fun _ => .var 0)

private def rightSelected : Term σ :=
  .app (.colour false 0 (Or.inl rfl)) (fun _ => negativeG)

private def leftRetained : Term σ :=
  .app (.colour true 2 (Or.inr (Or.inr rfl))) (fun _ => .var 0)

private def rightRetained : Term σ :=
  .app (.colour false 2 (Or.inr (Or.inr rfl))) (fun _ => negativeG)

private def mgu : Unit → Nat → ScopedTerm σ Unit
  | _, 0 => ScopedTerm.fromTerm () g
  | _, x + 1 => .var () (x + 1)

/-- The selected link is source-dual before unification. -/
theorem selected_dual : Dual A leftSelected rightSelected := by
  refine ⟨?_, ?_, (fun _ => positiveG), ?_⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · simp [leftSelected, rightSelected, positiveG, negativeG,
      Term.subst, Term.rename, Term.opposite, Head.opposite]
    funext i
    apply congrArg (Term.app (.colour true 1 (Or.inr (Or.inl rfl))))
    funext j
    exact Fin.elim0 j

/-- The retained link is separately source-dual before unification:
its left variable can be instantiated with a *coloured* positive g. -/
theorem retained_dual : Dual A leftRetained rightRetained := by
  refine ⟨?_, ?_, (fun _ => positiveG), ?_⟩
  · exact Or.inl (Or.inr (Or.inr rfl))
  · exact Or.inl (Or.inr (Or.inr rfl))
  · simp [leftRetained, rightRetained, positiveG, negativeG,
      Term.subst, Term.rename, Term.opposite, Head.opposite]
    funext i
    apply congrArg (Term.app
      (.colour true 1 (Or.inr (Or.inl rfl))))
    funext j
    exact Fin.elim0 j

/-- Selected underlying equation X=g, lifted through the plain
function symbol used at the coloured link's root. -/
private def selectedEquation : ScopedEquation σ Unit :=
  ⟨ScopedTerm.fromTerm ()
    (Term.underlying leftSelected),
    ScopedTerm.fromTerm ()
      (Term.underlying rightSelected)⟩

private def retainedEquation : ScopedEquation σ Unit :=
  ⟨ScopedTerm.fromTerm ()
    (Term.underlying leftRetained),
    ScopedTerm.fromTerm ()
      (Term.underlying rightRetained)⟩

/-- The selected underlying equation has a mathematically principal
unifier assigning the uncoloured ground term g to scoped variable X.
Every solution necessarily gives X the same ground value. -/
def selectedPrincipal :
    ScopedEquation.PrincipalUnifier selectedEquation where
  substitution := mgu
  solves := by
    simp [ScopedEquation.Satisfied, mgu, selectedEquation,
      leftSelected, rightSelected, negativeG, g,
      Term.underlying, ScopedTerm.fromTerm, ScopedTerm.subst, Head.underlying]
    funext i
    apply congrArg (ScopedTerm.app (.plain 1))
    funext j
    exact Fin.elim0 j
  principal := by
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    cases v
    cases x with
    | zero =>
        have heq : η () 0 = ScopedTerm.fromTerm () g := by
          have hq := hη
          simp [ScopedEquation.Satisfied, selectedEquation,
            leftSelected, rightSelected, negativeG, Term.underlying,
            ScopedTerm.fromTerm, ScopedTerm.subst, Head.underlying] at hq
          have h0 := congrFun hq (0 : Fin 1)
          apply h0.trans
          apply congrArg (ScopedTerm.app (.plain 1))
          funext j
          exact Fin.elim0 j
        change η () 0 = ScopedTerm.subst η (ScopedTerm.fromTerm () g)
        have hg : ScopedTerm.fromTerm () g =
            ScopedTerm.subst η (ScopedTerm.fromTerm () g) := by
          apply congrArg (ScopedTerm.app (.plain 1))
          funext j
          exact Fin.elim0 j
        exact heq.trans hg
    | succ k =>
        rfl

/-- The *same principal unifier* satisfies both underlying link
equations, so the indexed two-equation family is jointly solvable. -/
theorem solves_retained :
    ScopedEquation.Satisfied selectedPrincipal.substitution
      retainedEquation := by
  simp [ScopedEquation.Satisfied, selectedPrincipal, mgu,
    retainedEquation, leftRetained, rightRetained, g, negativeG,
    Term.underlying, ScopedTerm.fromTerm, ScopedTerm.subst, Head.underlying]
  funext i
  apply congrArg (ScopedTerm.app (.plain 1))
  funext j
  exact Fin.elim0 j

/-- The duality that existed at the retained link does not survive
the selected *principal* unifier: the uncoloured g in the resulting
left ray cannot unify with the positive-coloured g inside the
opposite-polarity right ray. -/
theorem principal_breaks_retained_dual :
    ¬ Dual A
      (Term.subst (fun _ => g) leftRetained)
      (Term.subst (fun _ => g) rightRetained) := by
  rintro ⟨_, _, η, heq⟩
  simp [leftRetained, rightRetained, g, negativeG,
    Term.rename, Term.opposite, Term.subst, Head.opposite] at heq
  have hc := congrFun heq (0 : Fin 1)
  cases hc


/-- Selecting the h-link first destroys the f-link under the erased
principal assignment, just as selecting f destroys h. -/
theorem principal_breaks_selected_dual :
    ¬ Dual A
      (Term.subst (fun _ => g) leftSelected)
      (Term.subst (fun _ => g) rightSelected) := by
  rintro ⟨_, _, η, heq⟩
  simp [leftSelected, rightSelected, g, negativeG,
    Term.rename, Term.opposite, Term.subst, Head.opposite] at heq
  have hc := congrFun heq (0 : Fin 1)
  cases hc

theorem neither_first_edge_preserves_dual :
    (¬ Dual A
      (Term.subst (fun _ => g) leftRetained)
      (Term.subst (fun _ => g) rightRetained)) ∧
    (¬ Dual A
      (Term.subst (fun _ => g) leftSelected)
      (Term.subst (fun _ => g) rightSelected)) :=
  ⟨principal_breaks_retained_dual, principal_breaks_selected_dual⟩

/-!
## Complete selected-colour membership (§49.10)

The basic `Dual` predicate uses an existential selected-colour test,
whereas Eng's 2026 thesis §49.10 requires *every* colour appearing in
either endpoint ray to be in C. This additional source condition is
explicitly tested here, so the example cannot evade the theorem by
using an excluded nested colour.
-/

/-- Precise source §49.10 all-colours-selected side condition,
distinct from merely finding one selected colour in a ray. -/
private def allColoursAllowed (C : Bool → Nat → Prop) : Term σ → Prop
  | .var _ => True
  | .app head args =>
      (match head with
        | .plain _ => True
        | .colour p f _ => C p f) ∧
      ∀ i, allColoursAllowed C (args i)

/-- Both pairs of original linked rays satisfy the stronger **all**
colours selected condition, including the inner negative colour on g
and its positive opposite. The free plain ray is also permitted. -/
theorem all_link_colours_selected :
    allColoursAllowed A leftSelected ∧
    allColoursAllowed A rightSelected ∧
    allColoursAllowed A leftRetained ∧
    allColoursAllowed A rightRetained ∧
    allColoursAllowed A g := by
  simp [allColoursAllowed, A, leftSelected, rightSelected,
    leftRetained, rightRetained, negativeG, g]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact Fin.elim0 j
  · intro i j
    exact Fin.elim0 j
  · intro i
    exact Fin.elim0 i

/-!
## A source-diagram presentation carrying the two equations

The old graph has two parallel edges on **distinct indexed rays**,
and one additional unlinked left ray. It is connected and satisfies
the stronger occurrence/ray-injective condition as well as the 2022
simple-link condition. The free ray makes the stronger 2020 correctness
condition nonvacuous.
-/

private def sourceLeft : Star σ 3 :=
  fun i => if i.val = 0 then leftSelected
    else if i.val = 1 then leftRetained else g

private def sourceRight : Star σ 2 :=
  fun i => if i.val = 0 then rightRetained else rightSelected

private def Φ : RawConstellation σ :=
  fun i => if i = 0 then some ⟨3, sourceLeft⟩
    else if i = 1 then some ⟨2, sourceRight⟩ else none

private def rayL0 : IndexedRay Φ 0 where
  count := 3
  star := sourceLeft
  found := by simp [Φ]
  index := 0

private def rayL1 : IndexedRay Φ 0 where
  count := 3
  star := sourceLeft
  found := by simp [Φ]
  index := 1

private def rayR0 : IndexedRay Φ 1 where
  count := 2
  star := sourceRight
  found := by simp [Φ]
  index := 1

private def rayR1 : IndexedRay Φ 1 where
  count := 2
  star := sourceRight
  found := by simp [Φ]
  index := 0

private def edge0 : DependencyEdge Φ A where
  source := 0
  target := 1
  left := rayL0
  right := rayR0
  dual := by simpa [IndexedRay.value, rayL0, rayR0, sourceLeft,
    sourceRight] using selected_dual

private def edge1 : DependencyEdge Φ A where
  source := 0
  target := 1
  left := rayL1
  right := rayR1
  dual := by simpa [IndexedRay.value, rayL1, rayR1, sourceLeft,
    sourceRight] using retained_dual

private def graph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 2
  source := fun _ => 0
  target := fun _ => 1

private def hom : GraphHomomorphism Φ A graph where
  vertex := fun v => v.val
  vertexDefined := by
    intro v
    have hv : v.val = 0 ∨ v.val = 1 := by
      have hlt := v.isLt
      change v.val < 2 at hlt
      omega
    rcases hv with h | h
    · have he : v = (0 : Fin 2) := Fin.ext h
      subst v
      change (Φ 0).isSome
      simp [Φ]
    · have he : v = (1 : Fin 2) := Fin.ext h
      subst v
      change (Φ 1).isSome
      simp [Φ]
  edge := fun e => if e.val = 0 then edge0 else edge1
  preservesSource := by
    intro e
    by_cases h : e.val = 0
    · simp [h, edge0, graph]
    · simp [h, edge1, graph]
  preservesTarget := by
    intro e
    by_cases h : e.val = 0
    · simp [h, edge0, graph]
    · simp [h, edge1, graph]

private theorem graph_connected : graph.Connected := by
  constructor
  · decide
  · intro u v
    have split (w : Fin 2) :
        w = (0 : Fin 2) ∨ w = (1 : Fin 2) := by
      by_cases h : w.val = 0
      · left
        exact Fin.ext h
      · right
        apply Fin.ext
        have hlt := w.isLt
        omega
    rcases split u with rfl | rfl
    · rcases split v with rfl | rfl
      · exact .refl _
      · exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · rcases split v with rfl | rfl
      · exact .step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
      · exact .refl _

private def presentation : DiagramPresentation Φ A :=
  ⟨graph, hom⟩

private theorem presentation_simple : SimpleRayLinks presentation := by
  letI : DecidableEq (RayPort presentation.graph) := inferInstance
  unfold SimpleRayLinks
  decide

private def diagram : PresentedDiagram Φ A where
  presentation := presentation
  connected := graph_connected
  rayLinksSimple := presentation_simple

/-- Concrete well-formed source diagram: two connected vertices, two
parallel links using four different ray positions, and one free ray. -/
def δ : DiagramOver (quotientOfRaw Φ) A :=
  presentedDiagramOver diagram

/-- Even the *literal index-comparison* reading of thesis §49.16's
opposite-end selected-ray distinctness is satisfied. Both chosen
endpoints use different numeric ray indices for every old edge, in
addition to being distinct (vertex, position) occurrence ports. -/
theorem endpoint_positions_distinct :
    ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
      (δ.diagram.presentation.map.edge e).left.index.val ≠
      (δ.diagram.presentation.map.edge e).right.index.val := by
  decide

/-- Original endpoint-incidence assignment is fully injective,
which proves the 2020 ray-injective restriction as well as the
weaker 2022 simple-link condition. -/
theorem diagram_rayInjective : DiagramRayInjective δ := by
  apply δ.rayInjective_of_incidencePortInjective
  unfold DiagramOver.IncidencePortInjective
  letI : DecidableEq (RayPort δ.diagram.presentation.graph) := inferInstance
  have differentEnds :
      ∀ (e f : Fin δ.diagram.presentation.graph.edgeCount),
        e ≠ f → ∀ s t : Bool,
          δ.portAtEdgeSide e s ≠ δ.portAtEdgeSide f t := by
    decide
  intro x y h
  rcases x with ⟨e, s⟩
  rcases y with ⟨f, t⟩
  by_cases he : e = f
  · subst f
    cases s <;> cases t
    · rfl
    · exfalso
      exact δ.diagram.rayLinksSimple.1 e h
    · exfalso
      exact δ.diagram.rayLinksSimple.1 e h.symm
    · rfl
  · exfalso
    exact differentEnds e f he s t h


/-- The scoped substitution determined by the selected equation in
the actual two-vertex graph: X at vertex zero becomes the *plain* g.
All other variables retain their distinct occurrence scopes. -/
private def diagramMgu :
    Fin graph.vertexCount → Nat →
      ScopedTerm σ (Fin graph.vertexCount) :=
  fun v x =>
    if v.val = 0 ∧ x = 0 then
      ScopedTerm.fromTerm (0 : Fin 2) g
    else .var v x

/-- The selected and retained source equations have exactly the
underlying ray-term contents of the algebraic example, but now in
different graph-vertex scopes. -/
private theorem selectedEquation_graph :
    δ.underlyingEquation (0 : Fin 2) =
      ⟨ScopedTerm.fromTerm (0 : Fin 2) (Term.underlying leftSelected),
       ScopedTerm.fromTerm (1 : Fin 2) (Term.underlying rightSelected)⟩ :=
  rfl

private theorem retainedEquation_graph :
    δ.underlyingEquation (1 : Fin 2) =
      ⟨ScopedTerm.fromTerm (0 : Fin 2) (Term.underlying leftRetained),
       ScopedTerm.fromTerm (1 : Fin 2) (Term.underlying rightRetained)⟩ :=
  rfl

private theorem diagramMgu_solves_selected :
    ScopedEquation.Satisfied diagramMgu
      (δ.underlyingEquation (0 : Fin 2)) := by
  rw [selectedEquation_graph]
  simp [ScopedEquation.Satisfied, diagramMgu, leftSelected,
    rightSelected, negativeG, Term.underlying,
    ScopedTerm.fromTerm, ScopedTerm.subst, Head.underlying]
  funext i
  apply congrArg (ScopedTerm.app (.plain 1))
  funext j
  exact Fin.elim0 j

private theorem diagramMgu_solves_retained :
    ScopedEquation.Satisfied diagramMgu
      (δ.underlyingEquation (1 : Fin 2)) := by
  rw [retainedEquation_graph]
  simp [ScopedEquation.Satisfied, diagramMgu, leftRetained,
    rightRetained, negativeG, Term.underlying,
    ScopedTerm.fromTerm, ScopedTerm.subst, Head.underlying]
  funext i
  apply congrArg (ScopedTerm.app (.plain 1))
  funext j
  exact Fin.elim0 j

/-- The concrete connected, ray-injective, simple-link graph's
**complete** underlying equation family is solvable by one *common*
substitution. This is exactly source correctness for 2022 diagrams. -/
theorem diagram_correct2022 : δ.correct2022 := by
  change δ.equationsSolvable
  refine ⟨diagramMgu, ?_⟩
  intro e
  have he : e = (0 : Fin 2) ∨ e = (1 : Fin 2) := by
    by_cases h : e.val = 0
    · left; exact Fin.ext h
    · right; apply Fin.ext
      change e.val = 1
      have hlt : e.val < 2 := by
        simpa [δ, presentedDiagramOver, diagram, presentation, graph] using e.isLt
      omega
  rcases he with he | he
  · subst e
    exact diagramMgu_solves_selected
  · subst e
    exact diagramMgu_solves_retained

/-- The third ray at the left diagram occurrence is not selected
by either of the two parallel linking edges. -/
theorem diagram_freePort :
    FreePort δ ⟨(0 : Fin 2), 2⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨3, sourceLeft⟩ : RawStar σ), ?_, by decide⟩
    rfl
  · rintro ⟨e, h⟩
    letI : DecidableEq (RayPort δ.diagram.presentation.graph) := inferInstance
    have absent :
        ∀ f : Fin δ.diagram.presentation.graph.edgeCount,
          δ.diagram.presentation.leftPort f ≠
              ⟨(0 : Fin 2), 2⟩ ∧
          δ.diagram.presentation.rightPort f ≠
              ⟨(0 : Fin 2), 2⟩ := by
      decide
    rcases h with h | h
    · exact (absent e).1 h
    · exact (absent e).2 h

/-- The concrete diagram is simultaneously correct for the earlier
2020 condition: the indexed underlying equations are solvable, and
there is at least one genuine free source ray. -/
theorem diagram_correct2020 : δ.correct2020 :=
  ⟨⟨⟨(0 : Fin 2), 2⟩, diagram_freePort⟩, diagram_correct2022⟩

/-- The exact selected source-graph equation has a *principal*
unifier in the graph's original two occurrence scopes—not merely
the one-scope algebraic simplification. Every alternative solution
factors through this substitution on **all** scoped variables. -/
def diagramSelectedPrincipal :
    ScopedEquation.PrincipalUnifier
      (δ.underlyingEquation (0 : Fin 2)) where
  substitution := diagramMgu
  solves := diagramMgu_solves_selected
  principal := by
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases h : v.val = 0 ∧ x = 0
    · have hv : v = (0 : Fin 2) := Fin.ext h.1
      have hx : x = 0 := h.2
      subst v
      subst x
      have heq : η (0 : Fin 2) 0 =
          ScopedTerm.fromTerm (0 : Fin 2) g := by
        have hq := hη
        rw [selectedEquation_graph] at hq
        simp [ScopedEquation.Satisfied, leftSelected,
          rightSelected, negativeG, Term.underlying,
          ScopedTerm.fromTerm, ScopedTerm.subst, Head.underlying] at hq
        have h0 := congrFun hq (0 : Fin 1)
        apply h0.trans
        apply congrArg (ScopedTerm.app (.plain 1))
        funext j
        exact Fin.elim0 j
      change η (0 : Fin 2) 0 =
          ScopedTerm.subst η (diagramMgu (0 : Fin 2) 0)
      rw [show diagramMgu (0 : Fin 2) 0 =
          ScopedTerm.fromTerm (0 : Fin 2) g from rfl]
      exact heq.trans (by
        apply congrArg (ScopedTerm.app (.plain 1))
        funext j
        exact Fin.elim0 j)
    · change η v x = ScopedTerm.subst η (diagramMgu v x)
      simp [diagramMgu, h, ScopedTerm.subst]

/-- The h-link also has the same plain principal unifier, so
neither contraction order can appeal to a different first-step MGU. -/
def diagramRetainedPrincipal :
    ScopedEquation.PrincipalUnifier
      (δ.underlyingEquation (1 : Fin 2)) where
  substitution := diagramMgu
  solves := diagramMgu_solves_retained
  principal := by
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases h : v.val = 0 ∧ x = 0
    · have hv : v = (0 : Fin 2) := Fin.ext h.1
      have hx : x = 0 := h.2
      subst v
      subst x
      have heq : η (0 : Fin 2) 0 =
          ScopedTerm.fromTerm (0 : Fin 2) g := by
        have hq := hη
        rw [retainedEquation_graph] at hq
        simp [ScopedEquation.Satisfied, leftRetained,
          rightRetained, negativeG, Term.underlying,
          ScopedTerm.fromTerm, ScopedTerm.subst, Head.underlying] at hq
        have h0 := congrFun hq (0 : Fin 1)
        apply h0.trans
        apply congrArg (ScopedTerm.app (.plain 1))
        funext j
        exact Fin.elim0 j
      change η (0 : Fin 2) 0 =
          ScopedTerm.subst η (diagramMgu (0 : Fin 2) 0)
      rw [show diagramMgu (0 : Fin 2) 0 =
          ScopedTerm.fromTerm (0 : Fin 2) g from rfl]
      exact heq.trans (by
        apply congrArg (ScopedTerm.app (.plain 1))
        funext j
        exact Fin.elim0 j)
    · change η v x = ScopedTerm.subst η (diagramMgu v x)
      simp [diagramMgu, h, ScopedTerm.subst]



/-- Not merely the exhibited MGU: EVERY unifier of the first link's
erased equation must send the shared left X to the plain ground g. -/
theorem every_selected_solution_fixes_X
    (η : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (hη : ScopedEquation.Satisfied η
      (δ.underlyingEquation (0 : Fin 2))) :
    η (0 : Fin 2) 0 = ScopedTerm.fromTerm (0 : Fin 2) g := by
  obtain ⟨μ, hfactor⟩ := diagramSelectedPrincipal.principal η hη
  calc
    η (0 : Fin 2) 0 =
        ScopedTerm.subst μ (diagramMgu (0 : Fin 2) 0) :=
      hfactor (0 : Fin 2) 0
    _ = ScopedTerm.fromTerm (0 : Fin 2) g := by
      change ScopedTerm.subst μ (ScopedTerm.fromTerm (0 : Fin 2) g) =
        ScopedTerm.fromTerm (0 : Fin 2) g
      apply congrArg (ScopedTerm.app (.plain 1))
      funext j
      exact Fin.elim0 j

/-- The same rigidity holds when the OTHER link is contracted first.
No unusual principal-unifier representative can evade plain g. -/
theorem every_retained_solution_fixes_X
    (η : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (hη : ScopedEquation.Satisfied η
      (δ.underlyingEquation (1 : Fin 2))) :
    η (0 : Fin 2) 0 = ScopedTerm.fromTerm (0 : Fin 2) g := by
  obtain ⟨μ, hfactor⟩ := diagramRetainedPrincipal.principal η hη
  calc
    η (0 : Fin 2) 0 =
        ScopedTerm.subst μ (diagramMgu (0 : Fin 2) 0) :=
      hfactor (0 : Fin 2) 0
    _ = ScopedTerm.fromTerm (0 : Fin 2) g := by
      change ScopedTerm.subst μ (ScopedTerm.fromTerm (0 : Fin 2) g) =
        ScopedTerm.fromTerm (0 : Fin 2) g
      apply congrArg (ScopedTerm.app (.plain 1))
      funext j
      exact Fin.elim0 j

/-- The *unconsumed* left endpoint of the second link, as an
original-index survivor of selected edge zero. -/
private def survivorLeft : δ.FusedStarPositions (0 : Fin 2) :=
  .inl ⟨(1 : Fin 3), (by decide : (1 : Fin 3) ≠ 0)⟩

/-- The *unconsumed* right endpoint of the second link, from the other
original star; the two survivors remain distinct even when they
become ends of one graph self-loop. -/
private def survivorRight : δ.FusedStarPositions (0 : Fin 2) :=
  .inr ⟨(0 : Fin 2), (by decide : (0 : Fin 2) ≠ 1)⟩

/-- Actual new source term in the **canonical fused RawStar**, not a
separate hypothetical post-substitution formula. -/
private def fusedLeftTerm : Term σ :=
  (δ.nonloopCanonicalRawStar (0 : Fin 2) diagramMgu).2
    ((δ.nonloopFusionIndex (0 : Fin 2)).backward survivorLeft)

private def fusedRightTerm : Term σ :=
  (δ.nonloopCanonicalRawStar (0 : Fin 2) diagramMgu).2
    ((δ.nonloopFusionIndex (0 : Fin 2)).backward survivorRight)

/-- Exact canonical fusion/source reification of the left surviving
ray: the selected principal unifier replaces its variable by the
**plain**, not coloured, source constant g. -/
theorem fusedLeftTerm_eq :
    fusedLeftTerm = Term.subst (fun _ => g) leftRetained := by
  unfold fusedLeftTerm
  rw [δ.nonloopCanonicalRawStar_ray (0 : Fin 2)
    diagramMgu survivorLeft]
  simp [DiagramOver.fusedStarRay, survivorLeft,
    δ, diagram, presentation, hom, graph, edge0, rayL0,
    leftRetained, g, ScopeCode.forFin, Term.subst]
  apply congrArg (Term.app (.colour true 2 (Or.inr (Or.inr rfl))))
  funext i
  apply congrArg (Term.app (.plain 1))
  funext j
  exact Fin.elim0 j

/-- The other surviving ray in the canonical fused star carries
exactly the old right occurrence's opposite-colour inner g; no
unwanted substitution into the ground ray has occurred. -/
theorem fusedRightTerm_eq :
    fusedRightTerm = Term.subst (fun _ => g) rightRetained := by
  unfold fusedRightTerm
  rw [δ.nonloopCanonicalRawStar_ray (0 : Fin 2)
    diagramMgu survivorRight]
  simp [DiagramOver.fusedStarRay, survivorRight,
    δ, diagram, presentation, hom, graph, edge0, rayR0,
    rightRetained, negativeG, g, ScopeCode.forFin, Term.subst]
  apply congrArg (Term.app (.colour false 2 (Or.inr (Or.inr rfl))))
  funext i
  apply congrArg (Term.app (.colour false 1 (Or.inr (Or.inl rfl))))
  funext j
  exact Fin.elim0 j

/-- The actual two surviving source rays in the **canonical fused
RawStar** are *not dual*. This is an admissible, ray-injective,
2020/2022-correct source diagram whose selected equation has a
principal unifier; thus correctness and principal unification alone
are insufficient to rebuild a residual dependency edge under the
current `Dual` definition. -/
theorem fusedCanonicalResidual_not_dual :
    ¬ Dual A fusedLeftTerm fusedRightTerm := by
  rw [fusedLeftTerm_eq, fusedRightTerm_eq]
  exact principal_breaks_retained_dual


/-!
## Reverse fusion: source-indexed surviving rays

Contracting the h-link (edge one) leaves the f-link in the canonical
fused RawStar. Both endpoints are actual source-indexed survivors.
-/

private def reverseSurvivorLeft : δ.FusedStarPositions (1 : Fin 2) :=
  .inl ⟨(0 : Fin 3), (by decide : (0 : Fin 3) ≠ 1)⟩

private def reverseSurvivorRight : δ.FusedStarPositions (1 : Fin 2) :=
  .inr ⟨(1 : Fin 2), (by decide : (1 : Fin 2) ≠ 0)⟩

private def reverseFusedLeftTerm : Term σ :=
  (δ.nonloopCanonicalRawStar (1 : Fin 2) diagramMgu).2
    ((δ.nonloopFusionIndex (1 : Fin 2)).backward reverseSurvivorLeft)

private def reverseFusedRightTerm : Term σ :=
  (δ.nonloopCanonicalRawStar (1 : Fin 2) diagramMgu).2
    ((δ.nonloopFusionIndex (1 : Fin 2)).backward reverseSurvivorRight)

theorem reverseFusedLeftTerm_eq :
    reverseFusedLeftTerm = Term.subst (fun _ => g) leftSelected := by
  unfold reverseFusedLeftTerm
  rw [δ.nonloopCanonicalRawStar_ray (1 : Fin 2)
    diagramMgu reverseSurvivorLeft]
  simp [DiagramOver.fusedStarRay, reverseSurvivorLeft,
    δ, diagram, presentation, hom, graph, edge1, rayL1,
    leftSelected, g, ScopeCode.forFin, Term.subst]
  apply congrArg (Term.app (.colour true 0 (Or.inl rfl)))
  funext i
  apply congrArg (Term.app (.plain 1))
  funext j
  exact Fin.elim0 j

theorem reverseFusedRightTerm_eq :
    reverseFusedRightTerm = Term.subst (fun _ => g) rightSelected := by
  unfold reverseFusedRightTerm
  rw [δ.nonloopCanonicalRawStar_ray (1 : Fin 2)
    diagramMgu reverseSurvivorRight]
  simp [DiagramOver.fusedStarRay, reverseSurvivorRight,
    δ, diagram, presentation, hom, graph, edge1, rayR1,
    rightSelected, negativeG, g, ScopeCode.forFin, Term.subst]
  apply congrArg (Term.app (.colour false 0 (Or.inl rfl)))
  funext i
  apply congrArg (Term.app (.colour false 1 (Or.inr (Or.inl rfl))))
  funext j
  exact Fin.elim0 j

/-- Canonical source fusion fails in BOTH possible first edge orders. -/
theorem reverseFusedCanonicalResidual_not_dual :
    ¬ Dual A reverseFusedLeftTerm reverseFusedRightTerm := by
  rw [reverseFusedLeftTerm_eq, reverseFusedRightTerm_eq]
  exact principal_breaks_selected_dual

theorem bothCanonicalFirstFusions_break_residual_dual :
    (¬ Dual A fusedLeftTerm fusedRightTerm) ∧
    (¬ Dual A reverseFusedLeftTerm reverseFusedRightTerm) :=
  ⟨fusedCanonicalResidual_not_dual, reverseFusedCanonicalResidual_not_dual⟩

/-!
## Shared coloured witness survives, erased MGU does not

Both original links have the SAME coloured solution X := +g, yet
the complete ERASED problem's principal solution binds X := plain g.
Both possible first edge contractions thereby destroy residual Dual.
-/

/-- Joint coloured unifiability does not rescue either erased fusion. -/
theorem common_coloured_link_solution :
    ∃ η : Nat → Term σ,
      Term.subst η leftSelected =
        Term.subst η (Term.opposite rightSelected) ∧
      Term.subst η leftRetained =
        Term.subst η (Term.opposite rightRetained) := by
  refine ⟨fun _ => positiveG, ?_, ?_⟩
  · simp [leftSelected, rightSelected, positiveG, negativeG,
      Term.subst, Term.opposite, Head.opposite]
    funext i
    apply congrArg (Term.app (.colour true 1 (Or.inr (Or.inl rfl))))
    funext j
    exact Fin.elim0 j
  · simp [leftRetained, rightRetained, positiveG, negativeG,
      Term.subst, Term.opposite, Head.opposite]
    funext i
    apply congrArg (Term.app (.colour true 1 (Or.inr (Or.inl rfl))))
    funext j
    exact Fin.elim0 j

end TranscendentalSyntax.SourceStellar.PrincipalDualityCounterexample
