import TranscendentalSyntax.DualitySubstitutionCounterexample
import TranscendentalSyntax.Fusion

/-!
# Principal equation unification does not automatically preserve Dual

An exact two-link experiment in the current 2022 source-inspired
mathematical definitions. The selected underlying equation fixes a
variable X to an **uncoloured** nullary term g. A different ray-link
is originally dual using a potential coloured instance of X, while
its underlying equation also fixes X to the uncoloured g.

The selected equation has an explicit *principal* unifier, the entire
underlying equation family is satisfiable by that same substitution,
and both original coloured links have independent Dual witnesses.
Nevertheless the residual linked rays after this principal
substitution are not dual.

The theorem here is first established at the algebraic two-link
level; a valid graph presentation and 2020/2022/thesis diagram
admissibility witness are separate follow-up obligations.
-/

namespace TranscendentalSyntax.SourceStellar.PrincipalDualityCounterexample

private def σ : Signature where
  arity := fun f => if f = 0 ∨ f = 2 then 1 else 0
  colourable := fun f => f = 0 ∨ f = 1 ∨ f = 2

private def A : Bool → Nat → Prop := fun _ f => f = 0 ∨ f = 2

private def g : Term σ := .app (.plain 1) Fin.elim0

private def positiveG : Term σ :=
  .app (.colour true 1 (Or.inr (Or.inl rfl))) Fin.elim0

private def negativeG : Term σ :=
  .app (.colour false 1 (Or.inr (Or.inl rfl))) Fin.elim0

private def leftSelected : Term σ :=
  .app (.colour true 0 (Or.inl rfl)) (fun _ => .var 0)

private def rightSelected : Term σ :=
  .app (.colour false 0 (Or.inl rfl)) (fun _ => g)

private def leftRetained : Term σ :=
  .app (.colour true 2 (Or.inr (Or.inr rfl))) (fun _ => .var 0)

private def rightRetained : Term σ :=
  .app (.colour false 2 (Or.inr (Or.inr rfl))) (fun _ => negativeG)

private def mgu : Unit → Nat → ScopedTerm σ Unit
  | _, 0 => ScopedTerm.fromTerm () g
  | _, x + 1 => .var () (x + 1)

/-- The selected link is source-dual before unification. -/
theorem selected_dual : Dual A leftSelected rightSelected := by
  refine ⟨?_, ?_, (fun _ => g), ?_⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · simp [leftSelected, rightSelected, g, Term.subst, Term.rename,
      Term.opposite]
    constructor
    · rfl
    · funext i
      apply congrArg (Term.app (.plain 1))
      funext j
      exact Fin.elim0 j

/-- The retained link is separately source-dual before unification:
its left variable can be instantiated with a *coloured* positive g. -/
theorem retained_dual : Dual A leftRetained rightRetained := by
  refine ⟨?_, ?_, (fun _ => positiveG), ?_⟩
  · exact Or.inl (Or.inr rfl)
  · exact Or.inl (Or.inr rfl)
  · simp [leftRetained, rightRetained, positiveG, negativeG,
      Term.subst, Term.rename, Term.opposite]
    constructor
    · rfl
    · funext i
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
      leftSelected, rightSelected, g,
      Term.underlying, ScopedTerm.fromTerm, ScopedTerm.subst]
    constructor
    · rfl
    · funext i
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
            leftSelected, rightSelected, g, Term.underlying,
            ScopedTerm.fromTerm, ScopedTerm.subst] at hq
          have h0 := congrFun hq.2 (0 : Fin 1)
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
    Term.underlying, ScopedTerm.fromTerm, ScopedTerm.subst]
  constructor
  · rfl
  · funext i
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
    Term.rename, Term.opposite, Term.subst] at heq
  have hc := congrFun heq.2 (0 : Fin 1)
  cases hc

end TranscendentalSyntax.SourceStellar.PrincipalDualityCounterexample
