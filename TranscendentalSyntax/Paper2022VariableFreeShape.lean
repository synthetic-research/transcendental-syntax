import TranscendentalSyntax.ExternalOpenPairObservations
import TranscendentalSyntax.Paper2022ActualisationValueBridge

/-!
# Variable-form preservation through actual ES2022 Phi+phi source fusion

The ground-only B0 value theorem cannot constrain the two real
variable-bearing free rays in the repeated-occurrence two-edge source
fixture. Before comparing their possible sharing across contraction
orders, one must determine whether their rays can cease to be variables
during source fusion (which inserts an old-scope selected MGU and
reifies it into a new diagram vertex scope).

We establish a principality theorem for variable-only equation
solutions, lift that theorem through the REAL old/new source free-ray
port bijection's fused/untouched dichotomy, and compose it through
two genuine nondeleting Phi+phi source contractions.

The two-step statement explicitly requires variable-valued selected
MGUs. It does not infer this property merely from correctness2022;
a solvable equation g(X) = g(f(Y)) would not admit a variable-valued
solution. Nor does variable FORM alone imply distinctness or joint
contextual equivalence of two output occurrences.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Recognise a *bare variable*, not merely an arbitrary term
containing variables. Signed/plain constructors are NOT variable-form,
regardless of their children or arity. -/
def ScopedTerm.VariableForm {σ : Signature} {V : Type} :
    ScopedTerm σ V → Prop
  | .var _ _ => True
  | .app _ _ => False

def Term.VariableForm {σ : Signature} : Term σ → Prop
  | .var _ => True
  | .app _ _ => False

/-- A variable-valued substitution maps EVERY input variable to a
single scoped variable rather than a constructor term. -/
def ScopedTerm.VariableValued {σ : Signature} {V : Type}
    (θ : V → Nat → ScopedTerm σ V) : Prop :=
  ∀ v x, ScopedTerm.VariableForm (θ v x)

/-- Arbitrary term substitution cannot change the outer constructor
of an application into a bare variable; therefore, if the substituted
term is variable-form, the original was already variable-form. -/
theorem ScopedTerm.variableForm_of_subst
    {σ : Signature} {V : Type}
    (θ : V → Nat → ScopedTerm σ V)
    (t : ScopedTerm σ V)
    (h : ScopedTerm.VariableForm (ScopedTerm.subst θ t)) :
    ScopedTerm.VariableForm t := by
  cases t with
  | var v x => trivial
  | app head args => exact h

/-- A bare variable remains a bare variable under any variable-valued
substitution, regardless of source-colour signature. -/
theorem ScopedTerm.variableForm_subst
    {σ : Signature} {V : Type}
    (θ : V → Nat → ScopedTerm σ V)
    (hθ : ScopedTerm.VariableValued θ)
    (t : ScopedTerm σ V)
    (ht : ScopedTerm.VariableForm t) :
    ScopedTerm.VariableForm (ScopedTerm.subst θ t) := by
  cases t with
  | var v x => exact hθ v x
  | app head args => exact False.elim ht

/-- PRINCIPALITY CANNOT INTRODUCE CONSTRUCTORS into the image of
ANY variable when the selected equation has a variable-valued
solution. This holds for every source signature, all arities, both
plain and signed constructors and the full scoped variable supply.

Proof: the variable-valued solution is an instance of the principal
substitution. Since substitution preserves application heads, a
constructor-headed principal image cannot specialize to a variable. -/
theorem ScopedEquation.PrincipalUnifier.variableValued_of_solution
    {σ : Signature} {V : Type}
    {q : ScopedEquation σ V}
    (u : ScopedEquation.PrincipalUnifier q)
    (θ : V → Nat → ScopedTerm σ V)
    (hθ : ScopedEquation.Satisfied θ q)
    (hv : ScopedTerm.VariableValued θ) :
    ScopedTerm.VariableValued u.substitution := by
  obtain ⟨μ, hμ⟩ := u.principal θ hθ
  intro v x
  exact ScopedTerm.variableForm_of_subst μ
    (u.substitution v x)
    (by
      rw [← hμ v x]
      exact hv v x)


/-- If a singleton source equation consists of the SAME outer head
applied to bare scoped variables on each side, it has a
variable-valued solution: collapse every scoped variable to the
same chosen variable (anchor,k). This works for every ranked source
constructor, including arbitrarily high dependent finite arities.
No assumption that the argument variables are distinct is needed. -/
theorem ScopedEquation.variableValued_solution_sameHeadVariables
    {σ : Signature} {V : Type}
    (head : Head σ)
    (lv rv : Fin head.arity → V)
    (lx rx : Fin head.arity → Nat)
    (anchor : V) (k : Nat) :
    ∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ
        (⟨ScopedTerm.app head (fun i => ScopedTerm.var (lv i) (lx i)),
          ScopedTerm.app head (fun i => ScopedTerm.var (rv i) (rx i))⟩ :
            ScopedEquation σ V) ∧
      ScopedTerm.VariableValued θ := by
  refine ⟨fun _ _ => ScopedTerm.var anchor k, ?_, ?_⟩
  · rfl
  · intro _ _
    trivial

/-- For the same flat common-head equation, **every mathematical
principal selected MGU** is necessarily variable-valued. Thus the
second-step residual task reduces to checking the actual retained
equation's constructor head and the shape of its arguments; it
does not require guessing a principal-unifier orientation. -/
theorem ScopedEquation.PrincipalUnifier.variableValued_sameHeadVariables
    {σ : Signature} {V : Type}
    (head : Head σ)
    (lv rv : Fin head.arity → V)
    (lx rx : Fin head.arity → Nat)
    (anchor : V) (k : Nat)
    (u : ScopedEquation.PrincipalUnifier
      (⟨ScopedTerm.app head (fun i => ScopedTerm.var (lv i) (lx i)),
        ScopedTerm.app head (fun i => ScopedTerm.var (rv i) (rx i))⟩ :
          ScopedEquation σ V)) :
    ScopedTerm.VariableValued u.substitution := by
  obtain ⟨θ, hs, hv⟩ :=
    ScopedEquation.variableValued_solution_sameHeadVariables
      head lv rv lx rx anchor k
  exact u.variableValued_of_solution θ hs hv


/-- A mathematically principal selected MGU cannot accidentally
identify two term values that SOME genuine solution of the selected
equation keeps apart. Equality of terms cannot be undone by any
further substitution, and every solution factors through the MGU.

This separates the remaining open-ray SHARING question from merely
showing that both outputs have bare-variable SHAPE. -/
theorem ScopedEquation.PrincipalUnifier.separates_of_solution
    {σ : Signature} {V : Type}
    {q : ScopedEquation σ V}
    (u : ScopedEquation.PrincipalUnifier q)
    (θ : V → Nat → ScopedTerm σ V)
    (hθ : ScopedEquation.Satisfied θ q)
    (a b : ScopedTerm σ V)
    (hsep : ScopedTerm.subst θ a ≠ ScopedTerm.subst θ b) :
    ScopedTerm.subst u.substitution a ≠
      ScopedTerm.subst u.substitution b := by
  intro heq
  obtain ⟨μ, hμ⟩ := u.principal θ hθ
  have hfactor :
      (fun v x => ScopedTerm.subst μ (u.substitution v x)) = θ := by
    funext v x
    exact (hμ v x).symm
  have hreconstruct (t : ScopedTerm σ V) :
      ScopedTerm.subst θ t =
        ScopedTerm.subst μ (ScopedTerm.subst u.substitution t) := by
    calc
      ScopedTerm.subst θ t =
        ScopedTerm.subst
          (fun v x => ScopedTerm.subst μ (u.substitution v x)) t := by
            exact congrArg (fun f => ScopedTerm.subst f t) hfactor.symm
      _ = ScopedTerm.subst μ (ScopedTerm.subst u.substitution t) :=
        (ScopedTerm.subst_comp u.substitution μ t).symm
  exact hsep ((hreconstruct a).trans
    ((congrArg (ScopedTerm.subst μ) heq).trans (hreconstruct b).symm))


/-!
## Exact criterion for a variable-valued equation solution

A mere consistency proof does not imply the existence of a
variable-valued solver. The exact condition is equality of the full
coloured constructor SKELETONS, retaining arbitrary arity and nesting
while replacing every occurrence-scoped variable by one common marker.
-/

/-- Fully coloured variable skeleton: collapse ALL scoped variable
occurrences to one fixed Unit variable, and retain EVERY constructor,
arity, sign and nested subtree without erasure. -/
def ScopedTerm.VariableSkeleton {σ : Signature} {V : Type} :
    ScopedTerm σ V → ScopedTerm σ Unit
  | .var _ _ => .var () 0
  | .app head args =>
      .app head (fun i => VariableSkeleton (args i))

/-- Any variable-valued substitution leaves the full constructor
skeleton unchanged, even if it identifies previously different
variables. This is the NECESSITY half of the criterion. -/
theorem ScopedTerm.variableSkeleton_subst_of_variableValued
    {σ : Signature} {V : Type}
    (θ : V → Nat → ScopedTerm σ V)
    (hθ : ScopedTerm.VariableValued θ)
    (t : ScopedTerm σ V) :
    ScopedTerm.VariableSkeleton (ScopedTerm.subst θ t) =
      ScopedTerm.VariableSkeleton t := by
  induction t with
  | var v x =>
      cases hval : θ v x with
      | var w y =>
          simpa only [ScopedTerm.subst, hval, ScopedTerm.VariableSkeleton]
      | app head args =>
          have impossible : False := by
            have hh := hθ v x
            rw [hval] at hh
            exact hh
          exact False.elim impossible
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.VariableSkeleton
            (ScopedTerm.subst θ (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.VariableSkeleton (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- The all-variables-to-one-variable substitution exactly evaluates
the variable skeleton into an arbitrary chosen original scope V.
This handles arbitrary constructors and recursive argument families. -/
theorem ScopedTerm.subst_constant_eq_skeleton
    {σ : Signature} {V : Type}
    (anchor : V) (t : ScopedTerm σ V) :
    ScopedTerm.subst (fun _ _ => ScopedTerm.var anchor 0) t =
      ScopedTerm.substAcross
        (fun (_ : Unit) (_ : Nat) => ScopedTerm.var anchor 0)
        (ScopedTerm.VariableSkeleton t) := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst
          (fun _ _ => ScopedTerm.var anchor 0) (args i)) =
        ScopedTerm.app head
        (fun i => ScopedTerm.substAcross
          (fun (_ : Unit) (_ : Nat) => ScopedTerm.var anchor 0)
          (ScopedTerm.VariableSkeleton (args i)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Exact general solution criterion for the TRUE fully coloured
scoped equation calculus. In a NONEMPTY variable scope (explicit
anchor), an equation admits a solution sending EVERY scoped variable
to a bare variable if and only if its entire colour-preserving
variable skeletons are IDENTICAL.

It extends the flat same-head theorem to nested constructor trees
without any speculative assumption about the actual surviving
source equation's shape. -/
theorem ScopedEquation.variableValued_solution_iff_skeleton
    {σ : Signature} {V : Type}
    (q : ScopedEquation σ V)
    (anchor : V) :
    (∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ q ∧
        ScopedTerm.VariableValued θ) ↔
      ScopedTerm.VariableSkeleton q.lhs =
        ScopedTerm.VariableSkeleton q.rhs := by
  constructor
  · rintro ⟨θ, hsolves, hv⟩
    calc
      ScopedTerm.VariableSkeleton q.lhs =
          ScopedTerm.VariableSkeleton (ScopedTerm.subst θ q.lhs) :=
        (ScopedTerm.variableSkeleton_subst_of_variableValued θ hv q.lhs).symm
      _ = ScopedTerm.VariableSkeleton (ScopedTerm.subst θ q.rhs) :=
        congrArg ScopedTerm.VariableSkeleton hsolves
      _ = ScopedTerm.VariableSkeleton q.rhs :=
        ScopedTerm.variableSkeleton_subst_of_variableValued θ hv q.rhs
  · intro heq
    refine ⟨fun _ _ => ScopedTerm.var anchor 0, ?_, ?_⟩
    · change ScopedTerm.subst (fun _ _ => ScopedTerm.var anchor 0) q.lhs =
          ScopedTerm.subst (fun _ _ => ScopedTerm.var anchor 0) q.rhs
      rw [ScopedTerm.subst_constant_eq_skeleton anchor q.lhs,
        ScopedTerm.subst_constant_eq_skeleton anchor q.rhs, heq]
    · intro _ _
      trivial

/-- For EVERY principal MGU, the exact criterion can be stated
without mentioning any particular source-level solver: equality of
the fully coloured variable skeletons is SUFFICIENT to force the
principal substitution to preserve variable form everywhere. -/
theorem ScopedEquation.PrincipalUnifier.variableValued_of_skeletonEq
    {σ : Signature} {V : Type}
    {q : ScopedEquation σ V}
    (u : ScopedEquation.PrincipalUnifier q)
    (anchor : V)
    (hs : ScopedTerm.VariableSkeleton q.lhs =
      ScopedTerm.VariableSkeleton q.rhs) :
    ScopedTerm.VariableValued u.substitution := by
  obtain ⟨θ, hθ, hv⟩ :=
    (ScopedEquation.variableValued_solution_iff_skeleton q anchor).mpr hs
  exact u.variableValued_of_solution θ hθ hv

/-- Reification to Nat-valued source variables preserves bare
variable form in both directions, including a zero-arity application
(which is still a constructor, not a variable). -/
theorem ScopedTerm.variableForm_toSource_iff
    {σ : Signature} {V : Type}
    (code : ScopeCode V) (t : ScopedTerm σ V) :
    Term.VariableForm (t.toSource code) ↔
      ScopedTerm.VariableForm t := by
  cases t <;> rfl

/-- Re-scoping a raw source ray at an actual new diagram vertex
preserves exactly whether it is a bare variable. -/
theorem ScopedTerm.variableForm_fromTerm_iff
    {σ : Signature} {V : Type}
    (v : V) (t : Term σ) :
    ScopedTerm.VariableForm (ScopedTerm.fromTerm v t) ↔
      Term.VariableForm t := by
  cases t <;> rfl

/-- The genuinely constructed ES2022 source Φ+φ residual, including
its fused vertex and every untouched vertex, preserves the
variable FORM of every actual original free ray whenever the
selected principal edge MGU maps all input variables to variables.

Crucially the proof uses the checked exact source term at the
REAL forward free port, not an abstract equation-list substitution
or a fictional raw-star reconstruction. -/
theorem DiagramOver.paper2022VariableFree_forward
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e))
    (hv : ScopedTerm.VariableValued u.substitution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hp : ScopedTerm.VariableForm (δ.freeRayTerm p)) :
    ScopedTerm.VariableForm
      ((δ.contractEdge
          hi ho hc e u).freeRayTerm
        ((δ.contractEdgeFreePortIso hi ho hc e u).forward p)) := by
  classical
  rcases δ.paper2022AllForward_freeRayTerm hi ho hc e u p with
    ⟨_, hvalue⟩ | ⟨_, hvalue⟩
  · rw [hvalue]
    apply (ScopedTerm.variableForm_fromTerm_iff _ _).2
    apply (ScopedTerm.variableForm_toSource_iff _ _).2
    exact ScopedTerm.variableForm_subst
      u.substitution hv (δ.freeRayTerm p) hp
  · rw [hvalue]
    apply (ScopedTerm.variableForm_fromTerm_iff _ _).2
    apply (ScopedTerm.variableForm_fromTerm_iff p.val.vertex _).1
    change ScopedTerm.VariableForm
      (ScopedTerm.fromTerm p.val.vertex
        (Classical.choose (δ.rawRayAtAvailablePort
          p.val p.property.1)).value)
    exact hp

/-- Variable form propagates through TWO genuine successive
source contractions, each using its own scoped principal MGU
on the real surviving edge. This is independent of MGU choices
except for the explicit variable-valued hypotheses, and retains
original free-ray occurrence identity via the composed source
free-port isomorphism. -/
theorem DiagramOver.TwoStepContraction.variable_free_after_two_steps
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A} {h : δ.ContractionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction h e₀ e₁ hne)
    (h₀ : ScopedTerm.VariableValued w.first.substitution)
    (h₁ : ScopedTerm.VariableValued w.second.substitution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hp : ScopedTerm.VariableForm (δ.freeRayTerm p)) :
    ScopedTerm.VariableForm
      (w.finalDiagram.freeRayTerm (w.freePortIso.forward p)) := by
  let p₁ :=
    (δ.contractEdgeFreePortIso
      h.rayInjective h.prefixOnly h.correct e₀ w.first).forward p
  have hp₁ := δ.paper2022VariableFree_forward
    h.rayInjective h.prefixOnly h.correct e₀ w.first h₀ p hp
  exact w.middle.paper2022VariableFree_forward
    w.middle_ready.rayInjective w.middle_ready.prefixOnly
    w.middle_ready.correct
    (δ.paper2022SurvivorEdge h e₀ e₁ hne w.first)
    w.second h₁ p₁ hp₁



/-!
## Complete contextual behavior, conditional on genuine output support

The earlier #76 theorem proved universality when the two actual
principal outputs were explicitly identified as two distinct scoped
variables. The next lemma avoids the need to guess their particular
names: a proof of bare-variable form and a proof of inequality suffice.
-/

/-- Variable-shaped but distinct ACTUAL principal free-ray outputs
jointly realize every pair of heterogeneous external target terms.
This is a structural sufficient criterion for complete two-port
contextual independence, not merely port-count preservation. -/
theorem DiagramOver.PrincipalProblemSolution.externalPair_all_of_variableForms_distinct
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hp : ScopedTerm.VariableForm (u.actualisation p))
    (hq : ScopedTerm.VariableForm (u.actualisation q))
    (hne : u.actualisation p ≠ u.actualisation q)
    {W : Type} (a b : ScopedTerm σ W) :
    u.ExternalPairRealisable p q a b := by
  cases hleft : u.actualisation p with
  | app head args =>
      exact False.elim (by rw [hleft] at hp; exact hp)
  | var v x =>
      cases hright : u.actualisation q with
      | app head args =>
          exact False.elim (by rw [hright] at hq; exact hq)
      | var w y =>
          exact u.externalPair_all_of_distinct_vars p q v w x y
            hleft hright (by
              intro hpairs
              apply hne
              have hp : v = w ∧ x = y := Prod.mk.inj hpairs
              obtain ⟨hv, hx⟩ := hp
              subst w
              subst y
              exact hleft.trans hright.symm) a b

namespace RepeatedSourceVariableShape

private abbrev δ := RepeatedOccurrenceFreeRays.δ

private abbrev left :
    {p : RayPort δ.diagram.presentation.graph // FreePort δ p} :=
  ⟨RepeatedOccurrenceFreeRays.pLeft, RepeatedOccurrenceFreeRays.left_free⟩

private abbrev right :
    {p : RayPort δ.diagram.presentation.graph // FreePort δ p} :=
  ⟨RepeatedOccurrenceFreeRays.pRight, RepeatedOccurrenceFreeRays.right_free⟩

/-- The already certified principal global solution of the real
connected TWO-edge diagram is itself variable-valued. Both old
equations equate unary g heads over scoped variables, without
forcing any constructor at a variable. -/
theorem principal_global_variableValued :
    ScopedTerm.VariableValued
      RepeatedOccurrenceFreeRays.principal.substitution := by
  classical
  intro v x
  obtain ⟨w, y, himage⟩ := RepeatedOccurrenceFreeRays.principal_variable_image v x
  rw [himage]
  trivial

/-- EVERY selected-edge principal MGU for EITHER original edge of
the genuine repeated-template diagram maps *all* scoped variables
to bare variables. This is derived from the existing certified
WHOLE-diagram variable-only solution and mathematical principality
of the independently selected single-edge MGU. Not a choice of a
specific unification algorithm or MGU orientation. -/
theorem any_first_selected_MGU_variableValued
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e)) :
    ScopedTerm.VariableValued u.substitution :=
  u.variableValued_of_solution
    RepeatedOccurrenceFreeRays.principal.substitution
    (RepeatedOccurrenceFreeRays.principal.solves e)
    principal_global_variableValued


/-- The independent ORIGINAL leaf free-ray values remain DISTINCT
after ANY selected first-edge principal MGU (either edge,
either MGU orientation). If that MGU identified them, the known
certified global source unifier could not later separate them.

The statement compares old-scope selected-MGU images, and does NOT
silently assert equality of their differently re-scoped source
residual terms or independence after the second contraction. -/
theorem any_first_selected_MGU_keeps_old_open_outputs_distinct
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e)) :
    ScopedTerm.subst u.substitution (δ.freeRayTerm left) ≠
      ScopedTerm.subst u.substitution (δ.freeRayTerm right) := by
  apply u.separates_of_solution
    RepeatedOccurrenceFreeRays.principal.substitution
    (RepeatedOccurrenceFreeRays.principal.solves e)
  change RepeatedOccurrenceFreeRays.principal.actualisation left ≠
    RepeatedOccurrenceFreeRays.principal.actualisation right
  rw [RepeatedOccurrenceFreeRays.canonical_principal_left,
    RepeatedOccurrenceFreeRays.canonical_principal_right]
  intro h
  cases h

/-- The actual two free occurrences of the repeated leaf template
are bare variables, not the ground outputs covered by #75. -/
theorem original_open_both :
    ScopedTerm.VariableForm (δ.freeRayTerm left) ∧
    ScopedTerm.VariableForm (δ.freeRayTerm right) := by
  constructor
  · rw [RepeatedOccurrenceFreeRays.canonical_freeRayTerm_left]
    trivial
  · rw [RepeatedOccurrenceFreeRays.canonical_freeRayTerm_right]
    trivial

/-- On the REAL source diagram, the two observed open-variable
free rays remain BARE VARIABLES after the first nondeleting
Φ+φ contraction, uniformly for ANY choice of first selected edge
and ANY mathematical principal edge unifier.

This checks both the fused and untouched branches of the exact
real source free-ray port bijection; it is stronger than an
abstract first-order equation-list statement. -/
theorem either_first_contraction_retains_open_variable_form
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e)) :
    let Δ := δ.contractEdge
      RepeatedOccurrenceFreeRays.rayInjective
      TwoStepRepeatedFixture.objective_prefix
      RepeatedOccurrenceFreeRays.correct2022 e u
    let portIso := δ.contractEdgeFreePortIso
      RepeatedOccurrenceFreeRays.rayInjective
      TwoStepRepeatedFixture.objective_prefix
      RepeatedOccurrenceFreeRays.correct2022 e u
    ScopedTerm.VariableForm (Δ.freeRayTerm (portIso.forward left)) ∧
    ScopedTerm.VariableForm (Δ.freeRayTerm (portIso.forward right)) := by
  constructor
  · exact δ.paper2022VariableFree_forward
      RepeatedOccurrenceFreeRays.rayInjective
      TwoStepRepeatedFixture.objective_prefix
      RepeatedOccurrenceFreeRays.correct2022 e u
      (any_first_selected_MGU_variableValued e u)
      left original_open_both.1
  · exact δ.paper2022VariableFree_forward
      RepeatedOccurrenceFreeRays.rayInjective
      TwoStepRepeatedFixture.objective_prefix
      RepeatedOccurrenceFreeRays.correct2022 e u
      (any_first_selected_MGU_variableValued e u)
      right original_open_both.2


/-- The only still-necessary *shape* premise for the real two-link
fixture is a VARIABLE-VALUED solution of the NEW retained equation
after the first actual fusion. This condition depends on the real
middle source scope, not the old equation-list scope.

Given such a solution, principality FORCES the second selected MGU
to remain variable-valued, and both provenance-matched final outputs
are bare variables. The hypothesis must not be silently discharged
using old-scope MGU existence or a globally invertible scope map. -/
theorem both_actual_final_outputs_variableForm_if_second_solvable_by_variables
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready e₀ e₁ hne)
    (θ : Fin w.middle.diagram.presentation.graph.vertexCount →
       Nat → ScopedTerm _ (Fin w.middle.diagram.presentation.graph.vertexCount))
    (hs : ScopedEquation.Satisfied θ
      (w.middle.underlyingEquation
        (δ.paper2022SurvivorEdge TwoStepRepeatedFixture.source_ready
          e₀ e₁ hne w.first)))
    (hv : ScopedTerm.VariableValued θ) :
    ScopedTerm.VariableForm
        (w.finalDiagram.freeRayTerm (w.freePortIso.forward left)) ∧
    ScopedTerm.VariableForm
        (w.finalDiagram.freeRayTerm (w.freePortIso.forward right)) := by
  have hfirst := any_first_selected_MGU_variableValued e₀ w.first
  have hsecond := w.second.variableValued_of_solution θ hs hv
  exact ⟨w.variable_free_after_two_steps hfirst hsecond left original_open_both.1,
    w.variable_free_after_two_steps hfirst hsecond right original_open_both.2⟩


/-- The EXACT output-support criterion for a genuine physical two-step
source contraction on the connected repeated-template fixture:
both provenance-matched terminal free rays are bare scoped variables
and they are distinct as fully coloured terms. This predicate does
not confuse free-port nonidentification with term-value independence. -/
def TerminalOpenPairIndependent
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready e₀ e₁ hne) :
    Prop :=
  ScopedTerm.VariableForm
      (w.finalDiagram.freeRayTerm (w.freePortIso.forward left)) ∧
  ScopedTerm.VariableForm
      (w.finalDiagram.freeRayTerm (w.freePortIso.forward right)) ∧
  w.finalDiagram.freeRayTerm (w.freePortIso.forward left) ≠
      w.finalDiagram.freeRayTerm (w.freePortIso.forward right)

/-- If a TRUE twice-contracted source result passes the precise
output-support criterion, it has complete paired external contextual
freedom for all requested terms, at any common observation scope W.

The final diagram has zero edges, so the principal witness is
constructed unconditionally and evaluates to its actual raw output. -/
theorem terminal_external_pair_universal_of_independent
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready e₀ e₁ hne)
    (hs : TerminalOpenPairIndependent w)
    {W : Type} (a b : ScopedTerm _ W) :
    DiagramOver.PrincipalProblemSolution.ExternalPairRealisable
      (ExternalRepeatedSourceFixture.actual_two_step_terminal_principal w)
        (w.freePortIso.forward left) (w.freePortIso.forward right) a b := by
  apply DiagramOver.PrincipalProblemSolution.externalPair_all_of_variableForms_distinct
    (ExternalRepeatedSourceFixture.actual_two_step_terminal_principal w)
    (w.freePortIso.forward left) (w.freePortIso.forward right)
  · rw [ExternalRepeatedSourceFixture.actual_two_step_terminal_actualisation_is_raw]
    exact hs.1
  · rw [ExternalRepeatedSourceFixture.actual_two_step_terminal_actualisation_is_raw]
    exact hs.2.1
  · rw [ExternalRepeatedSourceFixture.actual_two_step_terminal_actualisation_is_raw,
        ExternalRepeatedSourceFixture.actual_two_step_terminal_actualisation_is_raw]
    exact hs.2.2

/-- A genuine TWO-ORDER non-ground contextual confluence theorem,
conditional on the one remaining source-output support observation.
Unlike the earlier ground-only theorem, it compares TWO original
variable-bearing free-ray occurrences, with arbitrary external
targets a,b and one common substitution inside each final diagram.

Nothing about the internal vertex scopes is identified across orders;
the common target scope W is observer-controlled. -/
theorem crossOrder_terminal_external_pair_iff_of_independent
    (w₀₁ : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready
      (0 : Fin 2) (1 : Fin 2)
      (by intro h; have hv := congrArg Fin.val h; omega))
    (w₁₀ : δ.TwoStepContraction TwoStepRepeatedFixture.source_ready
      (1 : Fin 2) (0 : Fin 2)
      (by intro h; have hv := congrArg Fin.val h; omega))
    (h₀₁ : TerminalOpenPairIndependent w₀₁)
    (h₁₀ : TerminalOpenPairIndependent w₁₀)
    {W : Type} (a b : ScopedTerm _ W) :
    DiagramOver.PrincipalProblemSolution.ExternalPairRealisable
      (ExternalRepeatedSourceFixture.actual_two_step_terminal_principal w₀₁)
        (w₀₁.freePortIso.forward left) (w₀₁.freePortIso.forward right)
        a b ↔
    DiagramOver.PrincipalProblemSolution.ExternalPairRealisable
      (ExternalRepeatedSourceFixture.actual_two_step_terminal_principal w₁₀)
        (w₁₀.freePortIso.forward left) (w₁₀.freePortIso.forward right)
        a b := by
  constructor
  · intro _
    exact terminal_external_pair_universal_of_independent w₁₀ h₁₀ a b
  · intro _
    exact terminal_external_pair_universal_of_independent w₀₁ h₀₁ a b

end RepeatedSourceVariableShape


/-- A fully SOURCE-INDEXED second-stage criterion, phrased directly
on the REAL surviving edge of the intermediate nondeleting Φ+φ
diagram. Identical colour-preserving constructor skeletons force
every chosen second-stage principal MGU to remain variable-valued.

No formula for the particular residual vertex names, no reverse
global old/new scope map and no assumption about second-MGU
orientation is required. -/
theorem DiagramOver.TwoStepContraction.variable_free_of_survivor_skeleton
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A} {h : δ.ContractionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.TwoStepContraction h e₀ e₁ hne)
    (hv₀ : ScopedTerm.VariableValued w.first.substitution)
    (anchor : Fin w.middle.diagram.presentation.graph.vertexCount)
    (hs :
      let q := w.middle.underlyingEquation
        (δ.paper2022SurvivorEdge h e₀ e₁ hne w.first)
      ScopedTerm.VariableSkeleton q.lhs =
        ScopedTerm.VariableSkeleton q.rhs)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hp : ScopedTerm.VariableForm (δ.freeRayTerm p)) :
    ScopedTerm.VariableForm
      (w.finalDiagram.freeRayTerm (w.freePortIso.forward p)) := by
  have hv₁ : ScopedTerm.VariableValued w.second.substitution :=
    w.second.variableValued_of_skeletonEq anchor hs
  exact w.variable_free_after_two_steps hv₀ hv₁ p hp

end TranscendentalSyntax.SourceStellar
