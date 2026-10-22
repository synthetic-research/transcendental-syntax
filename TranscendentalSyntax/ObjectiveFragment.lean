import TranscendentalSyntax.ColouredResidualCompatibility
import TranscendentalSyntax.DiagramQuotient
import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.ScopedReification

/-!
# The objective fragment

ES2022 uses only rays whose colours are prefixes (p. 9), the objective
fragment of thesis §48.7. This module defines the fragment's terms and
diagrams. It shows that principal solutions of uncoloured equations are
uncoloured, and that principal substitution preserves the fragment and its
duality.

This module merges `ObjectiveFragment`, `PlainPrincipalUnifiers`, `ScopedPrefixFusionDual`, `PrincipalPrefixSourcePreservation` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## Duality in the objective fragment

ES2022 uses only rays whose colours are prefixes (p. 9): a coloured
head over uncoloured arguments, the objective fragment of thesis §48.7.
`PlainTerm` is the uncoloured part. Colour erasure and polarity
reversal leave a plain term unchanged, and substituting plain terms
keeps it plain.

For two rays with opposite coloured heads and plain arguments, any
unifier of their erased pair also unifies the full left ray with the
opposite of the full right ray (`prefix_joint_of_erased_unifier`). So
the rays are `Dual` as soon as their erased equation has a solution
(`dual_prefix_of_erased_unifiable`). Without the restriction this
fails: see `PrincipalDualityCounterexample`.

`DiagramOver.ObjectivePrefixOnly` restricts a diagram to this fragment:
every link joins two such rays, with the same head and opposite
polarities.
-/
namespace TranscendentalSyntax.SourceStellar

inductive PlainTerm {σ : Signature} : Term σ → Prop where
  | var (x : Nat) : PlainTerm (.var x)
  | app (f : Nat) (args : Fin (σ.arity f) → Term σ)
      (h : ∀ i, PlainTerm (args i)) :
      PlainTerm (.app (.plain f) args)

theorem PlainTerm.underlying_eq {σ : Signature}
    {t : Term σ} (h : PlainTerm t) : Term.underlying t = t := by
  induction h with
  | var x => rfl
  | app f args h ih =>
      change Term.app (.plain f) (fun i => Term.underlying (args i)) =
        Term.app (.plain f) args
      apply congrArg (Term.app (.plain f))
      funext i
      exact ih i

theorem PlainTerm.opposite_eq {σ : Signature}
    {t : Term σ} (h : PlainTerm t) : Term.opposite t = t := by
  induction h with
  | var x => rfl
  | app f args h ih =>
      change Term.app (.plain f) (fun i => Term.opposite (args i)) =
        Term.app (.plain f) args
      apply congrArg (Term.app (.plain f))
      funext i
      exact ih i

theorem PlainTerm.subst_closed {σ : Signature}
    {t : Term σ} (h : PlainTerm t)
    (θ : Nat → Term σ) (hθ : ∀ x, PlainTerm (θ x)) :
    PlainTerm (Term.subst θ t) := by
  induction h with
  | var x => exact hθ x
  | app f args h ih =>
      exact PlainTerm.app f (fun i => Term.subst θ (args i))
        (fun i => ih i)


/-- For outer-opposite, internally plain rays, equality after
colour erasure already entails full opposite-colour unification.
This is precisely the fragment used in the worked 2022 paper. -/
theorem prefix_joint_of_erased_equality
    {σ : Signature}
    (A : Bool → Nat → Prop)
    (pol : Bool) (f : Nat) (hf : σ.colourable f)
    (u v : Fin (σ.arity f) → Term σ)
    (hu : ∀ i, PlainTerm (u i))
    (hv : ∀ i, PlainTerm (v i))
    (hp : A pol f) (hn : A (!pol) f)
    (heq :
      Term.underlying (Term.app (.colour pol f hf) u) =
      Term.underlying (Term.app (.colour (!pol) f hf) v)) :
    JointColouredInstance A
      (Term.app (.colour pol f hf) u)
      (Term.app (.colour (!pol) f hf) v) := by
  have hargs : (fun i => Term.underlying (u i)) =
      (fun i => Term.underlying (v i)) := by
    change Term.app (.plain f) (fun i => Term.underlying (u i)) =
      Term.app (.plain f) (fun i => Term.underlying (v i)) at heq
    injection heq
  have huv : u = v := by
    funext i
    calc
      u i = Term.underlying (u i) := (hu i).underlying_eq.symm
      _ = Term.underlying (v i) := congrFun hargs i
      _ = v i := (hv i).underlying_eq
  have hfull : Term.app (.colour pol f hf) u =
      Term.opposite (Term.app (.colour (!pol) f hf) v) := by
    cases pol with
    | false =>
        change Term.app (.colour false f hf) u =
          Term.app (.colour false f hf)
            (fun i => Term.opposite (v i))
        apply congrArg (Term.app (.colour false f hf))
        funext i
        exact (congrFun huv i).trans (hv i).opposite_eq.symm
    | true =>
        change Term.app (.colour true f hf) u =
          Term.app (.colour true f hf)
            (fun i => Term.opposite (v i))
        apply congrArg (Term.app (.colour true f hf))
        funext i
        exact (congrFun huv i).trans (hv i).opposite_eq.symm
  refine ⟨Or.inl hp, Or.inl hn, (fun x => Term.var x), ?_⟩
  rw [Term.subst_var, Term.subst_var]
  exact hfull


/-- Direct paper-fragment preservation: a common substitution taking
variables to plain terms, when it solves the ERASED equation between
two prefix-opposite rays with originally plain arguments, makes their
FULL substituted rays source Dual. The counterexample with an internal
negative g does not satisfy the hypotheses. -/
theorem dual_after_plain_subst_prefix
    {σ : Signature}
    (A : Bool → Nat → Prop)
    (pol : Bool) (f : Nat) (hf : σ.colourable f)
    (u v : Fin (σ.arity f) → Term σ)
    (hu : ∀ i, PlainTerm (u i))
    (hv : ∀ i, PlainTerm (v i))
    (hp : A pol f) (hn : A (!pol) f)
    (θ : Nat → Term σ) (hθ : ∀ x, PlainTerm (θ x))
    (heq :
      Term.underlying
        (Term.subst θ (Term.app (.colour pol f hf) u)) =
      Term.underlying
        (Term.subst θ (Term.app (.colour (!pol) f hf) v))) :
    Dual A
      (Term.subst θ (Term.app (.colour pol f hf) u))
      (Term.subst θ (Term.app (.colour (!pol) f hf) v)) := by
  let u' : Fin (σ.arity f) → Term σ := fun i => Term.subst θ (u i)
  let v' : Fin (σ.arity f) → Term σ := fun i => Term.subst θ (v i)
  have hh : JointColouredInstance A
      (Term.app (.colour pol f hf) u')
      (Term.app (.colour (!pol) f hf) v') := by
    apply prefix_joint_of_erased_equality A pol f hf u' v'
      (fun i => PlainTerm.subst_closed (hu i) θ hθ)
      (fun i => PlainTerm.subst_closed (hv i) θ hθ)
      hp hn
    exact heq
  exact dual_of_jointColouredInstance A _ _ hh

/-- The precise local-fusion obligation is UNIFIABILITY of the
remaining erased edge, not literal equality immediately after the
first edge's principal substitution. For opposite outer prefixes
with plain arguments, ANY unifier of the erased pair also unifies
the full left ray with the opposite of the full right ray.

No colour-sensitive global witness and no plainness hypothesis on
the subsequent unifier are needed: it acts on arguments that are
plain BEFORE substitution, while source opposite is applied first. -/
theorem prefix_joint_of_erased_unifier
    {σ : Signature}
    (A : Bool → Nat → Prop)
    (pol : Bool) (f : Nat) (hf : σ.colourable f)
    (u v : Fin (σ.arity f) → Term σ)
    (hu : ∀ i, PlainTerm (u i))
    (hv : ∀ i, PlainTerm (v i))
    (hp : A pol f) (hn : A (!pol) f)
    (η : Nat → Term σ)
    (hη :
      Term.subst η
        (Term.underlying (Term.app (.colour pol f hf) u)) =
      Term.subst η
        (Term.underlying (Term.app (.colour (!pol) f hf) v))) :
    JointColouredInstance A
      (Term.app (.colour pol f hf) u)
      (Term.app (.colour (!pol) f hf) v) := by
  have hl :
      Term.underlying (Term.app (.colour pol f hf) u) =
        Term.app (.plain f) u := by
    change Term.app (.plain f) (fun i => Term.underlying (u i)) =
      Term.app (.plain f) u
    apply congrArg (Term.app (.plain f))
    funext i
    exact (hu i).underlying_eq
  have hr :
      Term.underlying (Term.app (.colour (!pol) f hf) v) =
        Term.app (.plain f) v := by
    change Term.app (.plain f) (fun i => Term.underlying (v i)) =
      Term.app (.plain f) v
    apply congrArg (Term.app (.plain f))
    funext i
    exact (hv i).underlying_eq
  rw [hl, hr] at hη
  have hargs :
      (fun i => Term.subst η (u i)) =
      (fun i => Term.subst η (v i)) := by
    change Term.app (.plain f) (fun i => Term.subst η (u i)) =
      Term.app (.plain f) (fun i => Term.subst η (v i)) at hη
    injection hη
  refine ⟨Or.inl hp, Or.inl hn, η, ?_⟩
  cases pol with
  | false =>
      change Term.app (.colour false f hf)
          (fun i => Term.subst η (u i)) =
        Term.app (.colour false f hf)
          (fun i => Term.subst η (Term.opposite (v i)))
      apply congrArg (Term.app (.colour false f hf))
      funext i
      rw [(hv i).opposite_eq]
      exact congrFun hargs i
  | true =>
      change Term.app (.colour true f hf)
          (fun i => Term.subst η (u i)) =
        Term.app (.colour true f hf)
          (fun i => Term.subst η (Term.opposite (v i)))
      apply congrArg (Term.app (.colour true f hf))
      funext i
      rw [(hv i).opposite_eq]
      exact congrFun hargs i

/-- The dependency graph admits a real Dual edge as soon as the
two prefix rays' ERASED equations share a unifier, even if the
already-substituted erased rays are not yet literally equal. -/
theorem dual_prefix_of_erased_unifiable
    {σ : Signature}
    (A : Bool → Nat → Prop)
    (pol : Bool) (f : Nat) (hf : σ.colourable f)
    (u v : Fin (σ.arity f) → Term σ)
    (hu : ∀ i, PlainTerm (u i))
    (hv : ∀ i, PlainTerm (v i))
    (hp : A pol f) (hn : A (!pol) f)
    (hsol : ∃ η : Nat → Term σ,
      Term.subst η
        (Term.underlying (Term.app (.colour pol f hf) u)) =
      Term.subst η
        (Term.underlying (Term.app (.colour (!pol) f hf) v))) :
    Dual A
      (Term.app (.colour pol f hf) u)
      (Term.app (.colour (!pol) f hf) v) := by
  obtain ⟨η, hη⟩ := hsol
  exact dual_of_jointColouredInstance A _ _
    (prefix_joint_of_erased_unifier A pol f hf
      u v hu hv hp hn η hη)

/-- An actual source diagram restricted to the 2022 objective
prefix-only fragment. Every OLD linked pair has the same colourable
head with opposite outer polarities and entirely plain arguments.
This is source syntax on the original chosen raw diagram, not an
assumption about arbitrary new source rays or a new graph. -/
def DiagramOver.ObjectivePrefixOnly {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A) : Prop :=
  ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
    ∃ (pol : Bool) (f : Nat) (hf : σ.colourable f)
      (argsL argsR : Fin (σ.arity f) → Term σ),
      (δ.diagram.presentation.map.edge e).left.value =
        Term.app (.colour pol f hf) argsL ∧
      (δ.diagram.presentation.map.edge e).right.value =
        Term.app (.colour (!pol) f hf) argsR ∧
      (∀ i, PlainTerm (argsL i)) ∧
      (∀ i, PlainTerm (argsR i)) ∧
      A pol f ∧ A (!pol) f

end TranscendentalSyntax.SourceStellar


/-!
## Principal solutions of colour-erased equation families are plain-valued

Source: Eng–Seiller 2022 Definitions 2.21–2.23 use first-order
underlying equations, whose terms have only plain heads.

The theorem below does NOT assert existence of a principal unifier
without a unification procedure. It proves that ANY principal solution
to a *plain* indexed equation family is necessarily plain-valued,
even if it was specified in the ambient language that permits
internal signed colour constructors. This closes the distinct
"chosen MGU might introduce coloured substitutions" loophole.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Erase every signed head, including internal signed heads. -/
def ScopedTerm.eraseColours {σ : Signature} {ι : Type} :
    ScopedTerm σ ι → ScopedTerm σ ι
  | .var v x => .var v x
  | .app head args =>
      .app (.plain head.underlying)
        (fun i => eraseColours (args i))

/-- Scoped first-order term with no signed head at ANY depth. -/
inductive PlainScopedTerm {σ : Signature} {ι : Type} :
    ScopedTerm σ ι → Prop where
  | var (v : ι) (x : Nat) :
      PlainScopedTerm (.var v x)
  | app (f : Nat) (args : Fin (σ.arity f) → ScopedTerm σ ι)
      (h : ∀ i, PlainScopedTerm (args i)) :
      PlainScopedTerm (.app (.plain f) args)

theorem ScopedTerm.eraseColours_plain {σ : Signature} {ι : Type}
    (t : ScopedTerm σ ι) :
    PlainScopedTerm (ScopedTerm.eraseColours t) := by
  induction t with
  | var v x => exact .var v x
  | app head args ih =>
      exact .app head.underlying
        (fun i => eraseColours (args i)) (fun i => ih i)

theorem PlainScopedTerm.eraseColours_eq {σ : Signature} {ι : Type}
    {t : ScopedTerm σ ι} (h : PlainScopedTerm t) :
    ScopedTerm.eraseColours t = t := by
  induction h with
  | var v x => rfl
  | app f args h ih =>
      change ScopedTerm.app (.plain f)
          (fun i => ScopedTerm.eraseColours (args i)) =
        ScopedTerm.app (.plain f) args
      apply congrArg (ScopedTerm.app (.plain f))
      funext i
      exact ih i

/-- Substitution cannot remove an existing signed head constructor,
even if the substituted variables themselves contain signed heads. -/
theorem PlainScopedTerm.of_subst
    {σ : Signature} {ι : Type}
    (θ : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι)
    (h : PlainScopedTerm (ScopedTerm.subst θ t)) :
    PlainScopedTerm t := by
  induction t with
  | var v x => exact .var v x
  | app head args ih =>
      cases head with
      | plain f =>
          have hh : ∀ i, PlainScopedTerm
              (ScopedTerm.subst θ (args i)) := by
            cases h with
            | app _ _ hx => exact hx
          exact .app f args (fun i => ih i (hh i))
      | colour pol f hc =>
          cases h

/-- Erasure commutes with any substitution, when BOTH input terms and
substituted variable values are erased. -/
theorem ScopedTerm.eraseColours_subst
    {σ : Signature} {ι : Type}
    (θ : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι) :
    ScopedTerm.eraseColours (ScopedTerm.subst θ t) =
    ScopedTerm.subst
      (fun v x => ScopedTerm.eraseColours (θ v x))
      (ScopedTerm.eraseColours t) := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.eraseColours
            (ScopedTerm.subst θ (args i))) =
        ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.subst
            (fun v x => ScopedTerm.eraseColours (θ v x))
            (ScopedTerm.eraseColours (args i)))
      apply congrArg (ScopedTerm.app (.plain head.underlying))
      funext i
      exact ih i

/-- Every solution of an entirely plain equation family can be
erased to a PLAIN solution; no additional unification hypothesis. -/
theorem ScopedEquation.erase_solution_plain
    {σ : Signature} {ι κ : Type}
    (P : κ → ScopedEquation σ ι)
    (hP : ∀ e, PlainScopedTerm (P e).lhs ∧
      PlainScopedTerm (P e).rhs)
    (θ : ι → Nat → ScopedTerm σ ι)
    (hθ : ∀ e, ScopedEquation.Satisfied θ (P e)) :
    ∀ e, ScopedEquation.Satisfied
      (fun v x => ScopedTerm.eraseColours (θ v x))
      (P e) := by
  intro e
  have eq := congrArg ScopedTerm.eraseColours (hθ e)
  change ScopedTerm.eraseColours
      (ScopedTerm.subst θ (P e).lhs) =
    ScopedTerm.eraseColours
      (ScopedTerm.subst θ (P e).rhs) at eq
  rw [ScopedTerm.eraseColours_subst,
      ScopedTerm.eraseColours_subst,
      (hP e).1.eraseColours_eq,
      (hP e).2.eraseColours_eq] at eq
  exact eq

/-- Core new result: an MGU for a plain equation FAMILY cannot
introduce signed colours, including into otherwise unconstrained
variable images. Proof uses its universal factorization property. -/
theorem ScopedEquation.PrincipalFamilySolution.plain_substitution
    {σ : Signature} {ι κ : Type}
    {P : κ → ScopedEquation σ ι}
    (u : ScopedEquation.PrincipalFamilySolution P)
    (hP : ∀ e, PlainScopedTerm (P e).lhs ∧
      PlainScopedTerm (P e).rhs) :
    ∀ v x, PlainScopedTerm (u.substitution v x) := by
  let η : ι → Nat → ScopedTerm σ ι :=
    fun v x => ScopedTerm.eraseColours (u.substitution v x)
  have hη : ∀ e, ScopedEquation.Satisfied η (P e) :=
    ScopedEquation.erase_solution_plain P hP u.substitution u.solves
  obtain ⟨μ, hfactor⟩ := u.principal η hη
  intro v x
  have hp : PlainScopedTerm (η v x) :=
    ScopedTerm.eraseColours_plain (u.substitution v x)
  rw [hfactor v x] at hp
  exact PlainScopedTerm.of_subst μ (u.substitution v x) hp


/-- Erasing any ordinary source ray term always yields plain syntax. -/
theorem PlainTerm.underlying_is_plain {σ : Signature} (t : Term σ) :
    PlainTerm (Term.underlying t) := by
  induction t with
  | var x => exact .var x
  | app head args ih =>
      exact .app head.underlying
        (fun i => Term.underlying (args i)) (fun i => ih i)

/-- Plainness survives tagging all variables by their diagram
occurrence scope. -/
theorem PlainScopedTerm.fromTerm
    {σ : Signature} {ι : Type}
    (v : ι) {t : Term σ} (ht : PlainTerm t) :
    PlainScopedTerm (ScopedTerm.fromTerm v t) := by
  induction ht with
  | var x => exact .var v x
  | app f args h ih =>
      exact .app f
        (fun i => ScopedTerm.fromTerm v (args i)) (fun i => ih i)

/-- Crucial source-specific bridge: every edge equation constructed
by Eng–Seiller's Definition 2.21 is PLAIN on both sides, regardless
of whether the original diagram rays themselves had internal colours.
This is because the source explicitly erases them to define P(delta).
-/
theorem DiagramOver.underlyingEquation_is_plain
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    PlainScopedTerm (δ.underlyingEquation e).lhs ∧
      PlainScopedTerm (δ.underlyingEquation e).rhs := by
  constructor
  · exact PlainScopedTerm.fromTerm _
      (PlainTerm.underlying_is_plain
        ((δ.diagram.presentation.map.edge e).left.value))
  · exact PlainScopedTerm.fromTerm _
      (PlainTerm.underlying_is_plain
        ((δ.diagram.presentation.map.edge e).right.value))

/-- Strongest form of the plainness conclusion:
every principal solution of the *complete source diagram* is
plain-valued, even when the source rays carry internal colours.

The old counterexample already uses a plain MGU, so the source's
general nested-colour obstruction is unaffected. -/
theorem DiagramOver.PrincipalProblemSolution.plain_substitution
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution) :
    ∀ v x, PlainScopedTerm (u.substitution v x) := by
  let P := fun e : Fin δ.diagram.presentation.graph.edgeCount =>
    δ.underlyingEquation e
  let pu : ScopedEquation.PrincipalFamilySolution P :=
    { substitution := u.substitution
      solves := u.solves
      principal := u.principal }
  exact pu.plain_substitution
    (δ.underlyingEquation_is_plain)

/-- The plainness result applies already to ANY selected-edge MGU,
independently of whether the complete diagram is solvable. -/
theorem DiagramOver.selectedEdgePrincipal_plain
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e)) :
    ∀ v x, PlainScopedTerm (u.substitution v x) := by
  let P : Unit → ScopedEquation σ
      (Fin δ.diagram.presentation.graph.vertexCount) :=
    fun _ => δ.underlyingEquation e
  let pu : ScopedEquation.PrincipalFamilySolution P :=
    { substitution := u.substitution
      solves := fun _ => u.solves
      principal := by
        intro η hη
        exact u.principal η (hη ()) }
  exact pu.plain_substitution (fun _ =>
    δ.underlyingEquation_is_plain e)

end TranscendentalSyntax.SourceStellar


/-!
## Reified prefix-only edge duality under plain scoped principal solutions

Eng–Seiller 2022 Definition 2.21 first erases ray colours and scopes
variables by DIAGRAM OCCURRENCE, while Definition 2.22 applies a
principal solution to the surviving rays. We prove that for
opposite-prefix rays whose arguments are plain, the scoped erased
equation entails source Dual of the fully-coloured reified results.

This is a source-fragment preservation theorem, not an assertion
that all surviving linked ports have a reconstructed dependency edge.
-/

namespace TranscendentalSyntax.SourceStellar

/-- The colour-erasure operation used in the principal plainness
proof is definitionally equivalent on each source constructor to the
existing source-equation erasure in ScopedReification. This lemma
makes the source-fidelity connection explicit rather than relying on
two independently named functions. -/
theorem ScopedTerm.eraseColours_eq_underlying
    {σ : Signature} {ι : Type}
    (t : ScopedTerm σ ι) :
    ScopedTerm.eraseColours t = ScopedTerm.underlying t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.eraseColours (args i)) =
        ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.underlying (args i))
      apply congrArg (ScopedTerm.app (.plain head.underlying))
      funext i
      exact ih i

/-- Reifying independently scoped plain terms preserves their
uncoloured status. The source variable allocator cannot inject
internal signed constructors. -/
theorem PlainScopedTerm.toSource
    {σ : Signature} {ι : Type} (code : ScopeCode ι)
    {t : ScopedTerm σ ι} (h : PlainScopedTerm t) :
    PlainTerm (t.toSource code) := by
  induction h with
  | var v x =>
      exact PlainTerm.var (code.encode v x)
  | app f args h ih =>
      exact PlainTerm.app f (fun i => (args i).toSource code)
        (fun i => ih i)

/-- Plain substitutions preserve plain argument terms in the
occurrence-scoped calculus. -/
theorem PlainScopedTerm.subst_closed
    {σ : Signature} {ι : Type}
    {t : ScopedTerm σ ι} (h : PlainScopedTerm t)
    (θ : ι → Nat → ScopedTerm σ ι)
    (hθ : ∀ v x, PlainScopedTerm (θ v x)) :
    PlainScopedTerm (ScopedTerm.subst θ t) := by
  induction h with
  | var v x => exact hθ v x
  | app f args h ih =>
      exact PlainScopedTerm.app f
        (fun i => ScopedTerm.subst θ (args i))
        (fun i => ih i)

/-- A plain solution of the erased, occurrence-scoped equation
preserves the full source Dual relation after reification, provided
the two actual coloured prefixes are opposites.

This is pointwise on the SAME occurrence-scoped solution; different
edges may share scopes and there is no fresh-renaming shortcut.
-/
theorem ScopedTerm.prefix_dual_after_plain_equation
    {σ : Signature} {ι : Type}
    (A : Bool → Nat → Prop) (code : ScopeCode ι)
    (pol : Bool) (f : Nat) (hf : σ.colourable f)
    (u v : Fin (σ.arity f) → ScopedTerm σ ι)
    (hu : ∀ i, PlainScopedTerm (u i))
    (hv : ∀ i, PlainScopedTerm (v i))
    (hp : A pol f) (hn : A (!pol) f)
    (θ : ι → Nat → ScopedTerm σ ι)
    (hθ : ∀ w x, PlainScopedTerm (θ w x))
    (heq : ScopedTerm.subst θ (ScopedTerm.app (.plain f) u) =
      ScopedTerm.subst θ (ScopedTerm.app (.plain f) v)) :
    Dual A
      ((ScopedTerm.subst θ
        (ScopedTerm.app (.colour pol f hf) u)).toSource code)
      ((ScopedTerm.subst θ
        (ScopedTerm.app (.colour (!pol) f hf) v)).toSource code) := by
  let u' : Fin (σ.arity f) → Term σ :=
    fun i => (ScopedTerm.subst θ (u i)).toSource code
  let v' : Fin (σ.arity f) → Term σ :=
    fun i => (ScopedTerm.subst θ (v i)).toSource code
  have hargs : (fun i => ScopedTerm.subst θ (u i)) =
      (fun i => ScopedTerm.subst θ (v i)) := by
    change ScopedTerm.app (.plain f)
        (fun i => ScopedTerm.subst θ (u i)) =
      ScopedTerm.app (.plain f)
        (fun i => ScopedTerm.subst θ (v i)) at heq
    injection heq
  have hvalues : u' = v' := by
    funext i
    exact congrArg (ScopedTerm.toSource code) (congrFun hargs i)
  have hu' : ∀ i, PlainTerm (u' i) := fun i =>
    PlainScopedTerm.toSource code
      (PlainScopedTerm.subst_closed (hu i) θ hθ)
  have hv' : ∀ i, PlainTerm (v' i) := fun i =>
    PlainScopedTerm.toSource code
      (PlainScopedTerm.subst_closed (hv i) θ hθ)
  have herase : Term.underlying
      (Term.app (.colour pol f hf) u') =
      Term.underlying (Term.app (.colour (!pol) f hf) v') := by
    change Term.app (.plain f)
        (fun i => Term.underlying (u' i)) =
      Term.app (.plain f)
        (fun i => Term.underlying (v' i))
    rw [hvalues]
  have hj := prefix_joint_of_erased_equality A pol f hf
    u' v' hu' hv' hp hn herase
  change Dual A (Term.app (.colour pol f hf) u')
    (Term.app (.colour (!pol) f hf) v')
  exact dual_of_jointColouredInstance A _ _ hj

end TranscendentalSyntax.SourceStellar


/-!
## The paper-used objective prefix fragment survives plain principal substitution

Old source rays in Eng–Seiller's 2022 working sublanguage have ONE
signed outer head and entirely plain argument terms. After a
mathematically principal solution of any source erased equation, all
variable images are plain (the previously proved universal property).
Hence the outer signed head survives, the substituted arguments are
still plain, and the exact original colour polarity and admissibility
are retained. This is algebraic preservation of source syntax, not a
claim that the canonical residual graph's routed values have yet been
identified with the substituted old endpoints.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A source objective/prefix-only ray is a single outer signed
colour constructor whose argument terms contain no signed colours. -/
def PrefixSourceRay {σ : Signature} (A : Bool → Nat → Prop)
    (r : Term σ) : Prop :=
  ∃ (pol : Bool) (f : Nat) (hf : σ.colourable f)
      (args : Fin (σ.arity f) → Term σ),
    r = Term.app (.colour pol f hf) args ∧
    (∀ i, PlainTerm (args i)) ∧ A pol f

/-- For any plain-valued occurrence-scoped substitution, a
source-prefix ray retains the exact outer colour, head symbol and
arity, and every argument remains plain in genuine source Nat terms. -/
theorem ScopedTerm.reified_prefix_after_plain_subst
    {σ : Signature} {ι : Type}
    (code : ScopeCode ι)
    (θ : ι → Nat → ScopedTerm σ ι)
    (hθ : ∀ v x, PlainScopedTerm (θ v x))
    (v : ι) (pol : Bool) (f : Nat) (hf : σ.colourable f)
    (args : Fin (σ.arity f) → Term σ)
    (hargs : ∀ i, PlainTerm (args i)) :
    ∃ args' : Fin (σ.arity f) → Term σ,
      ((ScopedTerm.subst θ
        (ScopedTerm.fromTerm v
          (Term.app (.colour pol f hf) args))).toSource code) =
        Term.app (.colour pol f hf) args' ∧
      ∀ i, PlainTerm (args' i) := by
  refine ⟨fun i =>
    ((ScopedTerm.subst θ
      (ScopedTerm.fromTerm v (args i))).toSource code), rfl, ?_⟩
  intro i
  exact PlainScopedTerm.toSource code
    (PlainScopedTerm.subst_closed
      (PlainScopedTerm.fromTerm v (hargs i)) θ hθ)

/-- The prefix-only restriction is preserved by the source MGU for
every old source ray and every actual old diagram occurrence scope.
The source predicate is now stable under the concrete source
reification, not just as an informal paper fragment restriction. -/
theorem DiagramOver.principal_reified_prefix_stable
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (r : Term σ)
    (hr : PrefixSourceRay A r) :
    PrefixSourceRay A
      ((ScopedTerm.subst u.substitution
        (ScopedTerm.fromTerm v r)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) := by
  obtain ⟨pol, f, hf, args, hform, hargs, hp⟩ := hr
  subst r
  obtain ⟨args', hform', hplain⟩ :=
    ScopedTerm.reified_prefix_after_plain_subst
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)
      u.substitution (δ.selectedEdgePrincipal_plain e₀ u)
      v pol f hf args hargs
  exact ⟨pol, f, hf, args', hform', hplain, hp⟩

/-! ## Erasure and plain substitution -/

/-- Tagging source variables by their diagram occurrence commutes
with fully recursive colour erasure, including internal colours. -/
theorem ScopedTerm.fromTerm_underlying
    {σ : Signature} {ι : Type}
    (v : ι) (r : Term σ) :
    ScopedTerm.fromTerm v (Term.underlying r) =
      (ScopedTerm.fromTerm v r).underlying := by
  induction r with
  | var x => rfl
  | app head args ih =>
      change ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.fromTerm v (Term.underlying (args i))) =
        ScopedTerm.app (.plain head.underlying)
          (fun i => (ScopedTerm.fromTerm v (args i)).underlying)
      apply congrArg (ScopedTerm.app (.plain head.underlying))
      funext i
      exact ih i

/-- A source MGU is plain on variable images, so fully recursive
colour erasure of the substituted term equals substitution applied
to the already erased term. -/
theorem ScopedTerm.underlying_subst_plain
    {σ : Signature} {ι : Type}
    (θ : ι → Nat → ScopedTerm σ ι)
    (hθ : ∀ v x, PlainScopedTerm (θ v x))
    (t : ScopedTerm σ ι) :
    (ScopedTerm.subst θ t).underlying =
      ScopedTerm.subst θ (t.underlying) := by
  have hfun :
      (fun v x => ScopedTerm.eraseColours (θ v x)) = θ := by
    funext v x
    exact (hθ v x).eraseColours_eq
  calc
    (ScopedTerm.subst θ t).underlying =
        ScopedTerm.eraseColours (ScopedTerm.subst θ t) :=
      (ScopedTerm.eraseColours_eq_underlying _).symm
    _ = ScopedTerm.subst
          (fun v x => ScopedTerm.eraseColours (θ v x))
          (ScopedTerm.eraseColours t) :=
      ScopedTerm.eraseColours_subst θ t
    _ = ScopedTerm.subst θ (t.underlying) := by
      rw [hfun, ScopedTerm.eraseColours_eq_underlying]

end TranscendentalSyntax.SourceStellar
