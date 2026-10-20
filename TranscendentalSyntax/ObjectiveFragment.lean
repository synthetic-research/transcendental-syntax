import TranscendentalSyntax.ColouredResidualCompatibility
import TranscendentalSyntax.DiagramQuotient

/-!
# Duality in the objective fragment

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


private theorem term_subst_id {σ : Signature} (t : Term σ) :
    Term.subst (fun x => Term.var x) t = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.subst
        (fun x => Term.var x) (args i)) = Term.app head args
      apply congrArg (Term.app head)
      funext i
      exact ih i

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
  rw [term_subst_id, term_subst_id]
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
