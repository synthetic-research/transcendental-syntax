import TranscendentalSyntax.ColouredResidualCompatibility

/-! Source-used prefix-only language: plain arguments and substitutions. -/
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
    injection heq with _ hh
    exact eq_of_heq hh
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

end TranscendentalSyntax.SourceStellar
