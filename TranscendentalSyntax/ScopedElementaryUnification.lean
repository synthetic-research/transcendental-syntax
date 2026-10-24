import TranscendentalSyntax.Actualisation

/-!
# Elementary principal unification in the ACTUAL scoped syntax

Originally Study 54.

Unlike the binary address terms in FiniteModel/PrincipalUnifier.lean,
these terms use the source signature's arbitrary dependent arities
and occurrence-scoped variables (vertex, local name). We prove the
elementary Robinson variable-elimination step directly for THIS syntax.

An acyclic variable equation has a principal solution: assigning
the designated occurrence-variable to the proposed RHS, with all
other variables fixed. Principality is UNIVERSAL factorization, not
merely satisfaction under one chosen solution.

The general one-equation existence theorem, for every signature and every
scope with an injective coding into `Nat`, is
`ScopedEquation.singleMGUExists_fromCertifiedBinary`, in the
`BinaryUnifierCorrespondence` bridge.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {V : Type}

/-- The occurs check: the variable `x` of scope `v` does not occur in a term,
at any depth (the negation of `ScopedTerm.HasVar`). -/
def ScopedTerm.Absent (v : V) (x : Nat) (t : ScopedTerm σ V) : Prop :=
  ¬ t.HasVar v x

/-- The occurs check on a variable: it fails exactly at `x` of scope `v`. -/
theorem ScopedTerm.absent_var (v w : V) (x y : Nat) :
    ScopedTerm.Absent (σ := σ) v x (.var w y) ↔ ¬ (w = v ∧ y = x) := Iff.rfl

/-- The occurs check on an application holds exactly when it holds for every argument.
With `ScopedTerm.absent_var`, these are the two clauses of the recursive occurs check, so
`Absent` is that check, by induction on terms. -/
theorem ScopedTerm.absent_app (v : V) (x : Nat) (head : Head σ)
    (args : Fin head.arity → ScopedTerm σ V) :
    ScopedTerm.Absent v x (.app head args) ↔ ∀ i, ScopedTerm.Absent v x (args i) := by
  simp [ScopedTerm.Absent, ScopedTerm.HasVar]

/-- An acyclic singleton assignment in the scoped variable supply.
All other occurrence-variable pairs remain syntactically unchanged. -/
noncomputable def ScopedTerm.single
    (v : V) (x : Nat) (rhs : ScopedTerm σ V) :
    V → Nat → ScopedTerm σ V := by
  classical
  exact fun w y => if w = v ∧ y = x then rhs else .var w y

@[simp] theorem ScopedTerm.single_self
    (v : V) (x : Nat) (rhs : ScopedTerm σ V) :
    ScopedTerm.single v x rhs v x = rhs := by
  simp [ScopedTerm.single]

@[simp] theorem ScopedTerm.single_other
    (v w : V) (x y : Nat) (rhs : ScopedTerm σ V)
    (h : ¬ (w = v ∧ y = x)) :
    ScopedTerm.single v x rhs w y = .var w y := by
  simp [ScopedTerm.single, h]

/-- Acyclic substitution does not rewrite its own right side.
This is the structural occurs-check correctness lemma for any
source signature and any occurrence-scope type. -/
theorem ScopedTerm.subst_single_of_absent
    (v : V) (x : Nat) (rhs t : ScopedTerm σ V)
    (h : ScopedTerm.Absent v x t) :
    ScopedTerm.subst (ScopedTerm.single v x rhs) t = t := by
  induction t with
  | var w y =>
      change ¬ (w = v ∧ y = x) at h
      exact ScopedTerm.single_other v w x y rhs h
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst (ScopedTerm.single v x rhs) (args i)) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i (fun hi => h ⟨i, hi⟩)

/-- The elementary equation X=t has a fully mathematical principal
unifier whenever X is absent from t. This includes nested colours
in t; the source's original equation family is plain by erasure,
but this syntactic theorem does not assume plainness. -/
noncomputable def ScopedEquation.principalVarEquation
    (v : V) (x : Nat) (rhs : ScopedTerm σ V)
    (h : ScopedTerm.Absent v x rhs) :
    ScopedEquation.PrincipalUnifier
      (⟨.var v x, rhs⟩ : ScopedEquation σ V) where
  substitution := ScopedTerm.single v x rhs
  solves := by
    change ScopedTerm.single v x rhs v x =
      ScopedTerm.subst (ScopedTerm.single v x rhs) rhs
    rw [ScopedTerm.single_self,
      ScopedTerm.subst_single_of_absent v x rhs rhs h]
  principal := by
    intro η hη
    change η v x = ScopedTerm.subst η rhs at hη
    refine ⟨η, ?_⟩
    intro w y
    by_cases hp : w = v ∧ y = x
    · obtain ⟨hw, hy⟩ := hp
      subst w
      subst y
      change η v x = ScopedTerm.subst η
        (ScopedTerm.single v x rhs v x)
      rw [ScopedTerm.single_self]
      exact hη
    · change η w y = ScopedTerm.subst η
        (ScopedTerm.single v x rhs w y)
      rw [ScopedTerm.single_other v w x y rhs hp]
      rfl

/-- Reflexive first-order equations have the identity principal
unifier without any occurs-check or MGU-existence hypothesis. -/
def ScopedEquation.principalReflexive
    (t : ScopedTerm σ V) :
    ScopedEquation.PrincipalUnifier
      (⟨t, t⟩ : ScopedEquation σ V) where
  substitution := ScopedTerm.identitySubst
  solves := rfl
  principal := by
    intro η _
    refine ⟨η, ?_⟩
    intro v x
    rfl

/-- Swap an equation without changing the actual principal
substitution or universal factorization property. This handles
the right-variable orientation of a selected edge equation. -/
def ScopedEquation.PrincipalUnifier.swap
    {q : ScopedEquation σ V}
    (u : ScopedEquation.PrincipalUnifier q) :
    ScopedEquation.PrincipalUnifier
      (⟨q.rhs, q.lhs⟩ : ScopedEquation σ V) where
  substitution := u.substitution
  solves := u.solves.symm
  principal := by
    intro η hη
    exact u.principal η hη.symm

/-- The reverse orientation t=X has the same principal unifier when
the variable does not occur in t. -/
noncomputable def ScopedEquation.principalVarEquationRight
    (v : V) (x : Nat) (lhs : ScopedTerm σ V)
    (h : ScopedTerm.Absent v x lhs) :
    ScopedEquation.PrincipalUnifier
      (⟨lhs, .var v x⟩ : ScopedEquation σ V) :=
  (ScopedEquation.principalVarEquation v x lhs h).swap

/-- Any two distinct occurrence-scoped variables admit an explicit
most-general unifier. Equal occurrence variables are reflexive,
also principal. No decidable equality on V is required: this is a
mathematical noncomputable construction, not a false executable
decision procedure for arbitrary scope types. -/
noncomputable def ScopedEquation.principalTwoVariables
    (v w : V) (x y : Nat) :
    ScopedEquation.PrincipalUnifier
      (⟨.var v x, .var w y⟩ : ScopedEquation σ V) := by
  classical
  by_cases h : v = w ∧ x = y
  · obtain ⟨hv, hx⟩ := h
    subst w
    subst y
    exact ScopedEquation.principalReflexive (.var v x)
  · exact ScopedEquation.principalVarEquation v x
      (.var w y) (by
        change ¬ (w = v ∧ y = x)
        intro h'
        exact h ⟨h'.1.symm, h'.2.symm⟩)

/-- Applying a scoped substitution to two terms with the same
outer head is equivalent to equating ALL their aligned arguments.
This faithfully retains every argument at arbitrary signature arity. -/
theorem ScopedEquation.satisfied_sameHead_iff
    (head : Head σ)
    (args rest : Fin head.arity → ScopedTerm σ V)
    (θ : V → Nat → ScopedTerm σ V) :
    ScopedEquation.Satisfied θ
        (⟨.app head args, .app head rest⟩ : ScopedEquation σ V) ↔
      ∀ i, ScopedTerm.subst θ (args i) =
        ScopedTerm.subst θ (rest i) := by
  constructor
  · intro h i
    have hfun :
        (fun j => ScopedTerm.subst θ (args j)) =
        (fun j => ScopedTerm.subst θ (rest j)) := by
      injection h with he
    exact congrFun hfun i
  · intro h
    change ScopedTerm.app head
      (fun i => ScopedTerm.subst θ (args i)) =
      ScopedTerm.app head
      (fun i => ScopedTerm.subst θ (rest i))
    apply congrArg (ScopedTerm.app head)
    funext i
    exact h i

/-- Different outer source heads cannot become equal by substituting
variables. The obstacle is syntactic, not a choice of principal
unifier or a specific source polarity convention. -/
theorem ScopedEquation.unsolvable_distinct_heads
    (a b : Head σ)
    (args : Fin a.arity → ScopedTerm σ V)
    (rest : Fin b.arity → ScopedTerm σ V)
    (hne : a ≠ b) :
    ¬ ∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ
        (⟨.app a args, .app b rest⟩ : ScopedEquation σ V) := by
  rintro ⟨θ, hθ⟩
  have he : a = b := by
    injection hθ with he _
  exact hne he

end TranscendentalSyntax.SourceStellar
