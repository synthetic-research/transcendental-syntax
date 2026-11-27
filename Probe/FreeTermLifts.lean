import TranscendentalSyntax.Syntax

/-!
# Research probe (#58, C3): Lemma U, the lifts of free term substitutions

**Never merged into main.** A probe of review 29 (#58, issuecomment-7226312781, §3(1)), on the
research branch `research/c3-free-term-lifts`. It formalises Lemma U of the record
issuecomment-7225925637, §3, as a theorem about the free terms `SourceStellar.Term σ` of
`TranscendentalSyntax.Syntax`, for every signature `σ`. It imports nothing else, so it is
independent of the localised stellar model R00.

**Lemma U** (the record's statement). In a category whose arrows `E → Γ` are tuples `(t_k)` of
terms over a free signature, in `E`'s variables, with composition by substitution and syntactic
equality, the sections `{u : p ∘ u = s}` of `p = (t_k)` over `s` are either none, or in natural
bijection with the choices of terms for the variables that occur in no `t_k`.

**The four hypotheses, and where each is in the statements here** (review 29, §3(1)).
- (U1) *Componentwise typing.* Every tuple of well-sorted terms is an arrow, each component chosen
  independently. Here the typing is `A : Nat → Term σ → Prop`, the terms allowed for each variable,
  and the allowed substitutions are the box `Typed A u : ∀ y, A y (u y)`. The way out is dependent
  typing, where the allowed values of one variable depend on the values of others.
- (U2) *Composition is substitution.* Here `comp p u k = (p k).subst u`. The way out is a
  composition that is not substitution.
- (U3) *Free terms, with syntactic equality.* Here the terms are the inductive type `Term σ`, the
  free term algebra of `σ`, compared with Lean's `=`. The way out is equations between terms.
- (U4) *One tuple per arrow*, one rule per input. Here an arrow `E → Γ` is one tuple `K → Term σ`
  and a lift is one substitution `Nat → Term σ`. The way out is case analysis, several rules for
  one input.
- In the abstract form (`TuplePresentation`), each hypothesis is a field: (U1) `U1`, (U2) `U2`,
  (U3) `U3_source` and `U3_target` with the codomain `Term σ`, and (U4) the tuple maps themselves.

**What is proved.**
- (a) Positions (`subtermAt_subst`, `subterm_subst_of_hasVar`): if `x` occurs in `t` at the
  position `π`, then `t.subst θ` carries `θ x` at `π`. So `t.subst θ = t.subst θ'` gives
  `θ x = θ' x` (`eq_of_subst_eq`), and conversely (`subst_congr`); together `subst_eq_subst_iff`.
- (b) The lift decomposition, for a tuple `p : K → Term σ`, any index type `K`:
  - two lifts of `s` agree on every variable used by `p` (`agree_of_lifts`);
  - a typed substitution that agrees with a lift on the used variables is a lift
    (`comp_eq_of_agree`); together `comp_eq_iff_agree`;
  - the bijection `liftsBijection : Lifts A p s ≅ PLift (Solvable A p s) × UnusedAssignment A p`,
    by restriction to the unused variables (`lemmaU`). `PLift (Solvable A p s)` is the type with
    one element when `s` has a lift and none otherwise.
- (c) Naturality (`Lifts.precomp`, `restrict_precomp`, `Solvable.precomp`): precomposition with a
  substitution `τ` of the stage's variables carries the lifts of `s` to the lifts of `s ∘ τ` and
  commutes with the restriction.
- The abstract form (`TuplePresentation.lemmaU`): the same bijection for any hom-sets presented by
  term tuples under (U1)–(U4).

**Variables.** Substitutions act on all variables `Nat`. For a tuple in `E`'s variables
`y₁ … y_m` only, with values in the terms over a stage `Δ`, take `A y` to be the terms over `Δ` of
`y`'s sort for each `y_j`, and `A y := (· = .var y)` for every other `y`: those variables are
unused, and their factors in `UnusedAssignment` are singletons.

**Not here.** Sorted variables beyond the box typing; input patterns (the record's sketch of one
pattern per input). `Fam_×(M)` is not literally an instance of `TuplePresentation`: a ground
component of an arrow remembers the component it comes from, which its tuple forgets. Its analogue
of Lemma U (agent E's Theorem R, and F3.8), proved by the same argument with the attachments carried
along, is in `Probe.FamMZero`; its term step is `eq_of_subst_eq`.
-/

namespace TranscendentalSyntax.SourceStellar.FreeTermLifts

variable {σ : Signature}

/-! ## Variables and positions -/

section Positions

/-- **The variable `x` occurs in `t`.** The definition is that of main's `Term.HasVar`
(`TranscendentalSyntax.PartialExecutionFragment`), which this file does not import. -/
def HasVar (x : Nat) : Term σ → Prop
  | .var y => y = x
  | .app _ args => ∃ i, HasVar x (args i)

/-- **A ground term**: no variable occurs in it. -/
def Ground (t : Term σ) : Prop :=
  ∀ x, ¬ HasVar x t

/-- **The subterm of `t` at the position `π`**, a list of argument indices read from the root, or
`none` when `π` is not a position of `t`. -/
def subtermAt : Term σ → List Nat → Option (Term σ)
  | t, [] => some t
  | .var _, _ :: _ => none
  | .app head args, i :: π => if h : i < head.arity then subtermAt (args ⟨i, h⟩) π else none

@[simp] theorem subtermAt_nil (t : Term σ) : subtermAt t [] = some t := by
  cases t <;> rfl

@[simp] theorem subtermAt_var_cons (y i : Nat) (π : List Nat) :
    subtermAt (.var y : Term σ) (i :: π) = none := rfl

theorem subtermAt_app_cons (head : Head σ) (args : Fin head.arity → Term σ) (i : Nat)
    (π : List Nat) :
    subtermAt (.app head args) (i :: π) =
      if h : i < head.arity then subtermAt (args ⟨i, h⟩) π else none := rfl

/-- **`s` is a subterm of `t`**: it sits at some position of `t`. -/
def Subterm (s t : Term σ) : Prop :=
  ∃ π, subtermAt t π = some s

theorem Subterm.refl (t : Term σ) : Subterm t t :=
  ⟨[], subtermAt_nil t⟩

/-- **`x` occurs in `t` exactly when `t` has the variable `x` at some position.** -/
theorem hasVar_iff_subterm {x : Nat} {t : Term σ} : HasVar x t ↔ Subterm (.var x) t := by
  induction t with
  | var y =>
      constructor
      · intro h
        change y = x at h
        subst h
        exact Subterm.refl _
      · rintro ⟨π, hπ⟩
        cases π with
        | nil =>
            have h := Option.some.inj ((subtermAt_nil _).symm.trans hπ)
            injection h
        | cons i π => cases hπ
  | app head args ih =>
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨π, hπ⟩ := (ih i).mp hi
        refine ⟨i.val :: π, ?_⟩
        rw [subtermAt_app_cons, dite_eq_left i.isLt]
        exact hπ
      · rintro ⟨π, hπ⟩
        cases π with
        | nil =>
            have h := Option.some.inj ((subtermAt_nil _).symm.trans hπ)
            cases h
        | cons i π =>
            rw [subtermAt_app_cons] at hπ
            by_cases hi : i < head.arity
            · rw [dite_eq_left hi] at hπ
              exact ⟨⟨i, hi⟩, (ih _).mpr ⟨π, hπ⟩⟩
            · rw [dite_eq_right hi] at hπ
              cases hπ

/-- **Substitution keeps positions**: if `t` has `s` at `π`, then `t.subst θ` has `s.subst θ`
at `π`. -/
theorem subtermAt_subst (θ : Nat → Term σ) {t s : Term σ} {π : List Nat}
    (h : subtermAt t π = some s) : subtermAt (t.subst θ) π = some (s.subst θ) := by
  induction t generalizing π with
  | var y =>
      cases π with
      | nil =>
          have := Option.some.inj ((subtermAt_nil _).symm.trans h)
          subst this
          exact subtermAt_nil _
      | cons i π => cases h
  | app head args ih =>
      cases π with
      | nil =>
          have := Option.some.inj ((subtermAt_nil _).symm.trans h)
          subst this
          exact subtermAt_nil _
      | cons i π =>
          rw [subtermAt_app_cons] at h
          change subtermAt (.app head (fun j => (args j).subst θ)) (i :: π) = _
          rw [subtermAt_app_cons]
          by_cases hi : i < head.arity
          · rw [dite_eq_left hi] at h ⊢
            exact ih _ h
          · rw [dite_eq_right hi] at h
            cases h

theorem subterm_subst (θ : Nat → Term σ) {s t : Term σ} (h : Subterm s t) :
    Subterm (s.subst θ) (t.subst θ) :=
  let ⟨π, hπ⟩ := h
  ⟨π, subtermAt_subst θ hπ⟩

/-- **The record's position argument**: if `x` occurs in `t`, then `θ x` is a subterm of
`t.subst θ`, at the position of `x`. -/
theorem subterm_subst_of_hasVar (θ : Nat → Term σ) {x : Nat} {t : Term σ} (h : HasVar x t) :
    Subterm (θ x) (t.subst θ) :=
  subterm_subst θ (hasVar_iff_subterm.mp h)

end Positions

/-! ## Lemma U(a): substitution at the variables of a term -/

section Substitution

/-- **Lemma U(a).** If `x` occurs in `t`, then `t.subst θ = t.subst θ'` gives `θ x = θ' x`: at a
position `π` of `x` in `t`, both sides carry `θ x` and `θ' x` (`subtermAt_subst`). -/
theorem eq_of_subst_eq {x : Nat} {t : Term σ} {θ θ' : Nat → Term σ} (hx : HasVar x t)
    (h : t.subst θ = t.subst θ') : θ x = θ' x := by
  obtain ⟨π, hπ⟩ := hasVar_iff_subterm.mp hx
  have h1 := subtermAt_subst θ hπ
  have h2 := subtermAt_subst θ' hπ
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- **The converse**: substitutions that agree on the variables of `t` agree on `t`. -/
theorem subst_congr {t : Term σ} {θ θ' : Nat → Term σ} (h : ∀ x, HasVar x t → θ x = θ' x) :
    t.subst θ = t.subst θ' := by
  induction t with
  | var y => exact h y rfl
  | app head args ih =>
      change Term.app head (fun i => (args i).subst θ) = Term.app head (fun i => (args i).subst θ')
      exact congrArg (Term.app head) (funext fun i => ih i fun x hx => h x ⟨i, hx⟩)

/-- **Lemma U(a), as an equivalence**: `t.subst θ = t.subst θ'` exactly when `θ` and `θ'` agree on
the variables of `t`. -/
theorem subst_eq_subst_iff {t : Term σ} {θ θ' : Nat → Term σ} :
    t.subst θ = t.subst θ' ↔ ∀ x, HasVar x t → θ x = θ' x :=
  ⟨fun h _ hx => eq_of_subst_eq hx h, subst_congr⟩

/-- **Substitutions compose.** -/
theorem subst_subst (θ μ : Nat → Term σ) (t : Term σ) :
    (t.subst μ).subst θ = t.subst (fun x => (μ x).subst θ) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => ((args i).subst μ).subst θ) =
        Term.app head (fun i => (args i).subst (fun x => (μ x).subst θ))
      exact congrArg (Term.app head) (funext ih)

/-- **The variables of a substituted term**: those of the values at the variables of `t`. -/
theorem hasVar_subst {θ : Nat → Term σ} {y : Nat} {t : Term σ} :
    HasVar y (t.subst θ) ↔ ∃ x, HasVar x t ∧ HasVar y (θ x) := by
  induction t with
  | var x =>
      constructor
      · intro h
        exact ⟨x, rfl, h⟩
      · rintro ⟨x', hx', h⟩
        change x = x' at hx'
        subst hx'
        exact h
  | app head args ih =>
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨x, hx, h⟩ := (ih i).mp hi
        exact ⟨x, ⟨i, hx⟩, h⟩
      · rintro ⟨x, ⟨i, hx⟩, h⟩
        exact ⟨i, (ih i).mpr ⟨x, hx, h⟩⟩

/-- **A ground term is fixed by every substitution.** -/
theorem subst_of_ground {t : Term σ} (h : Ground t) (θ : Nat → Term σ) : t.subst θ = t := by
  rw [subst_congr (θ' := fun x => .var x) (fun x hx => absurd hx (h x))]
  exact Term.subst_var t

/-- **A substitution that moves no variable of `t` fixes `t`.** -/
theorem subst_eq_self {t : Term σ} {θ : Nat → Term σ} (h : ∀ x, HasVar x t → θ x = .var x) :
    t.subst θ = t := by
  rw [subst_congr (θ' := fun x => .var x) h]
  exact Term.subst_var t

end Substitution

/-! ## Bijections

Core Lean has no `Equiv`; this is the plain structure the statements use. -/

/-- **A bijection** between `α` and `β`, given by two inverse maps. -/
structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

namespace Bijection

variable {α β γ : Type}

/-- Bijections compose. -/
def trans (e : Bijection α β) (f : Bijection β γ) : Bijection α γ where
  toFun a := f.toFun (e.toFun a)
  invFun c := e.invFun (f.invFun c)
  left_inv a := by rw [f.left_inv, e.left_inv]
  right_inv c := by rw [e.right_inv, f.right_inv]

theorem toFun_injective (e : Bijection α β) {a a' : α} (h : e.toFun a = e.toFun a') : a = a' := by
  rw [← e.left_inv a, ← e.left_inv a', h]

end Bijection

/-! ## Lemma U(b): the lifts through a tuple of terms -/

section Tuples

variable {K : Type}

/-- **(U2) Composition is substitution**: `p ∘ u` substitutes `u` in every component of `p`. -/
def comp (p : K → Term σ) (u : Nat → Term σ) : K → Term σ :=
  fun k => (p k).subst u

/-- **The variables used by `p`**: those that occur in some component. -/
def Used (p : K → Term σ) (y : Nat) : Prop :=
  ∃ k, HasVar y (p k)

/-- **(U1) Componentwise typing**: the value of each variable `y` lies in `A y`, chosen
independently of the values of the other variables. -/
def Typed (A : Nat → Term σ → Prop) (u : Nat → Term σ) : Prop :=
  ∀ y, A y (u y)

/-- **The lifts of `s` through `p`** (the sections of the record): the typed substitutions `u`
(U1) with `p ∘ u = s` (U2), an equality of tuples of free terms (U3). Each lift is one
substitution, and `p` one tuple (U4). -/
def Lifts (A : Nat → Term σ → Prop) (p s : K → Term σ) : Type :=
  {u : Nat → Term σ // Typed A u ∧ comp p u = s}

/-- **`s` has a lift through `p`.** -/
def Solvable (A : Nat → Term σ → Prop) (p s : K → Term σ) : Prop :=
  ∃ u, Typed A u ∧ comp p u = s

/-- **The assignments of the unused variables**: a typed value for each variable that occurs in
no component of `p`. -/
def UnusedAssignment (A : Nat → Term σ → Prop) (p : K → Term σ) : Type :=
  (y : {y : Nat // ¬ Used p y}) → {v : Term σ // A y.1 v}

theorem UnusedAssignment.ext {A : Nat → Term σ → Prop} {p : K → Term σ}
    {v v' : UnusedAssignment A p} (h : ∀ y, (v y).1 = (v' y).1) : v = v' :=
  funext fun y => Subtype.ext (h y)

/-- **Lemma U(b), first half**: two lifts agree on every variable used by `p`. -/
theorem agree_of_lifts {p s : K → Term σ} {u u' : Nat → Term σ} (hu : comp p u = s)
    (hu' : comp p u' = s) {y : Nat} (hy : Used p y) : u y = u' y := by
  obtain ⟨k, hk⟩ := hy
  exact eq_of_subst_eq hk (congrFun (hu.trans hu'.symm) k)

/-- **Lemma U(b), second half**: changing a lift on variables that `p` does not use gives a lift. -/
theorem comp_eq_of_agree {p s : K → Term σ} {u u' : Nat → Term σ} (hu : comp p u = s)
    (h : ∀ y, Used p y → u y = u' y) : comp p u' = s := by
  rw [← hu]
  funext k
  exact (subst_congr fun x hx => h x ⟨k, hx⟩).symm

/-- **The two halves together**: given one lift `u`, the lifts are the substitutions that agree
with `u` on the used variables. -/
theorem comp_eq_iff_agree {p s : K → Term σ} {u u' : Nat → Term σ} (hu : comp p u = s) :
    comp p u' = s ↔ ∀ y, Used p y → u y = u' y :=
  ⟨fun hu' _ hy => agree_of_lifts hu hu' hy, comp_eq_of_agree hu⟩

/-- **The restriction of a lift to the unused variables.** -/
def restrict {A : Nat → Term σ → Prop} {p s : K → Term σ} (u : Lifts A p s) :
    UnusedAssignment A p :=
  fun y => ⟨u.1 y.1, u.2.1 y.1⟩

open Classical in
/-- **Lemma U(b), the bijection**: restriction to the unused variables is a bijection
`Lifts A p s ≅ PLift (Solvable A p s) × UnusedAssignment A p`. The first factor has one element
when `s` has a lift and none otherwise. The inverse fixes a lift `u₀` and replaces its values at
the unused variables. -/
noncomputable def liftsBijection (A : Nat → Term σ → Prop) (p s : K → Term σ) :
    Bijection (Lifts A p s) (PLift (Solvable A p s) × UnusedAssignment A p) where
  toFun u := (⟨⟨u.1, u.2⟩⟩, restrict u)
  invFun b :=
    let u₀ := Classical.choose b.1.down
    let h₀ := Classical.choose_spec b.1.down
    ⟨fun y => if hy : Used p y then u₀ y else (b.2 ⟨y, hy⟩).1,
      fun y => by
        by_cases hy : Used p y
        · simp only [dite_eq_left hy]; exact h₀.1 y
        · simp only [dite_eq_right hy]; exact (b.2 ⟨y, hy⟩).2,
      comp_eq_of_agree h₀.2 fun y hy => by rw [dite_eq_left hy]⟩
  left_inv u := by
    apply Subtype.ext
    funext y
    by_cases hy : Used p y
    · simp only [dite_eq_left hy]
      exact agree_of_lifts (Classical.choose_spec (⟨u.1, u.2⟩ : Solvable A p s)).2 u.2.2 hy
    · simp only [dite_eq_right hy]
      rfl
  right_inv b := by
    obtain ⟨⟨h⟩, v⟩ := b
    refine Prod.ext rfl (UnusedAssignment.ext fun y => ?_)
    change (if hy : Used p y.1 then _ else (v ⟨y.1, hy⟩).1) = (v y).1
    rw [dite_eq_right y.2]

/-- **Lemma U(b)**: the lifts of `s` through `p` are none, or in bijection with the assignments of
the variables that `p` does not use, by restriction. -/
theorem lemmaU (A : Nat → Term σ → Prop) (p s : K → Term σ) :
    Nonempty (Bijection (Lifts A p s) (PLift (Solvable A p s) × UnusedAssignment A p)) ∧
      ((liftsBijection A p s).toFun = fun u => (⟨⟨u.1, u.2⟩⟩, restrict u)) :=
  ⟨⟨liftsBijection A p s⟩, rfl⟩

/-! ## Lemma U(c): naturality under precomposition -/

/-- **Precomposition** of `u` with a substitution `τ` of the stage's variables. -/
def precomp (u τ : Nat → Term σ) : Nat → Term σ :=
  fun y => (u y).subst τ

/-- **Composition is associative**: `p ∘ (u ∘ τ) = (p ∘ u) ∘ τ`. -/
theorem comp_precomp (p : K → Term σ) (u τ : Nat → Term σ) :
    comp p (precomp u τ) = comp (comp p u) τ := by
  funext k
  exact (subst_subst τ u (p k)).symm

variable {A A' : Nat → Term σ → Prop} {τ : Nat → Term σ}

/-- **Lifts are natural**: if `τ` carries the typing `A` into `A'`, precomposition with `τ`
carries the lifts of `s` to the lifts of `s ∘ τ`. -/
def Lifts.precomp (hτ : ∀ y v, A y v → A' y (v.subst τ)) {p s : K → Term σ} (u : Lifts A p s) :
    Lifts A' p (comp s τ) :=
  ⟨FreeTermLifts.precomp u.1 τ, fun y => hτ y _ (u.2.1 y), by rw [comp_precomp, u.2.2]⟩

/-- Precomposition of the assignments of the unused variables. -/
def UnusedAssignment.precomp (hτ : ∀ y v, A y v → A' y (v.subst τ)) {p : K → Term σ}
    (v : UnusedAssignment A p) : UnusedAssignment A' p :=
  fun y => ⟨(v y).1.subst τ, hτ y.1 _ (v y).2⟩

/-- **Lemma U(c)**: restriction commutes with precomposition, so the bijection of Lemma U(b) is
natural in the stage. -/
theorem restrict_precomp (hτ : ∀ y v, A y v → A' y (v.subst τ)) {p s : K → Term σ}
    (u : Lifts A p s) : restrict (u.precomp hτ) = (restrict u).precomp hτ :=
  rfl

/-- **Solvability is stable under precomposition.** -/
theorem Solvable.precomp (hτ : ∀ y v, A y v → A' y (v.subst τ)) {p s : K → Term σ}
    (h : Solvable A p s) : Solvable A' p (comp s τ) :=
  let ⟨u, hu⟩ := h
  let w := Lifts.precomp hτ ⟨u, hu⟩
  ⟨w.1, w.2⟩

end Tuples

/-! ## Lemma U for hom-sets presented by term tuples -/

section Presentation

/-- **A cospan `E → Γ ← Δ` presented by free term tuples**, with Lemma U's hypotheses as fields.
- (U4) One tuple per arrow: `tupleEΓ` gives each arrow `E → Γ` one tuple of terms in `E`'s
  variables; `tupleΔE` gives each arrow `Δ → E` one substitution of `E`'s variables; `tupleΔΓ`
  gives each arrow `Δ → Γ` one tuple.
- (U1) Componentwise typing (`U1`): the substitutions of the arrows `Δ → E` are exactly the box
  `∀ y, sort y (θ y)`.
- (U2) Composition is substitution (`U2`).
- (U3) Free terms with syntactic equality: the tuples are of `Term σ`, and arrows with equal tuples
  are equal (`U3_source`, `U3_target`). -/
structure TuplePresentation (σ : Signature) (K HomΔE HomEΓ HomΔΓ : Type) where
  comp : HomEΓ → HomΔE → HomΔΓ
  tupleEΓ : HomEΓ → K → Term σ
  tupleΔE : HomΔE → Nat → Term σ
  tupleΔΓ : HomΔΓ → K → Term σ
  sort : Nat → Term σ → Prop
  U1 : ∀ θ : Nat → Term σ, (∀ y, sort y (θ y)) ↔ ∃ u, tupleΔE u = θ
  U2 : ∀ p u, tupleΔΓ (comp p u) = FreeTermLifts.comp (tupleEΓ p) (tupleΔE u)
  U3_source : ∀ u u', tupleΔE u = tupleΔE u' → u = u'
  U3_target : ∀ s s', tupleΔΓ s = tupleΔΓ s' → s = s'

namespace TuplePresentation

variable {K HomΔE HomEΓ HomΔΓ : Type} (P : TuplePresentation σ K HomΔE HomEΓ HomΔΓ)

/-- **The arrows `Δ → E` over `s`, as the lifts of their tuples.** -/
noncomputable def liftsOfArrows (p : HomEΓ) (s : HomΔΓ) :
    Bijection {u : HomΔE // P.comp p u = s} (Lifts P.sort (P.tupleEΓ p) (P.tupleΔΓ s)) where
  toFun u := ⟨P.tupleΔE u.1, (P.U1 _).mpr ⟨u.1, rfl⟩, by rw [← P.U2, u.2]⟩
  invFun θ :=
    ⟨Classical.choose ((P.U1 θ.1).mp θ.2.1),
      P.U3_target _ _ (by rw [P.U2, Classical.choose_spec ((P.U1 θ.1).mp θ.2.1), θ.2.2])⟩
  left_inv u :=
    Subtype.ext (P.U3_source _ _ (Classical.choose_spec ((P.U1 (P.tupleΔE u.1)).mp
      ((P.U1 _).mpr ⟨u.1, rfl⟩))))
  right_inv θ := Subtype.ext (Classical.choose_spec ((P.U1 θ.1).mp θ.2.1))

/-- **Arrows over `s` exist exactly when the tuple of `s` has a lift.** -/
theorem exists_iff_solvable (p : HomEΓ) (s : HomΔΓ) :
    (∃ u, P.comp p u = s) ↔ Solvable P.sort (P.tupleEΓ p) (P.tupleΔΓ s) :=
  ⟨fun ⟨u, hu⟩ => let θ := (P.liftsOfArrows p s).toFun ⟨u, hu⟩; ⟨θ.1, θ.2⟩,
    fun ⟨θ, hθ⟩ => let u := (P.liftsOfArrows p s).invFun ⟨θ, hθ⟩; ⟨u.1, u.2⟩⟩

/-- **Lemma U, abstract form**: under (U1)–(U4), the arrows `u : Δ → E` with `p ∘ u = s` are none,
or in bijection with the typed assignments of the variables that `p`'s tuple does not use. -/
theorem lemmaU (p : HomEΓ) (s : HomΔΓ) :
    Nonempty (Bijection {u : HomΔE // P.comp p u = s}
      (PLift (∃ u, P.comp p u = s) × UnusedAssignment P.sort (P.tupleEΓ p))) :=
  ⟨((P.liftsOfArrows p s).trans (liftsBijection P.sort (P.tupleEΓ p) (P.tupleΔΓ s))).trans
    { toFun := fun b => (⟨(P.exists_iff_solvable p s).mpr b.1.down⟩, b.2)
      invFun := fun b => (⟨(P.exists_iff_solvable p s).mp b.1.down⟩, b.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩

end TuplePresentation

/-- **The free term tuples present themselves**: the hom-sets of typed substitutions and of tuples,
with substitution as composition, satisfy (U1)–(U4). So `lemmaU` is `TuplePresentation.lemmaU`
for this presentation. -/
def termTuples (A : Nat → Term σ → Prop) (K : Type) :
    TuplePresentation σ K {u : Nat → Term σ // Typed A u} (K → Term σ) (K → Term σ) where
  comp p u := comp p u.1
  tupleEΓ p := p
  tupleΔE u := u.1
  tupleΔΓ s := s
  sort := A
  U1 θ := ⟨fun h => ⟨⟨θ, h⟩, rfl⟩, fun ⟨u, hu⟩ => hu ▸ u.2⟩
  U2 _ _ := rfl
  U3_source _ _ h := Subtype.ext h
  U3_target _ _ h := h

end Presentation

end TranscendentalSyntax.SourceStellar.FreeTermLifts
