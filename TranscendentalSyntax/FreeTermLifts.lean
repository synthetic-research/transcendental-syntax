import TranscendentalSyntax.Indexing
import TranscendentalSyntax.RayDuality
import TranscendentalSyntax.TermVariables

/-!
# Lemma U: the lifts of free terms

**Lemma U** (#58, issuecomment-7225925637, §3). In a category whose arrows `E → Γ` are tuples
`(t_k)` of terms over a free signature, in `E`'s variables, with composition by substitution and
syntactic equality, the sections `{u : p ∘ u = s}` of `p = (t_k)` over `s` are either none, or in
natural bijection with the choices of terms for the variables that occur in no `t_k`.

**The headlines**, in the namespace `TranscendentalSyntax.SourceStellar.FreeTermLifts`, for any
signature `σ` (an implicit argument):
- `lifts_bijection A p s`, Lemma U(b): for an index type `K` (implicit), a typing
  `A : Nat → Term σ → Prop` of the variables and two tuples `p s : K → Term σ`, with no
  hypothesis, `Nonempty (IndexBijection (Lifts A p s) (PLift (Solvable A p s) ×
  UnusedAssignment A p))`, and the bijection given, `liftsBijection A p s`, sends a lift `u` to
  `(⟨⟨u.1, u.2⟩⟩, restrict u)`: the proof that `s` has a lift, and `u` restricted to the variables
  that `p` does not use.
- `TuplePresentation.sections_bijection P p s`, its abstract form: for types
  `K HomΔE HomEΓ HomΔΓ : Type` (implicit), a presentation
  `P : TuplePresentation σ K HomΔE HomEΓ HomΔΓ` of the three hom-sets by free term tuples, whose
  fields are Lemma U's hypotheses (below), and arrows `p : HomEΓ` and `s : HomΔΓ`,
  `Nonempty (IndexBijection {u : HomΔE // P.comp p u = s} (PLift (∃ u, P.comp p u = s) ×
  UnusedAssignment P.sort (P.tupleEΓ p)))`.

`PLift (Solvable A p s)` has one element when `s` has a lift and none otherwise. So the lifts are
none, or in bijection with `UnusedAssignment A p`: a value `v` with `A y v` for each variable `y`
that occurs in no component of `p`.

**Lemma U's four hypotheses**, and where each is in the statements (review 29, #58
issuecomment-7226312781, §3(1)).
- (U1) *Componentwise typing.* Every tuple of well-sorted terms is an arrow, each component chosen
  independently. Here the typing is `A : Nat → Term σ → Prop`, the terms allowed for each
  variable, and the allowed substitutions are the box `Typed A u : ∀ y, A y (u y)`. The way out is
  dependent typing, where the allowed values of one variable depend on the values of others.
- (U2) *Composition is substitution.* Here `comp p u k = Term.subst u (p k)`. The way out is a
  composition that is not substitution.
- (U3) *Free terms, with syntactic equality.* Here the terms are the inductive type `Term σ`, the
  free term algebra of `σ`, compared with Lean's `=`. The way out is equations between terms.
- (U4) *One tuple per arrow*, one rule per input. Here an arrow `E → Γ` is one tuple `K → Term σ`
  and a lift is one substitution `Nat → Term σ`. The way out is case analysis, several rules for
  one input.
- In the abstract form, each hypothesis is a field of `TuplePresentation`: (U1) is `U1`, the
  substitutions of the arrows `Δ → E` are exactly the box of `sort`; (U2) is `U2`; (U3) is
  `U3_source` and `U3_target`, arrows with equal tuples are equal, with the codomain `Term σ`; and
  (U4) is the tuple maps `tupleEΓ`, `tupleΔE` and `tupleΔΓ` themselves.

**What else is proved**, in the record's three parts.
- (a) Positions (`subtermAt_subst`, `subterm_subst_of_hasVar`): if `x` occurs in `t` at the
  position `π`, then `Term.subst θ t` carries `θ x` at `π`. So `Term.subst θ t = Term.subst θ' t`
  gives `θ x = θ' x` (`eq_of_subst_eq`). With the converse, `Term.subst_congr_hasVar`
  (`TermVariables`), this is `subst_eq_subst_iff`. Also: occurrence is being a subterm
  (`hasVar_iff_subterm`), the variables of `Term.subst θ t` (`hasVar_subst`), and a substitution
  that moves no variable of `t` fixes `t` (`subst_eq_self`).
- (b) The lift decomposition, for a tuple `p : K → Term σ`: two lifts of `s` agree on every
  variable that `p` uses (`agree_of_lifts`); a substitution that agrees with a lift on those
  variables is again a solution of `p ∘ u = s` (`comp_eq_of_agree`); together,
  `comp_eq_iff_agree`. The bijection `liftsBijection` restricts a lift to the unused variables;
  its inverse fixes one lift and replaces its values at the unused variables.
- (c) Naturality (`Lifts.precomp`, `restrict_precomp`, `Solvable.precomp`): precomposition with a
  substitution `τ` of the stage's variables, under which the typing `A` goes into `A'`, carries the
  lifts of `s` to the lifts of `s ∘ τ` and commutes with the restriction.
- The free term tuples present themselves (`termTuples`): the typed substitutions and the tuples,
  with substitution as composition, satisfy (U1)–(U4).

**The hypotheses, exactly.** Every statement is for any signature `σ`, any index type `K : Type`
where one occurs, any typings `A A' : Nat → Term σ → Prop`, and any terms, tuples and
substitutions. Beyond these, the theorems assume exactly the following:
- `eq_of_subst_eq`: `hx : Term.HasVar x t` and `h : t.subst θ = t.subst θ'`;
- `subst_eq_self`: `h : ∀ x, Term.HasVar x t → θ x = .var x`;
- `subtermAt_subst`: `h : subtermAt t π = some s`; `subterm_subst`: `h : Subterm s t`; and
  `subterm_subst_of_hasVar`: `h : Term.HasVar x t`;
- `agree_of_lifts`: `hu : comp p u = s`, `hu' : comp p u' = s` and `hy : Used p y`;
- `comp_eq_of_agree`: `hu : comp p u = s` and `h : ∀ y, Used p y → u y = u' y`;
- `comp_eq_iff_agree`: `hu : comp p u = s`;
- `UnusedAssignment.ext`: `h : ∀ y, (v y).1 = (v' y).1`;
- `restrict_precomp` and `Solvable.precomp`, with the definitions `Lifts.precomp` and
  `UnusedAssignment.precomp`: `hτ : ∀ y v, A y v → A' y (v.subst τ)`, and for `Solvable.precomp`
  also `h : Solvable A p s`;
- `TuplePresentation.sections_bijection` and `TuplePresentation.exists_iff_solvable`, with the
  definition `TuplePresentation.liftsOfArrows`: the presentation `P`, whose fields are (U1)–(U3);
- `lifts_bijection`, `subst_eq_subst_iff`, `hasVar_iff_subterm`, `hasVar_subst`, `comp_precomp`,
  `Subterm.refl`, `subtermAt_nil`, `subtermAt_var_cons` and `subtermAt_app_cons`: nothing.

**Variables, and the padding of unused slots.** Substitutions act on all variables `Nat`. For a
tuple in `E`'s variables `y₁ … y_m` only, with values in the terms over a stage `Δ`, take `A y` to
be the terms over `Δ` of `y`'s sort for each `y_j`, and `A y := (· = .var y)` for every other `y`:
those variables are unused, and their factors in `UnusedAssignment` are singletons.
- **This padding is pointwise.** It is correct for the bijection at one stage, but it is not
  automatically compatible with an arbitrary substitution of the stage. For example, let `E` use
  the variable 0 only, let `Δ` use the variable 1, and let `τ` send 1 to `.var 2`. The slot
  `y = 1` lies outside `E`, so it is padded with `.var 1`. If `A'` pads it the same way, then `hτ`
  fails at `y = 1`: `(.var 1).subst τ` is `.var 2`, which `A' 1` excludes.
- **Naturality for finite contexts** therefore needs a compatible padding, for example a reserved
  dummy variable that every reindexing fixes, or an explicit transport or normalisation of the
  inactive slots. Neither is formalised here. The naturality results (`Lifts.precomp`,
  `UnusedAssignment.precomp`, `restrict_precomp` and `Solvable.precomp`) are conditional on `hτ`,
  as they should be.

**Source contract.** The library's terms: ES2022's rays (Defs 2.1–2.6, colours as heads), as
`Syntax` defines them, for any signature `σ` and any index type `K`, with `Syntax`'s `Term.subst`
and syntactic equality. This is general mathematics about free terms. It formalises no source
result, and nothing here concerns stars, constellations, execution or the localised stellar model.
No `hMGU`.

**What is not claimed.**
- Anything under equations between terms (the way out of (U3)), case analysis (of (U4)),
  dependent typing (of (U1)), or a composition other than substitution (of (U2)).
- That the lifts are unique, or few. The factor `UnusedAssignment A p` can have many elements:
  Lemma U excludes *varying* proof relevance only, not proof relevance (review 29's correction,
  #58 issuecomment-7226312781, §1). Over every `s` with a lift, the lifts are in bijection with one
  set, which depends on `A` and `p` but not on `s`.
- That this set is independent of the stage. At a fixed stage, `UnusedAssignment A p` does not
  depend on `s`; it can depend on the stage, which the typing `A` encodes. This matters for any
  later claim about categories with families.
- Naturality of the abstract form. A `TuplePresentation` presents three hom-sets at one stage, and
  supplies no maps between stages, so `TuplePresentation.sections_bijection` is pointwise: a
  bijection at that stage. The naturality square is proved only for the concrete lifts, along a
  substitution `τ` that satisfies `hτ` (`restrict_precomp`).
- The record's corollary, that in such a category every family with comprehension is a
  proposition times a constant type: it is a hand argument, not stated here.
- That R00's term category Fam_×(M) is an instance. Encoded by their term tuples, its arrows satisfy
  (U2) but not (U3), since a ground component of an arrow remembers the component it comes from,
  which its tuple forgets (agent L4's `encode_not_injective`, #58 issuecomment-7227228119). Its
  analogue of Lemma U, F3.8, is proved directly, with `eq_of_subst_eq` as its step on the used
  components. It comes with that category, in a later PR of the package, in `Experiments`.
- Sorted variables beyond the box typing, and input patterns (the record's sketch of one pattern
  per input).

**The public surface** (review 33). All 38 declarations are public, in this module's own
namespace, as the promotion's rename map files them; none is private.
- The two headlines, `lifts_bijection` and `TuplePresentation.sections_bijection`.
- The definitions they are stated with: `comp`, `Used`, `Typed`, `Lifts`, `Solvable`,
  `UnusedAssignment`, `restrict`, `liftsBijection`, and the structure `TuplePresentation`, with its
  `liftsOfArrows`.
- Part (a): `subtermAt`, `subtermAt_nil`, `subtermAt_var_cons`, `subtermAt_app_cons`, `Subterm`,
  `Subterm.refl`, `hasVar_iff_subterm`, `subtermAt_subst`, `subterm_subst`,
  `subterm_subst_of_hasVar`, `eq_of_subst_eq`, `subst_eq_subst_iff`, `hasVar_subst` and
  `subst_eq_self`.
- Part (b): `UnusedAssignment.ext`, `agree_of_lifts`, `comp_eq_of_agree` and `comp_eq_iff_agree`.
- Part (c): `precomp`, `comp_precomp`, `Lifts.precomp`, `UnusedAssignment.precomp`,
  `restrict_precomp` and `Solvable.precomp`.
- The abstract form's: `TuplePresentation.exists_iff_solvable` and `termTuples`.

Three properties of syntax come with this module and live in `TermVariables`, in the namespace
`TranscendentalSyntax.SourceStellar`: `Term.ground_iff_forall_not_hasVar` (new),
`Term.subst_of_ground` and `Term.ground_subst`.

**The records** (#58). Lemma U was stated in the synthesis of B3 (issuecomment-7225925637, §3,
corrected in place). Review 29 (issuecomment-7226312781) records an independent check of it, sets
its four hypotheses and asks for it in Lean, as a reusable theorem about free term substitutions.
Agent L4 proved it, on `research/c3-free-term-lifts` at 34de672 (issuecomment-7227228119). Review
32 (issuecomment-7235747978) decided to promote it; agent PP's package (issuecomment-7236523004),
review 33 (issuecomment-7236752909) and PP's addendum (issuecomment-7237456343) set its names, its
contract and its public surface.

**Its place.** Public theory (role P) in the main library, a root entry: general mathematics on
free terms, which R00's term category and its F3.8 will use, in a later PR. Its imports are the
owners of the library declarations it uses: `TermVariables`, for `Term.HasVar` and
`Term.subst_congr_hasVar`; `RayDuality`, for `SourceDualDescent.subst_subst`, the composition of
substitutions; and `Indexing`, for `IndexBijection`. `Syntax` comes with the first two, so the
import closure is these four modules. No `hMGU`.

**Changes from the research proofs.** The source is the probe `Probe/FreeTermLifts.lean` of branch
`research/c3-r00-products` at 408998d (blob a9f8e10, as on `research/c3-free-term-lifts` at
34de672). Of its 46 declarations, 38 are here, one moved to `TermVariables`, and seven, copies of
library declarations, are dropped. The statements are unchanged under the renaming below, and the
proofs are unchanged but for the same renaming, with `Term.subst_congr_hasVar`'s two substitutions
given explicitly.
- **Names.** `lemmaU` is `lifts_bijection`, and `TuplePresentation.lemmaU` is
  `TuplePresentation.sections_bijection`. The namespace is the probe's.
- **Copies dropped for the library's declarations.** The probe restated seven library declarations,
  because it imported only `Syntax`:
  - `HasVar` and `Ground`, for `Term.HasVar` and `Term.Ground` (`TermVariables`). `HasVar x t`
    reads `Term.HasVar x t`, with the same argument order;
  - `subst_congr`, for `Term.subst_congr_hasVar` (`TermVariables`), whose two substitutions are
    explicit;
  - `subst_subst`, for `SourceDualDescent.subst_subst` (`RayDuality`), with the same arguments;
  - `Bijection` and `Bijection.trans`, for `IndexBijection` and `IndexBijection.trans`
    (`Indexing`). The fields `toFun`, `invFun`, `left_inv` and `right_inv` read `forward`,
    `backward`, `leftInv` and `rightInv`, in the same order;
  - `Bijection.toFun_injective`, which nothing used, a copy of `IndexBijection.forward_injective`.
- **One declaration moved.** The probe's `subst_of_ground` is `Term.subst_of_ground`, in
  `TermVariables`, stated with `Term.Ground` for the probe's `Ground t := ∀ x, ¬ HasVar x t`. In
  its proof, `h x` becomes `Term.ground_iff_forall_not_hasVar.mp h x`.
- **Docstrings.** The header is new. `subst_eq_subst_iff`'s docstring names its right-to-left half,
  and `termTuples`' says how the abstract form applies to it, with the new names. After the review
  of #452, `restrict_precomp`'s docstring states its condition `hτ`, and
  `TuplePresentation.sections_bijection`'s that it is pointwise.
-/

namespace TranscendentalSyntax.SourceStellar.FreeTermLifts

variable {σ : Signature}

/-! ## Variables and positions -/

section Positions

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
theorem hasVar_iff_subterm {x : Nat} {t : Term σ} :
    Term.HasVar x t ↔ Subterm (.var x) t := by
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
theorem subterm_subst_of_hasVar (θ : Nat → Term σ) {x : Nat} {t : Term σ}
    (h : Term.HasVar x t) : Subterm (θ x) (t.subst θ) :=
  subterm_subst θ (hasVar_iff_subterm.mp h)

end Positions

/-! ## Lemma U(a): substitution at the variables of a term -/

section Substitution

/-- **Lemma U(a).** If `x` occurs in `t`, then `t.subst θ = t.subst θ'` gives `θ x = θ' x`: at a
position `π` of `x` in `t`, both sides carry `θ x` and `θ' x` (`subtermAt_subst`). -/
theorem eq_of_subst_eq {x : Nat} {t : Term σ} {θ θ' : Nat → Term σ} (hx : Term.HasVar x t)
    (h : t.subst θ = t.subst θ') : θ x = θ' x := by
  obtain ⟨π, hπ⟩ := hasVar_iff_subterm.mp hx
  have h1 := subtermAt_subst θ hπ
  have h2 := subtermAt_subst θ' hπ
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- **Lemma U(a), as an equivalence**: `t.subst θ = t.subst θ'` exactly when `θ` and `θ'` agree on
the variables of `t`. The right-to-left half is `Term.subst_congr_hasVar` (`TermVariables`). -/
theorem subst_eq_subst_iff {t : Term σ} {θ θ' : Nat → Term σ} :
    t.subst θ = t.subst θ' ↔ ∀ x, Term.HasVar x t → θ x = θ' x :=
  ⟨fun h _ hx => eq_of_subst_eq hx h, Term.subst_congr_hasVar θ θ'⟩

/-- **The variables of a substituted term**: those of the values at the variables of `t`. -/
theorem hasVar_subst {θ : Nat → Term σ} {y : Nat} {t : Term σ} :
    Term.HasVar y (t.subst θ) ↔ ∃ x, Term.HasVar x t ∧ Term.HasVar y (θ x) := by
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

/-- **A substitution that moves no variable of `t` fixes `t`.** -/
theorem subst_eq_self {t : Term σ} {θ : Nat → Term σ}
    (h : ∀ x, Term.HasVar x t → θ x = .var x) : t.subst θ = t := by
  rw [Term.subst_congr_hasVar θ (fun x => .var x) h]
  exact Term.subst_var t

end Substitution

/-! ## Lemma U(b): the lifts through a tuple of terms -/

section Tuples

variable {K : Type}

/-- **(U2) Composition is substitution**: `p ∘ u` substitutes `u` in every component of `p`. -/
def comp (p : K → Term σ) (u : Nat → Term σ) : K → Term σ :=
  fun k => (p k).subst u

/-- **The variables used by `p`**: those that occur in some component. -/
def Used (p : K → Term σ) (y : Nat) : Prop :=
  ∃ k, Term.HasVar y (p k)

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
  exact (Term.subst_congr_hasVar u u' fun x hx => h x ⟨k, hx⟩).symm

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
    IndexBijection (Lifts A p s) (PLift (Solvable A p s) × UnusedAssignment A p) where
  forward u := (⟨⟨u.1, u.2⟩⟩, restrict u)
  backward b :=
    let u₀ := Classical.choose b.1.down
    let h₀ := Classical.choose_spec b.1.down
    ⟨fun y => if hy : Used p y then u₀ y else (b.2 ⟨y, hy⟩).1,
      fun y => by
        by_cases hy : Used p y
        · simp only [dite_eq_left hy]; exact h₀.1 y
        · simp only [dite_eq_right hy]; exact (b.2 ⟨y, hy⟩).2,
      comp_eq_of_agree h₀.2 fun y hy => by rw [dite_eq_left hy]⟩
  leftInv u := by
    apply Subtype.ext
    funext y
    by_cases hy : Used p y
    · simp only [dite_eq_left hy]
      exact agree_of_lifts (Classical.choose_spec (⟨u.1, u.2⟩ : Solvable A p s)).2 u.2.2 hy
    · simp only [dite_eq_right hy]
      rfl
  rightInv b := by
    obtain ⟨⟨h⟩, v⟩ := b
    refine Prod.ext rfl (UnusedAssignment.ext fun y => ?_)
    change (if hy : Used p y.1 then _ else (v ⟨y.1, hy⟩).1) = (v y).1
    rw [dite_eq_right y.2]

/-- **Lemma U(b)**: the lifts of `s` through `p` are none, or in bijection with the assignments of
the variables that `p` does not use, by restriction. -/
theorem lifts_bijection (A : Nat → Term σ → Prop) (p s : K → Term σ) :
    Nonempty (IndexBijection (Lifts A p s) (PLift (Solvable A p s) × UnusedAssignment A p)) ∧
      ((liftsBijection A p s).forward = fun u => (⟨⟨u.1, u.2⟩⟩, restrict u)) :=
  ⟨⟨liftsBijection A p s⟩, rfl⟩

/-! ## Lemma U(c): naturality under precomposition -/

/-- **Precomposition** of `u` with a substitution `τ` of the stage's variables. -/
def precomp (u τ : Nat → Term σ) : Nat → Term σ :=
  fun y => (u y).subst τ

/-- **Composition is associative**: `p ∘ (u ∘ τ) = (p ∘ u) ∘ τ`. -/
theorem comp_precomp (p : K → Term σ) (u τ : Nat → Term σ) :
    comp p (precomp u τ) = comp (comp p u) τ := by
  funext k
  exact (SourceDualDescent.subst_subst τ u (p k)).symm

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
natural in the stage, along every `τ` that satisfies `hτ`. The module header's section on
variables shows a padding of the unused slots for which `hτ` fails. -/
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
    IndexBijection {u : HomΔE // P.comp p u = s} (Lifts P.sort (P.tupleEΓ p) (P.tupleΔΓ s)) where
  forward u := ⟨P.tupleΔE u.1, (P.U1 _).mpr ⟨u.1, rfl⟩, by rw [← P.U2, u.2]⟩
  backward θ :=
    ⟨Classical.choose ((P.U1 θ.1).mp θ.2.1),
      P.U3_target _ _ (by rw [P.U2, Classical.choose_spec ((P.U1 θ.1).mp θ.2.1), θ.2.2])⟩
  leftInv u :=
    Subtype.ext (P.U3_source _ _ (Classical.choose_spec ((P.U1 (P.tupleΔE u.1)).mp
      ((P.U1 _).mpr ⟨u.1, rfl⟩))))
  rightInv θ := Subtype.ext (Classical.choose_spec ((P.U1 θ.1).mp θ.2.1))

/-- **Arrows over `s` exist exactly when the tuple of `s` has a lift.** -/
theorem exists_iff_solvable (p : HomEΓ) (s : HomΔΓ) :
    (∃ u, P.comp p u = s) ↔ Solvable P.sort (P.tupleEΓ p) (P.tupleΔΓ s) :=
  ⟨fun ⟨u, hu⟩ => let θ := (P.liftsOfArrows p s).forward ⟨u, hu⟩; ⟨θ.1, θ.2⟩,
    fun ⟨θ, hθ⟩ => let u := (P.liftsOfArrows p s).backward ⟨θ, hθ⟩; ⟨u.1, u.2⟩⟩

/-- **Lemma U, abstract form**: under (U1)–(U4), the arrows `u : Δ → E` with `p ∘ u = s` are none,
or in bijection with the typed assignments of the variables that `p`'s tuple does not use. The
bijection is pointwise, at the presentation's one stage `Δ`: a `TuplePresentation` supplies no
maps between stages, and no naturality is stated for it (compare `restrict_precomp`). -/
theorem sections_bijection (p : HomEΓ) (s : HomΔΓ) :
    Nonempty (IndexBijection {u : HomΔE // P.comp p u = s}
      (PLift (∃ u, P.comp p u = s) × UnusedAssignment P.sort (P.tupleEΓ p))) :=
  ⟨((P.liftsOfArrows p s).trans (liftsBijection P.sort (P.tupleEΓ p) (P.tupleΔΓ s))).trans
    { forward := fun b => (⟨(P.exists_iff_solvable p s).mpr b.1.down⟩, b.2)
      backward := fun b => (⟨(P.exists_iff_solvable p s).mp b.1.down⟩, b.2)
      leftInv := fun _ => rfl
      rightInv := fun _ => rfl }⟩

end TuplePresentation

/-- **The free term tuples present themselves**: the hom-sets of typed substitutions and of tuples,
with substitution as composition, satisfy (U1)–(U4). So `TuplePresentation.sections_bijection`
applies to this presentation, and there states the first half of `lifts_bijection`, with the
typed substitutions over `s` in place of `Lifts A p s`. -/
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
