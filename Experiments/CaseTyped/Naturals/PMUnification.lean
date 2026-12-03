import Experiments.CaseTyped.Naturals.PM
import TranscendentalSyntax.FreeTermLifts

/-!
# R_c⁺: the principal unifier of a term and a linear pattern, and the composite of two presentations

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the direct closure of PM under composition, of
P3's fifth proof wave (the review of #531, 6165264900, item 6: "give identity and relational
composition with closure (under HMGU via actual cuts, or separately via finite pattern
composition) … Prefer proving direct PM closure separately if feasible so the comparison does not
define PM by transport from NatHom"), before it is read at N: two lists of cells with linear,
pairwise non-unifiable guards are composed into one, with no `HMGU`, no execution and no choice.
Nothing here is special to N: every statement is over any sort signature.

**What it proves.**
- *The principal unifier of a typed term and a linear typed pattern* (`pmUnified_of_linear`):
  under one sort context `Δ`, for `u ∈ T_s` linear and `t ∈ T_s` sharing no variable with `u`,
  either no substitution unifies `t` and `u`, or some `θ` does that is *principal*
  (`PMPrincipal`): it sends each sorted variable into the terms of its sort under `Δ`; every
  unifier `σ` factors through it as `σ = σ ∘ θ`; it moves only variables of `t` and `u`, into
  terms over them. By recursion on the typing of `u`: a variable on either side is bound to the
  other side (`pmUnified_var_left`, `pmUnified_var_right`, by `pmPrincipal_bind`); two
  constructors are equal or clash; and arguments are unified one after the other, each against
  the image of the next (`PMPrincipal.seq`; `pmUnified_family` for a base constructor's
  arguments). Linearity of `u` is what makes the recursion structural: an argument of `u` is
  untouched by the unifier of the arguments before it, and no occurs-check can fail.
- *The unifier keeps linear tuples linear* (`PMKeepsLinear`, the second clause of `PMUnified`):
  a list of distinct variables that holds those of `t` and none of `u` has, under `θ`, images
  with no variable repeated (`pmKeepsLinear_bind`, `PMKeepsLinear.seq`). So a linear guard over
  the variables of `t` stays linear under `θ`.
- *The composite of two cells* (`pmCompCell`): for a cell `(Γ, π, t)` of a first presentation and
  a cell `(Γ', π', t')` of a second, with `π` and `π'` linear, `t` and `t'` over the variables of
  their guards, the two are put under one context, their variables apart (`pmJoinCtx`), and `t`
  is unified with `π'`: no unifier gives no cell, and a principal one, `θ`, gives the cell
  `(Γ ⊎ Γ', πθ, t'θ)`, whose guard is linear, whose output is over its guard's variables, and
  whose relation is the composite of the two cells' relations.
- *The composite of two presentations* (`pmCompPresentation`): two lists of cells, `A → B` and
  `B → C`, each with linear guards, pairwise non-unifiable, and outputs over their guards'
  variables, have a list of cells `A → C` of the same kind, each guard an instance of a guard of
  the first list, whose relation is the relational composite of theirs. The guards of two
  composites of one first cell do not unify because the second list's guards do not
  (`pmComp_not_unifiable`); across two first cells, because the first list's guards do not
  (#525's `exists_refinement`).

Its support: the variable occurrences of a substituted term (`pmVarOccurrences_subst`); what a
linear term says of its arguments, at an application, a constructor, a pair, the arguments of a
base constructor, and under an injective renaming (`pmLinearTerm_app`, `pmLinearTerm_ctorTerm`,
`pmLinearTerm_pairTerm`, `pmLinearTerm_argsTerm`, `pmLinearTerm_rename`); inversion at a base sort
(`pmInT_base_cases`); and two contexts under one, with the two renamings and the substitution that
undoes them (`pmJoinCtx`, `pmJoinSubst`, `pmInT_left`, `pmInT_right`,
`pmJoinSubst_closedSorted`, `pmJoinSubst_subst_left`, `pmJoinSubst_subst_right`).

**Source contract.** The review of #531 (6165264900), item 6, quoted above. IK report l. 79 ("PM(A,
B) is the set of functions V_A → V_B given by a finite partition of V_A into instance sets of
linear patterns, with output terms over each pattern's variables") and l. 312 ("PM is generated
under composition, pairing and copairing by …"). Read-only in the Gate 0 notes
(reports/IK-final-report.md). No source composes two presentations: IK's PM is closed under
composition as the image of the functor of K2 (IK report §1.5, ll. 299–304), through executions.
The construction here is the usual one for pattern matching: a cell of the composite is a cell of
the first function specialised by the most general unifier of its output with a guard of the
second.

**What is not claimed.**
- *Most general unifiers in general.* The pattern must be linear and share no variable with the
  term; the term may repeat variables (the diagonal `n ↦ (n, n)` has the output `pair(x, x)`).
  `HMGU`, the hypothesis that single equations have principal unifiers in every finite scope,
  is neither used nor proved, and no execution of a cut is built.
- *Exhaustiveness.* It is not a hypothesis here and not a conclusion: the composite's guards are
  exhaustive when both lists' are, the relations being composed, which
  `CaseTyped.Naturals.PMCategory` reads at N.
- *A canonical or least presentation*: the composite has one cell for each pair of cells whose
  output and guard unify, in the lists' order.
- *Anything about arrows, `≃_c` or verdicts*: lists of cells and their relations only.

**Choices made here.**
- *One context, variables apart.* The two cells are read under `pmJoinCtx Γ Γ'`, the first cell's
  variable `n` as `2n` and the second's as `2n + 1`; a sort context is a function on all variable
  names, so no fresh name is chosen. The unifier is then one substitution on one context.
- *Principal means idempotent on unifiers*: `σ = σ ∘ θ` for every unifier `σ`, of all
  substitutions, not only the closed sorted ones.
- *No unifier is a proposition*, the first alternative of `PMUnified`: constructors are compared
  through their codes, which are numbers, so the alternative is decided with no excluded middle.
- *Linearity is `LinearTerm`*, the list of variable occurrences having no repetition; what the
  recursion uses of it is that two arguments of one application share no variable.
- *The general statements stay here*, with names in `pm` (candidates to move: the linear-term
  lemmas beside `CaseTyped.Patterns`' `LinearTerm`, and the unifier beside `CaseTyped.Exactness`'
  linear patterns).

**Choice.** No declaration here uses `Classical.choice`: every one rests on `propext` and
`Quot.sound` alone.

**Ledger** (plan §4). Scope: naturals. Generated here: `pmUnified_of_linear` and
`pmCompPresentation` (G3.PM, given S0.*). Support: `PMPrincipal`, `PMKeepsLinear`, `PMUnified`,
`pmJoinCtx` and `pmJoinSubst` (G3.PM), and, proved, `PMPrincipal.mono`, `pmPrincipal_id`,
`pmPrincipal_bind`, `PMPrincipal.seq`, `PMKeepsLinear.mono`, `pmKeepsLinear_of_fixed`,
`pmKeepsLinear_bind`, `PMKeepsLinear.seq`, `pmUnified_var_left`, `pmUnified_var_right`,
`pmUnified_family`, `pmCompCell` and `pmCompCells_of_cell` (G3.PM); `pmVarOccurrences_subst`,
`pmFlatMap_fixed`, `pmLinearTerm_app`, `pmLinearTerm_ctorTerm`, `pmLinearTerm_pairTerm`,
`pmLinearTerm_argsTerm` and `pmLinearTerm_rename` (S0.pres); `pmInT_base_cases`, `pmJoinCtx_left`,
`pmJoinCtx_right`, `pmInT_left`, `pmInT_right`, `pmJoinSubst_closedSorted`,
`pmJoinSubst_subst_left` and `pmJoinSubst_subst_right` (S0.sorts); `pmComp_not_unifiable`
(S0.H3c). Supplied here: nothing.

**Imports.** `CaseTyped.Naturals.PM`, for the refinement of a list of cells item by item
(`exists_refinement`, `cellRel_append`), and through it `CaseTyped.Naturals.Presentations`
(`CellRel`), `CaseTyped.Naturals.Linearisation` (`InTWith.prod_cases`),
`CaseTyped.Naturals.Constructors` (`InTWith.one_cases`, `InTWith.sum_cases`),
`CaseTyped.Exactness` (the injectivity of the encoded constructors), `CaseTyped.CoPoints`
(`mem_varOccurrences_iff`), `CaseTyped.Grounding` (`InTWith.subst`,
`isValue_subst_of_closedSorted`, `hasVar_pairTerm`, `hasVar_argsTerm`) and
`CaseTyped.RelationalInvariance` (`exists_hasVar_of_hasVar_subst`, `eq_of_subst_eq_of_hasVar`).
The main library's `TranscendentalSyntax.FreeTermLifts`, for `FreeTermLifts.hasVar_subst`, the
variables of a substituted term. No calibration module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

variable {S : SortSignature}

/-! ## Linear terms -/

section Linear

/-- **The variable occurrences of a substituted term** (support; ledger S0.pres): those of the
images of its variable occurrences, in order. No choice. -/
theorem pmVarOccurrences_subst (θ : Nat → Term signature) (t : Term signature) :
    varOccurrences (Term.subst θ t) = (varOccurrences t).flatMap fun x => varOccurrences (θ x) := by
  induction t with
  | var x =>
      show varOccurrences (θ x) = [x].flatMap fun x => varOccurrences (θ x)
      exact (List.flatMap_singleton (fun x => varOccurrences (θ x)) x).symm
  | app head args ih =>
      show (List.ofFn fun i => varOccurrences (Term.subst θ (args i))).flatten =
        ((List.ofFn fun i => varOccurrences (args i)).flatten).flatMap
          fun x => varOccurrences (θ x)
      rw [List.flatMap_def, List.map_flatten, List.flatten_flatten, List.map_map, List.map_ofFn]
      exact congrArg (fun F => (List.ofFn F).flatten) (funext fun i => by
        rw [ih i, List.flatMap_def]; rfl)

/-- **A substitution that fixes the variables of a list leaves the list as it is** (support;
ledger S0.pres): the occurrences of the images are the list. No choice. -/
theorem pmFlatMap_fixed {θ : Nat → Term signature} :
    ∀ {ws : List Nat}, (∀ w ∈ ws, θ w = .var w) →
      (ws.flatMap fun w => varOccurrences (θ w)) = ws
  | [], _ => rfl
  | w :: ws, h => by
      rw [List.flatMap_cons, h w List.mem_cons_self,
        pmFlatMap_fixed fun w' hw' => h w' (List.mem_cons_of_mem _ hw')]
      rfl

/-- **The arguments of a linear application** (support; ledger S0.pres): each is linear, and two
of them share no variable. What the unifier's recursion reads of `LinearTerm`. No choice. -/
theorem pmLinearTerm_app {head : _} {args : Fin head.arity → Term signature}
    (h : LinearTerm (.app head args)) :
    (∀ i, LinearTerm (args i)) ∧
      ∀ i j, i ≠ j → ∀ z, (args i).HasVar z → ¬ (args j).HasVar z := by
  have h' : List.Pairwise (· ≠ ·) (List.ofFn fun i => varOccurrences (args i)).flatten := h
  obtain ⟨h₁, h₂⟩ := List.pairwise_flatten.mp h'
  refine ⟨fun i => h₁ _ (List.mem_ofFn.mpr ⟨i, rfl⟩), fun i j hij z hi hj => ?_⟩
  have hp := List.pairwise_iff_getElem.mp h₂
  rcases Nat.lt_or_gt_of_ne (fun e => hij (Fin.ext e)) with hlt | hgt
  · have h3 := hp i.val j.val (by rw [List.length_ofFn]; exact i.isLt)
      (by rw [List.length_ofFn]; exact j.isLt) hlt
    rw [List.getElem_ofFn, List.getElem_ofFn] at h3
    exact h3 z (mem_varOccurrences_iff.mpr hi) z (mem_varOccurrences_iff.mpr hj) rfl
  · have h3 := hp j.val i.val (by rw [List.length_ofFn]; exact j.isLt)
      (by rw [List.length_ofFn]; exact i.isLt) hgt
    rw [List.getElem_ofFn, List.getElem_ofFn] at h3
    exact h3 z (mem_varOccurrences_iff.mpr hj) z (mem_varOccurrences_iff.mpr hi) rfl

/-- **The argument of a linear constructor term is linear** (support; ledger S0.pres). -/
theorem pmLinearTerm_ctorTerm {f : Nat} {u : Term signature} (hf : 6 ≤ f)
    (h : LinearTerm (ctorTerm f u)) : LinearTerm u :=
  (pmLinearTerm_app h).1 ⟨0, lt_arity_of_six_le hf⟩

/-- **The components of a linear pair** (support; ledger S0.pres): each is linear, and they share
no variable. -/
theorem pmLinearTerm_pairTerm {u v : Term signature} (h : LinearTerm (pairTerm u v)) :
    LinearTerm u ∧ LinearTerm v ∧ ∀ z, u.HasVar z → ¬ v.HasVar z := by
  obtain ⟨h₁, h₂⟩ := pmLinearTerm_app
    (show LinearTerm (dot u v) from pmLinearTerm_ctorTerm (GenCtor.six_le_symbol .pair) h)
  exact ⟨h₁ ⟨0, by decide⟩, h₁ ⟨1, by decide⟩, h₂ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)⟩

/-- **The arguments of a base constructor in a linear term** (support; ledger S0.pres): each is
linear, and two of them share no variable, through the encoding `a·(b·…)` of `argsTerm`. -/
theorem pmLinearTerm_argsTerm : ∀ (n : Nat) (us : Fin n → Term signature),
    LinearTerm (argsTerm n us) →
      (∀ i, LinearTerm (us i)) ∧ ∀ i j, i ≠ j → ∀ z, (us i).HasVar z → ¬ (us j).HasVar z
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | 1, us, h => ⟨fun i => by
      obtain rfl : i = 0 := Fin.ext (by omega)
      exact h, fun i j hij => absurd (Fin.ext (by omega)) hij⟩
  | n + 2, us, h => by
      obtain ⟨h₁, h₂⟩ := pmLinearTerm_app
        (show LinearTerm (dot (us 0) (argsTerm (n + 1) fun i => us i.succ)) from h)
      have h0 : LinearTerm (us 0) := h₁ ⟨0, by decide⟩
      have hr : LinearTerm (argsTerm (n + 1) fun i => us i.succ) := h₁ ⟨1, by decide⟩
      have hd : ∀ z, (us 0).HasVar z → ¬ (argsTerm (n + 1) fun i => us i.succ).HasVar z :=
        h₂ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      have hd' : ∀ z, (argsTerm (n + 1) fun i => us i.succ).HasVar z → ¬ (us 0).HasVar z :=
        h₂ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
      obtain ⟨ih₁, ih₂⟩ := pmLinearTerm_argsTerm (n + 1) _ hr
      refine ⟨fun i => ?_, fun i j hij z hi hj => ?_⟩
      · induction i using Fin.cases with
        | zero => exact h0
        | succ k => exact ih₁ k
      · induction i using Fin.cases with
        | zero =>
            induction j using Fin.cases with
            | zero => exact hij rfl
            | succ l => exact hd z hi (hasVar_argsTerm (n + 1) _ l hj)
        | succ k =>
            induction j using Fin.cases with
            | zero => exact hd' z (hasVar_argsTerm (n + 1) _ k hi) hj
            | succ l => exact ih₂ k l (fun e => hij (congrArg Fin.succ e)) z hi hj

/-- **An injective renaming keeps a term linear** (support; ledger S0.pres). -/
theorem pmLinearTerm_rename {f : Nat → Nat} (hf : ∀ a b, f a = f b → a = b)
    {t : Term signature} (h : LinearTerm t) :
    LinearTerm (Term.subst (fun n => .var (f n)) t) := by
  unfold LinearTerm
  rw [pmVarOccurrences_subst]
  have e : ∀ l : List Nat,
      (l.flatMap fun x => varOccurrences (Term.var (f x) : Term signature)) = l.map f := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, ih]; rfl
  rw [e]
  exact List.Pairwise.map f (fun a b hab e => hab (hf a b e)) h

end Linear

/-! ## Principal solutions -/

/-- **`θ` is a principal solution of the unification problem `Sol` under `Δ`, moving only the
variables of `V`** (support; ledger G3.PM; the review of #531, 6165264900, item 6, "finite pattern
composition"):
- *sorted*: `θ` sends each variable of an inhabited sort `s` of `Δ` into `T_s` under `Δ`;
- *a solution*: `Sol θ`;
- *principal*: every solution `σ` is `σ ∘ θ`, variable by variable;
- *support*: `θ` fixes the variables outside `V`, and the image of a variable holds that variable
  or, for a variable of `V`, variables of `V`.

`Sol` is a predicate on substitutions, the solutions of one equation or of several. No sort is
enumerated, and `HMGU` is not assumed. -/
def PMPrincipal (S : SortSignature) (Δ : SortCtx S) (V : Nat → Prop)
    (Sol : (Nat → Term signature) → Prop) (θ : Nat → Term signature) : Prop :=
  (∀ z s, Z2Var S Δ z s → InT S Δ s (θ z)) ∧ Sol θ ∧
    (∀ σ, Sol σ → ∀ z, Term.subst σ (θ z) = σ z) ∧ (∀ z, ¬ V z → θ z = .var z) ∧
    ∀ z x, (θ z).HasVar x → x = z ∨ (V z ∧ V x)

section Principal

variable {Δ : SortCtx S} {V V' : Nat → Prop} {Sol Sol' : (Nat → Term signature) → Prop}
  {θ : Nat → Term signature}

/-- **A principal solution, for more variables and an equivalent problem** (support; ledger
G3.PM). No choice. -/
theorem PMPrincipal.mono (h : PMPrincipal S Δ V Sol θ) (hV : ∀ z, V z → V' z)
    (hS : ∀ σ, Sol σ ↔ Sol' σ) : PMPrincipal S Δ V' Sol' θ :=
  ⟨h.1, (hS θ).mp h.2.1, fun σ hσ => h.2.2.1 σ ((hS σ).mpr hσ),
    fun z hz => h.2.2.2.1 z fun hv => hz (hV z hv),
    fun z x hx => (h.2.2.2.2 z x hx).imp id fun hzx => ⟨hV z hzx.1, hV x hzx.2⟩⟩

/-- **The identity substitution is principal for a problem it solves** (support; ledger G3.PM).
-/
theorem pmPrincipal_id (h : Sol fun z => .var z) :
    PMPrincipal S Δ V Sol fun z => .var z :=
  ⟨fun _ _ hz => .var hz, h, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ hx => .inl hx.symm⟩

/-- **Binding a variable is principal** (support; ledger G3.PM): for `x` of sort `s` under `Δ`
and `u ∈ T_s` in which `x` does not occur, `x ↦ u` is a principal solution of `x = u`. No
occurs-check is needed beyond the hypothesis. No choice. -/
theorem pmPrincipal_bind {x : Nat} {s : CaseSort S.Base} {u : Term signature}
    (hx : Z2Var S Δ x s) (hu : InT S Δ s u) (hxu : ¬ u.HasVar x) :
    PMPrincipal S Δ (fun z => z = x ∨ u.HasVar z) (fun σ => σ x = Term.subst σ u)
      fun z => if z = x then u else .var z := by
  have hself : Term.subst (fun z => if z = x then u else .var z) u = u := by
    refine (Term.subst_congr_hasVar _ (fun z => .var z) fun z hz => ?_).trans (Term.subst_var u)
    exact ite_eq_right fun e : z = x => hxu (e ▸ hz)
  refine ⟨fun z s' hz => ?_, ?_, fun σ hσ z => ?_, fun z hz => ?_, fun z y hy => ?_⟩
  · show InT S Δ s' (if z = x then u else .var z)
    by_cases hzx : z = x
    · subst hzx
      rw [ite_eq_left rfl]
      cases Option.some.inj (hx.1.symm.trans hz.1)
      exact hu
    · rw [ite_eq_right hzx]
      exact .var hz
  · show (if x = x then u else .var x) = _
    rw [ite_eq_left rfl, hself]
  · show Term.subst σ (if z = x then u else .var z) = σ z
    by_cases hzx : z = x
    · rw [ite_eq_left hzx, hzx]
      exact hσ.symm
    · rw [ite_eq_right hzx]
      rfl
  · exact ite_eq_right fun e => hz (.inl e)
  · have hy' : (if z = x then u else Term.var z).HasVar y := hy
    by_cases hzx : z = x
    · rw [ite_eq_left hzx] at hy'
      exact .inr ⟨.inl hzx, .inr hy'⟩
    · rw [ite_eq_right hzx] at hy'
      exact .inl hy'.symm

/-- **Two problems, solved one after the other** (support; ledger G3.PM): if `θ₁` is principal for
`Sol₁`, whose solutions are closed under composition, and `θ₂` is principal for `Sol₂` read after
`θ₁`, then `θ₂ ∘ θ₁` is principal for both problems together. The step of the unifier at a pair
and at the arguments of a base constructor. No choice. -/
theorem PMPrincipal.seq {V₁ V₂ : Nat → Prop} {Sol₁ Sol₂ : (Nat → Term signature) → Prop}
    {θ₁ θ₂ : Nat → Term signature} (h₁ : PMPrincipal S Δ V₁ Sol₁ θ₁)
    (hst : ∀ σ δ, Sol₁ σ → Sol₁ fun z => Term.subst δ (σ z))
    (h₂ : PMPrincipal S Δ V₂ (fun σ => Sol₂ fun z => Term.subst σ (θ₁ z)) θ₂) :
    PMPrincipal S Δ (fun z => V₁ z ∨ V₂ z) (fun σ => Sol₁ σ ∧ Sol₂ σ)
      fun z => Term.subst θ₂ (θ₁ z) := by
  refine ⟨fun z s hz => InTWith.subst (h₁.1 z s hz) h₂.1, ⟨hst θ₁ θ₂ h₁.2.1, h₂.2.1⟩,
    fun σ hσ z => ?_, fun z hz => ?_, fun z x hx => ?_⟩
  · have hp₁ := h₁.2.2.1 σ hσ.1
    have e : (fun z => Term.subst σ (θ₁ z)) = σ := funext hp₁
    have hp₂ := h₂.2.2.1 σ (Eq.mpr (congrArg Sol₂ e) hσ.2)
    rw [SourceDualDescent.subst_subst]
    exact (Term.subst_congr_hasVar _ _ fun w _ => hp₂ w).trans (hp₁ z)
  · show Term.subst θ₂ (θ₁ z) = .var z
    rw [h₁.2.2.2.1 z fun h => hz (.inl h)]
    exact h₂.2.2.2.1 z fun h => hz (.inr h)
  · obtain ⟨w, hw, hwx⟩ := exists_hasVar_of_hasVar_subst hx
    rcases h₁.2.2.2.2 z w hw with rfl | ⟨hz, hw'⟩
    · rcases h₂.2.2.2.2 w x hwx with rfl | ⟨hw₂, hx₂⟩
      · exact .inl rfl
      · exact .inr ⟨.inr hw₂, .inr hx₂⟩
    · rcases h₂.2.2.2.2 w x hwx with rfl | ⟨-, hx₂⟩
      · exact .inr ⟨.inl hz, .inl hw'⟩
      · exact .inr ⟨.inl hz, .inr hx₂⟩

end Principal

/-! ## Linear images -/

/-- **`θ` keeps linear tuples linear** (support; ledger G3.PM): a list of distinct variables that
holds those of `T` and none of `U` has, under `θ`, images with no variable repeated, within an
image or across two. `T` is read as the variables of the term and `U` as those of the pattern. -/
def PMKeepsLinear (θ : Nat → Term signature) (T U : Nat → Prop) : Prop :=
  ∀ ws : List Nat, ws.Nodup → (∀ w ∈ ws, ¬ U w) → (∀ x, T x → x ∈ ws) →
    (ws.flatMap fun w => varOccurrences (θ w)).Nodup

section KeepsLinear

variable {θ : Nat → Term signature} {T T' U U' : Nat → Prop}

/-- (support; ledger G3.PM) For more variables on both sides. -/
theorem PMKeepsLinear.mono (h : PMKeepsLinear θ T U) (hT : ∀ x, T x → T' x)
    (hU : ∀ x, U x → U' x) : PMKeepsLinear θ T' U' :=
  fun ws hnd hw hx => h ws hnd (fun w hw' hu => hw w hw' (hU w hu)) fun x hx' => hx x (hT x hx')

/-- **A substitution that moves only variables of the pattern keeps linear tuples linear**
(support; ledger G3.PM): it fixes the tuple. -/
theorem pmKeepsLinear_of_fixed (h : ∀ z, ¬ U z → θ z = .var z) : PMKeepsLinear θ T U :=
  fun ws hnd hw _ => by
    rw [pmFlatMap_fixed fun w hw' => h w (hw w hw')]
    exact hnd

/-- **Binding a variable to a linear pattern keeps linear tuples linear** (support; ledger
G3.PM): the pattern takes the place of the variable, once, and shares no variable with the others.
No choice. -/
theorem pmKeepsLinear_bind {x : Nat} {u : Term signature} (hu : LinearTerm u) :
    PMKeepsLinear (fun z => if z = x then u else .var z) T fun z => u.HasVar z := by
  intro ws hnd hw hT
  clear hT
  have hw₀ : ∀ w ∈ ws, ¬ u.HasVar w := hw
  clear hw
  show (ws.flatMap fun w => varOccurrences (if w = x then u else Term.var w)).Nodup
  induction ws with
  | nil => exact List.nodup_nil
  | cons w ws ih =>
      obtain ⟨hwn, hnd'⟩ := List.nodup_cons.mp hnd
      have hw' : ∀ w' ∈ ws, ¬ u.HasVar w' := fun w' h => hw₀ w' (List.mem_cons_of_mem _ h)
      rw [List.flatMap_cons]
      by_cases hwx : w = x
      · have e := pmFlatMap_fixed (θ := fun z => if z = x then u else Term.var z) (ws := ws)
          fun w' h' => ite_eq_right fun e : w' = x => hwn (hwx ▸ e ▸ h')
        rw [ite_eq_left hwx, show (ws.flatMap fun w =>
          varOccurrences (if w = x then u else Term.var w)) = ws from e]
        exact List.nodup_append.mpr ⟨hu, hnd', fun a ha b hb e =>
          hw' b hb (e ▸ mem_varOccurrences_iff.mp ha)⟩
      · rw [ite_eq_right hwx]
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hnd' hw'⟩
        obtain ⟨w', hw'mem, hz⟩ := List.mem_flatMap.mp hmem
        have hz' : w ∈ varOccurrences (if w' = x then u else Term.var w') := hz
        by_cases hw'x : w' = x
        · rw [ite_eq_left hw'x] at hz'
          exact hw₀ w List.mem_cons_self (mem_varOccurrences_iff.mp hz')
        · rw [ite_eq_right hw'x] at hz'
          exact hwn (List.mem_singleton.mp hz' ▸ hw'mem)

/-- **Two substitutions that keep linear tuples linear, one after the other** (support; ledger
G3.PM): the image of a tuple under the first is the tuple that the second is read at
(`pmVarOccurrences_subst`). No choice. -/
theorem PMKeepsLinear.seq {θ₁ θ₂ : Nat → Term signature} {T₁ U₁ T₂ U₂ : Nat → Prop}
    (h₁ : PMKeepsLinear θ₁ T₁ U₁) (h₂ : PMKeepsLinear θ₂ T₂ U₂) (hT₁ : ∀ x, T₁ x → T x)
    (hU₁ : ∀ x, U₁ x → U x)
    (hU₂ : ∀ ws : List Nat, (∀ w ∈ ws, ¬ U w) → (∀ x, T x → x ∈ ws) →
      ∀ z ∈ ws.flatMap (fun w => varOccurrences (θ₁ w)), ¬ U₂ z)
    (hT₂ : ∀ ws : List Nat, (∀ x, T x → x ∈ ws) →
      ∀ x, T₂ x → x ∈ ws.flatMap fun w => varOccurrences (θ₁ w)) :
    PMKeepsLinear (fun z => Term.subst θ₂ (θ₁ z)) T U := by
  intro ws hnd hw hx
  have e : (ws.flatMap fun w => varOccurrences (Term.subst θ₂ (θ₁ w))) =
      (ws.flatMap fun w => varOccurrences (θ₁ w)).flatMap fun z => varOccurrences (θ₂ z) := by
    rw [List.flatMap_assoc]
    exact congrArg (fun F => ws.flatMap F) (funext fun w => pmVarOccurrences_subst θ₂ (θ₁ w))
  rw [e]
  exact h₂ _ (h₁ ws hnd (fun w hw' hu => hw w hw' (hU₁ w hu)) fun x hx' => hx x (hT₁ x hx'))
    (hU₂ ws hw hx) (hT₂ ws hx)

end KeepsLinear

/-! ## The unifier -/

/-- **`t` and `u` are unified, or do not unify** (support, the statement's shape; ledger G3.PM):
no substitution makes them equal, or some `θ` is a principal solution of `t = u` under `Δ`
(`PMPrincipal`), moving only their variables, and keeps linear the tuples of variables that hold
those of `t` and none of `u` (`PMKeepsLinear`). -/
def PMUnified (S : SortSignature) (Δ : SortCtx S) (t u : Term signature) : Prop :=
  (¬ ∃ σ : Nat → Term signature, Term.subst σ t = Term.subst σ u) ∨
    ∃ θ, PMPrincipal S Δ (fun z => t.HasVar z ∨ u.HasVar z)
        (fun σ => Term.subst σ t = Term.subst σ u) θ ∧
      PMKeepsLinear θ (fun z => t.HasVar z) fun z => u.HasVar z

section Unifier

variable {Δ : SortCtx S}

/-- **A variable against a linear pattern** (support; ledger G3.PM): it is bound to the pattern.
-/
theorem pmUnified_var_left {s : CaseSort S.Base} {x : Nat} {u : Term signature}
    (hx : Z2Var S Δ x s) (hu : InT S Δ s u) (hlin : LinearTerm u) (hxu : ¬ u.HasVar x) :
    PMUnified S Δ (.var x) u :=
  .inr ⟨_, (pmPrincipal_bind hx hu hxu).mono (fun _ hz => hz.imp (fun e => e.symm) id)
    fun _ => Iff.rfl, pmKeepsLinear_bind hlin⟩

/-- **A term against a variable of the pattern** (support; ledger G3.PM): the variable is bound to
the term. -/
theorem pmUnified_var_right {s : CaseSort S.Base} {y : Nat} {t : Term signature}
    (hy : Z2Var S Δ y s) (ht : InT S Δ s t) (hyt : ¬ t.HasVar y) : PMUnified S Δ t (.var y) :=
  .inr ⟨_, (pmPrincipal_bind hy ht hyt).mono (fun _ hz => hz.elim (fun e => .inr e.symm) .inl)
    fun _ => eq_comm, pmKeepsLinear_of_fixed fun _ hz => ite_eq_right fun e => hz e.symm⟩

/-- **A term of a base sort is a variable or a base constructor applied to terms of its argument
sorts** (support; ledger S0.sorts). No choice. -/
theorem pmInT_base_cases {V : Nat → CaseSort S.Base → Prop} {β : S.Base} {t : Term signature}
    (h : InTWith S V (.base β) t) :
    (∃ x, t = .var x ∧ V x (.base β)) ∨
      ∃ (c : S.Ctor) (us : Fin (S.args c).length → Term signature), S.result c = β ∧
        t = baseTerm S c us ∧ ∀ i, InTWith S V ((S.args c).get i) (us i) := by
  cases h with
  | var hv => exact .inl ⟨_, rfl, hv⟩
  | base hus => exact .inr ⟨_, _, rfl, rfl, hus⟩

/-- **Arguments unified one after the other** (support; ledger G3.PM): for terms `ts i` and
patterns `us i` of the same sorts, the patterns sharing no variable with each other or with the
terms, and each pattern unifying with every term of its sort apart from it (`ih`), the first `k`
equations `ts i = us i` have no solution or a principal one that keeps linear tuples linear. By
induction on `k`: the `k`-th pattern is untouched by the solution of the equations before it, and
is unified with the image of the `k`-th term (`PMPrincipal.seq`, `PMKeepsLinear.seq`). The step of
the unifier at a base constructor. No choice. -/
theorem pmUnified_family {n : Nat} (ss : Fin n → CaseSort S.Base)
    (ts us : Fin n → Term signature) (hts : ∀ i, InT S Δ (ss i) (ts i))
    (ih : ∀ i, ∀ t : Term signature, InT S Δ (ss i) t →
      (∀ z, t.HasVar z → ¬ (us i).HasVar z) → PMUnified S Δ t (us i))
    (hsib : ∀ i j, i ≠ j → ∀ z, (us i).HasVar z → ¬ (us j).HasVar z)
    (hd : ∀ i j z, (ts i).HasVar z → ¬ (us j).HasVar z) :
    ∀ k, k ≤ n →
      (¬ ∃ σ : Nat → Term signature, ∀ i : Fin n, i.val < k →
        Term.subst σ (ts i) = Term.subst σ (us i)) ∨
      ∃ θ, PMPrincipal S Δ
          (fun z => ∃ i : Fin n, i.val < k ∧ ((ts i).HasVar z ∨ (us i).HasVar z))
          (fun σ => ∀ i : Fin n, i.val < k → Term.subst σ (ts i) = Term.subst σ (us i)) θ ∧
        PMKeepsLinear θ (fun z => ∃ i : Fin n, i.val < k ∧ (ts i).HasVar z)
          fun z => ∃ i : Fin n, i.val < k ∧ (us i).HasVar z
  | 0, _ => .inr ⟨_, pmPrincipal_id fun _ hi => absurd hi (Nat.not_lt_zero _),
      pmKeepsLinear_of_fixed fun _ _ => rfl⟩
  | k + 1, hk => by
      rcases pmUnified_family ss ts us hts ih hsib hd k (Nat.le_of_succ_le hk) with
        hno | ⟨θ₁, h₁, hl₁⟩
      · exact .inl fun ⟨σ, hσ⟩ => hno ⟨σ, fun i hi => hσ i (Nat.lt_succ_of_lt hi)⟩
      · have hne : ∀ i : Fin n, i.val < k → i ≠ ⟨k, hk⟩ := fun i hi e =>
          absurd (congrArg Fin.val e) (Nat.ne_of_lt hi)
        have hfix : ∀ z, (us ⟨k, hk⟩).HasVar z → θ₁ z = .var z := fun z hz =>
          h₁.2.2.2.1 z fun ⟨i, hi, hv⟩ => hv.elim (fun h => hd i ⟨k, hk⟩ z h hz)
            fun h => hsib i ⟨k, hk⟩ (hne i hi) z h hz
        have hV : ∀ z, (Term.subst θ₁ (ts ⟨k, hk⟩)).HasVar z →
            (ts ⟨k, hk⟩).HasVar z ∨
              ∃ i : Fin n, i.val < k ∧ ((ts i).HasVar z ∨ (us i).HasVar z) := fun z hz => by
          obtain ⟨w, hw, hwz⟩ := exists_hasVar_of_hasVar_subst hz
          rcases h₁.2.2.2.2 w z hwz with rfl | ⟨-, hv⟩
          · exact .inl hw
          · exact .inr hv
        rcases ih ⟨k, hk⟩ (Term.subst θ₁ (ts ⟨k, hk⟩)) (InTWith.subst (hts ⟨k, hk⟩) h₁.1)
            (fun z hz hz' => by
              rcases hV z hz with h | ⟨i, hi, h | h⟩
              · exact hd ⟨k, hk⟩ ⟨k, hk⟩ z h hz'
              · exact hd i ⟨k, hk⟩ z h hz'
              · exact hsib i ⟨k, hk⟩ (hne i hi) z h hz') with
          hno | ⟨θ₂, h₂, hl₂⟩
        · refine .inl fun ⟨σ, hσ⟩ => hno ⟨σ, ?_⟩
          have hp := h₁.2.2.1 σ fun i hi => hσ i (Nat.lt_succ_of_lt hi)
          rw [SourceDualDescent.subst_subst]
          exact (Term.subst_congr_hasVar _ _ fun z _ => hp z).trans
            (hσ ⟨k, hk⟩ (Nat.lt_succ_self k))
        · refine .inr ⟨_, (h₁.seq
            (Sol₂ := fun σ => Term.subst σ (ts ⟨k, hk⟩) = Term.subst σ (us ⟨k, hk⟩))
            (fun σ δ e i hi => ?_) (h₂.mono (fun _ hz => hz) fun σ => ?_)).mono
            (fun z hz => ?_) fun σ => ?_, hl₁.seq hl₂ (fun x ⟨i, hi, h⟩ =>
              ⟨i, Nat.lt_succ_of_lt hi, h⟩) (fun x ⟨i, hi, h⟩ => ⟨i, Nat.lt_succ_of_lt hi, h⟩)
            (fun ws hw hx z hz hz' => ?_) fun ws hx x hx' => ?_⟩
          · show Term.subst (fun z => Term.subst δ (σ z)) (ts i) =
              Term.subst (fun z => Term.subst δ (σ z)) (us i)
            rw [← SourceDualDescent.subst_subst, ← SourceDualDescent.subst_subst, e i hi]
          · show Term.subst σ (Term.subst θ₁ (ts ⟨k, hk⟩)) = Term.subst σ (us ⟨k, hk⟩) ↔
              Term.subst (fun z => Term.subst σ (θ₁ z)) (ts ⟨k, hk⟩) =
                Term.subst (fun z => Term.subst σ (θ₁ z)) (us ⟨k, hk⟩)
            rw [SourceDualDescent.subst_subst, Term.subst_congr_hasVar
              (fun z => Term.subst σ (θ₁ z)) σ (t := us ⟨k, hk⟩)
                fun z hz => by rw [hfix z hz]; rfl]
          · rcases hz with ⟨i, hi, hv⟩ | hv | hv
            · exact ⟨i, Nat.lt_succ_of_lt hi, hv⟩
            · rcases hV z hv with h | ⟨i, hi, h⟩
              · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, .inl h⟩
              · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
            · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, .inr hv⟩
          · constructor
            · rintro ⟨h, hk'⟩ i hi
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
              · exact h i hlt
              · obtain rfl : i = ⟨k, hk⟩ := Fin.ext heq
                exact hk'
            · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi),
                h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
          · obtain ⟨w, hwmem, hzw⟩ := List.mem_flatMap.mp hz
            rcases h₁.2.2.2.2 w z (mem_varOccurrences_iff.mp hzw) with rfl | ⟨-, i, hi, h | h⟩
            · exact hw z hwmem ⟨⟨k, hk⟩, Nat.lt_succ_self k, hz'⟩
            · exact hd i ⟨k, hk⟩ z h hz'
            · exact hsib i ⟨k, hk⟩ (hne i hi) z h hz'
          · obtain ⟨w, hw, hwx⟩ := exists_hasVar_of_hasVar_subst hx'
            exact List.mem_flatMap.mpr ⟨w, hx w ⟨⟨k, hk⟩, Nat.lt_succ_self k, hw⟩,
              mem_varOccurrences_iff.mpr hwx⟩

/-- **The principal unifier of a typed term and a linear typed pattern** (generated; ledger G3.PM,
given S0.*; the review of #531, 6165264900, item 6, "finite pattern composition"), over any sort
signature: under one sort context `Δ`, for a linear `u ∈ T_s` and a term `t ∈ T_s` sharing no
variable with `u`, either no substitution unifies them, or some `θ` is a principal unifier, sorted
under `Δ`, that moves only their variables and keeps linear tuples linear (`PMUnified`). By
induction on the typing of `u`: a variable of `u` is bound to `t`; a variable `t` is bound to `u`;
`⋆` meets `⋆`; an injection meets the same injection, by its argument, or the other one, which
clashes; a pair meets a pair, its components one after the other; and a base constructor meets
the same one, its arguments one after the other (`pmUnified_family`), or another one, told apart
by their codes. No `HMGU`, no occurs-check and no choice: `u` is linear and apart from `t`. -/
theorem pmUnified_of_linear {s : CaseSort S.Base} {u : Term signature} (hu : InT S Δ s u) :
    LinearTerm u → ∀ t : Term signature, InT S Δ s t → (∀ z, t.HasVar z → ¬ u.HasVar z) →
      PMUnified S Δ t u := by
  unfold InT at hu
  induction hu with
  | @var y s hy =>
      intro _ t ht hd
      exact pmUnified_var_right hy ht fun h => hd y h rfl
  | unit =>
      intro hl t ht hd
      rcases InTWith.one_cases ht with ⟨x, rfl, hx⟩ | rfl
      · exact pmUnified_var_left hx InTWith.unit hl (hd x rfl)
      · exact .inr ⟨_, pmPrincipal_id rfl, pmKeepsLinear_of_fixed fun _ _ => rfl⟩
  | @inl a b u₁ hu₁ ih =>
      intro hl t ht hd
      rcases InTWith.sum_cases ht with ⟨x, rfl, hx⟩ | ⟨t₁, rfl, ht₁⟩ | ⟨t₁, rfl, ht₁⟩
      · exact pmUnified_var_left hx (InTWith.inl hu₁) hl (hd x rfl)
      · rcases ih (pmLinearTerm_ctorTerm (GenCtor.six_le_symbol .inl) hl) t₁ ht₁
            (fun z hz hz' => hd z ⟨⟨0, by decide⟩, hz⟩ ⟨⟨0, by decide⟩, hz'⟩) with
          hno | ⟨θ, hθ, hlθ⟩
        · exact .inl fun ⟨σ, e⟩ => hno ⟨σ, inlTerm_inj e⟩
        · exact .inr ⟨θ, hθ.mono (fun z hz => hz.imp (fun h => ⟨⟨0, by decide⟩, h⟩)
            fun h => ⟨⟨0, by decide⟩, h⟩) fun σ => ⟨congrArg inlTerm, inlTerm_inj⟩,
            hlθ.mono (fun _ h => ⟨⟨0, by decide⟩, h⟩) fun _ h => ⟨⟨0, by decide⟩, h⟩⟩
      · exact .inl fun ⟨σ, e⟩ => inlTerm_ne_inrTerm (Eq.symm e)
  | @inr a b u₁ hu₁ ih =>
      intro hl t ht hd
      rcases InTWith.sum_cases ht with ⟨x, rfl, hx⟩ | ⟨t₁, rfl, ht₁⟩ | ⟨t₁, rfl, ht₁⟩
      · exact pmUnified_var_left hx (InTWith.inr hu₁) hl (hd x rfl)
      · exact .inl fun ⟨σ, e⟩ => inlTerm_ne_inrTerm e
      · rcases ih (pmLinearTerm_ctorTerm (GenCtor.six_le_symbol .inr) hl) t₁ ht₁
            (fun z hz hz' => hd z ⟨⟨0, by decide⟩, hz⟩ ⟨⟨0, by decide⟩, hz'⟩) with
          hno | ⟨θ, hθ, hlθ⟩
        · exact .inl fun ⟨σ, e⟩ => hno ⟨σ, inrTerm_inj e⟩
        · exact .inr ⟨θ, hθ.mono (fun z hz => hz.imp (fun h => ⟨⟨0, by decide⟩, h⟩)
            fun h => ⟨⟨0, by decide⟩, h⟩) fun σ => ⟨congrArg inrTerm, inrTerm_inj⟩,
            hlθ.mono (fun _ h => ⟨⟨0, by decide⟩, h⟩) fun _ h => ⟨⟨0, by decide⟩, h⟩⟩
  | @pair a b u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
      intro hl t ht hd
      obtain ⟨hl₁, hl₂, hsib⟩ := pmLinearTerm_pairTerm hl
      rcases InTWith.prod_cases ht with ⟨x, rfl, hx⟩ | ⟨t₁, t₂, rfl, ht₁, ht₂⟩
      · exact pmUnified_var_left hx (InTWith.pair hu₁ hu₂) hl (hd x rfl)
      · have hd' : ∀ z, t₁.HasVar z ∨ t₂.HasVar z → ¬ (u₁.HasVar z ∨ u₂.HasVar z) :=
          fun z hz hz' => hd z (hasVar_pairTerm.mpr hz) (hasVar_pairTerm.mpr hz')
        rcases ih₁ hl₁ t₁ ht₁ (fun z hz hz' => hd' z (.inl hz) (.inl hz')) with
          hno | ⟨θ₁, h₁, hk₁⟩
        · refine .inl fun ⟨σ, e⟩ => hno ⟨σ, ?_⟩
          rw [subst_pairTerm, subst_pairTerm] at e
          exact (pairTerm_inj e).1
        · have hfix : ∀ z, u₂.HasVar z → θ₁ z = .var z := fun z hz =>
            h₁.2.2.2.1 z fun hv => hv.elim (fun h => hd' z (.inl h) (.inr hz))
              fun h => hsib z h hz
          have hV : ∀ z, (Term.subst θ₁ t₂).HasVar z →
              (t₁.HasVar z ∨ t₂.HasVar z) ∨ u₁.HasVar z := fun z hz => by
            obtain ⟨w, hw, hwz⟩ := exists_hasVar_of_hasVar_subst hz
            rcases h₁.2.2.2.2 w z hwz with rfl | ⟨-, hv⟩
            · exact .inl (.inr hw)
            · exact hv.elim (fun h => .inl (.inl h)) .inr
          rcases ih₂ hl₂ (Term.subst θ₁ t₂) (InTWith.subst ht₂ h₁.1) (fun z hz hz' =>
              (hV z hz).elim (fun h => hd' z h (.inr hz')) fun h => hsib z h hz') with
            hno | ⟨θ₂, h₂, hk₂⟩
          · refine .inl fun ⟨σ, e⟩ => hno ⟨σ, ?_⟩
            rw [subst_pairTerm, subst_pairTerm] at e
            obtain ⟨e₁, e₂⟩ := pairTerm_inj e
            have hp := h₁.2.2.1 σ e₁
            rw [SourceDualDescent.subst_subst]
            exact (Term.subst_congr_hasVar _ _ fun z _ => hp z).trans e₂
          · refine .inr ⟨_, (h₁.seq (Sol₂ := fun σ => Term.subst σ t₂ = Term.subst σ u₂)
              (fun σ δ e => ?_) (h₂.mono (fun _ hz => hz) fun σ => ?_)).mono
              (fun z hz => ?_) fun σ => ?_, hk₁.seq hk₂
              (fun _ h => hasVar_pairTerm.mpr (.inl h)) (fun _ h => hasVar_pairTerm.mpr (.inl h))
              (fun ws hw hx z hz hz' => ?_) fun ws hx x hx' => ?_⟩
            · show Term.subst (fun z => Term.subst δ (σ z)) t₁ =
                Term.subst (fun z => Term.subst δ (σ z)) u₁
              rw [← SourceDualDescent.subst_subst, ← SourceDualDescent.subst_subst, e]
            · show Term.subst σ (Term.subst θ₁ t₂) = Term.subst σ u₂ ↔
                Term.subst (fun z => Term.subst σ (θ₁ z)) t₂ =
                  Term.subst (fun z => Term.subst σ (θ₁ z)) u₂
              rw [SourceDualDescent.subst_subst, Term.subst_congr_hasVar
                (fun z => Term.subst σ (θ₁ z)) σ (t := u₂) fun z hz => by rw [hfix z hz]; rfl]
            · rcases hz with (h | h) | h | h
              · exact .inl (hasVar_pairTerm.mpr (.inl h))
              · exact .inr (hasVar_pairTerm.mpr (.inl h))
              · exact (hV z h).elim (fun h' => .inl (hasVar_pairTerm.mpr h'))
                  fun h' => .inr (hasVar_pairTerm.mpr (.inl h'))
              · exact .inr (hasVar_pairTerm.mpr (.inr h))
            · show Term.subst σ t₁ = Term.subst σ u₁ ∧ Term.subst σ t₂ = Term.subst σ u₂ ↔
                Term.subst σ (pairTerm t₁ t₂) = Term.subst σ (pairTerm u₁ u₂)
              rw [subst_pairTerm, subst_pairTerm]
              exact ⟨fun ⟨e₁, e₂⟩ => by rw [e₁, e₂], pairTerm_inj⟩
            · obtain ⟨w, hwmem, hzw⟩ := List.mem_flatMap.mp hz
              rcases h₁.2.2.2.2 w z (mem_varOccurrences_iff.mp hzw) with rfl | ⟨-, h | h⟩
              · exact hw z hwmem (hasVar_pairTerm.mpr (.inr hz'))
              · exact hd' z (.inl h) (.inr hz')
              · exact hsib z h hz'
            · obtain ⟨w, hw, hwx⟩ := exists_hasVar_of_hasVar_subst hx'
              exact List.mem_flatMap.mpr ⟨w, hx w (hasVar_pairTerm.mpr (.inr hw)),
                mem_varOccurrences_iff.mpr hwx⟩
  | @base c us hus ih =>
      intro hl t ht hd
      obtain ⟨hl₁, hsib⟩ := pmLinearTerm_argsTerm _ us
        (pmLinearTerm_ctorTerm (six_le_baseSymbol _) hl)
      rcases pmInT_base_cases ht with ⟨x, rfl, hx⟩ | ⟨c', ts, -, rfl, hts⟩
      · exact pmUnified_var_left hx (InTWith.base hus) hl (hd x rfl)
      · by_cases hcode : S.code c' = S.code c
        · obtain rfl : c' = c := S.code_injective hcode
          have hvar : ∀ (vs : Fin (S.args c').length → Term signature) (i) (z : Nat),
              (vs i).HasVar z → (baseTerm S c' vs).HasVar z := fun vs i z h =>
            ⟨⟨0, lt_arity_of_six_le (six_le_baseSymbol _)⟩, hasVar_argsTerm _ vs i h⟩
          rcases pmUnified_family (fun i => (S.args c').get i) ts us hts (fun i => ih i (hl₁ i))
              hsib (fun i j z hi hj => hd z (hvar ts i z hi) (hvar us j z hj)) _
              (Nat.le_refl _) with hno | ⟨θ, hθ, hkθ⟩
          · refine .inl fun ⟨σ, e⟩ => hno ⟨σ, fun i _ => ?_⟩
            rw [subst_baseTerm, subst_baseTerm] at e
            exact congrFun (baseTerm_args_eq e) i
          · refine .inr ⟨θ, hθ.mono (fun z ⟨i, _, hz⟩ => hz.imp (hvar ts i z) (hvar us i z))
              fun σ => ?_, hkθ.mono ?_ ?_⟩
            · show (∀ i : Fin (S.args c').length, i.val < (S.args c').length →
                  Term.subst σ (ts i) = Term.subst σ (us i)) ↔
                Term.subst σ (baseTerm S c' ts) = Term.subst σ (baseTerm S c' us)
              rw [subst_baseTerm, subst_baseTerm]
              exact ⟨fun h => congrArg _ (funext fun i => h i i.isLt),
                fun e i _ => congrFun (baseTerm_args_eq e) i⟩
            · rintro x ⟨i, -, h⟩
              exact hvar ts i x h
            · rintro x ⟨i, -, h⟩
              exact hvar us i x h
        · refine .inl fun ⟨σ, e⟩ => hcode ?_
          rw [subst_baseTerm, subst_baseTerm] at e
          exact congrArg S.code (baseTerm_ctor_eq e)

end Unifier

/-! ## Two contexts, joined -/

section Join

/-- **Two sort contexts under one, their variables apart** (support; ledger G3.PM): the variable
`2n` has the sort of `n` in the first context, and `2n + 1` that of `n` in the second. -/
def pmJoinCtx (Γ Γ' : SortCtx S) : SortCtx S :=
  fun n => if n % 2 = 0 then Γ (n / 2) else Γ' (n / 2)

/-- **Two substitutions under one** (support; ledger G3.PM): the first at the even variables, the
second at the odd ones, as `pmJoinCtx` joins their contexts. -/
def pmJoinSubst (σ σ' : Nat → Term signature) : Nat → Term signature :=
  fun n => if n % 2 = 0 then σ (n / 2) else σ' (n / 2)

variable {Γ Γ' : SortCtx S} {σ σ' : Nat → Term signature}

/-- (support; ledger S0.sorts) -/
theorem pmJoinCtx_left (Γ Γ' : SortCtx S) (n : Nat) : pmJoinCtx Γ Γ' (2 * n) = Γ n := by
  show (if 2 * n % 2 = 0 then Γ (2 * n / 2) else Γ' (2 * n / 2)) = Γ n
  rw [ite_eq_left (by omega), show 2 * n / 2 = n by omega]

/-- (support; ledger S0.sorts) -/
theorem pmJoinCtx_right (Γ Γ' : SortCtx S) (n : Nat) : pmJoinCtx Γ Γ' (2 * n + 1) = Γ' n := by
  show (if (2 * n + 1) % 2 = 0 then Γ ((2 * n + 1) / 2) else Γ' ((2 * n + 1) / 2)) = Γ' n
  rw [ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

/-- **A term of the first context, renamed `n ↦ 2n`, is a term of the joined context** (support;
ledger S0.sorts). -/
theorem pmInT_left {τ : CaseSort S.Base} {t : Term signature} (h : InT S Γ τ t) :
    InT S (pmJoinCtx Γ Γ') τ (Term.subst (fun n => .var (2 * n)) t) :=
  InTWith.subst h fun x _ hx => .var ⟨(pmJoinCtx_left Γ Γ' x).trans hx.1, hx.2⟩

/-- **A term of the second context, renamed `n ↦ 2n + 1`, is a term of the joined context**
(support; ledger S0.sorts). -/
theorem pmInT_right {τ : CaseSort S.Base} {t : Term signature} (h : InT S Γ' τ t) :
    InT S (pmJoinCtx Γ Γ') τ (Term.subst (fun n => .var (2 * n + 1)) t) :=
  InTWith.subst h fun x _ hx => .var ⟨(pmJoinCtx_right Γ Γ' x).trans hx.1, hx.2⟩

/-- **Two closed sorted substitutions, joined, are one of the joined context** (support; ledger
S0.sorts). -/
theorem pmJoinSubst_closedSorted (hσ : ClosedSorted S Γ σ) (hσ' : ClosedSorted S Γ' σ') :
    ClosedSorted S (pmJoinCtx Γ Γ') (pmJoinSubst σ σ') := by
  intro x s hx
  have hx' : (if x % 2 = 0 then Γ (x / 2) else Γ' (x / 2)) = some s := hx
  show IsValue S s (if x % 2 = 0 then σ (x / 2) else σ' (x / 2))
  by_cases h : x % 2 = 0
  · rw [ite_eq_left h] at hx' ⊢
    exact hσ _ s hx'
  · rw [ite_eq_right h] at hx' ⊢
    exact hσ' _ s hx'

/-- (support; ledger S0.sorts) The joined substitution undoes the first renaming. -/
theorem pmJoinSubst_subst_left (σ σ' : Nat → Term signature) (t : Term signature) :
    Term.subst (pmJoinSubst σ σ') (Term.subst (fun n => .var (2 * n)) t) = Term.subst σ t := by
  rw [SourceDualDescent.subst_subst]
  refine Term.subst_congr_hasVar _ _ fun x _ => ?_
  show (if 2 * x % 2 = 0 then σ (2 * x / 2) else σ' (2 * x / 2)) = σ x
  rw [ite_eq_left (by omega), show 2 * x / 2 = x by omega]

/-- (support; ledger S0.sorts) The joined substitution undoes the second renaming. -/
theorem pmJoinSubst_subst_right (σ σ' : Nat → Term signature) (t : Term signature) :
    Term.subst (pmJoinSubst σ σ') (Term.subst (fun n => .var (2 * n + 1)) t) =
      Term.subst σ' t := by
  rw [SourceDualDescent.subst_subst]
  refine Term.subst_congr_hasVar _ _ fun x _ => ?_
  show (if (2 * x + 1) % 2 = 0 then σ ((2 * x + 1) / 2) else σ' ((2 * x + 1) / 2)) = σ' x
  rw [ite_eq_right (by omega), show (2 * x + 1) / 2 = x by omega]

end Join

/-! ## Composing cells -/

section Compose

variable {A B C : CaseSort S.Base}

/-- **Two composites of one cell with two cells whose guards do not unify have guards that do
not unify** (support; ledger S0.H3c): were `πρ₁` and `πρ₂` to unify, the two substitutions would
agree on the variables of `π`, so on the output `t`, which they send to instances of the two
guards. No choice. -/
theorem pmComp_not_unifiable {π t π₁ π₂ g₁ g₂ : Term signature}
    (hvars : ∀ x, t.HasVar x → π.HasVar x) (hne : ¬ LocalisedStellar.Unifiable π₁ π₂)
    {ρ₁ ρ₁' ρ₂ ρ₂' : Nat → Term signature} (e₁ : g₁ = Term.subst ρ₁ π)
    (e₁' : Term.subst ρ₁ t = Term.subst ρ₁' π₁) (e₂ : g₂ = Term.subst ρ₂ π)
    (e₂' : Term.subst ρ₂ t = Term.subst ρ₂' π₂) : ¬ LocalisedStellar.Unifiable g₁ g₂ := by
  rintro ⟨α, β, e⟩
  rw [e₁, e₂, SourceDualDescent.subst_subst, SourceDualDescent.subst_subst] at e
  refine hne ⟨fun x => Term.subst α (ρ₁' x), fun x => Term.subst β (ρ₂' x), ?_⟩
  rw [← SourceDualDescent.subst_subst, ← SourceDualDescent.subst_subst, ← e₁', ← e₂',
    SourceDualDescent.subst_subst, SourceDualDescent.subst_subst]
  exact Term.subst_congr_hasVar _ _ fun x hx => eq_of_subst_eq_of_hasVar e (hvars x hx)

/-- **The composite of two cells** (support; ledger G3.PM; the review of #531, 6165264900, item 6):
for a cell `(Γ, π, t)`, `π ∈ T_A` linear and `t ∈ T_B` over its variables, and a cell
`(Γ', π', t')`, `π' ∈ T_B` linear and `t' ∈ T_C` over its variables, a list of at most one cell
`A → C`, with a linear guard that is an instance `πρ` of `π`, `tρ` being an instance of `π'`, and
an output over its guard's variables, whose relation is the composite of the two cells': `x` is
related to `z` when an instance of the first cell takes `x` to an instance of `π'` that the second
cell takes to `z`. The two cells are read under `pmJoinCtx Γ Γ'`, and `t` is unified with `π'`
(`pmUnified_of_linear`): no unifier gives no cell, the composite relation being empty; a principal
one, `θ`, gives the cell `(πθ, t'θ)`. No choice. -/
theorem pmCompCell {Γ Γ' : SortCtx S} {π t π' t' : Term signature} (hπ : InT S Γ A π)
    (hlinπ : LinearTerm π) (ht : InT S Γ B t) (hvars : ∀ x, t.HasVar x → π.HasVar x)
    (hπ' : InT S Γ' B π') (hlin : LinearTerm π') (ht' : InT S Γ' C t')
    (hvars' : ∀ x, t'.HasVar x → π'.HasVar x) :
    ∃ cs : List (SortCtx S × Term signature × Term signature),
      (∀ d ∈ cs, (InT S d.1 A d.2.1 ∧ LinearTerm d.2.1 ∧ InT S d.1 C d.2.2 ∧
          ∀ x, d.2.2.HasVar x → d.2.1.HasVar x) ∧
        ∃ ρ ρ', d.2.1 = Term.subst ρ π ∧ Term.subst ρ t = Term.subst ρ' π') ∧
      cs.Pairwise (fun d d' => ¬ LocalisedStellar.Unifiable d.2.1 d'.2.1) ∧
      ∀ x z, CellRel S cs x z ↔ ∃ σ, ClosedSorted S Γ σ ∧ Term.subst σ π = x ∧
        ∃ σ', ClosedSorted S Γ' σ' ∧ Term.subst σ' π' = Term.subst σ t ∧
          Term.subst σ' t' = z := by
  have hπL := pmInT_left (Γ' := Γ') hπ
  have htL := pmInT_left (Γ' := Γ') ht
  have hπR := pmInT_right (Γ := Γ) hπ'
  have htR := pmInT_right (Γ := Γ) ht'
  have hlinR : LinearTerm (Term.subst (fun n => .var (2 * n + 1)) π') :=
    pmLinearTerm_rename (fun a b h => by omega) hlin
  rcases pmUnified_of_linear hπR hlinR _ htL (fun z hz hz' => by
      obtain ⟨x, -, hx⟩ := exists_hasVar_of_hasVar_subst hz
      obtain ⟨y, -, hy⟩ := exists_hasVar_of_hasVar_subst hz'
      have h1 : 2 * x = z := hx
      have h2 : 2 * y + 1 = z := hy
      omega) with hno | ⟨θ, hθ, hkθ⟩
  · refine ⟨[], (fun _ h => nomatch h), List.Pairwise.nil, fun x z =>
      ⟨(fun ⟨_, h, _⟩ => nomatch h), ?_⟩⟩
    rintro ⟨σ, -, -, σ', -, e, -⟩
    exact (hno ⟨pmJoinSubst σ σ', by
      rw [pmJoinSubst_subst_left, pmJoinSubst_subst_right, e]⟩).elim
  · have hsol : Term.subst θ (Term.subst (fun n => .var (2 * n)) t) =
        Term.subst θ (Term.subst (fun n => .var (2 * n + 1)) π') := hθ.2.1
    have hlinG : LinearTerm (Term.subst θ (Term.subst (fun n => .var (2 * n)) π)) := by
      unfold LinearTerm
      rw [pmVarOccurrences_subst]
      refine hkθ _ (pmLinearTerm_rename (fun a b h => by omega) hlinπ) (fun w hw hw' => ?_)
        fun x hx => ?_
      · obtain ⟨a, -, ha⟩ := exists_hasVar_of_hasVar_subst (mem_varOccurrences_iff.mp hw)
        obtain ⟨b, -, hb⟩ := exists_hasVar_of_hasVar_subst hw'
        have h1 : 2 * a = w := ha
        have h2 : 2 * b + 1 = w := hb
        omega
      · obtain ⟨m, hm, hmx⟩ := exists_hasVar_of_hasVar_subst hx
        have hmx' : 2 * m = x := hmx
        subst hmx'
        exact mem_varOccurrences_iff.mpr
          (FreeTermLifts.hasVar_subst.mpr ⟨m, hvars m hm, rfl⟩)
    refine ⟨[(pmJoinCtx Γ Γ', Term.subst θ (Term.subst (fun n => .var (2 * n)) π),
      Term.subst θ (Term.subst (fun n => .var (2 * n + 1)) t'))], fun d hd => ?_,
      List.pairwise_singleton _ _, fun x z => ?_⟩
    · rw [List.mem_singleton.mp hd]
      refine ⟨⟨InTWith.subst hπL hθ.1, hlinG, InTWith.subst htR hθ.1, fun x hx => ?_⟩,
        fun n => θ (2 * n), fun n => θ (2 * n + 1), SourceDualDescent.subst_subst θ _ π,
        (SourceDualDescent.subst_subst θ _ t).symm.trans
          (hsol.trans (SourceDualDescent.subst_subst θ _ π'))⟩
      obtain ⟨w, hw, hwx⟩ := exists_hasVar_of_hasVar_subst hx
      obtain ⟨m, hm, hmw⟩ := exists_hasVar_of_hasVar_subst hw
      have hmw' : 2 * m + 1 = w := hmw
      subst hmw'
      have h1 : (Term.subst θ (Term.subst (fun n => .var (2 * n + 1)) π')).HasVar x :=
        FreeTermLifts.hasVar_subst.mpr ⟨2 * m + 1,
          FreeTermLifts.hasVar_subst.mpr ⟨m, hvars' m hm, rfl⟩, hwx⟩
      rw [← hsol] at h1
      obtain ⟨w', hw', hw'x⟩ := exists_hasVar_of_hasVar_subst h1
      obtain ⟨m', hm', hm'w⟩ := exists_hasVar_of_hasVar_subst hw'
      have hm'w' : 2 * m' = w' := hm'w
      subst hm'w'
      exact FreeTermLifts.hasVar_subst.mpr ⟨2 * m',
        FreeTermLifts.hasVar_subst.mpr ⟨m', hvars m' hm', rfl⟩, hw'x⟩
    · constructor
      · rintro ⟨d, hd, δ, hδ, hx, hz⟩
        obtain rfl := List.mem_singleton.mp hd
        subst hx hz
        have hval : ∀ n s, pmJoinCtx Γ Γ' n = some s → IsValue S s (Term.subst δ (θ n)) :=
          fun n s hn => isValue_subst_of_closedSorted hδ (hθ.1 n s ⟨hn, ⟨_, hδ n s hn⟩⟩)
        refine ⟨fun n => Term.subst δ (θ (2 * n)),
          fun n s hn => hval _ s ((pmJoinCtx_left Γ Γ' n).trans hn), ?_,
          fun n => Term.subst δ (θ (2 * n + 1)),
          fun n s hn => hval _ s ((pmJoinCtx_right Γ Γ' n).trans hn), ?_, ?_⟩
        · show _ = Term.subst δ (Term.subst θ (Term.subst (fun n => .var (2 * n)) π))
          rw [SourceDualDescent.subst_subst θ, SourceDualDescent.subst_subst δ]
          rfl
        · have e₁ : Term.subst (fun n => Term.subst δ (θ (2 * n + 1))) π' =
              Term.subst δ (Term.subst θ (Term.subst (fun n => .var (2 * n + 1)) π')) := by
            rw [SourceDualDescent.subst_subst θ, SourceDualDescent.subst_subst δ]
            rfl
          have e₂ : Term.subst (fun n => Term.subst δ (θ (2 * n))) t =
              Term.subst δ (Term.subst θ (Term.subst (fun n => .var (2 * n)) t)) := by
            rw [SourceDualDescent.subst_subst θ, SourceDualDescent.subst_subst δ]
            rfl
          rw [e₁, e₂, hsol]
        · show _ = Term.subst δ (Term.subst θ (Term.subst (fun n => .var (2 * n + 1)) t'))
          rw [SourceDualDescent.subst_subst θ, SourceDualDescent.subst_subst δ]
          rfl
      · rintro ⟨σ, hσ, rfl, σ', hσ', e, rfl⟩
        have hp := hθ.2.2.1 (pmJoinSubst σ σ') (show Term.subst (pmJoinSubst σ σ')
            (Term.subst (fun n => .var (2 * n)) t) = Term.subst (pmJoinSubst σ σ')
              (Term.subst (fun n => .var (2 * n + 1)) π') by
          rw [pmJoinSubst_subst_left, pmJoinSubst_subst_right, e])
        refine ⟨_, List.mem_singleton_self _, pmJoinSubst σ σ',
          pmJoinSubst_closedSorted hσ hσ', ?_, ?_⟩
        · show Term.subst (pmJoinSubst σ σ')
            (Term.subst θ (Term.subst (fun n => .var (2 * n)) π)) = Term.subst σ π
          rw [SourceDualDescent.subst_subst (pmJoinSubst σ σ') θ]
          exact (Term.subst_congr_hasVar _ _ fun z _ => hp z).trans
            (pmJoinSubst_subst_left σ σ' π)
        · show Term.subst (pmJoinSubst σ σ')
            (Term.subst θ (Term.subst (fun n => .var (2 * n + 1)) t')) = Term.subst σ' t'
          rw [SourceDualDescent.subst_subst (pmJoinSubst σ σ') θ]
          exact (Term.subst_congr_hasVar _ _ fun z _ => hp z).trans
            (pmJoinSubst_subst_right σ σ' t')

/-- **The composites of one cell with the cells of a list** (support; ledger G3.PM): for a cell
`(Γ, π, t)` and a list of cells `B → C` with linear, pairwise non-unifiable guards, a list of cells
`A → C` with linear, pairwise non-unifiable guards (`pmComp_not_unifiable`), each an instance of
`π` that comes from a cell of the list, whose relation takes an instance `πσ` to what the list's
relation takes `tσ` to. One composite (`pmCompCell`) for each cell of the list that the output
meets, in the list's order. No choice. -/
theorem pmCompCells_of_cell {Γ : SortCtx S} {π t : Term signature} (hπ : InT S Γ A π)
    (hlinπ : LinearTerm π) (ht : InT S Γ B t) (hvars : ∀ x, t.HasVar x → π.HasVar x) :
    ∀ cells' : List (SortCtx S × Term signature × Term signature),
      (∀ c ∈ cells', InT S c.1 B c.2.1 ∧ LinearTerm c.2.1 ∧ InT S c.1 C c.2.2 ∧
        ∀ x, c.2.2.HasVar x → c.2.1.HasVar x) →
      cells'.Pairwise (fun c c' => ¬ LocalisedStellar.Unifiable c.2.1 c'.2.1) →
      ∃ ds : List (SortCtx S × Term signature × Term signature),
        (∀ d ∈ ds, (InT S d.1 A d.2.1 ∧ LinearTerm d.2.1 ∧ InT S d.1 C d.2.2 ∧
            ∀ x, d.2.2.HasVar x → d.2.1.HasVar x) ∧
          ∃ c ∈ cells', ∃ ρ ρ', d.2.1 = Term.subst ρ π ∧
            Term.subst ρ t = Term.subst ρ' c.2.1) ∧
        ds.Pairwise (fun d d' => ¬ LocalisedStellar.Unifiable d.2.1 d'.2.1) ∧
        ∀ x z, CellRel S ds x z ↔ ∃ σ, ClosedSorted S Γ σ ∧ Term.subst σ π = x ∧
          CellRel S cells' (Term.subst σ t) z
  | [], _, _ => ⟨[], (fun _ h => nomatch h), List.Pairwise.nil, fun _ _ =>
      ⟨(fun ⟨_, h, _⟩ => nomatch h), fun ⟨_, _, _, _, h, _⟩ => nomatch h⟩⟩
  | c' :: rest, hcells, hpw => by
      obtain ⟨hc', hpw'⟩ := List.pairwise_cons.mp hpw
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hcells c' List.mem_cons_self
      obtain ⟨cs, hcs, hcsp, hcsr⟩ := pmCompCell hπ hlinπ ht hvars h₁ h₂ h₃ h₄
      obtain ⟨ds, hds, hdsp, hdsr⟩ := pmCompCells_of_cell hπ hlinπ ht hvars rest
        (fun c hc => hcells c (List.mem_cons_of_mem _ hc)) hpw'
      refine ⟨cs ++ ds, fun d hd => ?_,
        List.pairwise_append.mpr ⟨hcsp, hdsp, fun d hd d' hd' => ?_⟩, fun x z => ?_⟩
      · rcases List.mem_append.mp hd with h | h
        · obtain ⟨hq, ρ, ρ', e₁, e₂⟩ := hcs d h
          exact ⟨hq, c', List.mem_cons_self, ρ, ρ', e₁, e₂⟩
        · obtain ⟨hq, c, hc, ρ, ρ', e₁, e₂⟩ := hds d h
          exact ⟨hq, c, List.mem_cons_of_mem _ hc, ρ, ρ', e₁, e₂⟩
      · obtain ⟨-, ρ₁, ρ₁', e₁, e₁'⟩ := hcs d hd
        obtain ⟨-, c, hc, ρ₂, ρ₂', e₂, e₂'⟩ := hds d' hd'
        exact pmComp_not_unifiable hvars (hc' c hc) e₁ e₁' e₂ e₂'
      · rw [cellRel_append, hcsr, hdsr]
        constructor
        · rintro (⟨σ, hσ, rfl, σ', hσ', e, rfl⟩ | ⟨σ, hσ, rfl, c, hc, h⟩)
          · exact ⟨σ, hσ, rfl, c', List.mem_cons_self, σ', hσ', e, rfl⟩
          · exact ⟨σ, hσ, rfl, c, List.mem_cons_of_mem _ hc, h⟩
        · rintro ⟨σ, hσ, rfl, c, hc, σ', hσ', e, rfl⟩
          rcases List.mem_cons.mp hc with rfl | hc
          · exact .inl ⟨σ, hσ, rfl, σ', hσ', e, rfl⟩
          · exact .inr ⟨σ, hσ, rfl, c, hc, σ', hσ', e, rfl⟩

/-- **The composite of two presentations** (generated; ledger G3.PM, given S0.*; the review of
#531, 6165264900, item 6: "closure … separately via finite pattern composition"; IK report l. 312,
"PM is generated under composition"), over any sort signature: two lists of cells, `A → B` and
`B → C`, each with guards in its input type, linear and pairwise non-unifiable, and outputs in its
output type over their guards' variables, have a list of cells `A → C` of the same kind, each of
its guards an instance of a guard of the first list, whose relation is the relational composite
of the two lists' relations. Each cell of the composite comes from a cell of the first list and a
cell of the second whose guard meets the first's output (`pmCompCells_of_cell`), and the lists of
the first list's cells are put end to end (#525's `exists_refinement`). Exhaustiveness is not a
hypothesis: the guards of the composite are exhaustive when both lists' are, the relation being
the composite. No `HMGU`, no execution and no choice. -/
theorem pmCompPresentation {cells cells' : List (SortCtx S × Term signature × Term signature)}
    (hcells : ∀ c ∈ cells, InT S c.1 A c.2.1 ∧ LinearTerm c.2.1 ∧ InT S c.1 B c.2.2 ∧
      ∀ x, c.2.2.HasVar x → c.2.1.HasVar x)
    (hdis : DisjointFamily S (cells.map fun c => (c.1, c.2.1)))
    (hcells' : ∀ c ∈ cells', InT S c.1 B c.2.1 ∧ LinearTerm c.2.1 ∧ InT S c.1 C c.2.2 ∧
      ∀ x, c.2.2.HasVar x → c.2.1.HasVar x)
    (hdis' : DisjointFamily S (cells'.map fun c => (c.1, c.2.1))) :
    ∃ cells'' : List (SortCtx S × Term signature × Term signature),
      (∀ d ∈ cells'', (InT S d.1 A d.2.1 ∧ LinearTerm d.2.1 ∧ InT S d.1 C d.2.2 ∧
          ∀ x, d.2.2.HasVar x → d.2.1.HasVar x) ∧
        ∃ c ∈ cells, ∃ ρ, d.2.1 = Term.subst ρ c.2.1) ∧
      cells''.Pairwise (fun d d' => ¬ LocalisedStellar.Unifiable d.2.1 d'.2.1) ∧
      ∀ x z, (∃ y, CellRel S cells x y ∧ CellRel S cells' y z) ↔ CellRel S cells'' x z := by
  obtain ⟨cells'', h₁, h₂, h₃⟩ := exists_refinement
    (Q := fun d : SortCtx S × Term signature × Term signature =>
      InT S d.1 A d.2.1 ∧ LinearTerm d.2.1 ∧ InT S d.1 C d.2.2 ∧
        ∀ x, d.2.2.HasVar x → d.2.1.HasVar x)
    (pat := fun c : SortCtx S × Term signature × Term signature => c.2.1)
    (Rel := fun c x z => ∃ σ, ClosedSorted S c.1 σ ∧ Term.subst σ c.2.1 = x ∧
      CellRel S cells' (Term.subst σ c.2.2) z)
    cells (List.pairwise_map.mp hdis) fun c hc => by
      obtain ⟨ds, hds, hdsp, hdsr⟩ := pmCompCells_of_cell (C := C) (hcells c hc).1
        (hcells c hc).2.1 (hcells c hc).2.2.1 (hcells c hc).2.2.2 cells' hcells'
        (List.pairwise_map.mp hdis')
      exact ⟨ds, fun d hd => ⟨(hds d hd).1,
        let ⟨_, _, ρ, _, e, _⟩ := (hds d hd).2
        ⟨ρ, e⟩⟩, hdsp, fun x z => (hdsr x z).symm⟩
  refine ⟨cells'', h₁, h₂, fun x z => ?_⟩
  rw [← h₃]
  constructor
  · rintro ⟨y, ⟨c, hc, σ, hσ, rfl, rfl⟩, hyz⟩
    exact ⟨c, hc, σ, hσ, rfl, hyz⟩
  · rintro ⟨c, hc, σ, hσ, rfl, hyz⟩
    exact ⟨_, ⟨c, hc, σ, hσ, rfl, rfl⟩, hyz⟩

end Compose

end TranscendentalSyntax.MLL.CaseTyped.Naturals
