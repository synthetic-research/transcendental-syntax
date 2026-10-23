import TranscendentalSyntax.ExecutionRecolouring
import TranscendentalSyntax.PartialExecutionContraction

/-!
# Splitting a star

ES2022's proof of Lemma 4.18, in its ⊗/⅋ case, duplicates "the cut star for each pair"
of rays it links and relocates the atoms. This module makes the first step a transport
of executions: a star whose variable every link puts in one of two disjoint shapes is
replaced by its two instances, with equivalent executions.

**Two shapes** (`Shapes`): a binary plain symbol `·` and two distinct plain constants `l`
and `r`, giving the shapes `l·Y` and `r·Y`. The instance of a term along a branch `b`
replaces its variable `X` (`0`) by `b·X` (`Shapes.instantiate`), ray by ray for a star
(`Shapes.instantiateStar`).

**A split** (`RawConstellation.Splitting`): `R'` replaces the star `u` at the occurrence
`i` of `R` by its instances `u_l` at `i` and `u_r` at a new occurrence `j`, and keeps
every other star. The links must fix the branch:
- no ray of `u` is dual to a ray of `u`, so no edge joins two copies of `u`;
- every link of a ray of `u` **forces** a branch `b` (`Shapes.Forces`): every solution of
  its equation, placed at any two vertices, gives `X` the shape `b·_`. The ray of `u_b`
  keeps the link;
- every ray of `u_l` and of `u_r` is linkable, and `u` has a ray.

**Diagrams move across.**
- **Back** (`PresentedDiagram.unsplit`): each copy of `u_l` or `u_r` becomes a copy of
  `u`, with the same graph and ray positions. A link of `R'` is a link of `R`, since a
  ray of `u_b` is an instance of a ray of `u` (`SourceDualDescent.dual_of_subst`).
- **Forward** (`PresentedDiagram.splitWith`): given a branch for each vertex, each copy of
  `u` becomes a copy of `u_b`, provided the split rays of every edge stay dual
  (`PresentedDiagram.SplitsAlong`). The branches that a solution gives the copies of `u`
  qualify (`PresentedDiagram.splitsAlong_branchOf`): a link forces a branch, and the
  solution takes it.
- **Equations.** Stripping `b·` from the value of `X` at the copies of `u` turns the
  equations of a split diagram into those of the diagram
  (`PresentedDiagram.splitWith_satisfied_iff`). Putting it back does the converse
  (`PresentedDiagram.unsplit_satisfied_iff`).
- **Saturation**, by #185's criterion. A linkable port moves to a linkable port both ways
  (`RawConstellation.Splitting.rayLinkableAt_unsplit`, `rayLinkableAt_keep`,
  `rayLinkableAt_split`), so saturation is kept (`PresentedDiagram.splitWith_saturated`,
  `PresentedDiagram.unsplit_saturated`).
- **Branches.** In a saturated diagram over `R`, every ray of a copy of `u` is linked
  (`PresentedDiagram.portIncident_of_split`). So all solutions give a copy the same branch
  (`PresentedDiagram.exists_forced`, `PresentedDiagram.shaped_of_solution`), and
  isomorphic diagrams give corresponding copies the same branch
  (`PresentedDiagram.branchOf_iso`).

**The correct saturated classes correspond one to one**
(`RayInjectiveCorrectSaturatedDiagram.splitStarBijection`). A class splits along the branches
of any solution of any of its representatives
(`RayInjectiveCorrectSaturatedDiagram.splitStar_class`), and splitting and moving back are
inverse (`RayInjectiveCorrectSaturatedDiagram.unsplitStar_splitStar`,
`RayInjectiveCorrectSaturatedDiagram.splitStar_unsplitStar`).

**Corresponding classes have the same entry** (`rayInjectiveExecution_splitStar`). Stripping
`b·` from a principal solution gives a principal solution of the split diagram
(`PresentedDiagram.splitPrincipal`). The free rays are away from the copies of `u`, so
they are the same rays under the same values. The executions are therefore equivalent
presentations, multiplicities included (`rayInjectiveExecutionRaw_splitStar`), with the same
entries (`rayInjectiveExecutionEntries_splitStar`).

**Contexts** (`TermContext`). Replacing a ground context on both sides of a link keeps
its solutions (`SameLinkSolutions.replace_context`), since both equations say that the
fillings agree. This is how relocating an address, `p_x(b·□)` to `p_{x_b}(□)`, keeps
the solutions of the links, as a #205 recolouring requires.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU` for entries.
New implementation mathematics for ES2022 Lemma 4.18's ⊗/⅋ case (#135): the split is the
printed proof's duplicated cut star, one star for each branch, and the context lemma
serves its relocation of the atoms. Not here: the ⊗/⅋ instance for the translation of a
proof-structure (Def 4.17), and so no part of Lemma 4.18 itself.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Two shapes -/

/-- **Two shapes**, `l·Y` and `r·Y`: a binary plain symbol `·` and two distinct plain
constants `l` and `r`. The branch `true` is `l`, and `false` is `r`. -/
structure Shapes (σ : Signature) where
  /-- The binary symbol `·`. -/
  dot : Nat
  /-- The constant `l`. -/
  left : Nat
  /-- The constant `r`. -/
  right : Nat
  dot_arity : σ.arity dot = 2
  left_arity : σ.arity left = 0
  right_arity : σ.arity right = 0
  left_ne_right : left ≠ right

namespace Shapes

variable (sh : Shapes σ)

/-- The constant of a branch: `l` for `true`, `r` for `false`. -/
def constant : Bool → Nat
  | true => sh.left
  | false => sh.right

theorem constant_arity : ∀ b : Bool, σ.arity (sh.constant b) = 0
  | true => sh.left_arity
  | false => sh.right_arity

theorem constant_injective : ∀ {b b' : Bool}, sh.constant b = sh.constant b' → b = b'
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => absurd h sh.left_ne_right
  | false, true, h => absurd h.symm sh.left_ne_right

/-- A constant has no arguments. -/
theorem constant_args_eq {α : Sort _} (b : Bool)
    (f g : Fin (Head.arity (Head.plain (sh.constant b) : Head σ)) → α) : f = g :=
  funext fun m => absurd m.isLt (by
    have h0 : Head.arity (Head.plain (sh.constant b) : Head σ) = 0 := sh.constant_arity b
    omega)

/-- No arguments, for a constant. -/
def noArgs {α : Sort _} (b : Bool) :
    Fin (Head.arity (Head.plain (sh.constant b) : Head σ)) → α :=
  fun m => absurd m.isLt (by
    have h0 : Head.arity (Head.plain (sh.constant b) : Head σ) = 0 := sh.constant_arity b
    omega)

/-- The constant `l` or `r`, as a term. -/
def constTerm (b : Bool) : Term σ :=
  .app (.plain (sh.constant b)) (sh.noArgs b)

/-- `b·t`: `l·t` for `true`, `r·t` for `false`. -/
def term (b : Bool) (t : Term σ) : Term σ :=
  .app (.plain sh.dot) fun k => if k.val = 0 then sh.constTerm b else t

/-- The constant `l` or `r`, as a scoped term. -/
def constScoped {V : Type} (b : Bool) : ScopedTerm σ V :=
  .app (.plain (sh.constant b)) (sh.noArgs b)

/-- `b·t`, as a scoped term. -/
def shape {V : Type} (b : Bool) (t : ScopedTerm σ V) : ScopedTerm σ V :=
  .app (.plain sh.dot) fun k => if k.val = 0 then sh.constScoped b else t

theorem fromTerm_constTerm {V : Type} (v : V) (b : Bool) :
    ScopedTerm.fromTerm v (sh.constTerm b) = sh.constScoped b :=
  congrArg (ScopedTerm.app _) (sh.constant_args_eq b _ _)

theorem fromTerm_term {V : Type} (v : V) (b : Bool) (t : Term σ) :
    ScopedTerm.fromTerm v (sh.term b t) = sh.shape b (ScopedTerm.fromTerm v t) := by
  show ScopedTerm.app (.plain sh.dot)
      (fun k => ScopedTerm.fromTerm v (if k.val = 0 then sh.constTerm b else t)) =
    ScopedTerm.app (.plain sh.dot)
      (fun k => if k.val = 0 then sh.constScoped b else ScopedTerm.fromTerm v t)
  refine congrArg (ScopedTerm.app (.plain sh.dot)) (funext fun k => ?_)
  by_cases hk : k.val = 0
  · simp only [hk, ite_true]
    exact sh.fromTerm_constTerm v b
  · simp [hk]

theorem underlying_constTerm (b : Bool) : Term.underlying (sh.constTerm b) = sh.constTerm b :=
  congrArg (Term.app _) (sh.constant_args_eq b _ _)

theorem underlying_term (b : Bool) (t : Term σ) :
    Term.underlying (sh.term b t) = sh.term b (Term.underlying t) := by
  show Term.app (.plain sh.dot)
      (fun k => Term.underlying (if k.val = 0 then sh.constTerm b else t)) =
    Term.app (.plain sh.dot) (fun k => if k.val = 0 then sh.constTerm b else Term.underlying t)
  refine congrArg (Term.app (.plain sh.dot)) (funext fun k => ?_)
  by_cases hk : k.val = 0
  · simp only [hk, ite_true]
    exact sh.underlying_constTerm b
  · simp [hk]

theorem subst_constScoped {V : Type} (θ : V → Nat → ScopedTerm σ V) (b : Bool) :
    ScopedTerm.subst θ (sh.constScoped b) = sh.constScoped b :=
  congrArg (ScopedTerm.app _) (sh.constant_args_eq b _ _)

/-- **A substitution goes through a shape.** -/
theorem subst_shape {V : Type} (θ : V → Nat → ScopedTerm σ V) (b : Bool)
    (t : ScopedTerm σ V) :
    ScopedTerm.subst θ (sh.shape b t) = sh.shape b (ScopedTerm.subst θ t) := by
  show ScopedTerm.app (.plain sh.dot)
      (fun k => ScopedTerm.subst θ (if k.val = 0 then sh.constScoped b else t)) =
    ScopedTerm.app (.plain sh.dot)
      (fun k => if k.val = 0 then sh.constScoped b else ScopedTerm.subst θ t)
  refine congrArg (ScopedTerm.app (.plain sh.dot)) (funext fun k => ?_)
  by_cases hk : k.val = 0
  · simp only [hk, ite_true]
    exact sh.subst_constScoped θ b
  · simp [hk]

/-- **The shapes are injective and disjoint**: `b·t = b'·t'` only when `b = b'` and
`t = t'`. -/
theorem shape_inj {V : Type} {b b' : Bool} {t t' : ScopedTerm σ V}
    (h : sh.shape b t = sh.shape b' t') : b = b' ∧ t = t' := by
  have h' := eq_of_heq (ScopedTerm.app.inj h).2
  have k0 : 0 < Head.arity (Head.plain sh.dot : Head σ) := by
    show 0 < σ.arity sh.dot
    rw [sh.dot_arity]
    decide
  have k1 : 1 < Head.arity (Head.plain sh.dot : Head σ) := by
    show 1 < σ.arity sh.dot
    rw [sh.dot_arity]
    decide
  have h0 := congrFun h' ⟨0, k0⟩
  have h1 := congrFun h' ⟨1, k1⟩
  simp only [ite_true] at h0
  simp only [Nat.one_ne_zero, ite_false] at h1
  exact ⟨sh.constant_injective (Head.plain.inj (ScopedTerm.app.inj h0).1), h1⟩

/-- The argument under `·`, if the term is `x·t`; the term itself otherwise. -/
def strip {V : Type} : ScopedTerm σ V → ScopedTerm σ V
  | .app (.plain f) args =>
      if h : f = sh.dot then
        args ⟨1, by
          show 1 < σ.arity f
          rw [h, sh.dot_arity]
          decide⟩
      else .app (.plain f) args
  | t => t

@[simp] theorem strip_shape {V : Type} (b : Bool) (t : ScopedTerm σ V) :
    sh.strip (sh.shape b t) = t := by
  simp [strip, shape]

/-! ### Instances along a branch -/

/-- The substitution `X ↦ b·X` on the variable `0`, every other variable fixed. -/
def instSubst (b : Bool) : Nat → Term σ :=
  fun x => if x = 0 then sh.term b (.var 0) else .var x

/-- The **instance of a term along a branch**, `t[X := b·X]`. -/
def instantiate (b : Bool) (t : Term σ) : Term σ :=
  Term.subst (sh.instSubst b) t

/-- The instance of a star along a branch: every ray instantiated. -/
def instantiateStar (b : Bool) (u : RawStar σ) : RawStar σ :=
  ⟨u.1, fun k => sh.instantiate b (u.2 k)⟩

/-- **The equation of an instance, under the stripped substitution**: where `θ` gives
`X` at `v` the value `b·t` and `θ'` gives it `t`, agreeing on every other variable at
`v`, the instance at `v` under `θ'` is the term at `v` under `θ`. -/
theorem subst_fromTerm_instantiate {V : Type} {θ θ' : V → Nat → ScopedTerm σ V} {v : V}
    {b : Bool} (h0 : θ v 0 = sh.shape b (θ' v 0)) (hx : ∀ x, x ≠ 0 → θ' v x = θ v x)
    (t : Term σ) :
    ScopedTerm.subst θ' (ScopedTerm.fromTerm v (Term.underlying (sh.instantiate b t))) =
      ScopedTerm.subst θ (ScopedTerm.fromTerm v (Term.underlying t)) := by
  induction t with
  | var x =>
      by_cases hx0 : x = 0
      · subst hx0
        show ScopedTerm.subst θ'
            (ScopedTerm.fromTerm v (Term.underlying (sh.instSubst b 0))) = θ v 0
        simp only [instSubst, ite_true]
        rw [sh.underlying_term, sh.fromTerm_term, sh.subst_shape, h0]
        rfl
      · show ScopedTerm.subst θ'
            (ScopedTerm.fromTerm v (Term.underlying (sh.instSubst b x))) = θ v x
        simp only [instSubst, hx0, ite_false]
        exact hx x hx0
  | app head args ih =>
      show ScopedTerm.app (.plain head.underlying)
          (fun k => ScopedTerm.subst θ'
            (ScopedTerm.fromTerm v (Term.underlying (sh.instantiate b (args k))))) =
        ScopedTerm.app (.plain head.underlying)
          (fun k => ScopedTerm.subst θ (ScopedTerm.fromTerm v (Term.underlying (args k))))
      exact congrArg _ (funext ih)

end Shapes

/-- A substitution into a term at one vertex depends only on the substitution there. -/
theorem ScopedTerm.subst_fromTerm_congr {V : Type} {θ θ' : V → Nat → ScopedTerm σ V} {v : V}
    (h : ∀ x, θ v x = θ' v x) (t : Term σ) :
    ScopedTerm.subst θ (ScopedTerm.fromTerm v t) =
      ScopedTerm.subst θ' (ScopedTerm.fromTerm v t) := by
  induction t with
  | var x => exact h x
  | app head args ih =>
      show ScopedTerm.app head (fun k => ScopedTerm.subst θ (ScopedTerm.fromTerm v (args k))) =
        ScopedTerm.app head (fun k => ScopedTerm.subst θ' (ScopedTerm.fromTerm v (args k)))
      exact congrArg _ (funext ih)

/-! ## Contexts -/

/-- A **context**: a term with one hole, under plain symbols, each with given terms as
its other arguments. -/
inductive TermContext (σ : Signature) where
  | hole
  | app (f : Nat) (k : Fin (σ.arity f)) (args : Fin (σ.arity f) → Term σ)
      (inner : TermContext σ)

namespace TermContext

/-- Filling the hole. -/
def fill : TermContext σ → Term σ → Term σ
  | .hole, t => t
  | .app f k args inner, t =>
      .app (.plain f) fun m => if m.val = k.val then inner.fill t else args m

/-- A **ground** context: no variable in its other arguments. -/
def Ground : TermContext σ → Prop
  | .hole => True
  | .app _ k args inner => (∀ m, m ≠ k → ∀ x, ¬ (args m).HasVar x) ∧ inner.Ground

end TermContext

/-- A term with no variable is the same at every vertex. -/
theorem ScopedTerm.fromTerm_eq_of_noVar {V : Type} (v w : V) {t : Term σ}
    (h : ∀ x, ¬ t.HasVar x) : ScopedTerm.fromTerm v t = ScopedTerm.fromTerm w t := by
  induction t with
  | var y => exact absurd rfl (h y)
  | app head args ih =>
      show ScopedTerm.app head (fun m => ScopedTerm.fromTerm v (args m)) =
        ScopedTerm.app head (fun m => ScopedTerm.fromTerm w (args m))
      exact congrArg _ (funext fun m => ih m fun x hx => h x ⟨m, hx⟩)

/-- **A ground context on both sides of an equation can be peeled off**: the equation
between the filled terms has the solutions of the equation between the fillings. -/
theorem TermContext.satisfied_fill_iff {V : Type} {θ : V → Nat → ScopedTerm σ V} {v w : V}
    (C : TermContext σ) (hC : C.Ground) (a b : Term σ) :
    ScopedEquation.Satisfied θ
        ⟨ScopedTerm.fromTerm v (C.fill a), ScopedTerm.fromTerm w (C.fill b)⟩ ↔
      ScopedEquation.Satisfied θ ⟨ScopedTerm.fromTerm v a, ScopedTerm.fromTerm w b⟩ := by
  induction C with
  | hole => exact Iff.rfl
  | app f k args inner ih =>
      obtain ⟨hargs, hinner⟩ := hC
      show ScopedEquation.Satisfied θ
          ⟨.app (.plain f) fun m =>
              ScopedTerm.fromTerm v (if m.val = k.val then inner.fill a else args m),
            .app (.plain f) fun m =>
              ScopedTerm.fromTerm w (if m.val = k.val then inner.fill b else args m)⟩ ↔
        _
      rw [ScopedEquation.satisfied_app_iff]
      constructor
      · intro H
        have hk := H k
        simp only [ite_true] at hk
        exact (ih hinner).mp hk
      · intro H m
        by_cases hm : m.val = k.val
        · simp only [hm, ite_true]
          exact (ih hinner).mpr H
        · simp only [hm, ite_false]
          show ScopedTerm.subst θ (ScopedTerm.fromTerm v (args m)) =
            ScopedTerm.subst θ (ScopedTerm.fromTerm w (args m))
          rw [ScopedTerm.fromTerm_eq_of_noVar v w (hargs m fun he => hm (congrArg Fin.val he))]

/-- **Replacing a ground context on both sides of a link keeps its solutions**: when
the colour-erased terms are `C[a]` and `C[b]`, and `D[a]` and `D[b]`, for ground
contexts `C` and `D`, both equations say `a = b`. This is the clause on solutions of a
#205 recolouring that relocates an address, `p_x(b·□)` becoming `p_{x_b}(□)` on both
sides of a link. -/
theorem SameLinkSolutions.replace_context {r s r' s' a b : Term σ} {C D : TermContext σ}
    (hC : C.Ground) (hD : D.Ground) (hr : Term.underlying r = C.fill a)
    (hs : Term.underlying s = C.fill b) (hr' : Term.underlying r' = D.fill a)
    (hs' : Term.underlying s' = D.fill b) :
    SameLinkSolutions r s r' s' := by
  intro V v w θ
  rw [hr, hs, hr', hs']
  exact (C.satisfied_fill_iff hC a b).trans (D.satisfied_fill_iff hD a b).symm

/-! ## Splitting a star -/

/-- The link between `r` and `s` **forces the branch `b`**: every solution of their
equation, placed at any two vertices, gives `r`'s variable `X` (`0`) the value `b·t`
for some `t`. -/
def Shapes.Forces (sh : Shapes σ) (b : Bool) (r s : Term σ) : Prop :=
  ∀ (V : Type) (v w : V) (θ : V → Nat → ScopedTerm σ V),
    ScopedEquation.Satisfied θ ⟨ScopedTerm.fromTerm v (Term.underlying r),
      ScopedTerm.fromTerm w (Term.underlying s)⟩ → ∃ t, θ v 0 = sh.shape b t

/-- `R'` **splits** `R` at the occurrence `i`, along two shapes, with `j` the new
occurrence: the star `u` at `i` is replaced by its instances `u_l = u[X := l·X]` at
`i` and `u_r = u[X := r·X]` at `j`, and every other star stays. The links fix the
branch:
- no ray of `u` is dual to a ray of `u`;
- a link of a ray of `u` forces one branch `b`, and the ray of `u_b` keeps the link;
- every ray of `u_l` and of `u_r` is linkable;
- `u` has a ray. -/
structure RawConstellation.Splitting (R R' : RawConstellation σ) (S : Bool → Nat → Prop)
    (sh : Shapes σ) (i j : Nat) (u : RawStar σ) : Prop where
  /-- The new occurrence is not `i`. -/
  ne : i ≠ j
  /-- `u` is at `i` in `R`. -/
  at_i : R i = some u
  /-- `R` has nothing at `j`. -/
  at_j : R j = none
  /-- `u_l` is at `i` in `R'`. -/
  split_left : R' i = some (sh.instantiateStar true u)
  /-- `u_r` is at `j` in `R'`. -/
  split_right : R' j = some (sh.instantiateStar false u)
  /-- Every other star stays. -/
  other : ∀ k, k ≠ i → k ≠ j → R' k = R k
  /-- `u` has a ray. -/
  nonempty : 0 < u.1
  /-- No ray of `u` is dual to a ray of `u`. -/
  no_self : ∀ r s : IndexedRay R i, ¬ Dual S r.value s.value
  /-- A link of a ray of `u` forces a branch, and the ray of `u_b` keeps it. -/
  link : ∀ {k : Nat} (r : IndexedRay R i) (s : IndexedRay R k), Dual S r.value s.value →
    ∃ b, Dual S (sh.instantiate b r.value) s.value ∧ sh.Forces b r.value s.value
  /-- Every ray of `u_l` and of `u_r` is linkable. -/
  linkable : ∀ (b : Bool) (r : IndexedRay R i),
    ∃ (k : Nat) (s : IndexedRay R k), Dual S (sh.instantiate b r.value) s.value

/-- Where a split moves an occurrence, along the branch `b`: `i` to `i` for `l` and to
`j` for `r`; every other occurrence stays. -/
def splitLabel (i j : Nat) (b : Bool) (k : Nat) : Nat :=
  if k = i then (if b then i else j) else k

/-- And back: `j` to `i`; every other occurrence stays. -/
def unsplitLabel (i j : Nat) (k : Nat) : Nat :=
  if k = j then i else k

theorem unsplitLabel_splitLabel {i j k : Nat} (hij : i ≠ j) (hk : k ≠ j) (b : Bool) :
    unsplitLabel i j (splitLabel i j b k) = k := by
  by_cases hki : k = i
  · subst hki
    cases b <;> simp [splitLabel, unsplitLabel, hij]
  · simp [splitLabel, unsplitLabel, hki, hk]

theorem splitLabel_unsplitLabel {i j : Nat} (hij : i ≠ j) (k : Nat) :
    splitLabel i j (decide (k = i)) (unsplitLabel i j k) = k := by
  by_cases hkj : k = j
  · subst hkj
    simp [splitLabel, unsplitLabel, Ne.symm hij]
  · by_cases hki : k = i
    · subst hki
      simp [splitLabel, unsplitLabel, hkj]
    · simp [splitLabel, unsplitLabel, hkj, hki]

/-- A ray's star has as many rays as the star found at its occurrence. -/
theorem IndexedRay.count_eq_of_found {Φ : RawConstellation σ} {k : Nat} {s : RawStar σ}
    (r : IndexedRay Φ k) (hs : Φ k = some s) : r.count = s.1 :=
  congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))

/-- Two rays at equal occurrences and positions have the same value. -/
theorem IndexedRay.value_eq_of_eq {Φ : RawConstellation σ} {k k' : Nat} (hk : k = k')
    (r : IndexedRay Φ k) (s : IndexedRay Φ k') (hpos : r.index.val = s.index.val) :
    r.value = s.value := by
  subst hk
  exact IndexedRay.value_eq_of_position r s hpos

section Rays

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop} {sh : Shapes σ} {i j : Nat}
  {u : RawStar σ}

/-- A ray of `R` is not at `j`. -/
theorem RawConstellation.Splitting.ne_j (h : R.Splitting R' S sh i j u) {k : Nat}
    (r : IndexedRay R k) : k ≠ j := by
  rintro rfl
  have hf := r.found
  rw [h.at_j] at hf
  cases hf

/-- A **ray, split along the branch `b`**: the ray at the same position of the star its
occurrence moves to, instantiated along `b` if it is a ray of `u`. -/
def IndexedRay.split (h : R.Splitting R' S sh i j u) (b : Bool) {k : Nat}
    (r : IndexedRay R k) : IndexedRay R' (splitLabel i j b k) where
  count := r.count
  star := if k = i then fun m => sh.instantiate b (r.star m) else r.star
  found := by
    by_cases hk : k = i
    · subst hk
      have hu : u = ⟨r.count, r.star⟩ := Option.some.inj (h.at_i.symm.trans r.found)
      subst hu
      cases b
      · simp only [splitLabel, ite_true, Bool.false_eq_true, ite_false]
        exact h.split_right
      · simp only [splitLabel, ite_true]
        exact h.split_left
    · simp only [splitLabel, hk, ite_false]
      exact (h.other k hk (h.ne_j r)).trans r.found
  index := r.index

theorem IndexedRay.split_value (h : R.Splitting R' S sh i j u) (b : Bool) {k : Nat}
    (r : IndexedRay R k) :
    (r.split h b).value = if k = i then sh.instantiate b r.value else r.value := by
  by_cases hk : k = i
  · simp [IndexedRay.split, IndexedRay.value, hk]
  · simp [IndexedRay.split, IndexedRay.value, hk]

/-- A ray of `R` at an occurrence other than `i`, as a ray of `R'`. -/
def IndexedRay.keep (h : R.Splitting R' S sh i j u) {k : Nat} (r : IndexedRay R k)
    (hk : k ≠ i) : IndexedRay R' k where
  count := r.count
  star := r.star
  found := (h.other k hk (h.ne_j r)).trans r.found
  index := r.index

/-- The occurrence a split ray comes from occurs in `R`. -/
theorem RawConstellation.Splitting.occurs_unsplit (h : R.Splitting R' S sh i j u) {k : Nat}
    (hk : Occurs R' k) : Occurs R (unsplitLabel i j k) := by
  unfold Occurs at hk ⊢
  by_cases hkj : k = j
  · simp [unsplitLabel, hkj, h.at_i]
  · by_cases hki : k = i
    · simp [unsplitLabel, hki, h.at_i]
    · rw [h.other k hki hkj] at hk
      simpa [unsplitLabel, hkj] using hk

/-- The star an occurrence of `R'` comes from has as many rays. -/
theorem RawConstellation.Splitting.count_unsplit (h : R.Splitting R' S sh i j u) {k : Nat}
    (r : IndexedRay R' k) :
    (R.starAt ⟨unsplitLabel i j k, h.occurs_unsplit r.occurrence.property⟩).1 = r.count := by
  have key : ∀ (k' : Nat) (hk' : (R k').isSome) (s : RawStar σ), R k' = some s →
      R.starAt ⟨k', hk'⟩ = s := fun _ _ _ hs => Option.get_of_eq_some _ hs
  have hR : ∃ s : RawStar σ, R (unsplitLabel i j k) = some s ∧ s.1 = r.count := by
    by_cases hkj : k = j
    · have hf : R' j = some ⟨r.count, r.star⟩ := hkj ▸ r.found
      exact ⟨u, by simp [unsplitLabel, hkj, h.at_i],
        congrArg Sigma.fst (Option.some.inj (h.split_right.symm.trans hf))⟩
    · by_cases hki : k = i
      · have hf : R' i = some ⟨r.count, r.star⟩ := hki ▸ r.found
        exact ⟨u, by simp [unsplitLabel, hki, h.at_i],
          congrArg Sigma.fst (Option.some.inj (h.split_left.symm.trans hf))⟩
      · refine ⟨⟨r.count, r.star⟩, ?_, rfl⟩
        simp only [unsplitLabel, hkj, ite_false]
        exact (h.other k hki hkj).symm.trans r.found
  obtain ⟨s, hs, hc⟩ := hR
  exact (congrArg Sigma.fst (key _ _ s hs)).trans hc

/-- A **ray of `R'`, back in `R`**: the ray at the same position of the star its
occurrence comes from. -/
def IndexedRay.unsplit (h : R.Splitting R' S sh i j u) {k : Nat} (r : IndexedRay R' k) :
    IndexedRay R (unsplitLabel i j k) :=
  R.rayAt ⟨unsplitLabel i j k, h.occurs_unsplit r.occurrence.property⟩
    ⟨r.index.val, by rw [h.count_unsplit r]; exact r.index.isLt⟩

/-- **A ray of `R'` is its ray back in `R`, instantiated along its branch if it comes
from `u`.** -/
theorem IndexedRay.value_unsplit (h : R.Splitting R' S sh i j u) {k : Nat}
    (r : IndexedRay R' k) :
    r.value = if unsplitLabel i j k = i then sh.instantiate (decide (k = i)) (r.unsplit h).value
      else (r.unsplit h).value := by
  rw [← IndexedRay.split_value h]
  exact IndexedRay.value_eq_of_eq (splitLabel_unsplitLabel h.ne k).symm _ _ rfl

end Rays

/-! ## Links across a split -/

section Links

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop} {sh : Shapes σ} {i j : Nat}
  {u : RawStar σ}

/-- A shape is a plain term. -/
theorem Shapes.plain_term (sh : Shapes σ) (b : Bool) (t : Term σ) (ht : PlainTerm t) :
    PlainTerm (sh.term b t) :=
  PlainTerm.app sh.dot _ fun k => by
    by_cases hk : k.val = 0
    · simp only [hk, ite_true]
      exact PlainTerm.app (sh.constant b) _ fun m => absurd m.isLt (by
        have h0 : σ.arity (sh.constant b) = 0 := sh.constant_arity b
        omega)
    · simp only [hk, ite_false]
      exact ht

theorem Shapes.plain_instSubst (sh : Shapes σ) (b : Bool) (x : Nat) :
    PlainTerm (sh.instSubst b x) := by
  by_cases hx : x = 0
  · simp only [Shapes.instSubst, hx, ite_true]
    exact sh.plain_term b _ (PlainTerm.var 0)
  · simp only [Shapes.instSubst, hx, ite_false]
    exact PlainTerm.var x

/-- **Undoing an instance keeps a link**: a ray dual to an instance is dual to the
ray. -/
theorem Shapes.dual_of_instantiate (sh : Shapes σ) {b : Bool} {r s : Term σ}
    (hd : Dual S (sh.instantiate b r) s) : Dual S r s := by
  have hs : Dual S (Term.subst (sh.instSubst b) r) (Term.subst Term.var s) := by
    rw [Term.subst_var]
    exact hd
  exact SourceDualDescent.dual_of_subst S _ _ r s
    (HasSelectedColour.of_subst_plain (sh.plain_instSubst b) hd.1) hd.2.1 hs

/-- The substitution a ray of `R'` is an instance of its ray back in `R` by. -/
def splitSubst (sh : Shapes σ) (i j k : Nat) : Nat → Term σ :=
  if unsplitLabel i j k = i then sh.instSubst (decide (k = i)) else Term.var

theorem plain_splitSubst (sh : Shapes σ) (i j k x : Nat) : PlainTerm (splitSubst sh i j k x) := by
  unfold splitSubst
  by_cases hk : unsplitLabel i j k = i
  · simp only [hk, ite_true]
    exact sh.plain_instSubst _ x
  · simp only [hk, ite_false]
    exact PlainTerm.var x

theorem IndexedRay.value_unsplit_subst (h : R.Splitting R' S sh i j u) {k : Nat}
    (r : IndexedRay R' k) : r.value = Term.subst (splitSubst sh i j k) (r.unsplit h).value := by
  rw [IndexedRay.value_unsplit h r]
  by_cases hk : unsplitLabel i j k = i
  · simp only [hk, ite_true, splitSubst]
    rfl
  · simp only [hk, ite_false, splitSubst]
    exact (Term.subst_var _).symm

/-- **A link of `R'` is a link of `R`**, between the rays back. -/
theorem IndexedRay.dual_unsplit (h : R.Splitting R' S sh i j u) {k k' : Nat}
    (r : IndexedRay R' k) (s : IndexedRay R' k') (hd : Dual S r.value s.value) :
    Dual S (r.unsplit h).value (s.unsplit h).value := by
  rw [r.value_unsplit_subst h, s.value_unsplit_subst h] at hd
  exact SourceDualDescent.dual_of_subst S _ _ _ _
    (HasSelectedColour.of_subst_plain (plain_splitSubst sh i j k) hd.1)
    (HasSelectedColour.of_subst_plain (plain_splitSubst sh i j k') hd.2.1) hd

theorem RawConstellation.Splitting.link_of_eq (h : R.Splitting R' S sh i j u) {k k' : Nat}
    (hk : k = i) (r : IndexedRay R k) (s : IndexedRay R k') (hd : Dual S r.value s.value) :
    ∃ b, Dual S (sh.instantiate b r.value) s.value ∧ sh.Forces b r.value s.value := by
  subst hk
  exact h.link r s hd

theorem RawConstellation.Splitting.no_self_of_eq (h : R.Splitting R' S sh i j u) {k k' : Nat}
    (hk : k = i) (hk' : k' = i) (r : IndexedRay R k) (s : IndexedRay R k') :
    ¬ Dual S r.value s.value := by
  subst hk
  subst hk'
  exact h.no_self r s

/-- The ray of `u` at a position. -/
def RawConstellation.Splitting.uRay (h : R.Splitting R' S sh i j u) {pos : Nat}
    (hpos : pos < u.1) : IndexedRay R i where
  count := u.1
  star := u.2
  found := h.at_i
  index := ⟨pos, hpos⟩

/-- The ray at an occurrence and position is **linkable**: some ray is dual to it. -/
def RawConstellation.RayLinkableAt (R : RawConstellation σ) (S : Bool → Nat → Prop)
    (k pos : Nat) : Prop :=
  ∃ r : IndexedRay R k, r.index.val = pos ∧
    ∃ (k' : Nat) (s : IndexedRay R k'), Dual S r.value s.value

/-- **A port is linkable exactly when its ray is.** -/
theorem PresentedDiagram.linkable_iff (δ : PresentedDiagram R S)
    (p : RayPort δ.presentation.graph) :
    (presentedDiagramOver δ).Linkable p ↔
      R.RayLinkableAt S (δ.presentation.map.vertex p.vertex) p.position := by
  constructor
  · rintro ⟨out, d, hd, hk⟩
    cases out with
    | false =>
        have hd' : d.target = δ.presentation.map.vertex p.vertex := hd
        rw [← hd']
        exact ⟨d.right, hk, _, d.left, d.dual.symm⟩
    | true =>
        have hd' : d.source = δ.presentation.map.vertex p.vertex := hd
        rw [← hd']
        exact ⟨d.left, hk, _, d.right, d.dual⟩
  · rintro ⟨r, hr, k', s, hd⟩
    exact ⟨true, ⟨_, k', r, s, hd⟩, rfl, hr⟩

/-- **A linkable ray of `R'` is linkable back in `R`.** -/
theorem RawConstellation.Splitting.rayLinkableAt_unsplit (h : R.Splitting R' S sh i j u)
    {k pos : Nat} (hl : R'.RayLinkableAt S k pos) :
    R.RayLinkableAt S (unsplitLabel i j k) pos := by
  obtain ⟨r, hr, k', s, hd⟩ := hl
  exact ⟨r.unsplit h, hr, _, s.unsplit h, r.dual_unsplit h s hd⟩

/-- **A linkable ray of `R` away from `i` stays linkable in `R'`**: a link to a ray of
`u` is kept by the ray of `u_b` for its branch. -/
theorem RawConstellation.Splitting.rayLinkableAt_keep (h : R.Splitting R' S sh i j u)
    {k pos : Nat} (hk : k ≠ i) (hl : R.RayLinkableAt S k pos) : R'.RayLinkableAt S k pos := by
  obtain ⟨r, hr, k', s, hd⟩ := hl
  by_cases hk' : k' = i
  · obtain ⟨b, hb, -⟩ := h.link_of_eq hk' s r hd.symm
    refine ⟨r.keep h hk, hr, _, s.split h b, ?_⟩
    rw [IndexedRay.split_value]
    simp only [hk', ite_true]
    exact hb.symm
  · exact ⟨r.keep h hk, hr, k', s.keep h hk', hd⟩

/-- **The rays of `u` are linkable in `R`.** -/
theorem RawConstellation.Splitting.rayLinkableAt_u (h : R.Splitting R' S sh i j u) {pos : Nat}
    (hpos : pos < u.1) : R.RayLinkableAt S i pos := by
  obtain ⟨k, s, hd⟩ := h.linkable true (h.uRay hpos)
  exact ⟨h.uRay hpos, rfl, k, s, sh.dual_of_instantiate hd⟩

/-- **The rays of `u_l` and `u_r` are linkable in `R'`.** -/
theorem RawConstellation.Splitting.rayLinkableAt_split (h : R.Splitting R' S sh i j u)
    (b : Bool) {pos : Nat} (hpos : pos < u.1) : R'.RayLinkableAt S (splitLabel i j b i) pos := by
  obtain ⟨k, s, hd⟩ := h.linkable b (h.uRay hpos)
  have hk : k ≠ i := fun hk => h.no_self_of_eq rfl hk (h.uRay hpos) s (sh.dual_of_instantiate hd)
  refine ⟨(h.uRay hpos).split h b, rfl, k, s.keep h hk, ?_⟩
  rw [IndexedRay.split_value]
  simp only [ite_true]
  exact hd

end Links

/-! ## Substitutions along the branches -/

namespace Shapes

/-- At the vertices in `P`, `X` has the shape of the vertex's branch. -/
def Shaped (sh : Shapes σ) {V : Type} (P : V → Prop) (br : V → Bool)
    (θ : V → Nat → ScopedTerm σ V) : Prop :=
  ∀ v, P v → ∃ t, θ v 0 = sh.shape (br v) t

variable (sh : Shapes σ) {V : Type} (P : V → Prop) [DecidablePred P]

/-- `b·` stripped from the value of `X` at the vertices in `P`. -/
def stripAt (θ : V → Nat → ScopedTerm σ V) : V → Nat → ScopedTerm σ V :=
  fun v x => if P v ∧ x = 0 then sh.strip (θ v 0) else θ v x

/-- `b·` put on the value of `X` at the vertices in `P`, with `b` their branch. -/
def shapeAt (br : V → Bool) (θ : V → Nat → ScopedTerm σ V) :
    V → Nat → ScopedTerm σ V :=
  fun v x => if P v ∧ x = 0 then sh.shape (br v) (θ v 0) else θ v x

variable {P}

theorem stripAt_of_not (θ : V → Nat → ScopedTerm σ V) {v : V} (hv : ¬ P v) (x : Nat) :
    sh.stripAt P θ v x = θ v x := by
  simp [stripAt, hv]

theorem stripAt_of_ne (θ : V → Nat → ScopedTerm σ V) {v : V} {x : Nat} (hx : x ≠ 0) :
    sh.stripAt P θ v x = θ v x := by
  simp [stripAt, hx]

theorem stripAt_zero {br : V → Bool} {θ : V → Nat → ScopedTerm σ V}
    (hθ : sh.Shaped P br θ)
    {v : V} (hv : P v) : θ v 0 = sh.shape (br v) (sh.stripAt P θ v 0) := by
  obtain ⟨t, ht⟩ := hθ v hv
  simp [stripAt, hv, ht]

theorem shapeAt_of_not (br : V → Bool) (θ : V → Nat → ScopedTerm σ V) {v : V} (hv : ¬ P v)
    (x : Nat) : sh.shapeAt P br θ v x = θ v x := by
  simp [shapeAt, hv]

theorem shapeAt_of_ne (br : V → Bool) (θ : V → Nat → ScopedTerm σ V) {v : V} {x : Nat}
    (hx : x ≠ 0) : sh.shapeAt P br θ v x = θ v x := by
  simp [shapeAt, hx]

theorem shapeAt_zero (br : V → Bool) (θ : V → Nat → ScopedTerm σ V) {v : V} (hv : P v) :
    sh.shapeAt P br θ v 0 = sh.shape (br v) (θ v 0) := by
  simp [shapeAt, hv]

theorem shaped_shapeAt (br : V → Bool) (θ : V → Nat → ScopedTerm σ V) :
    sh.Shaped P br (sh.shapeAt P br θ) :=
  fun _ hv => ⟨_, sh.shapeAt_zero br θ hv⟩

theorem stripAt_shapeAt (br : V → Bool) (θ : V → Nat → ScopedTerm σ V) :
    sh.stripAt P (sh.shapeAt P br θ) = θ := by
  funext v x
  by_cases hv : P v ∧ x = 0
  · obtain ⟨hv, rfl⟩ := hv
    simp [stripAt, shapeAt, hv]
  · simp only [stripAt, hv, ite_false, shapeAt]

theorem stripAt_of_not_and (θ : V → Nat → ScopedTerm σ V) {v : V} {x : Nat}
    (hvx : ¬ (P v ∧ x = 0)) : sh.stripAt P θ v x = θ v x := by
  unfold stripAt
  rw [ite_eq_right hvx]

theorem shapeAt_of_not_and (br : V → Bool) (θ : V → Nat → ScopedTerm σ V) {v : V} {x : Nat}
    (hvx : ¬ (P v ∧ x = 0)) : sh.shapeAt P br θ v x = θ v x := by
  unfold shapeAt
  rw [ite_eq_right hvx]

/-- The branch a substitution gives a vertex: `l` when its value of `X` is `l·t`. -/
noncomputable def branchOf (θ : V → Nat → ScopedTerm σ V) (v : V) : Bool :=
  @decide (∃ t, θ v 0 = sh.shape true t) (Classical.propDecidable _)

theorem branchOf_eq {θ : V → Nat → ScopedTerm σ V} {v : V} {b : Bool} {t : ScopedTerm σ V}
    (hθ : θ v 0 = sh.shape b t) : sh.branchOf θ v = b := by
  cases b
  · exact @decide_eq_false _ (Classical.propDecidable _) fun ⟨_, ht'⟩ =>
      Bool.noConfusion (sh.shape_inj (hθ.symm.trans ht')).1
  · exact @decide_eq_true _ (Classical.propDecidable _) ⟨t, hθ⟩

end Shapes

/-! ## Diagrams across a split -/

section Diagrams

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop} {sh : Shapes σ} {i j : Nat}
  {u : RawStar σ}

/-- An occurrence of `R` is not `j`. -/
theorem RawConstellation.Splitting.ne_j_of_occurs (h : R.Splitting R' S sh i j u) {k : Nat}
    (hk : Occurs R k) : k ≠ j := by
  rintro rfl
  unfold Occurs at hk
  rw [h.at_j] at hk
  cases hk

/-- An occurrence moved by a split occurs. -/
theorem RawConstellation.Splitting.occurs_split (h : R.Splitting R' S sh i j u) (b : Bool)
    {k : Nat} (hk : Occurs R k) : Occurs R' (splitLabel i j b k) := by
  by_cases hki : k = i
  · unfold Occurs
    cases b <;> simp [splitLabel, hki, h.split_left, h.split_right]
  · have hkj := h.ne_j_of_occurs hk
    unfold Occurs at hk ⊢
    simp only [splitLabel, hki, ite_false]
    rw [h.other k hki hkj]
    exact hk

/-- A ray at an occurrence equal to another, as a ray there. -/
def IndexedRay.castOcc {Φ : RawConstellation σ} {k k' : Nat} (hk : k = k') (r : IndexedRay Φ k) :
    IndexedRay Φ k' :=
  hk ▸ r

@[simp] theorem IndexedRay.castOcc_index {Φ : RawConstellation σ} {k k' : Nat} (hk : k = k')
    (r : IndexedRay Φ k) : (r.castOcc hk).index.val = r.index.val := by
  subst hk
  rfl

/-- A **dependency edge, back in `R`.** -/
def DependencyEdge.unsplit (h : R.Splitting R' S sh i j u) (d : DependencyEdge R' S) :
    DependencyEdge R S where
  source := unsplitLabel i j d.source
  target := unsplitLabel i j d.target
  left := d.left.unsplit h
  right := d.right.unsplit h
  dual := d.left.dual_unsplit h d.right d.dual

/-- A **diagram over `R'`, back in `R`**: the same graph and ray positions, each vertex
labelled `j` relabelled `i`. -/
def PresentedDiagram.unsplit (h : R.Splitting R' S sh i j u) (δ : PresentedDiagram R' S) :
    PresentedDiagram R S where
  presentation :=
    { graph := δ.presentation.graph
      map :=
        { vertex := fun v => unsplitLabel i j (δ.presentation.map.vertex v)
          vertexDefined := fun v => h.occurs_unsplit (δ.presentation.map.vertexDefined v)
          edge := fun e => (δ.presentation.map.edge e).unsplit h
          preservesSource := fun e =>
            congrArg (unsplitLabel i j) (δ.presentation.map.preservesSource e)
          preservesTarget := fun e =>
            congrArg (unsplitLabel i j) (δ.presentation.map.preservesTarget e) } }
  connected := δ.connected
  rayLinksSimple := δ.rayLinksSimple

/-- A **dependency edge, split** along the branches of its ends, given that the split
rays are still dual. -/
def DependencyEdge.split (h : R.Splitting R' S sh i j u) (d : DependencyEdge R S)
    (b b' : Bool) (hd : Dual S (d.left.split h b).value (d.right.split h b').value) :
    DependencyEdge R' S where
  source := splitLabel i j b d.source
  target := splitLabel i j b' d.target
  left := d.left.split h b
  right := d.right.split h b'
  dual := hd

/-- Along the branches `br` of the vertices, the split rays of every edge of `δ` are
dual. -/
def PresentedDiagram.SplitsAlong (h : R.Splitting R' S sh i j u) (δ : PresentedDiagram R S)
    (br : Fin δ.presentation.graph.vertexCount → Bool) : Prop :=
  ∀ e, Dual S
    ((δ.presentation.map.edge e).left.split h (br (δ.presentation.graph.source e))).value
    ((δ.presentation.map.edge e).right.split h (br (δ.presentation.graph.target e))).value

/-- A **diagram over `R`, split** along the branches `br` of its vertices: the same
graph and ray positions, each vertex labelled `i` relabelled `i` or `j` by its branch. -/
def PresentedDiagram.splitWith (h : R.Splitting R' S sh i j u) (δ : PresentedDiagram R S)
    (br : Fin δ.presentation.graph.vertexCount → Bool) (hbr : δ.SplitsAlong h br) :
    PresentedDiagram R' S where
  presentation :=
    { graph := δ.presentation.graph
      map :=
        { vertex := fun v => splitLabel i j (br v) (δ.presentation.map.vertex v)
          vertexDefined := fun v => h.occurs_split (br v) (δ.presentation.map.vertexDefined v)
          edge := fun e => (δ.presentation.map.edge e).split h
            (br (δ.presentation.graph.source e)) (br (δ.presentation.graph.target e)) (hbr e)
          preservesSource := fun e => by
            show splitLabel i j _ (δ.presentation.map.edge e).source = _
            rw [δ.presentation.map.preservesSource e]
          preservesTarget := fun e => by
            show splitLabel i j _ (δ.presentation.map.edge e).target = _
            rw [δ.presentation.map.preservesTarget e] } }
  connected := δ.connected
  rayLinksSimple := δ.rayLinksSimple

/-! ### Ports -/

theorem PresentedDiagram.splitWith_portAvailable_iff (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S) (br : Fin δ.presentation.graph.vertexCount → Bool)
    (hbr : δ.SplitsAlong h br) (p : RayPort δ.presentation.graph) :
    PortAvailable (presentedDiagramOver (δ.splitWith h br hbr)) p ↔
      PortAvailable (presentedDiagramOver δ) p := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := (presentedDiagramOver (δ.splitWith h br hbr)).rawRayAtAvailablePort p hp
    refine portAvailable_of_ray (presentedDiagramOver δ) p
      ((r.unsplit h).castOcc (unsplitLabel_splitLabel h.ne
        (h.ne_j_of_occurs (δ.presentation.map.vertexDefined p.vertex)) _)) ?_
    exact (IndexedRay.castOcc_index _ _).trans hr
  · intro hp
    obtain ⟨r, hr⟩ := (presentedDiagramOver δ).rawRayAtAvailablePort p hp
    exact portAvailable_of_ray (presentedDiagramOver (δ.splitWith h br hbr)) p
      (r.split h (br p.vertex)) hr

theorem PresentedDiagram.unsplit_portAvailable_iff (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R' S) (p : RayPort δ.presentation.graph) :
    PortAvailable (presentedDiagramOver (δ.unsplit h)) p ↔
      PortAvailable (presentedDiagramOver δ) p := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := (presentedDiagramOver (δ.unsplit h)).rawRayAtAvailablePort p hp
    refine portAvailable_of_ray (presentedDiagramOver δ) p
      ((r.split h (decide (δ.presentation.map.vertex p.vertex = i))).castOcc
        (splitLabel_unsplitLabel h.ne _)) ?_
    exact (IndexedRay.castOcc_index _ _).trans hr
  · intro hp
    obtain ⟨r, hr⟩ := (presentedDiagramOver δ).rawRayAtAvailablePort p hp
    exact portAvailable_of_ray (presentedDiagramOver (δ.unsplit h)) p (r.unsplit h) hr

/-! ### Equations -/

/-- **At an end of an edge, the split ray under the stripped substitution is the ray
under the substitution.** -/
theorem PresentedDiagram.subst_split_end (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S) (br : Fin δ.presentation.graph.vertexCount → Bool)
    (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hθ : sh.Shaped (fun v => δ.presentation.map.vertex v = i) br θ)
    (v : Fin δ.presentation.graph.vertexCount) {k : Nat}
    (hk : k = δ.presentation.map.vertex v) (r : IndexedRay R k) :
    ScopedTerm.subst (sh.stripAt (fun v => δ.presentation.map.vertex v = i) θ)
        (ScopedTerm.fromTerm v (Term.underlying (r.split h (br v)).value)) =
      ScopedTerm.subst θ (ScopedTerm.fromTerm v (Term.underlying r.value)) := by
  rw [IndexedRay.split_value]
  by_cases hki : k = i
  · rw [ite_eq_left hki]
    have hv : δ.presentation.map.vertex v = i := hk.symm.trans hki
    exact sh.subst_fromTerm_instantiate (sh.stripAt_zero hθ hv)
      (fun x hx => sh.stripAt_of_ne θ hx) r.value
  · rw [ite_eq_right hki]
    have hv : ¬ δ.presentation.map.vertex v = i := fun hv => hki (hk.trans hv)
    exact ScopedTerm.subst_fromTerm_congr (fun x => sh.stripAt_of_not θ hv x) _

/-- **The equations of a split diagram, under the stripped substitution, are those of
the diagram.** -/
theorem PresentedDiagram.splitWith_satisfied_iff (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S) (br : Fin δ.presentation.graph.vertexCount → Bool)
    (hbr : δ.SplitsAlong h br)
    (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hθ : sh.Shaped (fun v => δ.presentation.map.vertex v = i) br θ)
    (e : Fin δ.presentation.graph.edgeCount) :
    ScopedEquation.Satisfied (sh.stripAt (fun v => δ.presentation.map.vertex v = i) θ)
        ((presentedDiagramOver (δ.splitWith h br hbr)).underlyingEquation e) ↔
      ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e) := by
  show ScopedTerm.subst _ (ScopedTerm.fromTerm (δ.presentation.graph.source e)
        (Term.underlying ((δ.presentation.map.edge e).left.split h
          (br (δ.presentation.graph.source e))).value)) =
      ScopedTerm.subst _ (ScopedTerm.fromTerm (δ.presentation.graph.target e)
        (Term.underlying ((δ.presentation.map.edge e).right.split h
          (br (δ.presentation.graph.target e))).value)) ↔
    ScopedTerm.subst θ (ScopedTerm.fromTerm (δ.presentation.graph.source e)
        (Term.underlying (δ.presentation.map.edge e).left.value)) =
      ScopedTerm.subst θ (ScopedTerm.fromTerm (δ.presentation.graph.target e)
        (Term.underlying (δ.presentation.map.edge e).right.value))
  rw [δ.subst_split_end h br θ hθ _ (δ.presentation.map.preservesSource e),
    δ.subst_split_end h br θ hθ _ (δ.presentation.map.preservesTarget e)]

/-- **And the equations of a split diagram are those of the diagram, under the shaped
substitution.** -/
theorem PresentedDiagram.splitWith_satisfied_iff_shapeAt (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S) (br : Fin δ.presentation.graph.vertexCount → Bool)
    (hbr : δ.SplitsAlong h br)
    (η : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (e : Fin δ.presentation.graph.edgeCount) :
    ScopedEquation.Satisfied η
        ((presentedDiagramOver (δ.splitWith h br hbr)).underlyingEquation e) ↔
      ScopedEquation.Satisfied (sh.shapeAt (fun v => δ.presentation.map.vertex v = i) br η)
        ((presentedDiagramOver δ).underlyingEquation e) := by
  have := δ.splitWith_satisfied_iff h br hbr _ (sh.shaped_shapeAt br η) e
  rwa [sh.stripAt_shapeAt] at this

/-- The branches of the vertices of a diagram over `R'`: `l` at `i`. -/
def PresentedDiagram.branches (δ : PresentedDiagram R' S) (i : Nat) :
    Fin δ.presentation.graph.vertexCount → Bool :=
  fun v => decide (δ.presentation.map.vertex v = i)

/-- **At an end of an edge, the ray back under the shaped substitution is the ray
under the substitution.** -/
theorem PresentedDiagram.subst_unsplit_end (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R' S)
    (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (v : Fin δ.presentation.graph.vertexCount) {k : Nat}
    (hk : k = δ.presentation.map.vertex v) (r : IndexedRay R' k) :
    ScopedTerm.subst (sh.shapeAt (fun v => unsplitLabel i j (δ.presentation.map.vertex v) = i)
        (δ.branches i) θ) (ScopedTerm.fromTerm v (Term.underlying (r.unsplit h).value)) =
      ScopedTerm.subst θ (ScopedTerm.fromTerm v (Term.underlying r.value)) := by
  rw [IndexedRay.value_unsplit h r]
  by_cases hu : unsplitLabel i j k = i
  · rw [ite_eq_left hu]
    have hv : unsplitLabel i j (δ.presentation.map.vertex v) = i := hk ▸ hu
    have hb : decide (k = i) = δ.branches i v := by
      show decide (k = i) = decide (δ.presentation.map.vertex v = i)
      rw [hk]
    rw [hb]
    exact (sh.subst_fromTerm_instantiate (sh.shapeAt_zero (δ.branches i) θ hv)
      (fun x hx => (sh.shapeAt_of_ne (δ.branches i) θ hx).symm) _).symm
  · rw [ite_eq_right hu]
    have hv : ¬ unsplitLabel i j (δ.presentation.map.vertex v) = i := fun hv => hu (hk ▸ hv)
    exact ScopedTerm.subst_fromTerm_congr (fun x => sh.shapeAt_of_not (δ.branches i) θ hv x) _

/-- **The equations of a diagram back in `R`, under the shaped substitution, are those
of the diagram.** -/
theorem PresentedDiagram.unsplit_satisfied_iff (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R' S)
    (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (e : Fin δ.presentation.graph.edgeCount) :
    ScopedEquation.Satisfied
        (sh.shapeAt (fun v => unsplitLabel i j (δ.presentation.map.vertex v) = i)
          (δ.branches i) θ)
        ((presentedDiagramOver (δ.unsplit h)).underlyingEquation e) ↔
      ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e) := by
  show ScopedTerm.subst _ (ScopedTerm.fromTerm (δ.presentation.graph.source e)
        (Term.underlying ((δ.presentation.map.edge e).left.unsplit h).value)) =
      ScopedTerm.subst _ (ScopedTerm.fromTerm (δ.presentation.graph.target e)
        (Term.underlying ((δ.presentation.map.edge e).right.unsplit h).value)) ↔
    ScopedTerm.subst θ (ScopedTerm.fromTerm (δ.presentation.graph.source e)
        (Term.underlying (δ.presentation.map.edge e).left.value)) =
      ScopedTerm.subst θ (ScopedTerm.fromTerm (δ.presentation.graph.target e)
        (Term.underlying (δ.presentation.map.edge e).right.value))
  rw [δ.subst_unsplit_end h θ _ (δ.presentation.map.preservesSource e),
    δ.subst_unsplit_end h θ _ (δ.presentation.map.preservesTarget e)]

/-- **A diagram back in `R` is correct when the diagram is.** -/
theorem PresentedDiagram.unsplit_correct (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R' S) (hc : (presentedDiagramOver δ).correct2022) :
    (presentedDiagramOver (δ.unsplit h)).correct2022 := by
  obtain ⟨θ, hθ⟩ := hc
  exact ⟨_, fun e => (δ.unsplit_satisfied_iff h θ e).mpr (hθ e)⟩

/-! ### Saturation -/

/-- **A split diagram is saturated when the diagram is**: a linkable port of the split
diagram is linkable in the diagram. -/
theorem PresentedDiagram.splitWith_saturated (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S) (br : Fin δ.presentation.graph.vertexCount → Bool)
    (hbr : δ.SplitsAlong h br) (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S)) :
    RayInjectiveSaturated
      (⟨sourceDiagramOf (presentedDiagramOver (δ.splitWith h br hbr)), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R') S) := by
  refine (rayInjectiveSaturated_iff_not_linkable
    (presentedDiagramOver (δ.splitWith h br hbr)) hi).mpr fun p hp hl => ?_
  have hl' : R'.RayLinkableAt S
      (splitLabel i j (br p.vertex) (δ.presentation.map.vertex p.vertex)) p.position :=
    ((δ.splitWith h br hbr).linkable_iff p).mp hl
  have hback := h.rayLinkableAt_unsplit hl'
  rw [unsplitLabel_splitLabel h.ne
    (h.ne_j_of_occurs (δ.presentation.map.vertexDefined p.vertex))] at hback
  exact (rayInjectiveSaturated_iff_not_linkable _ hi).mp hsat p hp ((δ.linkable_iff p).mpr hback)

/-- **A diagram back in `R` is saturated when the diagram is**: a linkable port back in
`R` is linkable in the diagram, at a ray of `u_l` or `u_r` since those are linkable,
and elsewhere since a link to `u` is kept by `u_l` or `u_r`. -/
theorem PresentedDiagram.unsplit_saturated (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R' S) (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R') S)) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (δ.unsplit h)), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S) := by
  refine (rayInjectiveSaturated_iff_not_linkable
    (presentedDiagramOver (δ.unsplit h)) hi).mpr fun p hp hl => ?_
  have hl' : R.RayLinkableAt S (unsplitLabel i j (δ.presentation.map.vertex p.vertex))
      p.position := ((δ.unsplit h).linkable_iff p).mp hl
  apply (rayInjectiveSaturated_iff_not_linkable _ hi).mp hsat p hp
  refine (δ.linkable_iff p).mpr ?_
  by_cases hu : unsplitLabel i j (δ.presentation.map.vertex p.vertex) = i
  · obtain ⟨r, hr, -⟩ := hl'
    have hc : r.count = u.1 := r.count_eq_of_found (by rw [hu]; exact h.at_i)
    have hpos : p.position < u.1 := by
      have := r.index.isLt
      omega
    have hl'' := h.rayLinkableAt_split (decide (δ.presentation.map.vertex p.vertex = i)) hpos
    have heq : splitLabel i j (decide (δ.presentation.map.vertex p.vertex = i)) i =
        δ.presentation.map.vertex p.vertex := by
      have := splitLabel_unsplitLabel h.ne (δ.presentation.map.vertex p.vertex)
      rwa [hu] at this
    rwa [heq] at hl''
  · have hkj : δ.presentation.map.vertex p.vertex ≠ j := fun hkj =>
      hu (by simp [unsplitLabel, hkj])
    have hk : unsplitLabel i j (δ.presentation.map.vertex p.vertex) =
        δ.presentation.map.vertex p.vertex := by simp [unsplitLabel, hkj]
    rw [hk] at hl' hu
    exact h.rayLinkableAt_keep hu hl'

/-- **In a saturated diagram over `R`, every ray of a copy of `u` is linked**: it is
linkable. -/
theorem PresentedDiagram.portIncident_of_split (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S) (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    (p : RayPort δ.presentation.graph) (hv : δ.presentation.map.vertex p.vertex = i)
    (hpos : p.position < u.1) : PortIncident (presentedDiagramOver δ) p := by
  refine Classical.byContradiction fun hp => ?_
  apply (rayInjectiveSaturated_iff_not_linkable _ hi).mp hsat p hp
  rw [δ.linkable_iff, hv]
  exact h.rayLinkableAt_u hpos

/-! ### Branches -/

/-- **In a saturated diagram over `R`, the links of a copy of `u` force a branch**: every
solution gives its `X` the shape of one branch. -/
theorem PresentedDiagram.exists_forced (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S) (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    (v : Fin δ.presentation.graph.vertexCount) (hv : δ.presentation.map.vertex v = i) :
    ∃ b, ∀ θ : Fin δ.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin δ.presentation.graph.vertexCount),
      (∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e)) →
        ∃ t, θ v 0 = sh.shape b t := by
  obtain ⟨e, he⟩ := δ.portIncident_of_split h hi hsat ⟨v, 0⟩ hv h.nonempty
  rcases he with he | he
  · have hsrc : δ.presentation.graph.source e = v := congrArg RayPort.vertex he
    have hocc : (δ.presentation.map.edge e).source = i :=
      (δ.presentation.map.preservesSource e).trans (hsrc ▸ hv)
    obtain ⟨b, -, hf⟩ := h.link_of_eq hocc _ _ (δ.presentation.map.edge e).dual
    refine ⟨b, fun θ hθ => ?_⟩
    have ht : ∃ t, θ (δ.presentation.graph.source e) 0 = sh.shape b t := hf _ _ _ θ (hθ e)
    rw [hsrc] at ht
    exact ht
  · have htgt : δ.presentation.graph.target e = v := congrArg RayPort.vertex he
    have hocc : (δ.presentation.map.edge e).target = i :=
      (δ.presentation.map.preservesTarget e).trans (htgt ▸ hv)
    obtain ⟨b, -, hf⟩ := h.link_of_eq hocc _ _ (δ.presentation.map.edge e).dual.symm
    refine ⟨b, fun θ hθ => ?_⟩
    have ht : ∃ t, θ (δ.presentation.graph.target e) 0 = sh.shape b t :=
      hf _ _ _ θ ((ScopedEquation.satisfied_swap θ _).mp (hθ e))
    rw [htgt] at ht
    exact ht

/-- **Every solution of a saturated diagram over `R` gives the copies of `u` the branches
of any one solution.** -/
theorem PresentedDiagram.shaped_of_solution (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S) (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    {θ₀ θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)}
    (hθ₀ : ∀ e, ScopedEquation.Satisfied θ₀
      ((presentedDiagramOver δ).underlyingEquation e))
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e)) :
    sh.Shaped (fun v => δ.presentation.map.vertex v = i) (sh.branchOf θ₀) θ := by
  intro v hv
  obtain ⟨b, hb⟩ := δ.exists_forced h hi hsat v hv
  obtain ⟨_, ht₀⟩ := hb θ₀ hθ₀
  rw [sh.branchOf_eq ht₀]
  exact hb θ hθ

/-- **Along the branches of a solution, the split rays of every edge are dual**: a link
of a ray of `u` forces a branch, which the solution takes. -/
theorem PresentedDiagram.splitsAlong_branchOf (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S)
    {θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e)) :
    δ.SplitsAlong h (sh.branchOf θ) := by
  intro e
  rw [IndexedRay.split_value, IndexedRay.split_value]
  by_cases hs : (δ.presentation.map.edge e).source = i
  · have ht : ¬ (δ.presentation.map.edge e).target = i := fun ht =>
      h.no_self_of_eq hs ht _ _ (δ.presentation.map.edge e).dual
    rw [ite_eq_left hs, ite_eq_right ht]
    obtain ⟨b, hb, hf⟩ := h.link_of_eq hs _ _ (δ.presentation.map.edge e).dual
    obtain ⟨_, htt⟩ : ∃ t, θ (δ.presentation.graph.source e) 0 = sh.shape b t :=
      hf _ _ _ θ (hθ e)
    rw [sh.branchOf_eq htt]
    exact hb
  · rw [ite_eq_right hs]
    by_cases ht : (δ.presentation.map.edge e).target = i
    · rw [ite_eq_left ht]
      obtain ⟨b, hb, hf⟩ := h.link_of_eq ht _ _ (δ.presentation.map.edge e).dual.symm
      obtain ⟨_, htt⟩ : ∃ t, θ (δ.presentation.graph.target e) 0 = sh.shape b t :=
        hf _ _ _ θ ((ScopedEquation.satisfied_swap θ _).mp (hθ e))
      rw [sh.branchOf_eq htt]
      exact hb.symm
    · rw [ite_eq_right ht]
      exact (δ.presentation.map.edge e).dual

end Diagrams

/-! ## Isomorphisms -/

section Isomorphisms

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop} {sh : Shapes σ} {i j : Nat}
  {u : RawStar σ}

theorem Shapes.mapScope_shape (sh : Shapes σ) {V W : Type} (f : V → W) (b : Bool)
    (t : ScopedTerm σ V) :
    ScopedTerm.mapScope f (sh.shape b t) = sh.shape b (ScopedTerm.mapScope f t) := by
  show ScopedTerm.app (.plain sh.dot)
      (fun k => ScopedTerm.mapScope f (if k.val = 0 then sh.constScoped b else t)) =
    ScopedTerm.app (.plain sh.dot)
      (fun k => if k.val = 0 then sh.constScoped b else ScopedTerm.mapScope f t)
  refine congrArg (ScopedTerm.app (.plain sh.dot)) (funext fun k => ?_)
  by_cases hk : k.val = 0
  · simp only [hk, ite_true]
    exact congrArg (ScopedTerm.app _) (sh.constant_args_eq b _ _)
  · simp [hk]

/-- Renaming by permutations that fix every name changes nothing. -/
theorem ScopedTerm.renameLocal_of_fixed {V : Type} (ν : V → VariablePermutation)
    (hν : ∀ w x, (ν w).forward x = x) (t : ScopedTerm σ V) :
    ScopedTerm.renameLocal ν t = t := by
  induction t with
  | var w x => exact congrArg (ScopedTerm.var w) (hν w x)
  | app head args ih =>
      show ScopedTerm.app head (fun k => ScopedTerm.renameLocal ν (args k)) =
        ScopedTerm.app head args
      exact congrArg _ (funext ih)

/-- **Isomorphic diagrams over `R'` move back to isomorphic diagrams**, by the same
bijections. -/
def DiagramOverIsomorphism.unsplit (h : R.Splitting R' S sh i j u) {δ ε : PresentedDiagram R' S}
    (f : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver ε)) :
    DiagramOverIsomorphism (presentedDiagramOver (δ.unsplit h))
      (presentedDiagramOver (ε.unsplit h)) where
  vertex := f.vertex
  edge := f.edge
  starLabel v := congrArg (unsplitLabel i j) (f.starLabel v)
  rayLink := f.rayLink

/-- **Isomorphic diagrams over `R` split along matching branches are isomorphic**, by the
same bijections. -/
def DiagramOverIsomorphism.splitWith (h : R.Splitting R' S sh i j u)
    {δ ε : PresentedDiagram R S}
    (f : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver ε))
    (brδ : Fin δ.presentation.graph.vertexCount → Bool) (hbrδ : δ.SplitsAlong h brδ)
    (brε : Fin ε.presentation.graph.vertexCount → Bool) (hbrε : ε.SplitsAlong h brε)
    (hbr : ∀ v, δ.presentation.map.vertex v = i → brδ v = brε (f.vertex.forward v)) :
    DiagramOverIsomorphism (presentedDiagramOver (δ.splitWith h brδ hbrδ))
      (presentedDiagramOver (ε.splitWith h brε hbrε)) where
  vertex := f.vertex
  edge := f.edge
  starLabel v := by
    show splitLabel i j (brδ v) (δ.presentation.map.vertex v) =
      splitLabel i j (brε (f.vertex.forward v)) (ε.presentation.map.vertex (f.vertex.forward v))
    have hl : δ.presentation.map.vertex v = ε.presentation.map.vertex (f.vertex.forward v) :=
      f.starLabel v
    rw [← hl]
    by_cases hv : δ.presentation.map.vertex v = i
    · rw [hbr v hv]
    · simp [splitLabel, hv]
  rayLink := f.rayLink

/-- **Moving a split diagram back gives the diagram back**, up to isomorphism. -/
def PresentedDiagram.unsplitSplitIsomorphism (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S) (br : Fin δ.presentation.graph.vertexCount → Bool)
    (hbr : δ.SplitsAlong h br) :
    DiagramOverIsomorphism (presentedDiagramOver ((δ.splitWith h br hbr).unsplit h))
      (presentedDiagramOver δ) where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel v := unsplitLabel_splitLabel h.ne
    (h.ne_j_of_occurs (δ.presentation.map.vertexDefined v)) _
  rayLink _ := SameUndirectedLink.refl _ _

/-- **Splitting a diagram moved back, along the branches of its labels, gives it back**,
up to isomorphism. -/
def PresentedDiagram.splitUnsplitIsomorphism (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R' S) (br : Fin δ.presentation.graph.vertexCount → Bool)
    (hbr : (δ.unsplit h).SplitsAlong h br)
    (hbrv : ∀ v, unsplitLabel i j (δ.presentation.map.vertex v) = i → br v = δ.branches i v) :
    DiagramOverIsomorphism (presentedDiagramOver ((δ.unsplit h).splitWith h br hbr))
      (presentedDiagramOver δ) where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel v := by
    show splitLabel i j (br v) (unsplitLabel i j (δ.presentation.map.vertex v)) =
      δ.presentation.map.vertex v
    by_cases hu : unsplitLabel i j (δ.presentation.map.vertex v) = i
    · rw [hbrv v hu]
      exact splitLabel_unsplitLabel h.ne _
    · have hkj : δ.presentation.map.vertex v ≠ j := fun hkj =>
        hu (by simp [unsplitLabel, hkj])
      have hk : unsplitLabel i j (δ.presentation.map.vertex v) = δ.presentation.map.vertex v := by
        simp [unsplitLabel, hkj]
      rw [hk] at hu ⊢
      simp [splitLabel, hu]
  rayLink _ := SameUndirectedLink.refl _ _

/-- **Isomorphic saturated diagrams over `R` give the copies of `u` the same branches**: a
solution of one moves to a solution of the other, which every solution's branches
match. -/
theorem PresentedDiagram.branchOf_iso (h : R.Splitting R' S sh i j u)
    {δ ε : PresentedDiagram R S}
    (f : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver ε))
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    {θδ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)}
    (hθδ : ∀ e, ScopedEquation.Satisfied θδ ((presentedDiagramOver δ).underlyingEquation e))
    {θε : Fin ε.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin ε.presentation.graph.vertexCount)}
    (hθε : ∀ e, ScopedEquation.Satisfied θε ((presentedDiagramOver ε).underlyingEquation e))
    (v : Fin δ.presentation.graph.vertexCount) (hv : δ.presentation.map.vertex v = i) :
    sh.branchOf θδ v = sh.branchOf θε (f.vertex.forward v) := by
  have hback := f.solutions_transport_backward (fun _ => VariablePermutation.identity)
    (renameRawConstellation_identity R) θε hθε
  obtain ⟨t, ht⟩ := δ.shaped_of_solution h hi hsat hθδ hback v hv
  have hid : ∀ X : ScopedTerm σ (Fin ε.presentation.graph.vertexCount),
      ScopedTerm.renameLocal (fun w => (((fun _ => VariablePermutation.identity) :
        Nat → VariablePermutation)
          (δ.presentation.map.vertex (f.vertex.backward w))).symm) X = X :=
    ScopedTerm.renameLocal_of_fixed _ (fun _ _ => rfl)
  have ht' : ScopedTerm.mapScope f.vertex.backward (θε (f.vertex.forward v) 0) =
      sh.shape (sh.branchOf θδ v) t := by
    have h0 := ht
    simp only [ScopedTerm.representativeConjugateSubst, ScopedTerm.representativeTransport,
      IndexBijection.symm, hid] at h0
    exact h0
  have ht'' := congrArg (ScopedTerm.mapScope f.vertex.forward) ht'
  have hinv : ScopedTerm.mapScope f.vertex.forward
      (ScopedTerm.mapScope f.vertex.backward (θε (f.vertex.forward v) 0)) =
        θε (f.vertex.forward v) 0 :=
    ScopedTerm.mapScope_inverse f.vertex.symm _
  rw [hinv] at ht''
  exact (sh.branchOf_eq (ht''.trans (sh.mapScope_shape _ _ _))).symm

end Isomorphisms

/-! ## Classes -/

section Classes

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop} {sh : Shapes σ} {i j : Nat}
  {u : RawStar σ}

/-- A solution of the equations of a class's representative on the raw constellation. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.solution
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    Fin c.onRaw.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin c.onRaw.presentation.graph.vertexCount) :=
  Classical.choose c.onRaw_correct

theorem RayInjectiveCorrectSaturatedDiagram.solution_solves
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    ∀ e, ScopedEquation.Satisfied c.solution
      ((presentedDiagramOver c.onRaw).underlyingEquation e) :=
  Classical.choose_spec c.onRaw_correct

/-- A **correct saturated class, split**: its representative on the raw constellation,
split along the branches of a solution. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.splitStar (h : R.Splitting R' S sh i j u)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (c.onRaw.splitWith h (sh.branchOf c.solution)
      (c.onRaw.splitsAlong_branchOf h c.solution_solves))), c.onRaw_rayInjective⟩,
    c.onRaw.splitWith_saturated h _ _ c.onRaw_rayInjective c.onRaw_saturated,
    ⟨_, fun e => (c.onRaw.splitWith_satisfied_iff h _ _ c.solution
      (c.onRaw.shaped_of_solution h c.onRaw_rayInjective c.onRaw_saturated c.solution_solves
        c.solution_solves) e).mpr (c.solution_solves e)⟩⟩

/-- A **correct saturated class, back in `R`**: its representative on the raw
constellation, moved back. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.unsplitStar (h : R.Splitting R' S sh i j u)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (c.onRaw.unsplit h)), c.onRaw_rayInjective⟩,
    c.onRaw.unsplit_saturated h c.onRaw_rayInjective c.onRaw_saturated,
    c.onRaw.unsplit_correct h c.onRaw_correct⟩

/-- **The split class is that of any representative on the raw constellation, split
along the branches of any solution.** -/
theorem RayInjectiveCorrectSaturatedDiagram.splitStar_class (h : R.Splitting R' S sh i j u)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) (δ : PresentedDiagram R S)
    (hδ : sourceDiagramOf (presentedDiagramOver δ) = c.val.val)
    {θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e)) :
    (c.splitStar h).val.val = sourceDiagramOf (presentedDiagramOver
      (δ.splitWith h (sh.branchOf θ) (δ.splitsAlong_branchOf h hθ))) := by
  obtain ⟨f⟩ := Quotient.exact (c.onRaw_class.trans hδ.symm)
  exact sourceDiagram_eq_of_iso (f.splitWith h _ _ _ _ fun v hv =>
    c.onRaw.branchOf_iso h f c.onRaw_rayInjective c.onRaw_saturated c.solution_solves hθ v hv)

/-- **The class back in `R` is that of any representative on the raw constellation,
moved back.** -/
theorem RayInjectiveCorrectSaturatedDiagram.unsplitStar_class (h : R.Splitting R' S sh i j u)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S) (δ : PresentedDiagram R' S)
    (hδ : sourceDiagramOf (presentedDiagramOver δ) = c.val.val) :
    (c.unsplitStar h).val.val = sourceDiagramOf (presentedDiagramOver (δ.unsplit h)) := by
  obtain ⟨f⟩ := Quotient.exact (c.onRaw_class.trans hδ.symm)
  exact sourceDiagram_eq_of_iso (f.unsplit h)

/-- **Splitting a class and moving it back gives it back.** -/
theorem RayInjectiveCorrectSaturatedDiagram.unsplitStar_splitStar (h : R.Splitting R' S sh i j u)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    (c.splitStar h).unsplitStar h = c :=
  Subtype.ext (Subtype.ext
    ((RayInjectiveCorrectSaturatedDiagram.unsplitStar_class h (c.splitStar h) _ rfl).trans
      ((sourceDiagram_eq_of_iso (c.onRaw.unsplitSplitIsomorphism h _ _)).trans c.onRaw_class)))

/-- **Moving a class back and splitting it gives it back**: a diagram moved back has a
solution giving each copy of `u` the branch of its label. -/
theorem RayInjectiveCorrectSaturatedDiagram.splitStar_unsplitStar (h : R.Splitting R' S sh i j u)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S) :
    (c.unsplitStar h).splitStar h = c := by
  obtain ⟨θ, hθ⟩ := c.onRaw_correct
  let θ₂ := sh.shapeAt (fun v => unsplitLabel i j (c.onRaw.presentation.map.vertex v) = i)
    (c.onRaw.branches i) θ
  have hθ₂ : ∀ e, ScopedEquation.Satisfied θ₂
      ((presentedDiagramOver (c.onRaw.unsplit h)).underlyingEquation e) :=
    fun e => (c.onRaw.unsplit_satisfied_iff h θ e).mpr (hθ e)
  refine Subtype.ext (Subtype.ext
    ((RayInjectiveCorrectSaturatedDiagram.splitStar_class h (c.unsplitStar h)
      (c.onRaw.unsplit h) rfl hθ₂).trans
      ((sourceDiagram_eq_of_iso (c.onRaw.splitUnsplitIsomorphism h _ _
        fun v hv => sh.branchOf_eq (sh.shapeAt_zero (c.onRaw.branches i) θ hv))).trans
      c.onRaw_class)))

/-- **The correct saturated classes of `R` and of its split correspond one to one.** -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.splitStarBijection
    (h : R.Splitting R' S sh i j u) :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S) where
  forward := RayInjectiveCorrectSaturatedDiagram.splitStar h
  backward := RayInjectiveCorrectSaturatedDiagram.unsplitStar h
  leftInv := RayInjectiveCorrectSaturatedDiagram.unsplitStar_splitStar h
  rightInv := RayInjectiveCorrectSaturatedDiagram.splitStar_unsplitStar h

end Classes

/-! ## Entries and the execution -/

section Entries

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop} {sh : Shapes σ} {i j : Nat}
  {u : RawStar σ}

/-- **The free ports of a split diagram are those of the diagram.** -/
theorem PresentedDiagram.splitWith_freePort_iff (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S) (br : Fin δ.presentation.graph.vertexCount → Bool)
    (hbr : δ.SplitsAlong h br) (p : RayPort δ.presentation.graph) :
    FreePort (presentedDiagramOver (δ.splitWith h br hbr)) p ↔
      FreePort (presentedDiagramOver δ) p :=
  and_congr (δ.splitWith_portAvailable_iff h br hbr p) Iff.rfl

/-- **In a saturated diagram over `R`, no free port is at a copy of `u`.** -/
theorem PresentedDiagram.not_split_of_free (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S) (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    {p : RayPort δ.presentation.graph} (hp : FreePort (presentedDiagramOver δ) p) :
    δ.presentation.map.vertex p.vertex ≠ i := by
  intro hv
  obtain ⟨r, hr⟩ := (presentedDiagramOver δ).rawRayAtAvailablePort p hp.1
  have hc : r.count = u.1 := r.count_eq_of_found (by
    show R (δ.presentation.map.vertex p.vertex) = some u
    rw [hv]
    exact h.at_i)
  have hpos : p.position < u.1 := by
    have := r.index.isLt
    omega
  exact hp.2 (δ.portIncident_of_split h hi hsat p hv hpos)

/-- **A principal solution, stripped, is a principal solution of the split diagram**:
a solution of the split diagram, shaped, solves the diagram, so it factors through the
principal solution, and so does the solution itself. -/
def PresentedDiagram.splitPrincipal (h : R.Splitting R' S sh i j u)
    (δ : PresentedDiagram R S) (br : Fin δ.presentation.graph.vertexCount → Bool)
    (hbr : δ.SplitsAlong h br) (w : (presentedDiagramOver δ).PrincipalProblemSolution)
    (hshape : sh.Shaped (fun v => δ.presentation.map.vertex v = i) br w.substitution) :
    (presentedDiagramOver (δ.splitWith h br hbr)).PrincipalProblemSolution where
  substitution := sh.stripAt (V := Fin δ.presentation.graph.vertexCount)
    (fun v => δ.presentation.map.vertex v = i) w.substitution
  solves e := (δ.splitWith_satisfied_iff h br hbr w.substitution hshape e).mpr (w.solves e)
  principal η hη := by
    obtain ⟨μ, hμ⟩ := w.principal _ fun e =>
      (δ.splitWith_satisfied_iff_shapeAt h br hbr η e).mp (hη e)
    refine ⟨μ, fun v x => ?_⟩
    by_cases hvx : δ.presentation.map.vertex v = i ∧ x = 0
    · obtain ⟨hv, rfl⟩ := hvx
      have h1 := (sh.shapeAt_zero br η hv).symm.trans (hμ v 0)
      have h2 := h1.trans ((congrArg (ScopedTerm.subst μ) (sh.stripAt_zero hshape hv)).trans
        (sh.subst_shape μ _ _))
      exact (sh.shape_inj h2).2
    · exact ((sh.shapeAt_of_not_and br η hvx).symm.trans (hμ v x)).trans
        (congrArg (ScopedTerm.subst μ) (sh.stripAt_of_not_and
          (P := fun v : Fin δ.presentation.graph.vertexCount => δ.presentation.map.vertex v = i)
          w.substitution hvx).symm)

/-- **A class and the class of its representative split have the same entry**: the
stripped principal solution is principal for the split representative, and the free
rays, away from the copies of `u`, are the same rays under the same values. -/
theorem rayInjectiveExecution_splitWith
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (h : R.Splitting R' S sh i j u)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) (δ : PresentedDiagram R S)
    (hc : sourceDiagramOf (presentedDiagramOver δ) = c.val.val)
    (br : Fin δ.presentation.graph.vertexCount → Bool) (hbr : δ.SplitsAlong h br)
    (hshape : ∀ θ : Fin δ.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin δ.presentation.graph.vertexCount),
      (∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e)) →
        sh.Shaped (fun v => δ.presentation.map.vertex v = i) br θ)
    (c' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S)
    (hc' : sourceDiagramOf (presentedDiagramOver (δ.splitWith h br hbr)) = c'.val.val) :
    rayInjectiveExecution hMGU c' = rayInjectiveExecution hMGU c := by
  have hcorrect : (presentedDiagramOver δ).correct2022 := by
    have h0 := c.property.2
    rw [← hc] at h0
    exact h0
  have hi : DiagramRayInjective (presentedDiagramOver δ) := by
    have h0 := c.val.property
    rw [← hc] at h0
    exact h0
  have hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S) := by
    have hv : (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
        RayInjectiveDiagram (quotientOfRaw R) S) = c.val := Subtype.ext hc
    rw [hv]
    exact c.property.1
  obtain ⟨w⟩ := (presentedDiagramOver δ).principalProblemSolution_exists_of_singleMGU
    hcorrect (hMGU _)
  let w' := δ.splitPrincipal h br hbr w (hshape _ w.solves)
  have hterm : ∀ (p : RayPort δ.presentation.graph)
      (hp : FreePort (presentedDiagramOver δ) p)
      (hp' : FreePort (presentedDiagramOver (δ.splitWith h br hbr)) p),
      w'.actualisation ⟨p, hp'⟩ = w.actualisation ⟨p, hp⟩ := by
    intro p hp hp'
    have hv := δ.not_split_of_free h hi hsat hp
    obtain ⟨r, hr⟩ := (presentedDiagramOver δ).rawRayAtAvailablePort p hp.1
    have hval : (r.split h (br p.vertex)).value = r.value :=
      (IndexedRay.split_value h _ r).trans (ite_eq_right hv)
    show ScopedTerm.subst (sh.stripAt (V := Fin δ.presentation.graph.vertexCount)
          (fun v => δ.presentation.map.vertex v = i) w.substitution)
        ((presentedDiagramOver (δ.splitWith h br hbr)).freeRayTerm ⟨p, hp'⟩) =
      ScopedTerm.subst w.substitution ((presentedDiagramOver δ).freeRayTerm ⟨p, hp⟩)
    rw [DiagramOver.freeRayTerm_witness (δ := presentedDiagramOver (δ.splitWith h br hbr))
        ⟨p, r.split h (br p.vertex), hr, hp'⟩,
      DiagramOver.freeRayTerm_witness (δ := presentedDiagramOver δ) ⟨p, r, hr, hp⟩]
    show ScopedTerm.subst (sh.stripAt (V := Fin δ.presentation.graph.vertexCount)
          (fun v => δ.presentation.map.vertex v = i) w.substitution)
        (ScopedTerm.fromTerm p.vertex (r.split h (br p.vertex)).value) =
      ScopedTerm.subst w.substitution (ScopedTerm.fromTerm p.vertex r.value)
    rw [hval]
    exact ScopedTerm.subst_fromTerm_congr (fun x => sh.stripAt_of_not
      (P := fun v : Fin δ.presentation.graph.vertexCount => δ.presentation.map.vertex v = i)
      w.substitution hv x) _
  have hout : OutputEquivalent w'.actualisation w.actualisation :=
    ⟨{ forward := fun p => ⟨p.val, (δ.splitWith_freePort_iff h br hbr p.val).mp p.property⟩
       backward := fun p => ⟨p.val, (δ.splitWith_freePort_iff h br hbr p.val).mpr p.property⟩
       leftInv := fun _ => rfl
       rightInv := fun _ => rfl },
      ⟨fun v x => .var v x, fun p =>
        (ScopedTerm.substAcross_var _).trans (hterm p.val _ p.property)⟩,
      ⟨fun v x => .var v x, fun p =>
        (ScopedTerm.substAcross_var _).trans (hterm p.val p.property _).symm⟩⟩
  rw [rayInjectiveExecution_eq hMGU
      (⟨presentedDiagramOver (δ.splitWith h br hbr), hc', w'⟩ : c'.Presentation),
    rayInjectiveExecution_eq hMGU (⟨presentedDiagramOver δ, hc, w⟩ : c.Presentation)]
  exact Quotient.sound (hout.variant.outputRawStar_variant _ _ _ _)

/-- **A class and its split have the same entry.** -/
theorem rayInjectiveExecution_splitStar
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (h : R.Splitting R' S sh i j u)
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    rayInjectiveExecution hMGU (c.splitStar h) = rayInjectiveExecution hMGU c :=
  rayInjectiveExecution_splitWith hMGU h c c.onRaw c.onRaw_class _ _
    (fun _ hθ => c.onRaw.shaped_of_solution h c.onRaw_rayInjective c.onRaw_saturated
      c.solution_solves hθ) (c.splitStar h) rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **A split gives equivalent executions**, multiplicities included: corresponding
classes, with equal entries (`RawConstellation.ofFamilyEquiv`). -/
noncomputable def rayInjectiveExecutionRaw_splitStar (h : R.Splitting R' S sh i j u) :
    (rayInjectiveExecutionRaw hMGU R S).PresentationEquiv (rayInjectiveExecutionRaw hMGU R' S) :=
  RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
    (RayInjectiveCorrectSaturatedDiagram.splitStarBijection h)
    fun d => Quotient.exact ((UnorderedAlphaStar.rep_spec _).trans
      ((rayInjectiveExecution_splitStar hMGU h d).symm.trans (UnorderedAlphaStar.rep_spec _).symm))

/-- **And the same sets of entries.** -/
theorem rayInjectiveExecutionEntries_splitStar (h : R.Splitting R' S sh i j u) :
    rayInjectiveExecutionEntries hMGU R S = rayInjectiveExecutionEntries hMGU R' S :=
  funext fun _ => propext
    ⟨fun ⟨d, hd⟩ => ⟨d.splitStar h, (rayInjectiveExecution_splitStar hMGU h d).trans hd⟩,
      fun ⟨d, hd⟩ => ⟨d.unsplitStar h, by
        rw [← rayInjectiveExecution_splitStar hMGU h, d.splitStar_unsplitStar h]
        exact hd⟩⟩

end Entries

end TranscendentalSyntax.SourceStellar
