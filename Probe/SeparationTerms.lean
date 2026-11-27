import Probe.R00Statements

/-!
# Research probe (#58, C3), review 29: first-order terms for D2

**Never merged into main.** Part of the probe of review 29 on R00 separation and the reusable
objects, branch `research/c3-r00-separation`.

The term-level facts that Theorem D2's tests use, on the library's first-order terms.
- **Composition of substitutions** (`Term.subst_subst`), and ground terms, which no substitution
  moves (`Term.subst_of_ground`); a ground payload unifies with a payload exactly when it is an
  instance of it (`unifiable_ground_iff`).
- **Fresh unary symbols** (`SymbolsBelow`, `exists_symbolsBelow`): every term uses finitely many
  symbols, so the symbols `b + 6 + x` are fresh for it once `b` is large; the library's `signature`
  gives every symbol outside `{1, 2, 3, 5}` arity one.
- **Lemma G** (agent D, §1; `instanceOn_of_freeze`): with `θ` sending each variable `x` to the
  ground `h_x(l)`, `h_x` the fresh symbol `b + 6 + x`, if `t′θ` is an instance of `t` then `t′` is.
  The proof is D's: `unfreeze b` replaces each `h_x(…)` by `x`, and commutes with substitution on
  terms without the fresh symbols (`unfreeze_subst`).
- **Mutual instances are variants** (`variantOn_of_instanceOn`): if two tuples of terms are each an
  instance of the other, one permutation of the variables carries the first to the second.

Tuples are families `t : StableSite → Term` read on the sites `S`, with the keys of `S` bounded.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.ProbeR00

open SourceStellar
open LocalisedStellar
open SitePartition (siteOf siteOf_key)

/-! ## Substitutions and ground terms -/

section Substitution

variable {σ : Signature}

/-- **Substituting twice is substituting the composite.** -/
theorem Term.subst_subst (α β : Nat → Term σ) (t : Term σ) :
    Term.subst β (Term.subst α t) = Term.subst (fun x => Term.subst β (α x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.subst β (Term.subst α (args i))) =
        Term.app head (fun i => Term.subst _ (args i))
      exact congrArg (Term.app head) (funext ih)

/-- **No substitution moves a ground term.** -/
theorem Term.subst_of_ground {t : Term σ} (h : Term.Ground t) (α : Nat → Term σ) :
    Term.subst α t = t := by
  induction t with
  | var x => exact h.elim
  | app head args ih =>
      change Term.app head (fun i => Term.subst α (args i)) = Term.app head args
      exact congrArg (Term.app head) (funext fun i => ih i (h i))

/-- **A ground substitution grounds a term.** -/
theorem Term.ground_subst {α : Nat → Term σ} (hα : ∀ x, Term.Ground (α x)) :
    ∀ t : Term σ, Term.Ground (Term.subst α t)
  | .var x => hα x
  | .app _ args => fun i => Term.ground_subst hα (args i)

/-- **A ground payload unifies with a payload exactly when it is an instance of it.** -/
theorem unifiable_ground_iff {t s : Term signature} (hs : Term.Ground s) :
    Unifiable t s ↔ ∃ α, Term.subst α t = s := by
  constructor
  · rintro ⟨α, β, e⟩
    exact ⟨α, e.trans (Term.subst_of_ground hs β)⟩
  · rintro ⟨α, e⟩
    exact ⟨α, fun x => .var x, e.trans (Term.subst_var s).symm⟩

/-- **Composing with a substitution undone by another**: if `τ` undoes `α` on `u`, it undoes `α`
at every variable of `u`. -/
theorem Term.subst_var_of_subst_subst {α τ : Nat → Term σ} :
    ∀ {u : Term σ}, Term.subst τ (Term.subst α u) = u →
      ∀ x, u.HasVar x → Term.subst τ (α x) = .var x
  | .var y, h, x, hx => by
      change y = x at hx
      subst hx
      exact h
  | .app head args, h, x, ⟨i, hx⟩ => by
      change Term.app head (fun i => Term.subst τ (Term.subst α (args i))) = Term.app head args at h
      injection h with _ hargs
      have hi : Term.subst τ (Term.subst α (args i)) = args i := congrFun hargs i
      exact Term.subst_var_of_subst_subst hi x hx

end Substitution

/-! ## Tuples on a bounded set of sites -/

section Tuples

/-- **`t′` is an instance of `t` on `S`**: one substitution carries `t ℓ` to `t′ ℓ` at every site
`ℓ` of `S`. -/
def InstanceOn (S : StableSite → Prop) (t t' : StableSite → Term signature) : Prop :=
  ∃ α : Nat → Term signature, ∀ ℓ, S ℓ → Term.subst α (t ℓ) = t' ℓ

/-- **`t` and `t′` are variants on `S`**: one permutation of the variables carries `t ℓ` to `t′ ℓ`
at every site of `S`. -/
def VariantOn (S : StableSite → Prop) (t t' : StableSite → Term signature) : Prop :=
  ∃ ν : VariablePermutation, ∀ ℓ, S ℓ → t' ℓ = Term.rename ν.forward (t ℓ)

theorem VariantOn.instanceOn {S : StableSite → Prop} {t t' : StableSite → Term signature}
    (h : VariantOn S t t') : InstanceOn S t t' :=
  let ⟨ν, hν⟩ := h
  ⟨fun x => .var (ν.forward x), fun ℓ hℓ => by rw [hν ℓ hℓ, Term.rename_eq_subst]⟩

theorem VariantOn.symm {S : StableSite → Prop} {t t' : StableSite → Term signature}
    (h : VariantOn S t t') : VariantOn S t' t := by
  obtain ⟨ν, hν⟩ := h
  refine ⟨ν.symm, fun ℓ hℓ => ?_⟩
  rw [hν ℓ hℓ]
  exact (Term.rename_backward_forward ν (t ℓ)).symm

/-- **The variables of a tuple on the sites of bounded keys**, as a list. -/
noncomputable def tupleVars (S : StableSite → Prop) (t : StableSite → Term signature) (N : Nat) :
    List Nat := by
  classical
  exact (List.range N).flatMap fun i => if S (siteOf i) then (t (siteOf i)).varList else []

theorem mem_tupleVars {S : StableSite → Prop} {t : StableSite → Term signature} {N : Nat}
    (hN : ∀ ℓ, S ℓ → ℓ.key < N) {x : Nat} :
    x ∈ tupleVars S t N ↔ ∃ ℓ, S ℓ ∧ (t ℓ).HasVar x := by
  classical
  unfold tupleVars
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, -, hx⟩
    by_cases hS : S (siteOf i)
    · rw [ite_eq_left hS] at hx
      exact ⟨_, hS, Term.hasVar_of_mem_varList hx⟩
    · rw [ite_eq_right hS] at hx
      cases hx
  · rintro ⟨ℓ, hS, hx⟩
    refine ⟨ℓ.key, List.mem_range.mpr (hN ℓ hS), ?_⟩
    rw [siteOf_key, ite_eq_left hS]
    exact Term.mem_varList hx

/-- **Mutual instances are variants**: if `t′` is an instance of `t` and `t` one of `t′` on `S`,
then `t` and `t′` are variants on `S`. The first substitution sends each variable of `t` to a
variable (the second undoes it), injectively, and that partial bijection extends to a permutation
(`VariablePermutation.exists_extending`). -/
theorem variantOn_of_instanceOn {S : StableSite → Prop} {t t' : StableSite → Term signature}
    {N : Nat} (hN : ∀ ℓ, S ℓ → ℓ.key < N) (h : InstanceOn S t t') (h' : InstanceOn S t' t) :
    VariantOn S t t' := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  -- `τ` undoes `α` at every variable of `t`
  have undo : ∀ x, (∃ ℓ, S ℓ ∧ (t ℓ).HasVar x) → Term.subst τ (α x) = .var x := by
    rintro x ⟨ℓ, hS, hx⟩
    have e : Term.subst τ (Term.subst α (t ℓ)) = t ℓ := by rw [hα ℓ hS, hτ ℓ hS]
    exact Term.subst_var_of_subst_subst e x hx
  -- so `α` sends each of them to a variable
  have isVar : ∀ x, (∃ ℓ, S ℓ ∧ (t ℓ).HasVar x) → ∃ y, α x = .var y := by
    intro x hx
    have e := undo x hx
    cases hαx : α x with
    | var y => exact ⟨y, rfl⟩
    | app head args =>
        rw [hαx] at e
        cases e
  let ρ : Nat → Nat := fun x => match α x with
    | .var y => y
    | .app _ _ => x
  have hρ : ∀ x, (∃ ℓ, S ℓ ∧ (t ℓ).HasVar x) → α x = .var (ρ x) := by
    intro x hx
    obtain ⟨y, hy⟩ := isVar x hx
    simp only [ρ, hy]
  let L : List (Nat × Nat) := (tupleVars S t N).map fun x => (x, ρ x)
  obtain ⟨ν, hν⟩ := VariablePermutation.exists_extending L (by
    intro p hp q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    have hx' := (mem_tupleVars hN).mp hx
    have hy' := (mem_tupleVars hN).mp hy
    constructor
    · rintro rfl
      rfl
    · intro e
      change ρ x = ρ y at e
      have ex := undo x hx'
      have ey := undo y hy'
      rw [hρ x hx', e] at ex
      rw [hρ y hy'] at ey
      exact Term.var.inj (ex.symm.trans ey))
  refine ⟨ν, fun ℓ hS => ?_⟩
  rw [← hα ℓ hS, Term.rename_eq_subst]
  refine Term.subst_congr_hasVar _ _ fun x hx => ?_
  have hx' : ∃ ℓ, S ℓ ∧ (t ℓ).HasVar x := ⟨ℓ, hS, hx⟩
  rw [hρ x hx', hν (x, ρ x) (List.mem_map.mpr ⟨x, (mem_tupleVars hN).mpr hx', rfl⟩)]

/-- **Two tuples that are not variants**: one is not an instance of the other. -/
theorem not_instanceOn_of_not_variantOn {S : StableSite → Prop}
    {t t' : StableSite → Term signature} {N : Nat} (hN : ∀ ℓ, S ℓ → ℓ.key < N)
    (h : ¬ VariantOn S t t') : ¬ InstanceOn S t t' ∨ ¬ InstanceOn S t' t := by
  by_cases h₁ : InstanceOn S t t'
  · exact .inr fun h₂ => h (variantOn_of_instanceOn hN h₁ h₂)
  · exact .inl h₁

end Tuples

/-! ## Fresh unary symbols -/

section Fresh

variable {σ : Signature}

/-- **Every head of `t` has its symbol below `n`.** -/
def SymbolsBelow (n : Nat) : Term σ → Prop
  | .var _ => True
  | .app head args => head.underlying < n ∧ ∀ i, SymbolsBelow n (args i)

theorem SymbolsBelow.mono {n m : Nat} (hnm : n ≤ m) : ∀ {t : Term σ}, SymbolsBelow n t →
    SymbolsBelow m t
  | .var _, _ => trivial
  | .app _ args, ⟨h, h'⟩ => ⟨by omega, fun i => SymbolsBelow.mono hnm (h' i)⟩

/-- **A bound below every symbol of a finite family.** -/
theorem exists_bound_family {n : Nat} (f : Fin n → Nat) : ∃ b, ∀ i, f i ≤ b := by
  induction n with
  | zero => exact ⟨0, fun i => i.elim0⟩
  | succ n ih =>
      obtain ⟨b, hb⟩ := ih fun i => f i.castSucc
      refine ⟨max b (f (Fin.last n)), fun i => ?_⟩
      induction i using Fin.lastCases with
      | last => exact Nat.le_max_right _ _
      | cast j => exact Nat.le_trans (hb j) (Nat.le_max_left _ _)

/-- **Every term uses finitely many symbols.** -/
theorem exists_symbolsBelow : ∀ t : Term σ, ∃ n, SymbolsBelow n t
  | .var _ => ⟨0, trivial⟩
  | .app head args => by
      have ih : ∀ i, ∃ n, SymbolsBelow n (args i) := fun i => exists_symbolsBelow (args i)
      obtain ⟨b, hb⟩ := exists_bound_family fun i => Classical.choose (ih i)
      refine ⟨max b head.underlying + 1, by omega, fun i => ?_⟩
      exact (Classical.choose_spec (ih i)).mono (by have := hb i; omega)

/-- **A bound on the symbols of a tuple on the sites of bounded keys.** -/
theorem exists_symbolsBelow_tuple (S : StableSite → Prop) (t : StableSite → Term σ) (N : Nat)
    (hN : ∀ ℓ, S ℓ → ℓ.key < N) : ∃ b, ∀ ℓ, S ℓ → SymbolsBelow b (t ℓ) := by
  obtain ⟨b, hb⟩ := exists_bound_family fun i : Fin N =>
    Classical.choose (exists_symbolsBelow (t (siteOf i.val)))
  refine ⟨b, fun ℓ hS => ?_⟩
  have h := Classical.choose_spec (exists_symbolsBelow (t (siteOf (⟨ℓ.key, hN ℓ hS⟩ : Fin N).val)))
  rw [show (⟨ℓ.key, hN ℓ hS⟩ : Fin N).val = ℓ.key from rfl, siteOf_key] at h
  have hb' := hb ⟨ℓ.key, hN ℓ hS⟩
  simp only [siteOf_key] at hb'
  exact h.mono hb'

end Fresh

/-! ## The generic ground instance and Lemma G -/

section LemmaG

/-- **The fresh ground term `h_x(l)`**, with `h_x` the symbol `b + 6 + x`, of arity one. -/
def freezeVar (b x : Nat) : Term signature :=
  .app (.plain (b + 6 + x)) fun _ => branchTerm .left

/-- **The generic ground instance**: each variable `x` to `h_x(l)`. -/
def freeze (b : Nat) (t : Term signature) : Term signature :=
  Term.subst (freezeVar b) t

theorem ground_freezeVar (b x : Nat) : Term.Ground (freezeVar b x) := fun _ => fun i => i.elim0

theorem plainTerm_freezeVar (b x : Nat) : PlainTerm (freezeVar b x) :=
  PlainTerm.app _ _ fun _ => plainTerm_branchTerm _

theorem ground_freeze (b : Nat) (t : Term signature) : Term.Ground (freeze b t) :=
  Term.ground_subst (ground_freezeVar b) t

theorem plainTerm_freeze (b : Nat) {t : Term signature} (ht : PlainTerm t) :
    PlainTerm (freeze b t) :=
  ht.subst_closed _ (plainTerm_freezeVar b)

/-- **Undoing the freeze**: each `h_x(…)` with `h_x` fresh becomes `x`. -/
def unfreeze (b : Nat) : Term signature → Term signature
  | .var x => .var x
  | .app (.plain f) args =>
      if b + 6 ≤ f then .var (f - (b + 6)) else .app (.plain f) fun i => unfreeze b (args i)
  | .app (.colour p f h) args => .app (.colour p f h) fun i => unfreeze b (args i)

theorem unfreeze_freezeVar (b x : Nat) : unfreeze b (freezeVar b x) = .var x := by
  show (if b + 6 ≤ b + 6 + x then Term.var (b + 6 + x - (b + 6)) else _) = _
  rw [ite_eq_left (by omega), show b + 6 + x - (b + 6) = x by omega]

/-- **Undoing the freeze commutes with substitution** on a term without the fresh symbols. -/
theorem unfreeze_subst (b : Nat) (α : Nat → Term signature) :
    ∀ {u : Term signature}, SymbolsBelow (b + 6) u →
      unfreeze b (Term.subst α u) = Term.subst (fun x => unfreeze b (α x)) u
  | .var _, _ => rfl
  | .app (.plain f) args, ⟨hf, ha⟩ => by
      have hf' : ¬ b + 6 ≤ f := by
        change f < b + 6 at hf
        omega
      change (if b + 6 ≤ f then Term.var (f - (b + 6))
        else Term.app (.plain f) fun i => unfreeze b (Term.subst α (args i))) =
          Term.app (.plain f) fun i => Term.subst _ (args i)
      rw [ite_eq_right hf']
      exact congrArg (Term.app (.plain f)) (funext fun i => unfreeze_subst b α (ha i))
  | .app (.colour p f h) args, ⟨_, ha⟩ => by
      change Term.app (.colour p f h) (fun i => unfreeze b (Term.subst α (args i))) =
        Term.app (.colour p f h) fun i => Term.subst _ (args i)
      exact congrArg (Term.app (.colour p f h)) (funext fun i => unfreeze_subst b α (ha i))

theorem unfreeze_freeze (b : Nat) {u : Term signature} (hu : SymbolsBelow (b + 6) u) :
    unfreeze b (freeze b u) = u := by
  unfold freeze
  rw [unfreeze_subst b _ hu]
  simp only [unfreeze_freezeVar]
  exact Term.subst_var u

/-- **Lemma G** (agent D, §1): if the generic ground instance `t′θ` of `t′` is an instance of `t`,
then `t′` is an instance of `t`, on the sites of `S`, the fresh symbols being above those of both
tuples. -/
theorem instanceOn_of_freeze {S : StableSite → Prop} {t t' : StableSite → Term signature} {b : Nat}
    (ht : ∀ ℓ, S ℓ → SymbolsBelow (b + 6) (t ℓ)) (ht' : ∀ ℓ, S ℓ → SymbolsBelow (b + 6) (t' ℓ))
    (h : InstanceOn S t fun ℓ => freeze b (t' ℓ)) : InstanceOn S t t' := by
  obtain ⟨α, hα⟩ := h
  refine ⟨fun x => unfreeze b (α x), fun ℓ hS => ?_⟩
  rw [← unfreeze_subst b α (ht ℓ hS), hα ℓ hS, unfreeze_freeze b (ht' ℓ hS)]

/-- **A generic ground instance is an instance.** -/
theorem instanceOn_freeze (S : StableSite → Prop) (t : StableSite → Term signature) (b : Nat) :
    InstanceOn S t fun ℓ => freeze b (t ℓ) :=
  ⟨freezeVar b, fun _ _ => rfl⟩

/-- **An instance of an instance is an instance.** -/
theorem InstanceOn.trans {S : StableSite → Prop} {t t' t'' : StableSite → Term signature}
    (h : InstanceOn S t t') (h' : InstanceOn S t' t'') : InstanceOn S t t'' := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨β, hβ⟩ := h'
  exact ⟨fun x => Term.subst β (α x), fun ℓ hS => by
    rw [← Term.subst_subst, hα ℓ hS, hβ ℓ hS]⟩

end LemmaG

end TranscendentalSyntax.MLL.ProbeR00
