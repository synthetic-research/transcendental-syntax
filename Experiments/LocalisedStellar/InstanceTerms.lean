import Experiments.LocalisedStellar.Core
import TranscendentalSyntax.PartitionOrthogonality

/-!
# The localised stellar model: instances and variants of term tuples, for Theorem D2

The facts about first-order terms that the separating tests of Theorem D2 use
(`LocalisedStellar.AdmissibleSeparation`): instances and variants of tuples of terms, fresh unary
symbols, the generic ground instance, and Lemma G. They are about the library's terms over the MLL
signature `signature` (ES2022's translation of proofs) and need nothing of the model's semantics
but its unifiability, `Unifiable`. A tuple is a family `t : StableSite → Term signature`, read on a
set of sites `S`.

**The headlines**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, each with its
exact hypotheses.
- `instanceOn_of_freezeTerm`, Lemma G (agent D). Hypotheses:
  `ht : ∀ ℓ, S ℓ → SymbolsBelow (b + 6) (t ℓ)` and `ht' : ∀ ℓ, S ℓ → SymbolsBelow (b + 6) (t' ℓ)`
  (the fresh symbols lie above those of both tuples), and
  `h : InstanceOn S t fun ℓ => freezeTerm b (t' ℓ)` (the generic ground instance of `t′` is an
  instance of `t`). Conclusion: `InstanceOn S t t'`. The converse, that a generic ground instance
  is an instance, is `instanceOn_freezeTerm`.
- `variantOn_of_instanceOn`, mutual instances are variants. Hypotheses:
  `hN : ∀ ℓ, S ℓ → ℓ.key < N` (the keys of `S` are bounded), `h : InstanceOn S t t'` and
  `h' : InstanceOn S t' t`. Conclusion: `VariantOn S t t'`. Its contrapositive is
  `not_instanceOn_of_not_variantOn`: with `hN` and `h : ¬ VariantOn S t t'`, one tuple is not an
  instance of the other.
- `unifiable_ground_iff`. Hypothesis: `hs : Term.Ground s`. Conclusion:
  `Unifiable t s ↔ ∃ α, Term.subst α t = s`: a ground payload unifies with a payload exactly when
  it is an instance of it.

**The notions, exactly.**
- `InstanceOn S t t'`: one substitution `α` with `Term.subst α (t ℓ) = t' ℓ` at every site `ℓ` of
  `S`. The same `α` serves every site: `t′` is jointly an instance of `t`, not only site by site.
- `VariantOn S t t'`: one permutation `ν` of the variables (`VariablePermutation`) with
  `t' ℓ = Term.rename ν.forward (t ℓ)` at every site of `S`, again the same at every site. Its API
  is `VariantOn.instanceOn` (a variant is an instance), `VariantOn.symm` and `InstanceOn.trans`.
- `tupleVars S t N`: the variables of `t` at the sites of `S` whose keys are below `N`, as a list
  (`mem_tupleVars`).
- `SymbolsBelow n t`: every head of `t` has its symbol (`Head.underlying`) below `n`. Every term
  has such a bound (`exists_symbolsBelow`), and so has every tuple on the sites of bounded keys
  (`exists_symbolsBelow_tuple`, through the bound of a finite family, `exists_bound_family`).
- `freezeTermVar b x`: the ground term `h_x(l)`, the plain symbol `b + 6 + x` applied to the
  constant `branchTerm .left`. The signature gives arity one to every symbol outside
  `{1, 2, 3, 5}`, so `h_x` is unary, and fresh for every term whose symbols lie below `b + 6`.
  `freezeTerm b t`, the generic ground instance of `t`, substitutes `freezeTermVar b x` for each
  variable `x` (`ground_freezeTerm`, `plainTerm_freezeTerm`), and `unfreezeTerm b` undoes it,
  replacing each `h_x(…)` by `x` (`unfreezeTerm_freezeTerm`). These names are unrelated to the
  model's freezing of sites in the frozen cut (`LocalisedStellar.Freezing`).

**The proofs.** Lemma G is D's: `unfreezeTerm b` commutes with substitution on terms without the
fresh symbols (`unfreezeTerm_subst`), so it carries a substitution from `t` to the generic ground
instance of `t′` to one from `t` to `t′`. Mutual instances: the second substitution undoes the
first at every variable of `t` (`Term.subst_var_of_subst_subst`), so the first sends those
variables to variables, injectively, and that partial bijection extends to a permutation (the main
library's `VariablePermutation.exists_extending`). For a ground `s`, no substitution moves `s` (the
main library's `Term.subst_of_ground`).

**Source contract.** The library's first-order terms (ES2022 Defs 2.1–2.6, colours as heads),
over the MLL signature, with `Term.subst` and syntactic equality; and the localised stellar model
of `LocalisedStellar.Core` for `Unifiable` only, whose header states the model's contract in full.
The model is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed;
(c) stays the established reconstruction in the main library. No most general unifiers are used:
no `hMGU` appears.

**What is not claimed.**
- Anything about terms under equations, or about other signatures: the fresh symbols and the
  generic ground instance use the MLL signature's unary symbols. `Term.subst_var_of_subst_subst`,
  `SymbolsBelow`, `SymbolsBelow.mono` and `exists_symbolsBelow` hold for any signature.
- Anything about constellations, tests or orthogonality: those are in
  `LocalisedStellar.AdmissibleSeparation`, which is the only module that uses this one.
- A result of the sources: Lemma G and mutual instances are #58's research, for Theorem D2.

**The public surface.** The three headlines above and the supporting declarations, all public, as
the promotion's map keeps them: `InstanceOn`, `VariantOn`, `VariantOn.instanceOn`, `VariantOn.symm`,
`InstanceOn.trans`, `tupleVars`, `mem_tupleVars`, `not_instanceOn_of_not_variantOn`,
`Term.subst_var_of_subst_subst`, `SymbolsBelow`, `SymbolsBelow.mono`, `exists_bound_family`,
`exists_symbolsBelow`, `exists_symbolsBelow_tuple`, `freezeTermVar`, `freezeTerm`,
`ground_freezeTermVar`, `plainTerm_freezeTermVar`, `ground_freezeTerm`, `plainTerm_freezeTerm`,
`unfreezeTerm`, `unfreezeTerm_freezeTermVar`, `unfreezeTerm_subst`, `unfreezeTerm_freezeTerm` and
`instanceOn_freezeTerm`. No declaration of the module is private.

**Its place.** An experimental alternative (role X), in `Experiments`, beside the model. Most of
these facts are about terms only, but their one client is Theorem D2, so they stay beside it, as
the promotion's map places them.

**The records** (#58). Lemma G and the cases of the separating test that use it are agent D's, by
hand (issuecomment-7224838632, §1). Agent L1 proved them in Lean, with Theorem D2
(issuecomment-7227598704). Review 32 (issuecomment-7235747978) decided to promote the R00 results;
agent PP's package (issuecomment-7236523004), review 33 (issuecomment-7236752909) and PP's addendum
(issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** 28 of the 31 declarations of the probe
`Probe/SeparationTerms.lean` of branch `research/c3-r00-products` at 408998d (blob 8baaeeb,
unchanged since its one commit, 64ea936), with their statements and proofs unchanged but for the
names: the probe's namespace `MLL.ProbeR00` is the model's, `MLL.LocalisedStellar`, and the probe's
`freeze`, `freezeVar` and `unfreeze`, which would clash with the model's `freeze`, are `freezeTerm`,
`freezeTermVar` and `unfreezeTerm`, in every name made from them (`instanceOn_of_freeze` is
`instanceOn_of_freezeTerm`). The other three are copies of main-library lemmas and are not ported:
the composition of substitutions `Term.subst_subst` is `SourceDualDescent.subst_subst`
(`RayDuality`), and `Term.subst_of_ground` and `Term.ground_subst` are `Term.subst_of_ground` and
`Term.ground_subst` of `TermVariables`, the second ported there by an earlier part of the
promotion. The module header is new; in the docstrings, the citation of D's report (§1) is
shortened to the agent, whose #58 record is above.

**Imports.** The module imports `LocalisedStellar.Core`, which owns `Unifiable`, and the main
library's `PartitionOrthogonality`, which owns `SitePartition.siteOf` and `siteOf_key`, the site
of a key, through which `tupleVars` and `exists_symbolsBelow_tuple` read the sites of bounded keys.
Every other module that owns a declaration the proofs use is in their import closure, so the build
needs no other import: the terms and substitutions of `Syntax` (with `VariablePermutation`),
`RayDuality`, `TermVariables` and `PartialExecutionFragment`, the plain terms of
`ObjectiveFragment`, the signature and `branchTerm` of `ProofStructureVehicle`,
`plainTerm_branchTerm` of `ProofStructureTests`, and `StableSite`.

**Scope.** First-order terms over the MLL signature, for the localised, restricted reconstruction
of `LocalisedStellar.Core`. Not ES2022 as printed, and no equivalence with ES2022's semantics is
claimed.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (siteOf siteOf_key)

/-! ## Substitutions and ground terms -/

section Substitution

variable {σ : Signature}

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
def freezeTermVar (b x : Nat) : Term signature :=
  .app (.plain (b + 6 + x)) fun _ => branchTerm .left

/-- **The generic ground instance**: each variable `x` to `h_x(l)`. -/
def freezeTerm (b : Nat) (t : Term signature) : Term signature :=
  Term.subst (freezeTermVar b) t

theorem ground_freezeTermVar (b x : Nat) : Term.Ground (freezeTermVar b x) := fun _ => fun i => i.elim0

theorem plainTerm_freezeTermVar (b x : Nat) : PlainTerm (freezeTermVar b x) :=
  PlainTerm.app _ _ fun _ => plainTerm_branchTerm _

theorem ground_freezeTerm (b : Nat) (t : Term signature) : Term.Ground (freezeTerm b t) :=
  Term.ground_subst (ground_freezeTermVar b) t

theorem plainTerm_freezeTerm (b : Nat) {t : Term signature} (ht : PlainTerm t) :
    PlainTerm (freezeTerm b t) :=
  ht.subst_closed _ (plainTerm_freezeTermVar b)

/-- **Undoing the freeze**: each `h_x(…)` with `h_x` fresh becomes `x`. -/
def unfreezeTerm (b : Nat) : Term signature → Term signature
  | .var x => .var x
  | .app (.plain f) args =>
      if b + 6 ≤ f then .var (f - (b + 6)) else .app (.plain f) fun i => unfreezeTerm b (args i)
  | .app (.colour p f h) args => .app (.colour p f h) fun i => unfreezeTerm b (args i)

theorem unfreezeTerm_freezeTermVar (b x : Nat) : unfreezeTerm b (freezeTermVar b x) = .var x := by
  show (if b + 6 ≤ b + 6 + x then Term.var (b + 6 + x - (b + 6)) else _) = _
  rw [ite_eq_left (by omega), show b + 6 + x - (b + 6) = x by omega]

/-- **Undoing the freeze commutes with substitution** on a term without the fresh symbols. -/
theorem unfreezeTerm_subst (b : Nat) (α : Nat → Term signature) :
    ∀ {u : Term signature}, SymbolsBelow (b + 6) u →
      unfreezeTerm b (Term.subst α u) = Term.subst (fun x => unfreezeTerm b (α x)) u
  | .var _, _ => rfl
  | .app (.plain f) args, ⟨hf, ha⟩ => by
      have hf' : ¬ b + 6 ≤ f := by
        change f < b + 6 at hf
        omega
      change (if b + 6 ≤ f then Term.var (f - (b + 6))
        else Term.app (.plain f) fun i => unfreezeTerm b (Term.subst α (args i))) =
          Term.app (.plain f) fun i => Term.subst _ (args i)
      rw [ite_eq_right hf']
      exact congrArg (Term.app (.plain f)) (funext fun i => unfreezeTerm_subst b α (ha i))
  | .app (.colour p f h) args, ⟨_, ha⟩ => by
      change Term.app (.colour p f h) (fun i => unfreezeTerm b (Term.subst α (args i))) =
        Term.app (.colour p f h) fun i => Term.subst _ (args i)
      exact congrArg (Term.app (.colour p f h)) (funext fun i => unfreezeTerm_subst b α (ha i))

theorem unfreezeTerm_freezeTerm (b : Nat) {u : Term signature} (hu : SymbolsBelow (b + 6) u) :
    unfreezeTerm b (freezeTerm b u) = u := by
  unfold freezeTerm
  rw [unfreezeTerm_subst b _ hu]
  simp only [unfreezeTerm_freezeTermVar]
  exact Term.subst_var u

/-- **Lemma G** (agent D): if the generic ground instance `t′θ` of `t′` is an instance of `t`,
then `t′` is an instance of `t`, on the sites of `S`, the fresh symbols being above those of both
tuples. -/
theorem instanceOn_of_freezeTerm {S : StableSite → Prop} {t t' : StableSite → Term signature} {b : Nat}
    (ht : ∀ ℓ, S ℓ → SymbolsBelow (b + 6) (t ℓ)) (ht' : ∀ ℓ, S ℓ → SymbolsBelow (b + 6) (t' ℓ))
    (h : InstanceOn S t fun ℓ => freezeTerm b (t' ℓ)) : InstanceOn S t t' := by
  obtain ⟨α, hα⟩ := h
  refine ⟨fun x => unfreezeTerm b (α x), fun ℓ hS => ?_⟩
  rw [← unfreezeTerm_subst b α (ht ℓ hS), hα ℓ hS, unfreezeTerm_freezeTerm b (ht' ℓ hS)]

/-- **A generic ground instance is an instance.** -/
theorem instanceOn_freezeTerm (S : StableSite → Prop) (t : StableSite → Term signature) (b : Nat) :
    InstanceOn S t fun ℓ => freezeTerm b (t ℓ) :=
  ⟨freezeTermVar b, fun _ _ => rfl⟩

/-- **An instance of an instance is an instance.** -/
theorem InstanceOn.trans {S : StableSite → Prop} {t t' t'' : StableSite → Term signature}
    (h : InstanceOn S t t') (h' : InstanceOn S t' t'') : InstanceOn S t t'' := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨β, hβ⟩ := h'
  exact ⟨fun x => Term.subst β (α x), fun ℓ hS => by
    rw [← SourceDualDescent.subst_subst, hα ℓ hS, hβ ℓ hS]⟩

end LemmaG

end TranscendentalSyntax.MLL.LocalisedStellar
