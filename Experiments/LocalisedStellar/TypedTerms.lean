import Experiments.LocalisedStellar.TermCategory

/-!
# The localised stellar model: the term level of K3, the typed unary terms `M(i, i′)`

In the localised stellar model ((V0) in #58, C3), in its regime R00: the terms that K3 puts on the
comonoid morphisms between negative literals, the typed unary terms `M(i, i′)`, with substitution
for `x` as their composition, and Lemma M, which characterises them by the payloads they send. Like
the rest of the model, this is an experimental alternative in the blueprint's sense (role X), not
ES2022 as printed; (c) stays the established reconstruction in the main library.

**One canonical presentation.** R00's term category `Fam_×(M)` is presented canonically by
`LocalisedStellar.TermCategory`. `InM`, `IsUnary` and `substX` are K3's names for TermCategory's
`M`, `OneVar` and `inst` (abbreviations): `InM i i' t` is `M i i' t`, `IsUnary t` is `OneVar t`,
and `substX t' t` is `inst t t'`, the arguments exchanged. K3's list-indexed homs `FamHom`, in
`LocalisedStellar.TermCategoryLists`, abbreviate `TermCategory.Hom` over `ctxOfList` (the ordinary
family `Hom`, not the completion's `HomZero`), with K3's accessors kept; the identification of the
two presentations is there.

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`.
- *Unary terms and substitution.* `IsUnary t`: `t` is plain and has no variable but `x = X` (the
  variable `0`); `x` need not occur, so ground plain terms are unary. `substX t' t` replaces every
  variable of `t'` by `t`, which on a unary `t'` is `t'[t/x]`. Unary terms are closed under it
  (`IsUnary.substX`), `x` is a unit on both sides (`substX_X`, and `X_substX` for a unary `t`), it
  is associative (`substX_assoc`), and it commutes with `·` and fixes the index numerals
  (`substX_dot`, `substX_indexTerm`). An occurrence of `v` in `t[θ]` comes from an occurrence of
  some `x` in `t` with `v` in `θ x` (`hasVar_subst`).
- *`M(i, i′)`* (`InM`, agent K's Lemma M taken as the definition, which is TermCategory's): `x` when
  `i = i′`, and the terms `(indexTerm i′)·b` with `b` unary. Its terms are unary (`InM.isUnary`),
  it contains `x` at `i = i′` (`inM_X`), and it is closed under substitution, from `M(i, i′)` and
  `M(i′, i″)` into `M(i, i″)` (`inM_substX`). With the unit and associativity laws above, `M` is a
  category on the indices, stated pointwise; no category record bundles it here.
- *Lemma M* (`inM_iff`): `t ∈ M(i, i′)` exactly when `t` is unary and sends every plain `u`
  unifiable with `i·Y` (`dot (indexTerm i) X`) to a term unifiable with `i′·Y`.
  - One inclusion is `unifiable_of_inM`.
  - The other (`inM_of_typed`) uses only the two ground instances `i·l` and `i·r` of `i·Y`
    (`inM_of_ground`, with `groundIndex_facts`): `t[i·b/x]` is ground, so it is `i′·s` on the nose.
    A variable `t` is `x`, with `i = i′` by the injectivity of `indexTerm`. Otherwise `t = a·b`
    (`eq_dot_of_subst_eq_dot`), and `a` has no variable, since substitution for `x` is injective
    on a term with `x` (`substX_inj_of_hasVar`) and `i·l ≠ i·r`; so `a = indexTerm i′`
    (`subst_of_noVar`).

**What some names mean, exactly.**
- `IsUnary` is TermCategory's `T({x})`, ground terms included; it is not "the variable `x` occurs".
- `substX t' t` is `t'[t/x]` only on unary `t'`; in general it replaces every variable of `t'`.
- `inM_iff` is Lemma M: the definition `InM` is K's form, and `inM_iff` proves it equal to K's set
  of typed unary terms. Its stellar reading, membership and admissibility of K3's arrows, is in
  `LocalisedStellar.TypedArrows`.

**Hypotheses.** Beyond the terms and indices that each statement names, the theorems assume exactly:
- `IsUnary.substX`: `IsUnary t'` and `IsUnary t`; `X_substX`: `IsUnary t`;
- `hasVar_subst`: `(Term.subst θ t).HasVar v`;
- `InM.isUnary`: `InM i i' t`; `inM_substX`: `InM i i' t` and `InM i' i'' t'`;
- `unifiable_of_inM`: `InM i i' t` and `Unifiable u (dot (indexTerm i) X)`;
- `substX_inj_of_hasVar`: `s.HasVar 0` and `substX s u₁ = substX s u₂`;
- `subst_of_noVar`: `∀ v, ¬ s.HasVar v`;
- `eq_dot_of_subst_eq_dot`: `∀ v, t ≠ .var v` and `Term.subst θ t = dot a b`;
- `inM_of_ground`: `IsUnary t`, and that `t` sends `i·b` to a term unifiable with `i′·Y` for both
  branches `b`; `inM_of_typed`: `IsUnary t`, and that `t` sends every plain `u` unifiable with
  `i·Y` to a term unifiable with `i′·Y`;
- the others: nothing.

No `hMGU`, no constellation and no execution.

**Source contract.** The term level of the localised stellar model of `LocalisedStellar.Core`,
whose header states its contract in full, in the regime R00, the repaired model: intrinsic
polarity, the one-class pole, the localised universe, admissibility, static saturation and the
wired cut, under the hypotheses H1–H4; not ES2022 as printed, nor unrestricted stellar resolution.
Terms only, with syntactic equality. The contract of K3, agent PP's package (§5): `hMGU` wherever
a composite occurs, R00's `C` up to `~ps`, nonempty families; its theorems on constellations are
in `LocalisedStellar.TypedArrows` and `LocalisedStellar.UnaryComposites`, on the literals, in
`LocalisedStellar.FamilyProducts` for one input (E8), and in `LocalisedStellar.Decomposition` and
`LocalisedStellar.FamilyFunctor` for several inputs (E9), with the explicit representative in
`LocalisedStellar.ExplicitRepresentative` (E10). R00 is one of the regimes investigated (R00, R10,
R01 and R11; `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the
correct interpretation of stellar resolution, or that these results hold for Eng–Seiller's
calculus without qualification.

**What is not claimed.**
- Anything about constellations or execution: K3's arrows are in `LocalisedStellar.TypedArrows`,
  and K3 on the literals in `LocalisedStellar.UnaryComposites`.
- A category record for `M`: its laws are stated pointwise; TermCategory is the presentation of
  `Fam_×(M)`.
- Comprehension, dependent types, or terms with input patterns.
- A result of the sources: this is new mathematics from #58's research.

**The public surface.** All 22 declarations are public, as the promotion's map keeps them:
`IsUnary`, `substX`, `hasVar_subst`, `isUnary_X`, `IsUnary.substX`, `substX_X`, `X_substX`,
`substX_assoc`, `substX_dot`, `substX_indexTerm`, `InM`, `InM.isUnary`, `inM_X`, `inM_substX`,
`unifiable_of_inM`, `substX_inj_of_hasVar`, `subst_of_noVar`, `eq_dot_of_subst_eq_dot`,
`groundIndex_facts`, `inM_of_ground`, `inM_of_typed` and `inM_iff`.

**Axioms** (`#print axioms`): within `propext`, `Classical.choice` and `Quot.sound`; `inM_iff` uses
all three, as on the research branch.

**The records** (#58). Agent K stated Lemma M and K3 by hand (issuecomment-7224838632). Agent L2
proved Lemma M in both directions in Lean, in its phase 2 (issuecomment-7228641003) [Lean research,
branch `research/c3-r00-products`]. Review 32 (issuecomment-7235747978) decided to promote the R00
results; agent PP's package (issuecomment-7236523004, PR E7, its contract in §5), review 33
(issuecomment-7236752909) and PP's addendum (issuecomment-7237456343, §3: one canonical
presentation) set their names and contracts, and issuecomment-7238176614 made the abbreviations
of this module and of `FamHom` part of this PR.

**Changes from the research proofs.** The probe `Probe/R00TypedTerms.lean` of branch
`research/c3-r00-products` at 408998d (blob 9002ad8, last changed in 4b25a68), its sections on
unary terms and on `M(i, i′)`; its section on `FamHom` is in `LocalisedStellar.TermCategoryLists`.
Statements and proofs are unchanged but for these.
- *The term level is merged* (PP's addendum, §3): `IsUnary`, `substX` and `InM`, definitions in the
  probe, are abbreviations of `TermCategory.OneVar`, `inst` (arguments exchanged) and `M`. Their
  values and kinds change, as declared; their types and every statement here are unchanged, and
  the probe's bodies equal the new ones by `rfl` (`IsUnary t` is `PlainTerm t ∧ ∀ v, t.HasVar v →
  v = 0`, `substX t' t` is `Term.subst (fun _ => t) t'`).
- *Four proof steps* that unfolded the old bodies follow the abbreviations: `substX_assoc`,
  `substX_inj_of_hasVar` and `inM_of_ground` unfold `TermCategory.inst` after `substX`; and in
  `inM_substX`, where `rcases` now yields the unary term's hypothesis in `M`'s form, `OneVar b'`,
  `hb'.substX h.isUnary` is written `IsUnary.substX hb' h.isUnary`.
- The module header is new; "agent K, final report §4.3" is "agent K".

**Imports.** `LocalisedStellar.TermCategory`, which owns `M`, `OneVar` and `inst`. Every other
module that owns a declaration used here is in its closure: `LocalisedStellar.Core` (`indexTerm`,
`indexTerm_injective`, `subst_indexTerm`, `plainTerm_indexTerm`, `Unifiable`) and, in the main
library, `ProofStructureVehicle` (`signature`, `X`, `dot`, `branchTerm`), `ProofStructureTests`
(`plainTerm_dot`, `plainTerm_branchTerm`), `ProofStructureTensorPar` (`subst_dot`,
`subst_branchTerm`), `CorrectionGraphs` (`dot_inj`), `ObjectiveFragment` (`PlainTerm`),
`TermVariables` (`Term.HasVar`, `Term.subst_congr_hasVar`), `RayDuality`
(`SourceDualDescent.subst_subst`) and `ExecutionMatching` (`Term.subst_var_zero_eq_self`). The
probe imported `LocalisedStellar.Core`; the abbreviations need TermCategory.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Unary terms and substitution -/

section Unary

/-- **A unary term**: a plain term with no variable but `x = X` (the variable `0`), which need not
occur, so ground plain terms are unary. K3's name for `TermCategory.OneVar`, an abbreviation. -/
abbrev IsUnary (t : Term signature) : Prop := TermCategory.OneVar t

/-- **Substitution for `x`**: every variable of `t'` replaced by `t`, which is `t'[t/x]` on a unary
`t'`. K3's name for `TermCategory.inst`, with its arguments exchanged, an abbreviation. -/
abbrev substX (t' t : Term signature) : Term signature := TermCategory.inst t t'

/-- **An occurrence of `v` in `t[θ]`** comes from an occurrence of some `x` in `t` with `v` in
`θ x`. -/
theorem hasVar_subst {θ : Nat → Term signature} :
    ∀ {t : Term signature} {v : Nat}, (Term.subst θ t).HasVar v → ∃ x, t.HasVar x ∧ (θ x).HasVar v
  | .var y, _, h => ⟨y, rfl, h⟩
  | .app _ args, _, ⟨i, hi⟩ =>
      let ⟨x, hx, hxv⟩ := hasVar_subst (t := args i) hi
      ⟨x, ⟨i, hx⟩, hxv⟩

theorem isUnary_X : IsUnary X := ⟨PlainTerm.var 0, fun _ h => h.symm⟩

/-- **Substituting a unary term in a unary term gives a unary term.** -/
theorem IsUnary.substX {t' t : Term signature} (h' : IsUnary t') (h : IsUnary t) :
    IsUnary (substX t' t) :=
  ⟨h'.1.subst_closed _ fun _ => h.1, fun v hv => by
    obtain ⟨_, -, hxv⟩ := hasVar_subst hv
    exact h.2 v hxv⟩

theorem substX_X (t : Term signature) : substX X t = t := rfl

theorem X_substX {t : Term signature} (h : IsUnary t) : substX t X = t :=
  Term.subst_var_zero_eq_self h.2

theorem substX_assoc (t'' t' t : Term signature) :
    substX t'' (substX t' t) = substX (substX t'' t') t := by
  unfold substX TermCategory.inst
  rw [SourceDualDescent.subst_subst]

theorem substX_dot (a b t : Term signature) : substX (dot a b) t = dot (substX a t) (substX b t) :=
  subst_dot _ a b

theorem substX_indexTerm (i : Nat) (t : Term signature) : substX (indexTerm i) t = indexTerm i :=
  subst_indexTerm _ i

end Unary

/-! ## The typed unary terms `M(i, i′)` -/

section Typed

/-- **`M(i, i′)`, in the form of Lemma M** (agent K): `x` when `i = i′`, and the terms
`(indexTerm i′)·b` with `b` unary. K3's name for `TermCategory.M`, an abbreviation. -/
abbrev InM (i i' : Nat) (t : Term signature) : Prop := TermCategory.M i i' t

theorem InM.isUnary {i i' : Nat} {t : Term signature} (h : InM i i' t) : IsUnary t := by
  rcases h with ⟨-, rfl⟩ | ⟨b, hb, rfl⟩
  · exact isUnary_X
  · refine ⟨plainTerm_dot (plainTerm_indexTerm i') hb.1, fun v hv => ?_⟩
    obtain ⟨j, hj⟩ := hv
    by_cases h0 : j.val = 0
    · have e : (fun j : Fin 2 => if j.val = 0 then indexTerm i' else b) j = indexTerm i' := by
        simp only [h0, ↓reduceIte]
      rw [e] at hj
      have := congrArg (Term.HasVar v) (subst_indexTerm (fun _ => .var (v + 1)) i')
      rw [← this] at hj
      obtain ⟨_, -, hxv⟩ := hasVar_subst hj
      exact absurd hxv (by simp [Term.HasVar])
    · have e : (fun j : Fin 2 => if j.val = 0 then indexTerm i' else b) j = b := by
        simp only [h0, ↓reduceIte]
      rw [e] at hj
      exact hb.2 v hj

/-- **The identity**: `x ∈ M(i, i)`. -/
theorem inM_X (i : Nat) : InM i i X := .inl ⟨rfl, rfl⟩

/-- **Composition is substitution**: `t ∈ M(i, i′)` and `t' ∈ M(i′, i″)` give
`t'[t/x] ∈ M(i, i″)`. -/
theorem inM_substX {i i' i'' : Nat} {t t' : Term signature} (h : InM i i' t) (h' : InM i' i'' t') :
    InM i i'' (substX t' t) := by
  rcases h' with ⟨rfl, rfl⟩ | ⟨b', hb', rfl⟩
  · rw [substX_X]
    exact h
  · refine .inr ⟨substX b' t, IsUnary.substX hb' h.isUnary, ?_⟩
    rw [substX_dot, substX_indexTerm]

/-- **Lemma M, the inclusion that the typing gives**: a term of `M(i, i′)` sends every `u` unifiable
with `i·Y` to a term unifiable with `i′·Y`; `u` need not be plain. -/
theorem unifiable_of_inM {i i' : Nat} {t : Term signature} (h : InM i i' t) {u : Term signature}
    (hu : Unifiable u (dot (indexTerm i) X)) : Unifiable (substX t u) (dot (indexTerm i') X) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨b, -, rfl⟩
  · exact hu
  · refine ⟨fun x => .var x, fun _ => substX b u, ?_⟩
    rw [Term.subst_var, substX_dot, substX_indexTerm, subst_dot, subst_indexTerm]
    rfl

/-- **Substitution for `x` is injective on a term that has `x`.** -/
theorem substX_inj_of_hasVar : ∀ {s : Term signature} {u₁ u₂ : Term signature}, s.HasVar 0 →
    substX s u₁ = substX s u₂ → u₁ = u₂
  | .var _, _, _, _, e => e
  | .app _ args, _, _, ⟨i, hi⟩, e => by
      unfold substX TermCategory.inst Term.subst at e
      injection e with _ e'
      exact substX_inj_of_hasVar hi (congrFun e' i)

/-- **A term with no variable is fixed by every substitution.** -/
theorem subst_of_noVar {θ : Nat → Term signature} {s : Term signature}
    (h : ∀ v, ¬ s.HasVar v) : Term.subst θ s = s :=
  (Term.subst_congr_hasVar θ (fun x => .var x) fun v hv => absurd hv (h v)).trans (Term.subst_var s)

/-- **A non-variable term whose instance is a `·` is a `·`.** -/
theorem eq_dot_of_subst_eq_dot {θ : Nat → Term signature} {t a b : Term signature}
    (ht : ∀ v, t ≠ .var v) (e : Term.subst θ t = dot a b) :
    ∃ a' b', t = dot a' b' ∧ Term.subst θ a' = a ∧ Term.subst θ b' = b := by
  cases t with
  | var v => exact absurd rfl (ht v)
  | app hd args =>
      unfold Term.subst dot at e
      injection e with h₁ h₂
      subst h₁
      have h₃ := eq_of_heq h₂
      refine ⟨args ⟨0, by decide⟩, args ⟨1, by decide⟩, ?_, congrFun h₃ ⟨0, by decide⟩,
        congrFun h₃ ⟨1, by decide⟩⟩
      unfold dot
      refine congrArg (Term.app (.plain 1)) (funext fun j => ?_)
      have hj : j.val < 2 := j.isLt
      by_cases h0 : j.val = 0
      · simp only [h0, ↓reduceIte]
        exact congrArg args (Fin.ext h0)
      · simp only [h0, ↓reduceIte]
        exact congrArg args (Fin.ext (show j.val = 1 by omega))

/-- **The ground instance `i·b`** of `i·Y`, for a branch `b`: it is plain, unifiable with `i·Y`,
and fixed by every substitution. -/
theorem groundIndex_facts (i : Nat) (b : Branch) :
    PlainTerm (dot (indexTerm i) (branchTerm b)) ∧
      Unifiable (dot (indexTerm i) (branchTerm b)) (dot (indexTerm i) X) ∧
      ∀ θ : Nat → Term signature,
        Term.subst θ (dot (indexTerm i) (branchTerm b)) = dot (indexTerm i) (branchTerm b) := by
  have hfix : ∀ θ : Nat → Term signature,
      Term.subst θ (dot (indexTerm i) (branchTerm b)) = dot (indexTerm i) (branchTerm b) :=
    fun θ => by rw [subst_dot, subst_indexTerm, subst_branchTerm]
  refine ⟨plainTerm_dot (plainTerm_indexTerm i) (plainTerm_branchTerm b),
    ⟨fun x => .var x, fun _ => branchTerm b, ?_⟩, hfix⟩
  rw [hfix, subst_dot, subst_indexTerm]
  rfl

/-- **Two ground instances decide `M(i, i′)`**: a unary term that sends both `i·l` and `i·r` to
terms unifiable with `i′·Y` is in `M(i, i′)`. -/
theorem inM_of_ground {i i' : Nat} {t : Term signature} (ht : IsUnary t)
    (h : ∀ b : Branch, Unifiable (substX t (dot (indexTerm i) (branchTerm b)))
      (dot (indexTerm i') X)) : InM i i' t := by
  -- the instance of `t` at a ground `i·b` is ground, so it is `i′·s` on the nose
  have key : ∀ b : Branch, ∃ s, substX t (dot (indexTerm i) (branchTerm b)) =
      dot (indexTerm i') s := by
    intro b
    obtain ⟨-, -, hfix⟩ := groundIndex_facts i b
    obtain ⟨α, β, e⟩ := h b
    refine ⟨β 0, ?_⟩
    have hg : Term.subst α (substX t (dot (indexTerm i) (branchTerm b))) =
        substX t (dot (indexTerm i) (branchTerm b)) := by
      unfold substX TermCategory.inst
      rw [SourceDualDescent.subst_subst]
      simp only [hfix]
    rw [← hg, e, subst_dot, subst_indexTerm]
    rfl
  by_cases hv : ∃ v, t = .var v
  · obtain ⟨v, rfl⟩ := hv
    have hv0 : v = 0 := ht.2 v rfl
    subst hv0
    obtain ⟨s, e⟩ := key .right
    exact .inl ⟨(indexTerm_injective (dot_inj e).1), rfl⟩
  · have ht' : ∀ v, t ≠ .var v := fun v e => hv ⟨v, e⟩
    obtain ⟨s₁, e₁⟩ := key .right
    obtain ⟨s₂, e₂⟩ := key .left
    obtain ⟨a', b', rfl, ea₁, -⟩ := eq_dot_of_subst_eq_dot ht' e₁
    obtain ⟨a'', b'', e', ea₂, -⟩ := eq_dot_of_subst_eq_dot ht' e₂
    obtain ⟨rfl, rfl⟩ := dot_inj e'
    -- the head `a'` has no variable: else the two ground instances would agree
    have hnv : ∀ v, ¬ a'.HasVar v := by
      intro v hv'
      have hv0 : v = 0 := ht.2 v ⟨⟨0, by decide⟩, hv'⟩
      subst hv0
      have := substX_inj_of_hasVar hv' (ea₁.trans ea₂.symm)
      have hb := (dot_inj this).2
      unfold branchTerm at hb
      injection hb with hb'
      injection hb' with hb''
      omega
    have ha : a' = indexTerm i' := (subst_of_noVar hnv).symm.trans ea₁
    subst ha
    refine .inr ⟨b', ⟨?_, fun v hv' => ht.2 v ⟨⟨1, by decide⟩, hv'⟩⟩, rfl⟩
    have hp := ht.1
    unfold dot at hp
    cases hp with
    | app _ _ hargs => exact hargs ⟨1, by decide⟩

/-- **Lemma M, the other inclusion** (agent K): a unary term that sends every plain `u` unifiable
with `i·Y` to a term unifiable with `i′·Y` is in `M(i, i′)`. -/
theorem inM_of_typed {i i' : Nat} {t : Term signature} (ht : IsUnary t)
    (h : ∀ u, PlainTerm u → Unifiable u (dot (indexTerm i) X) →
      Unifiable (substX t u) (dot (indexTerm i') X)) : InM i i' t :=
  inM_of_ground ht fun b => h _ (groundIndex_facts i b).1 (groundIndex_facts i b).2.1

/-- **Lemma M** (agent K): `M(i, i′)` is K's set of typed unary terms, those that send every plain
payload unifiable with `i·Y` to one unifiable with `i′·Y`. -/
theorem inM_iff {i i' : Nat} {t : Term signature} :
    InM i i' t ↔ IsUnary t ∧ ∀ u, PlainTerm u → Unifiable u (dot (indexTerm i) X) →
      Unifiable (substX t u) (dot (indexTerm i') X) :=
  ⟨fun h => ⟨h.isUnary, fun _ _ hu => unifiable_of_inM h hu⟩, fun ⟨ht, h⟩ => inM_of_typed ht h⟩

end Typed

end TranscendentalSyntax.MLL.LocalisedStellar
