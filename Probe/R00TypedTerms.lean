import Experiments.LocalisedStellar.Core

/-!
# Research probe (#58, C3): the term level of K3, typed unary terms and `Fam_×(M)`

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`. Self-contained: it uses only R00's terms
(`SourceStellar.Term signature`, `dot`, `X`, `indexTerm`), no constellation and no execution.

**The typed unary terms** (agent K, final report §4.3, Lemma M's form; `InM`).
`M(i, i′) = {x : i = i′} ∪ {(indexTerm i′)·b : b a unary term}`, a unary term being a plain term
whose only variable is `x = X` (`IsUnary`). Composition is substitution for `x` (`substX`), and the
identity is `x`: a category on the indices (`inM_substX`, `substX_X`, `X_substX`, `substX_assoc`).

**Lemma M** (`inM_iff`): `M(i, i′)` is K's set `{t unary : t[u/x] ~ i′·Y for every plain u ~ i·Y}`.
- `M(i, i′)` is in it (`unifiable_of_inM`).
- Conversely (`inM_of_typed`), only the two ground instances `i·l` and `i·r` of `i·Y` are used:
  `t[i·b/x]` is ground, so it is `i′·s` on the nose. A variable `t` is `x`, with `i = i′` by the
  injectivity of `indexTerm`. Otherwise `t = a·b`, and `a` has no variable, since substitution
  for `x` is injective on a term with `x` (`substX_inj_of_hasVar`) and `i·l ≠ i·r`; so
  `a = indexTerm i′`.

**`Fam_×(M)`** (agent K, §4.4; `FamHom`). For lists of indices `δs` and `γs`, a hom `δs → γs` is,
for each output `k`, an input `φ(k)` and a typed term `t_k ∈ M(δ_{φ(k)}, γ_k)`: the hom-sets
`∏_k Σ_j M(δ_j, γ_k)` of the free finite-product completion of `M`. Composition is substitution
(`FamHom.comp`: output `l` of `g ∘ f` comes from input `φ_f(φ_g(l))` with the term
`t_g(l)[t_f(φ_g(l))/x]`, K's "composition is substitution"), the identity is `k ↦ (k, x)`, and the
category laws hold (`FamHom.id_comp`, `FamHom.comp_id`, `FamHom.comp_assoc`). Concatenation of
outputs is a product (`FamHom.fst_pair`, `FamHom.snd_pair`, `FamHom.pair_fst_snd`): a hom into
`γs ++ γs'` is exactly a pair of homs, the term level of Fox's theorem on negative `⅋`-products,
with `⅋` as concatenation.

This is the description to which K3 carries the hom-sets of `C` between negative `⅋`-products.
The model-level bijection (K3 proper) is not formalised here; its statement is in the probe's
report, with the steps that remain.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

/-! ## Unary terms and substitution -/

section Unary

/-- **A unary term**: a plain term whose only variable is `x = X` (the variable `0`). -/
def IsUnary (t : Term signature) : Prop := PlainTerm t ∧ ∀ v, t.HasVar v → v = 0

/-- **Substitution for `x`**: `t'[t/x]`, on unary terms. -/
def substX (t' t : Term signature) : Term signature := Term.subst (fun _ => t) t'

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
  unfold substX
  rw [SourceDualDescent.subst_subst]

theorem substX_dot (a b t : Term signature) : substX (dot a b) t = dot (substX a t) (substX b t) :=
  subst_dot _ a b

theorem substX_indexTerm (i : Nat) (t : Term signature) : substX (indexTerm i) t = indexTerm i :=
  subst_indexTerm _ i

end Unary

/-! ## The typed unary terms `M(i, i′)` -/

section Typed

/-- **`M(i, i′)`, in the form of Lemma M** (agent K, §4.3): `x` when `i = i′`, and the terms
`(indexTerm i′)·b` with `b` unary. -/
def InM (i i' : Nat) (t : Term signature) : Prop :=
  (i = i' ∧ t = X) ∨ ∃ b, IsUnary b ∧ t = dot (indexTerm i') b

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
  · refine .inr ⟨substX b' t, hb'.substX h.isUnary, ?_⟩
    rw [substX_dot, substX_indexTerm]

/-- **Lemma M, the inclusion that the typing gives**: a term of `M(i, i′)` sends every plain `u`
unifiable with `i·Y` to a term unifiable with `i′·Y`. -/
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
      unfold substX Term.subst at e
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

/-- **The ground instance `i·b`** of `i·Y`, for a branch `b`. -/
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
      unfold substX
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

/-- **Lemma M, the other inclusion** (agent K, §4.3): a unary term that sends every plain `u`
unifiable with `i·Y` to a term unifiable with `i′·Y` is in `M(i, i′)`. -/
theorem inM_of_typed {i i' : Nat} {t : Term signature} (ht : IsUnary t)
    (h : ∀ u, PlainTerm u → Unifiable u (dot (indexTerm i) X) →
      Unifiable (substX t u) (dot (indexTerm i') X)) : InM i i' t :=
  inM_of_ground ht fun b => h _ (groundIndex_facts i b).1 (groundIndex_facts i b).2.1

/-- **Lemma M** (agent K, §4.3): `M(i, i′)` is K's set of typed unary terms, those that send every
plain payload unifiable with `i·Y` to one unifiable with `i′·Y`. -/
theorem inM_iff {i i' : Nat} {t : Term signature} :
    InM i i' t ↔ IsUnary t ∧ ∀ u, PlainTerm u → Unifiable u (dot (indexTerm i) X) →
      Unifiable (substX t u) (dot (indexTerm i') X) :=
  ⟨fun h => ⟨h.isUnary, fun _ _ hu => unifiable_of_inM h hu⟩, fun ⟨ht, h⟩ => inM_of_typed ht h⟩

end Typed

/-! ## `Fam_×(M)`: the free finite-product completion on nonempty families -/

section Fam

/-- **A hom of `Fam_×(M)` from `δs` to `γs`**: for each output `k`, the input `φ k` that it comes
from, and a typed term `t k ∈ M(δ_{φ k}, γ_k)`. -/
structure FamHom (δs γs : List Nat) where
  /-- The input of each output. -/
  φ : Fin γs.length → Fin δs.length
  /-- The term of each output. -/
  t : Fin γs.length → Term signature
  /-- The typing. -/
  typed : ∀ k, InM δs[φ k] γs[k] (t k)

namespace FamHom

variable {δs γs γs' εs ζs : List Nat}

theorem ext {f g : FamHom δs γs} (hφ : f.φ = g.φ) (ht : f.t = g.t) : f = g := by
  cases f
  cases g
  cases hφ
  cases ht
  rfl

/-- **The identity**: each output from itself, with the term `x`. -/
def id (δs : List Nat) : FamHom δs δs := ⟨fun k => k, fun _ => X, fun k => inM_X _⟩

/-- **Composition is substitution** (agent K, §4.4): output `l` of `g ∘ f` comes from input
`φ_f(φ_g(l))`, with the term `t_g(l)[t_f(φ_g(l))/x]`. -/
def comp (g : FamHom γs εs) (f : FamHom δs γs) : FamHom δs εs :=
  ⟨fun l => f.φ (g.φ l), fun l => substX (g.t l) (f.t (g.φ l)),
    fun l => inM_substX (f.typed (g.φ l)) (g.typed l)⟩

theorem id_comp (f : FamHom δs γs) : comp (id γs) f = f :=
  ext rfl (funext fun _ => substX_X _)

theorem comp_id (f : FamHom δs γs) : comp f (id δs) = f :=
  ext rfl (funext fun k => X_substX (f.typed k).isUnary)

theorem comp_assoc (h : FamHom εs ζs) (g : FamHom γs εs) (f : FamHom δs γs) :
    comp h (comp g f) = comp (comp h g) f :=
  ext rfl (funext fun _ => substX_assoc _ _ _)

/-- **The first projection** `δs ++ δs' → δs`. -/
def fst (δs δs' : List Nat) : FamHom (δs ++ δs') δs :=
  ⟨fun k => ⟨k.val, by simp; omega⟩, fun _ => X, fun k => by
    have : (δs ++ δs')[k.val]'(by simp; omega) = δs[k] := List.getElem_append_left k.isLt
    exact .inl ⟨this, rfl⟩⟩

/-- **The second projection** `δs ++ δs' → δs'`. -/
def snd (δs δs' : List Nat) : FamHom (δs ++ δs') δs' :=
  ⟨fun k => ⟨δs.length + k.val, by simp⟩, fun _ => X, fun k => by
    have : (δs ++ δs')[δs.length + k.val]'(by simp) = δs'[k] := by
      rw [List.getElem_append_right (by omega)]
      simp
    exact .inl ⟨this, rfl⟩⟩

/-- **The pairing** `⟨f, g⟩ : δs → γs ++ γs'`. -/
def pair (f : FamHom δs γs) (g : FamHom δs γs') : FamHom δs (γs ++ γs') :=
  ⟨fun k => if h : k.val < γs.length then f.φ ⟨k.val, h⟩
      else g.φ ⟨k.val - γs.length, by have := k.isLt; simp at this; omega⟩,
    fun k => if h : k.val < γs.length then f.t ⟨k.val, h⟩
      else g.t ⟨k.val - γs.length, by have := k.isLt; simp at this; omega⟩,
    fun k => by
      by_cases h : k.val < γs.length
      · simp only [h, ↓reduceDIte]
        have e : (γs ++ γs')[k] = γs[k.val] := List.getElem_append_left h
        rw [e]
        exact f.typed ⟨k.val, h⟩
      · simp only [h, ↓reduceDIte]
        have e : (γs ++ γs')[k] = γs'[k.val - γs.length]'(by have := k.isLt; simp at this; omega) :=
          List.getElem_append_right (by omega)
        rw [e]
        exact g.typed _⟩

theorem fst_pair (f : FamHom δs γs) (g : FamHom δs γs') : comp (fst γs γs') (pair f g) = f := by
  refine ext (funext fun k => ?_) (funext fun k => ?_)
  · show (if h : k.val < γs.length then f.φ ⟨k.val, h⟩ else _) = f.φ k
    simp [k.isLt]
  · show substX X (if h : k.val < γs.length then f.t ⟨k.val, h⟩ else _) = f.t k
    simp [k.isLt, substX_X]

theorem snd_pair (f : FamHom δs γs) (g : FamHom δs γs') : comp (snd γs γs') (pair f g) = g := by
  have hn : ∀ k : Fin γs'.length, ¬ (γs.length + k.val < γs.length) := fun k => by omega
  refine ext (funext fun k => ?_) (funext fun k => ?_)
  · show (if h : γs.length + k.val < γs.length then _ else
      g.φ ⟨γs.length + k.val - γs.length, _⟩) = g.φ k
    rw [dif_neg (hn k)]
    congr 1
    exact Fin.ext (by simp)
  · show substX X (if h : γs.length + k.val < γs.length then _ else
      g.t ⟨γs.length + k.val - γs.length, _⟩) = g.t k
    rw [dif_neg (hn k), substX_X]
    congr 1
    exact Fin.ext (by simp)

/-- **Concatenation is a product in `Fam_×(M)`**: a hom into `γs ++ γs'` is the pairing of its two
projections. With `fst_pair` and `snd_pair`, the bijection with pairs of homs. -/
theorem pair_fst_snd (h : FamHom δs (γs ++ γs')) :
    pair (comp (fst γs γs') h) (comp (snd γs γs') h) = h := by
  refine ext (funext fun k => ?_) (funext fun k => ?_)
  · by_cases hk : k.val < γs.length
    · show (if h' : k.val < γs.length then h.φ ⟨k.val, _⟩ else _) = h.φ k
      simp [hk]
    · show (if h' : k.val < γs.length then _ else h.φ ⟨γs.length + (k.val - γs.length), _⟩) =
        h.φ k
      simp only [hk, ↓reduceDIte]
      congr 1
      exact Fin.ext (by simp; omega)
  · by_cases hk : k.val < γs.length
    · show (if h' : k.val < γs.length then substX X (h.t ⟨k.val, _⟩) else _) = h.t k
      simp [hk, substX_X]
    · show (if h' : k.val < γs.length then _ else
        substX X (h.t ⟨γs.length + (k.val - γs.length), _⟩)) = h.t k
      simp only [hk, ↓reduceDIte, substX_X]
      congr 1
      exact Fin.ext (by simp; omega)

end FamHom

end Fam

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
