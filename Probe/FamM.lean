import Probe.FreeTermLifts
import Experiments.LocalisedStellar.Core

/-!
# Research probe (#58, C3): `Fam_×(M)`, the category of R00's typed unary terms

**Never merged into main.** A probe of review 29 (#58, issuecomment-7226312781), on the research
branch `research/c3-free-term-lifts`. A plain, self-contained definition of the category
`Fam_×(M)` that agent K's K3 identifies with the comonoid morphisms between negative `⅋`-products
(record issuecomment-7224838632, §2; agent K's report, §4; agent F's report, §1). K3 itself is not
used or proved here.

**Terms.** Over main's `signature` (`TranscendentalSyntax.ProofStructureVehicle`): the binary `dot`
(symbol `1`), the constants `l = branchTerm .left` (symbol `2`), `r = branchTerm .right`
(symbol `3`) and `g = gTerm` (symbol `5`), the variable `x = X` (the variable `0`), and
`indexTerm i` (`LocalisedStellar.Core`), with `indexTerm 0 = r` and `indexTerm (i+1) = l · indexTerm i`.
`T({x})` is the set of plain terms whose only variable is `x`, ground terms included (`OneVar`).

**M** (agent K's Lemma M, as the definition). `M(i, i′) = {x : i = i′} ∪ {(indexTerm i′)·b : b ∈
T({x})}` (`M`). Composition is substitution: `inst w t` replaces every variable of `t` by `w`,
which on `T({x})` is `t[w/x]`. Three facts (agent F's report, §1):
- (M-a) every `M(i, i′)` contains the two distinct constants `(indexTerm i′)·l` and
  `(indexTerm i′)·(l·l)` (`M_two_constants`);
- (M-b) no element of `M` is `l` or `l·l` (`M.ne_l_ll`);
- (M-c) if `t` contains `x`, then `w ↦ t[w/x]` is injective (`inst_injective`). This is Lemma U(a)
  (`FreeTermLifts.eq_of_subst_eq`).
And two of agent E's (Lemma 1(a) and (d)): an element of `M(e, i)` determines `i`
(`M.sort_unique`), and no subterm of an index term lies in `M` (`not_M_of_subterm_indexTerm`).

**Fam_×(M).** A family `(δ_j)_{j<m}` of sorts is a `Ctx`; the objects of `Fam_×(M)` are the nonempty
ones (`ObC`), and all of them, the empty family included, are the objects of `C⁺` (`ObCPlus`;
agent K, §5.2: the empty family is the formal terminal object, with no arrows out of it into a
nonempty family). An arrow `(δ_j)_{j<m} → (γ_k)_{k<n}` (`Hom`) is a pair `(φ, t)`: `att = φ : [n] → [m]`
and `t_k ∈ M(δ_{φ k}, γ_k)`. Composition (`Hom.comp`) is substitution, and the laws hold
(`Hom.comp_id`, `Hom.id_comp`, `Hom.comp_assoc`). The product `Γ ⅋ B` is concatenation
(`Ctx.append`), with the projection `fst Γ B`.

**Pullbacks** (`Cone`, `Cone.IsPullback`, `HasPullback`, `Carrable`): a cone over `E →p Γ ←σ Δ`
from a stage `D` is a pair of arrows with `p ∘ u = σ ∘ τ`; a pullback is a cone through which every
cone from a stage in the class `Ob` factors uniquely, and its apex is in `Ob`. `Ob` is `ObC` for
`Fam_×(M)` and `ObCPlus` for `C⁺`.

**The unused components** (`unusedList`, `Ctx.unused`, `Ctx.toUnused`): for `φ : [n] → [m]`, the
components of `E` that `φ` does not reach, in increasing order, and the projection onto them.
-/

namespace TranscendentalSyntax.MLL.ProbeFamM

open SourceStellar
open LocalisedStellar (indexTerm indexTerm_injective subst_indexTerm plainTerm_indexTerm)
open SourceStellar.FreeTermLifts (HasVar Ground Subterm subtermAt subtermAt_app_cons subtermAt_nil
  subst_congr eq_of_subst_eq subst_subst hasVar_subst subst_of_ground subst_eq_self
  subterm_subst_of_hasVar Bijection)

/-! ## Terms -/

section Terms

/-- **The probe's occurrence is main's**: `FreeTermLifts.HasVar` is `Term.HasVar`
(`TranscendentalSyntax.PartialExecutionFragment`), which `Probe.FreeTermLifts` could not import.
So Lemma U is stated for main's notion of occurrence. -/
theorem hasVar_iff_main {σ : Signature} {x : Nat} {t : Term σ} : HasVar x t ↔ Term.HasVar x t := by
  induction t with
  | var y => exact Iff.rfl
  | app head args ih =>
      exact ⟨fun ⟨i, hi⟩ => ⟨i, (ih i).mp hi⟩, fun ⟨i, hi⟩ => ⟨i, (ih i).mpr hi⟩⟩

theorem arity_dot : (Head.plain 1 : Head signature).arity = 2 := rfl

theorem arity_branchTerm (b : Branch) :
    (Head.plain (match b with | .left => 2 | .right => 3) : Head signature).arity = 0 := by
  cases b <;> rfl

theorem dot_ne_var (t u : Term signature) (y : Nat) : dot t u ≠ .var y := by
  intro h
  cases h

theorem branchTerm_ne_var (b : Branch) (y : Nat) : branchTerm b ≠ .var y := by
  cases b <;> (intro h; cases h)

theorem dot_ne_branchTerm (t u : Term signature) (b : Branch) : dot t u ≠ branchTerm b := by
  intro h
  cases b <;> (unfold dot branchTerm at h; injection h with hh; injection hh with hf; omega)

theorem branchTerm_left_ne_right : branchTerm .left ≠ branchTerm .right := by
  intro h
  unfold branchTerm at h
  injection h with hh
  injection hh with hf
  omega

/-- **No index term is `l`.** -/
theorem indexTerm_ne_left : ∀ n, indexTerm n ≠ branchTerm .left
  | 0 => fun h => branchTerm_left_ne_right h.symm
  | _ + 1 => dot_ne_branchTerm _ _ _

/-- **The variables of `t · u`** are those of `t` and of `u`. -/
theorem hasVar_dot {y : Nat} {t u : Term signature} :
    HasVar y (dot t u) ↔ HasVar y t ∨ HasVar y u := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases h0 : i.val = 0
    · exact .inl (by simpa [h0] using hi)
    · exact .inr (by simpa [h0] using hi)
  · rintro (h | h)
    · exact ⟨⟨0, by decide⟩, by simpa using h⟩
    · exact ⟨⟨1, by decide⟩, by simpa using h⟩

theorem ground_branchTerm (b : Branch) : Ground (branchTerm b) := by
  intro x h
  cases b
  · exact (show ∃ i : Fin 0, HasVar x (Fin.elim0 i : Term signature) from h).elim
      fun i _ => i.elim0
  · exact (show ∃ i : Fin 0, HasVar x (Fin.elim0 i : Term signature) from h).elim
      fun i _ => i.elim0

theorem ground_dot {t u : Term signature} (ht : Ground t) (hu : Ground u) : Ground (dot t u) :=
  fun x h => (hasVar_dot.mp h).elim (ht x) (hu x)

/-- **Index terms are ground.** -/
theorem ground_indexTerm : ∀ n, Ground (indexTerm n)
  | 0 => ground_branchTerm .right
  | n + 1 => ground_dot (ground_branchTerm .left) (ground_indexTerm n)

/-- **`t[w/x]`**: every variable of `t` replaced by `w`. On `T({x})`, and so on `M`, this is the
substitution of `w` for `x`. Composition in `Fam_×(M)` is `inst`. -/
def inst (w t : Term signature) : Term signature :=
  t.subst fun _ => w

@[simp] theorem inst_X (w : Term signature) : inst w X = w := rfl

@[simp] theorem inst_dot (w t u : Term signature) : inst w (dot t u) = dot (inst w t) (inst w u) :=
  subst_dot _ t u

@[simp] theorem inst_indexTerm (w : Term signature) (n : Nat) : inst w (indexTerm n) = indexTerm n :=
  subst_indexTerm _ n

@[simp] theorem inst_branchTerm (w : Term signature) (b : Branch) :
    inst w (branchTerm b) = branchTerm b :=
  subst_branchTerm _ b

/-- **Composition is associative.** -/
theorem inst_inst (w v t : Term signature) : inst w (inst v t) = inst (inst w v) t :=
  subst_subst _ _ t

theorem inst_of_ground {t : Term signature} (h : Ground t) (w : Term signature) : inst w t = t :=
  subst_of_ground h _

theorem subtermAt_branchTerm_cons (b : Branch) (i : Nat) (π : List Nat) :
    subtermAt (branchTerm b) (i :: π) = none := by
  cases b <;> exact dite_eq_right fun h => absurd h (Nat.not_lt_zero i)

/-- **The subterms of `l` and `r`**: themselves. -/
theorem subterm_branchTerm {s : Term signature} {b : Branch} (h : Subterm s (branchTerm b)) :
    s = branchTerm b := by
  obtain ⟨π, hπ⟩ := h
  cases π with
  | nil => exact (Option.some.inj ((subtermAt_nil _).symm.trans hπ)).symm
  | cons i π =>
      rw [subtermAt_branchTerm_cons] at hπ
      cases hπ

/-- **The subterms of `t · u`**: itself, and those of `t` and of `u`. -/
theorem subterm_dot {s t u : Term signature} (h : Subterm s (dot t u)) :
    s = dot t u ∨ Subterm s t ∨ Subterm s u := by
  obtain ⟨π, hπ⟩ := h
  cases π with
  | nil => exact .inl (Option.some.inj ((subtermAt_nil _).symm.trans hπ)).symm
  | cons i π =>
      rw [dot, subtermAt_app_cons] at hπ
      by_cases hi : i < (Head.plain 1 : Head signature).arity
      · rw [dite_eq_left hi] at hπ
        by_cases h0 : i = 0
        · simp only [h0, ↓reduceIte] at hπ
          exact .inr (.inl ⟨π, hπ⟩)
        · simp only [h0, ↓reduceIte] at hπ
          exact .inr (.inr ⟨π, hπ⟩)
      · rw [dite_eq_right hi] at hπ
        cases hπ

/-- **The subterms of an index term** are `l` and index terms. -/
theorem subterm_indexTerm {s : Term signature} :
    ∀ {n : Nat}, Subterm s (indexTerm n) → s = branchTerm .left ∨ ∃ m, s = indexTerm m
  | 0, h => .inr ⟨0, subterm_branchTerm h⟩
  | n + 1, h =>
      match subterm_dot h with
      | .inl h => .inr ⟨n + 1, h⟩
      | .inr (.inl h) => .inl (subterm_branchTerm h)
      | .inr (.inr h) => subterm_indexTerm h

/-- **The subterms of `l · l`**: itself and `l`. -/
theorem subterm_ll {s : Term signature} (h : Subterm s (dot (branchTerm .left) (branchTerm .left))) :
    s = dot (branchTerm .left) (branchTerm .left) ∨ s = branchTerm .left := by
  rcases subterm_dot h with h | h | h
  · exact .inl h
  · exact .inr (subterm_branchTerm h)
  · exact .inr (subterm_branchTerm h)

theorem plainTerm_of_dot {t u : Term signature} (h : PlainTerm (dot t u)) :
    PlainTerm t ∧ PlainTerm u := by
  unfold dot at h
  cases h with
  | app f args hargs =>
      exact ⟨by simpa using hargs ⟨0, by decide⟩, by simpa using hargs ⟨1, by decide⟩⟩

/-- **A term whose substitution is a `·`** is a variable, or a `·` of terms substituted into the
two factors. -/
theorem eq_dot_of_subst_eq_dot {θ : Nat → Term signature} {b t u : Term signature}
    (h : b.subst θ = dot t u) :
    (∃ y, b = .var y) ∨ ∃ t' u', b = dot t' u' ∧ t'.subst θ = t ∧ u'.subst θ = u := by
  cases b with
  | var y => exact .inl ⟨y, rfl⟩
  | app head args =>
      refine .inr ?_
      change Term.app head (fun i => (args i).subst θ) = dot t u at h
      unfold dot at h
      injection h with hhead hargs
      subst hhead
      have hargs := eq_of_heq hargs
      refine ⟨args ⟨0, by decide⟩, args ⟨1, by decide⟩, ?_, ?_, ?_⟩
      · unfold dot
        refine congrArg (Term.app (.plain 1)) (funext fun i => ?_)
        have hi : i.val < 2 := i.isLt
        by_cases h0 : i.val = 0
        · rw [ite_eq_left h0]
          exact congrArg args (Fin.ext h0)
        · rw [ite_eq_right h0]
          exact congrArg args (Fin.ext (by simp only; omega))
      · simpa using congrFun hargs ⟨0, by decide⟩
      · simpa using congrFun hargs ⟨1, by decide⟩

end Terms

/-! ## `T({x})` and `M` -/

section TypedTerms

/-- **`T({x})`**: plain, and no variable other than `x` (the variable `0`). Ground terms are
included. -/
def OneVar (b : Term signature) : Prop :=
  PlainTerm b ∧ ∀ y, HasVar y b → y = 0

theorem oneVar_X : OneVar X :=
  ⟨.var 0, fun _ h => h.symm⟩

theorem oneVar_of_ground {b : Term signature} (hp : PlainTerm b) (hg : Ground b) : OneVar b :=
  ⟨hp, fun y h => absurd h (hg y)⟩

theorem oneVar_branchTerm (b : Branch) : OneVar (branchTerm b) :=
  oneVar_of_ground (plainTerm_branchTerm b) (ground_branchTerm b)

theorem oneVar_indexTerm (n : Nat) : OneVar (indexTerm n) :=
  oneVar_of_ground (plainTerm_indexTerm n) (ground_indexTerm n)

theorem oneVar_dot {t u : Term signature} (ht : OneVar t) (hu : OneVar u) : OneVar (dot t u) :=
  ⟨plainTerm_dot ht.1 hu.1, fun y h => (hasVar_dot.mp h).elim (ht.2 y) (hu.2 y)⟩

theorem OneVar.of_dot {t u : Term signature} (h : OneVar (dot t u)) : OneVar t ∧ OneVar u :=
  ⟨⟨(plainTerm_of_dot h.1).1, fun y hy => h.2 y (hasVar_dot.mpr (.inl hy))⟩,
    ⟨(plainTerm_of_dot h.1).2, fun y hy => h.2 y (hasVar_dot.mpr (.inr hy))⟩⟩

/-- **`x` is a right unit for substitution on `T({x})`.** -/
theorem OneVar.inst_X {b : Term signature} (h : OneVar b) : inst X b = b :=
  subst_eq_self fun y hy => by rw [h.2 y hy]; rfl

theorem oneVar_inst {w b : Term signature} (hw : OneVar w) (hb : OneVar b) : OneVar (inst w b) :=
  ⟨PlainTerm.subst_closed hb.1 _ fun _ => hw.1, fun y hy => by
    obtain ⟨_, -, h⟩ := hasVar_subst.mp hy
    exact hw.2 y h⟩

/-- **`M(i, i′)`, the typed unary terms** (agent K's Lemma M): `x` when `i = i′`, and every
`(indexTerm i′)·b` with `b` in `T({x})`. -/
def M (i i' : Nat) (t : Term signature) : Prop :=
  (i = i' ∧ t = X) ∨ ∃ b, OneVar b ∧ t = dot (indexTerm i') b

theorem M_X (i : Nat) : M i i X :=
  .inl ⟨rfl, rfl⟩

theorem M_dot (i i' : Nat) {b : Term signature} (hb : OneVar b) : M i i' (dot (indexTerm i') b) :=
  .inr ⟨b, hb, rfl⟩

/-- **`x ∈ M(i, i′)` exactly when `i = i′`.** -/
theorem M_X_iff {i i' : Nat} : M i i' X ↔ i = i' := by
  constructor
  · rintro (⟨h, -⟩ | ⟨b, -, h⟩)
    · exact h
    · exact absurd h.symm (dot_ne_var _ _ 0)
  · rintro rfl
    exact M_X i

theorem M.oneVar {i i' : Nat} {t : Term signature} (h : M i i' t) : OneVar t := by
  rcases h with ⟨-, rfl⟩ | ⟨b, hb, rfl⟩
  · exact oneVar_X
  · exact oneVar_dot (oneVar_indexTerm i') hb

/-- **`M` is closed under composition.** -/
theorem M.comp {i i' i'' : Nat} {w t : Term signature} (hw : M i i' w) (ht : M i' i'' t) :
    M i i'' (inst w t) := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨b, hb, rfl⟩
  · exact hw
  · rw [inst_dot, inst_indexTerm]
    exact M_dot i i'' (oneVar_inst hw.oneVar hb)

/-- **A ground element of `M(i, i′)` lies in every `M(j, i′)`.** -/
theorem M.of_ground {i i' : Nat} {t : Term signature} (h : M i i' t) (hg : Ground t) (j : Nat) :
    M j i' t := by
  rcases h with ⟨-, rfl⟩ | ⟨b, hb, rfl⟩
  · exact absurd rfl (hg 0)
  · exact M_dot j i' hb

/-- **An element of `M(e, i)` determines `i`** (agent E's Lemma 1(a)). -/
theorem M.sort_unique {d e e' : Nat} {t : Term signature} (h : M d e t) (h' : M d e' t) : e = e' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨b, -, rfl⟩
  · exact M_X_iff.mp h'
  · rcases h' with ⟨-, h'⟩ | ⟨b', -, h'⟩
    · exact absurd h' (dot_ne_var _ _ 0)
    · exact indexTerm_injective (dot_inj h').1

/-- **(M-a)**: every `M(i, i′)` contains the two distinct constants `(indexTerm i′)·l` and
`(indexTerm i′)·(l·l)`. -/
theorem M_two_constants (i i' : Nat) :
    M i i' (dot (indexTerm i') (branchTerm .left)) ∧
      M i i' (dot (indexTerm i') (dot (branchTerm .left) (branchTerm .left))) ∧
      dot (indexTerm i') (branchTerm .left) ≠
        dot (indexTerm i') (dot (branchTerm .left) (branchTerm .left)) :=
  ⟨M_dot i i' (oneVar_branchTerm .left),
    M_dot i i' (oneVar_dot (oneVar_branchTerm .left) (oneVar_branchTerm .left)),
    fun h => dot_ne_branchTerm _ _ .left (dot_inj h).2.symm⟩

/-- **(M-b)**: no element of `M` is `l` or `l·l`: an element is `x` or has the form
`(indexTerm i′)·b`, and `indexTerm i′` is never `l`. -/
theorem M.ne_l_ll {i i' : Nat} {t : Term signature} (h : M i i' t) :
    t ≠ branchTerm .left ∧ t ≠ dot (branchTerm .left) (branchTerm .left) := by
  rcases h with ⟨-, rfl⟩ | ⟨b, -, rfl⟩
  · exact ⟨fun h => branchTerm_ne_var .left 0 h.symm, fun h => dot_ne_var _ _ 0 h.symm⟩
  · exact ⟨dot_ne_branchTerm _ _ .left, fun h => indexTerm_ne_left i' (dot_inj h).1⟩

/-- **(M-c)**: if `t` contains `x`, then `w ↦ t[w/x]` is injective. This is Lemma U(a). -/
theorem inst_injective {t : Term signature} (ht : HasVar 0 t) :
    Function.Injective fun w => inst w t :=
  fun _ _ h => eq_of_subst_eq (θ := fun _ => _) (θ' := fun _ => _) ht h

/-- **No subterm of an index term lies in `M`** (agent E's Lemma 1(d)). -/
theorem not_M_of_subterm_indexTerm {s : Term signature} {n d δ : Nat}
    (h : Subterm s (indexTerm n)) : ¬ M d δ s := by
  intro hs
  rcases subterm_indexTerm h with rfl | ⟨m, rfl⟩
  · exact hs.ne_l_ll.1 rfl
  · rcases hs with ⟨-, h⟩ | ⟨b, -, h⟩
    · cases m with
      | zero => exact branchTerm_ne_var .right 0 h
      | succ m => exact dot_ne_var _ _ 0 h
    · cases m with
      | zero => exact dot_ne_branchTerm _ _ .right h.symm
      | succ m => exact indexTerm_ne_left δ (dot_inj h).1.symm

/-- **The reverse of composition**: if `b ∈ T({x})`, `v ∈ M(d, δ)` and `b[v/x] ∈ M(d, e)`, then
`b ∈ M(δ, e)`. -/
theorem M.of_inst {b v : Term signature} {d δ e : Nat} (hb : OneVar b) (hv : M d δ v)
    (h : M d e (inst v b)) : M δ e b := by
  rcases h with ⟨rfl, h⟩ | ⟨b'', -, h⟩
  · -- `b[v/x] = x`, so `b` is a variable, which is `x`, and `v = x`.
    cases b with
    | var y =>
        have hy : y = 0 := hb.2 y rfl
        subst hy
        change v = X at h
        subst h
        exact M_X_iff.mpr (M_X_iff.mp hv).symm
    | app head args =>
        exact absurd h (by intro h; cases h)
  · rcases eq_dot_of_subst_eq_dot h with ⟨y, rfl⟩ | ⟨t', u', rfl, ht', -⟩
    · -- `b = x` and `v = (indexTerm e)·b''`, so `δ = e`.
      have hy : y = 0 := hb.2 y rfl
      subst hy
      change v = _ at h
      subst h
      exact M_X_iff.mpr (hv.sort_unique (M_dot d e (hv.oneVar.of_dot.2)))
    · by_cases hg : Ground t'
      · rw [subst_of_ground hg] at ht'
        subst ht'
        exact M_dot δ e hb.of_dot.2
      · -- `t'` has a variable, so `v` is a subterm of `t'[v/x] = indexTerm e`.
        obtain ⟨y, hy⟩ := Classical.not_forall.mp hg
        have hs := subterm_subst_of_hasVar (fun _ => v) (Classical.not_not.mp hy)
        rw [ht'] at hs
        exact absurd hv (not_M_of_subterm_indexTerm hs)

end TypedTerms

/-! ## The category `Fam_×(M)` -/

section Category

/-- **A family of sorts** `(δ_j)_{j < len}`, possibly empty. -/
structure Ctx where
  len : Nat
  sort : Fin len → Nat

/-- **The objects of `Fam_×(M)`**: the nonempty families. -/
def ObC (Γ : Ctx) : Prop :=
  0 < Γ.len

/-- **The objects of `C⁺`**: all families. The empty one is the formal terminal object `1`: it
receives exactly one arrow from each family, and sends none to a nonempty one. -/
def ObCPlus (_ : Ctx) : Prop :=
  True

/-- **`Y_i`**: the family with one component, of sort `i`. -/
abbrev single (i : Nat) : Ctx :=
  ⟨1, fun _ => i⟩

/-- **An arrow** `(δ_j)_{j<m} → (γ_k)_{k<n}`: for each output `k`, the component `att k` of the
source it comes from, and a term `term k ∈ M(δ_{att k}, γ_k)`. -/
structure Hom (Δ Γ : Ctx) where
  att : Fin Γ.len → Fin Δ.len
  term : Fin Γ.len → Term signature
  typed : ∀ k, M (Δ.sort (att k)) (Γ.sort k) (term k)

namespace Hom

variable {C D E Γ Δ : Ctx}

theorem ext {f g : Hom Δ Γ} (h₁ : f.att = g.att) (h₂ : f.term = g.term) : f = g := by
  cases f
  cases g
  cases h₁
  cases h₂
  rfl

theorem ext_iff' {f g : Hom Δ Γ} :
    f = g ↔ (∀ k, f.att k = g.att k) ∧ ∀ k, f.term k = g.term k :=
  ⟨fun h => h ▸ ⟨fun _ => rfl, fun _ => rfl⟩, fun ⟨h₁, h₂⟩ => ext (funext h₁) (funext h₂)⟩

/-- **The identity**: each output comes from its own component, with the term `x`. -/
def id (Γ : Ctx) : Hom Γ Γ where
  att k := k
  term _ := X
  typed _ := M_X _

/-- **Composition is substitution**: `g ∘ f` takes output `k` of `g` from the component of `f`'s
output `g.att k`, with the term `(g.term k)[f.term (g.att k)/x]`. -/
def comp (g : Hom E Γ) (f : Hom Δ E) : Hom Δ Γ where
  att k := f.att (g.att k)
  term k := inst (f.term (g.att k)) (g.term k)
  typed k := (f.typed (g.att k)).comp (g.typed k)

@[simp] theorem comp_att (g : Hom E Γ) (f : Hom Δ E) (k : Fin Γ.len) :
    (g.comp f).att k = f.att (g.att k) := rfl

@[simp] theorem comp_term (g : Hom E Γ) (f : Hom Δ E) (k : Fin Γ.len) :
    (g.comp f).term k = inst (f.term (g.att k)) (g.term k) := rfl

@[simp] theorem id_att (Γ : Ctx) (k : Fin Γ.len) : (Hom.id Γ).att k = k := rfl

@[simp] theorem id_term (Γ : Ctx) (k : Fin Γ.len) : (Hom.id Γ).term k = X := rfl

theorem comp_id (g : Hom E Γ) : g.comp (Hom.id E) = g :=
  ext rfl (funext fun k => (g.typed k).oneVar.inst_X)

theorem id_comp (f : Hom Δ Γ) : (Hom.id Γ).comp f = f :=
  ext rfl rfl

theorem comp_assoc (h : Hom E Γ) (g : Hom D E) (f : Hom C D) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext rfl (funext fun _ => inst_inst _ _ _)

/-- **An isomorphism.** -/
def IsIso (f : Hom Δ Γ) : Prop :=
  ∃ g : Hom Γ Δ, f.comp g = Hom.id Γ ∧ g.comp f = Hom.id Δ

theorem IsIso.comp {g : Hom E Γ} {f : Hom Δ E} (hg : g.IsIso) (hf : f.IsIso) :
    (g.comp f).IsIso := by
  obtain ⟨g', hg₁, hg₂⟩ := hg
  obtain ⟨f', hf₁, hf₂⟩ := hf
  refine ⟨f'.comp g', ?_, ?_⟩
  · rw [comp_assoc, ← comp_assoc f, hf₁, id_comp, hg₁]
  · rw [comp_assoc, ← comp_assoc g', hg₂, id_comp, hf₂]

/-- **An arrow with the term `x` everywhere and a bijective `att` is an isomorphism**: a
permutation of components. -/
theorem isIso_of_bijective (f : Hom Δ Γ) (hX : ∀ k, f.term k = X)
    (hi : Function.Injective f.att) (hs : Function.Surjective f.att) : f.IsIso := by
  have hsort : ∀ k, Δ.sort (f.att k) = Γ.sort k := fun k => by
    have := f.typed k
    rw [hX k] at this
    exact M_X_iff.mp this
  refine ⟨⟨fun j => Classical.choose (hs j), fun _ => X, fun j => M_X_iff.mpr ?_⟩, ?_, ?_⟩
  · rw [← hsort, Classical.choose_spec (hs j)]
  · refine ext (funext fun k => hi (Classical.choose_spec (hs (f.att k)))) (funext fun k => ?_)
    rw [comp_term, hX k]
    rfl
  · refine ext (funext fun j => Classical.choose_spec (hs j)) (funext fun j => ?_)
    rw [comp_term]
    exact hX _

end Hom

/-- Functions on `Fin (m + n)` agree when they agree on both summands. -/
theorem funext_addCases {m n : Nat} {α : Type} {f g : Fin (m + n) → α}
    (h₁ : ∀ i, f (Fin.castAdd n i) = g (Fin.castAdd n i))
    (h₂ : ∀ j, f (Fin.natAdd m j) = g (Fin.natAdd m j)) : f = g :=
  funext fun i => by
    induction i using Fin.addCases with
    | left i => exact h₁ i
    | right j => exact h₂ j

/-- **`Γ ⅋ B`**: the concatenation of two families, the product of `Fam_×(M)` (Fox's theorem in
C, agent K's Theorem F). -/
abbrev Ctx.append (Γ B : Ctx) : Ctx :=
  ⟨Γ.len + B.len, Fin.addCases Γ.sort B.sort⟩

@[simp] theorem Ctx.append_sort_castAdd (Γ B : Ctx) (k : Fin Γ.len) :
    (Γ.append B).sort (Fin.castAdd B.len k) = Γ.sort k :=
  Fin.addCases_left (motive := fun _ => Nat) k

@[simp] theorem Ctx.append_sort_natAdd (Γ B : Ctx) (j : Fin B.len) :
    (Γ.append B).sort (Fin.natAdd Γ.len j) = B.sort j :=
  Fin.addCases_right (motive := fun _ => Nat) j

/-- **The first projection** `π₁ : Γ ⅋ B → Γ`. -/
def fst (Γ B : Ctx) : Hom (Γ.append B) Γ where
  att k := Fin.castAdd B.len k
  term _ := X
  typed k := by
    rw [Ctx.append_sort_castAdd]
    exact M_X _

/-- **`σ ⅋ B`**: `σ` on the first factor and the identity on `B`. -/
def Hom.parId {Δ Γ : Ctx} (σ : Hom Δ Γ) (B : Ctx) : Hom (Δ.append B) (Γ.append B) where
  att := Fin.addCases (fun k => Fin.castAdd B.len (σ.att k)) fun j => Fin.natAdd Δ.len j
  term := Fin.addCases σ.term fun _ => X
  typed i := by
    induction i using Fin.addCases with
    | left k =>
        simp only [Fin.addCases_left]
        exact σ.typed k
    | right j =>
        simp only [Fin.addCases_right]
        exact M_X _

/-! ## Cones and pullbacks -/

variable {E Γ Δ : Ctx}

/-- **A cone** over the cospan `E →p Γ ←σ Δ`, from the stage `D`: a commuting square. -/
structure Cone (p : Hom E Γ) (σ : Hom Δ Γ) (D : Ctx) where
  fst : Hom D E
  snd : Hom D Δ
  comm : p.comp fst = σ.comp snd

/-- **A pullback cone**, relative to the class `Ob` of stages: every cone from a stage in `Ob`
factors through it, uniquely. -/
def Cone.IsPullback (Ob : Ctx → Prop) {p : Hom E Γ} {σ : Hom Δ Γ} {P : Ctx} (c : Cone p σ P) :
    Prop :=
  ∀ D, Ob D → ∀ d : Cone p σ D, ∃ m : Hom D P, (c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) ∧
    ∀ m' : Hom D P, c.fst.comp m' = d.fst → c.snd.comp m' = d.snd → m' = m

/-- **`p` has a pullback along `σ`**, relative to `Ob`: a pullback cone whose apex is in `Ob`. -/
def HasPullback (Ob : Ctx → Prop) (p : Hom E Γ) (σ : Hom Δ Γ) : Prop :=
  ∃ P, Ob P ∧ ∃ c : Cone p σ P, c.IsPullback Ob

/-- **`p` is carrable**, relative to `Ob`: it has a pullback along every arrow into its codomain
from an object of `Ob`. -/
def Carrable (Ob : Ctx → Prop) (p : Hom E Γ) : Prop :=
  ∀ Δ, Ob Δ → ∀ σ : Hom Δ Γ, HasPullback Ob p σ

/-! ## The unused components -/

/-- **The components that `φ` does not reach**, in increasing order. -/
def unusedList {n m : Nat} (φ : Fin n → Fin m) : List (Fin m) :=
  (List.finRange m).filter fun j => decide (∀ k, φ k ≠ j)

theorem mem_unusedList {n m : Nat} {φ : Fin n → Fin m} {j : Fin m} :
    j ∈ unusedList φ ↔ ∀ k, φ k ≠ j := by
  simp [unusedList, List.mem_filter, List.mem_finRange]

theorem nodup_unusedList {n m : Nat} (φ : Fin n → Fin m) : (unusedList φ).Nodup :=
  List.Nodup.sublist List.filter_sublist (List.nodup_finRange m)

theorem unused_getElem {n m : Nat} (φ : Fin n → Fin m) (i : Fin (unusedList φ).length) (k : Fin n) :
    φ k ≠ (unusedList φ)[i] :=
  mem_unusedList.mp (List.getElem_mem _) k

/-- **The position of an unused component** in `unusedList φ`. -/
def unusedIndex {n m : Nat} (φ : Fin n → Fin m) (j : Fin m) (hj : ∀ k, φ k ≠ j) :
    Fin (unusedList φ).length :=
  ⟨(unusedList φ).idxOf j, List.idxOf_lt_length_iff.mpr (mem_unusedList.mpr hj)⟩

theorem getElem_unusedIndex {n m : Nat} (φ : Fin n → Fin m) (j : Fin m) (hj : ∀ k, φ k ≠ j) :
    (unusedList φ)[unusedIndex φ j hj] = j :=
  List.getElem_idxOf _

theorem unusedIndex_getElem {n m : Nat} (φ : Fin n → Fin m) (i : Fin (unusedList φ).length)
    (h : ∀ k, φ k ≠ (unusedList φ)[i]) : unusedIndex φ (unusedList φ)[i] h = i :=
  Fin.ext ((nodup_unusedList φ).getElem_inj.mp (getElem_unusedIndex φ _ h))

/-- **`E`'s unused components**: the family of the components of `E` that `φ` does not reach. -/
abbrev Ctx.unused (E : Ctx) {n : Nat} (φ : Fin n → Fin E.len) : Ctx :=
  ⟨(unusedList φ).length, fun i => E.sort (unusedList φ)[i]⟩

/-- **The projection onto the unused components.** -/
def Ctx.toUnused (E : Ctx) {n : Nat} (φ : Fin n → Fin E.len) : Hom E (E.unused φ) where
  att i := (unusedList φ)[i.val]'i.isLt
  term _ := X
  typed _ := M_X _

/-- **`φ`, then the unused components.** -/
def withUnused {n m : Nat} (φ : Fin n → Fin m) : Fin (n + (unusedList φ).length) → Fin m :=
  Fin.addCases φ fun i => (unusedList φ)[i]

theorem withUnused_injective {n m : Nat} {φ : Fin n → Fin m} (hφ : Function.Injective φ) :
    Function.Injective (withUnused φ) := by
  intro a b h
  induction a using Fin.addCases with
  | left a =>
      induction b using Fin.addCases with
      | left b =>
          simp only [withUnused, Fin.addCases_left] at h
          rw [hφ h]
      | right b =>
          simp only [withUnused, Fin.addCases_left, Fin.addCases_right] at h
          exact absurd h (unused_getElem φ b a)
  | right a =>
      induction b using Fin.addCases with
      | left b =>
          simp only [withUnused, Fin.addCases_left, Fin.addCases_right] at h
          exact absurd h.symm (unused_getElem φ a b)
      | right b =>
          simp only [withUnused, Fin.addCases_right] at h
          rw [Fin.ext ((nodup_unusedList φ).getElem_inj.mp h)]

theorem withUnused_surjective {n m : Nat} (φ : Fin n → Fin m) :
    Function.Surjective (withUnused φ) := by
  intro j
  by_cases h : ∃ k, φ k = j
  · obtain ⟨k, rfl⟩ := h
    exact ⟨Fin.castAdd _ k, Fin.addCases_left k⟩
  · have hj : ∀ k, φ k ≠ j := fun k hk => h ⟨k, hk⟩
    refine ⟨Fin.natAdd n (unusedIndex φ j hj), ?_⟩
    simp only [withUnused, Fin.addCases_right]
    exact getElem_unusedIndex φ j hj

end Category

end TranscendentalSyntax.MLL.ProbeFamM
