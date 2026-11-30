import Experiments.LocalisedStellar.TypedTerms

/-!
# The localised stellar model: K3's list view of R00's term category, and the identification

In the localised stellar model ((V0) in #58, C3), in its regime R00: K3 indexes R00's term category
`Fam_×(M)` by lists of sorts. This module defines that view and identifies it with the canonical
presentation, `LocalisedStellar.TermCategory`. Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**The identification of K3's list view with the canonical presentation.**
- `ctxOfList` and `listOfCtx` are inverse;
- `ctxOfList l` is an object (`ObC`) exactly when `l ≠ []`;
- `FamHom` abbreviates `TermCategory.Hom` over `ctxOfList`, with K3's accessors kept, so
  `homOfFamHom` and `famHomOfHom` are the identity, inverse and functorial by `rfl`;
- the terms agree by definition (`inst_eq_substX`, `mIffInM`): `LocalisedStellar.TypedTerms`'
  `InM`, `IsUnary` and `substX` abbreviate TermCategory's `M`, `OneVar` and `inst`.

**What it defines and proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`.
- *Lists and families.* `ctxOfList l` is the family `⟨l.length, fun j => l[j]⟩`, and
  `listOfCtx Γ` is `List.ofFn Γ.sort`. `ctxOfList_spec`: `listOfCtx (ctxOfList l) = l`,
  `ctxOfList (listOfCtx Γ) = Γ`, and `ObC (ctxOfList l) ↔ l ≠ []`. The second equation holds only
  propositionally, through `TermCategoryLists.ctx_ext` (two families are equal when their lengths
  are and their sorts agree along the cast).
- *K3's homs.* `FamHom δs γs` is `TermCategory.Hom (ctxOfList δs) (ctxOfList γs)`. Its accessors
  are K3's: `φ` (TermCategory's `att`) gives each output `k` the input it comes from, `t`
  (`term`) its term, and the theorem `typed` reads TermCategory's typing over the lists,
  `InM δs[f.φ k] γs[k] (f.t k)`. Its identity, composite and laws are TermCategory's: `FamHom.id`,
  `FamHom.comp` (output `l` of `g ∘ f` from input `φ_f(φ_g(l))`, with the term
  `t_g(l)[t_f(φ_g(l))/x]`), `FamHom.ext`, `FamHom.id_comp`, `FamHom.comp_id`, and
  `FamHom.comp_assoc`, which is TermCategory's `Hom.comp_assoc` read the other way round.
- *Concatenation is a product.* `FamHom.fst δs δs' : FamHom (δs ++ δs') δs`,
  `FamHom.snd δs δs' : FamHom (δs ++ δs') δs'` and `FamHom.pair f g : FamHom δs (γs ++ γs')`, with
  `FamHom.fst_pair`, `FamHom.snd_pair` and `FamHom.pair_fst_snd`: a hom into `γs ++ γs'` is exactly
  a pair of homs, the term level of Fox's theorem with `⅋` as the concatenation of lists. These
  are K3's projections over `δs ++ δs'`, built as `TermCategory.Hom`s, with the probe's index
  arithmetic. It holds for all lists: for nonempty ones it is the binary product of `Fam_×(M)`,
  and with an empty list it concerns C⁺, not R00's objects. In R00's `C` the one product source
  is E6's `admCotensor_fox_isProd`, and relating the two is the bridge's,
  `LocalisedStellar.TermCategoryBridge` (E12: `TermCategoryBridge.isProd_famAppend`).
- *The identification.* `homOfFamHom` and `famHomOfHom` are the identity between `FamHom δs γs`
  and `TermCategory.Hom (ctxOfList δs) (ctxOfList γs)`; `homFamHom_bijection` (inverse both ways)
  and `homFamHom_functor` (identities and composites preserved) hold by `rfl`; `mIffInM`
  (`M i i' t ↔ InM i i' t`) by `Iff.rfl`; and `inst_eq_substX` (`inst w t = substX t w`) by `rfl`.

**What some names mean, exactly.**
- `homFamHom_bijection` and `homFamHom_functor` record that the two presentations are one: the maps
  are identities, so the statements hold by `rfl`. They are kept as the identification's API.
- `FamHom.fst`, `FamHom.snd` and `FamHom.pair` are over the list `δs ++ δs'`, not over
  TermCategory's `Ctx.append`, which has its own `fst`, `snd` and `pair` (the last two added with
  the bridge, E12). `ctxOfList (δs ++ δs')` and `(ctxOfList δs).append (ctxOfList δs')` are equal
  only propositionally (their lengths agree by `List.length_append`, a theorem), not by `rfl`;
  relating the two is the bridge's, `LocalisedStellar.TermCategoryBridge` (E12:
  `ctxOfList_append`, `TermCategoryBridge.fst_appendIso`, `snd_appendIso` and `pair_appendIso`).
- `FamHom` is TermCategory's ordinary family `Hom`, between the families `ctxOfList δs` and
  `ctxOfList γs`. It is not `HomZero`, the arrows of the completion with a formal empty object
  (`LocalisedStellar.TermCategoryZero`), which nothing here concerns.
- `FamHom` is the ordinary `Hom` over every pair of lists, the empty one included. The objects of
  `Fam_×(M)` are the families `ctxOfList l` with `l ≠ []` (`ctxOfList_spec`), and K3 and R00 use
  `FamHom` between nonempty lists. With an empty list it is a hom of C⁺, not an arrow between
  objects of `Fam_×(M)` or of R00's `C`: for example, the empty family map in `FamHom [i] []`.
  What the model recovers is nonempty context combination: the reusable objects of R00's `C`,
  with Fox's binary products (E4, E6). The empty family, C⁺'s formal terminal object
  (`ObCPlus`), is extra structure, which R00's `C` does not have (E6's `noTerminal_C`).

**Hypotheses.** Beyond the lists, families and homs that each statement names, the theorems assume
exactly: `TermCategoryLists.ctx_ext`: `h : Γ.len = Γ'.len` and
`∀ j, Γ.sort j = Γ'.sort (Fin.cast h j)`; `FamHom.ext`: `f.φ = g.φ` and `f.t = g.t`; the others:
nothing. No `hMGU`, no constellation and no execution.

**Source contract.** Terms, families and homs only, of R00's term category, the term level of the
localised stellar model of `LocalisedStellar.Core` in its regime R00 (whose header states the
model's contract in full): not ES2022 as printed. TermCategory is the canonical presentation of
`Fam_×(M)` (review 33's amendment 5; PP's addendum, §3); `FamHom` is K3's list view of it, through
which the K3 PRs read it. R00 is one of the regimes investigated (R00, R10, R01 and R11;
`docs/phase-report-foundational.md`, §2.4); nothing here claims that it is the correct
interpretation of stellar resolution.

**What is not claimed.**
- Anything about R00's `C`: K3 on the literals is `LocalisedStellar.UnaryComposites`, K3 for one
  input is `LocalisedStellar.FamilyProducts` (E8), and K3 for several inputs is
  `LocalisedStellar.FamilyFunctor`, through K3's decomposition in `LocalisedStellar.Decomposition`
  (E9); the equivalence of `Fam_×(M)` on nonempty families with `C` is `famF_isEquivalence`, in
  `LocalisedStellar.TermCategoryBridge` (E12).
- A relation between `FamHom.fst`, `snd`, `pair` and TermCategory's `fst`, `snd` and `pair` over
  `Ctx.append`: that is the bridge's (above).
- That `ctxOfList` and `listOfCtx` are inverse by `rfl`: the second equation is propositional.
- A category with families, or comprehension.

**The public surface.** All 26 declarations are public: the 23 of the promotion's map, and K3's
three accessors of `FamHom`, which the map's `FamHom` had as structure fields:
- the lists: `ctxOfList`, `listOfCtx`, `TermCategoryLists.ctx_ext` and `ctxOfList_spec`;
- the homs: `FamHom`, its accessors `FamHom.φ`, `FamHom.t` and `FamHom.typed`, and `FamHom.ext`,
  `FamHom.id`, `FamHom.comp`, `FamHom.id_comp`, `FamHom.comp_id`, `FamHom.comp_assoc`,
  `FamHom.fst`, `FamHom.snd`, `FamHom.pair`, `FamHom.fst_pair`, `FamHom.snd_pair` and
  `FamHom.pair_fst_snd`;
- the identification: `homOfFamHom`, `famHomOfHom`, `mIffInM`, `homFamHom_bijection`,
  `homFamHom_functor` and `inst_eq_substX` (kept by the re-audit: the term-level identification).

**Axioms** (`#print axioms`): within `propext` and `Quot.sound`; `mIffInM`, `inst_eq_substX` and
`listOfCtx` use none. On the research branch, the `FamHom` laws and `homFamHom_functor` also use
`Classical.choice`; here they are TermCategory's laws and `rfl`, and do not.

**The records** (#58). Agent K stated K3 with `Fam_×(M)` by hand (issuecomment-7224838632). Agent
L2 wrote K3's `FamHom` (`Probe/R00TypedTerms.lean`) and, in its phase 5, the identification with
agent L4's term category (issuecomment-7231409837) [Lean research, branch
`research/c3-r00-products`]. Review 33 (issuecomment-7236752909, amendment 5) made TermCategory
canonical; PP's addendum (issuecomment-7237456343, §3) moved the identification here, into PR E7,
and PP's probe of the abbreviation (issuecomment-7238176614, §2) made `FamHom` an abbreviation from
this PR on.

**Changes from the research proofs.** From branch `research/c3-r00-products` at 408998d:
- `Probe/R00TypedTerms.lean` (blob 9002ad8, last changed in 4b25a68), its section on `FamHom`;
- `Probe/R00BridgeStatements.lean` (blob 7eafb4d, last changed in f713ea6): `ctxOfList`,
  `listOfCtx`, `inst_eq_substX`, `homOfFamHom`, `famHomOfHom`, and the statement propositions
  `CtxOfListStatement`, `MIffInMStatement`, `HomFamHomBijectionStatement` and
  `HomFamHomFunctorStatement`, whose contents are written out as the types of the theorems below;
- `Probe/R00BridgeBasics.lean` (blob 15bbcc0, last changed in edab0e3): `bb_ctx_ext` (here
  `TermCategoryLists.ctx_ext`), `ctxOfList_spec`, `mIffInM`, `homFamHom_bijection` and
  `homFamHom_functor`.

Following PP's probe of the abbreviation (`e15/E15Probe.lean` in the evidence, which elaborated
against 408998d), with these changes, declared:
- *`FamHom` is an abbreviation*, of `TermCategory.Hom (ctxOfList δs) (ctxOfList γs)`, for the
  probe's structure with fields `φ`, `t` and `typed`. The accessors `φ` and `t` are abbreviations
  of `att` and `term`, and `typed` a theorem, so no field is renamed and no statement changes;
  statements written with them keep their elaborated form, up to proof irrelevance. `FamHom.id` and
  `FamHom.comp` are TermCategory's, and `FamHom.fst`, `snd` and `pair` are built as
  `TermCategory.Hom`s with the probe's proofs; their values change. The laws are TermCategory's.
- *`homOfFamHom` and `famHomOfHom`* took `hM : MIffInMStatement`; it is discharged by `mIffInM` and
  then removed, the two typings being one proposition; so the inner `∀ hM` of the two statements
  of the bijection and the functor is gone too. The two maps are now the identity.
- *`mIffInM`* is `Iff.rfl`; the probe proved it through `bb_oneVar_iff_isUnary`, which is not
  promoted (it restates `IsUnary`'s definition).
- The module header is new, and so are the docstrings of the accessors and of the identification.

**Imports.** `LocalisedStellar.TypedTerms`, which owns `InM` and `substX`; in its closure is
`LocalisedStellar.TermCategory` (`Ctx`, `Hom`, `Hom.id`, `Hom.comp` and its laws, `Hom.ext`, `M`,
`M_X_iff`, `inst`, `inst_X`, `ObC`).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Lists and families -/

section Lists

/-- **The family of a list** `l`: TermCategory's `Ctx` with `len = l.length` and `sort j = l[j]`.
Under it, K3's `FamHom δs γs` is `TermCategory.Hom (ctxOfList δs) (ctxOfList γs)`. The nonempty
lists `i :: l` give the objects of `Fam_×(M)`, the `ObC` families (`ctxOfList_spec`). -/
def ctxOfList (l : List Nat) : TermCategory.Ctx :=
  ⟨l.length, fun j => l[j]⟩

/-- **The list of a family** `Γ`: `List.ofFn Γ.sort`, the inverse of `ctxOfList`
(`ctxOfList_spec`). -/
def listOfCtx (Γ : TermCategory.Ctx) : List Nat :=
  List.ofFn Γ.sort

/-- **Two families are equal** when their lengths are and their sorts agree along the cast. -/
theorem TermCategoryLists.ctx_ext {Γ Γ' : TermCategory.Ctx} (h : Γ.len = Γ'.len)
    (hs : ∀ j : Fin Γ.len, Γ.sort j = Γ'.sort (Fin.cast h j)) : Γ = Γ' := by
  obtain ⟨n, s⟩ := Γ
  obtain ⟨n', s'⟩ := Γ'
  obtain rfl : n = n' := h
  exact congrArg (TermCategory.Ctx.mk n) (funext hs)

/-- **`ctxOfList` and `listOfCtx` are inverse, and `ctxOfList l` is an object of `Fam_×(M)` exactly
when `l ≠ []`.** The first equation is core's `List.ofFn_getElem`. The second is propositional, its
two sides having their sorts over `Fin (List.ofFn Γ.sort).length` and `Fin Γ.len`
(`TermCategoryLists.ctx_ext`, with `List.length_ofFn` and `List.getElem_ofFn`). The third is
`List.length_pos_iff`. -/
theorem ctxOfList_spec :
    (∀ l : List Nat, listOfCtx (ctxOfList l) = l) ∧
      (∀ Γ : TermCategory.Ctx, ctxOfList (listOfCtx Γ) = Γ) ∧
        ∀ l : List Nat, TermCategory.ObC (ctxOfList l) ↔ l ≠ [] :=
  ⟨fun _ => List.ofFn_getElem,
    fun _ => TermCategoryLists.ctx_ext List.length_ofFn fun _ => List.getElem_ofFn _,
    fun _ => List.length_pos_iff⟩

end Lists

/-! ## K3's homs `FamHom`, as TermCategory's -/

section Fam

/-- **K3's homs from `δs` to `γs`**, in K3's list view: `TermCategory.Hom` between the families of
the two lists. For each output `k`, the input `φ k` that it comes from, and a typed term
`t k ∈ M(δ_{φ k}, γ_k)`. It is the ordinary `Hom` over every pair of lists: between nonempty lists
a hom of `Fam_×(M)` (`ctxOfList_spec`), as K3 and R00 use it; with an empty list a hom of C⁺, not
an arrow between objects of `Fam_×(M)` or of R00's `C` (for example, the empty family map in
`FamHom [i] []`). It is not `HomZero`. -/
abbrev FamHom (δs γs : List Nat) : Type :=
  TermCategory.Hom (ctxOfList δs) (ctxOfList γs)

namespace FamHom

variable {δs γs γs' εs ζs : List Nat}

/-- **The input of each output**: `att`, read over the list. -/
abbrev φ (f : FamHom δs γs) : Fin γs.length → Fin δs.length :=
  TermCategory.Hom.att f

/-- **The term of each output**: `term`. -/
abbrev t (f : FamHom δs γs) : Fin γs.length → Term signature :=
  TermCategory.Hom.term f

/-- **The typing**, as K3 states it: `typed` of `TermCategory.Hom`, read over the lists. -/
theorem typed (f : FamHom δs γs) (k : Fin γs.length) : InM δs[f.φ k] γs[k] (f.t k) :=
  TermCategory.Hom.typed f k

theorem ext {f g : FamHom δs γs} (hφ : f.φ = g.φ) (ht : f.t = g.t) : f = g :=
  TermCategory.Hom.ext hφ ht

/-- **The identity**: each output from itself, with the term `x`. -/
def id (δs : List Nat) : FamHom δs δs :=
  TermCategory.Hom.id _

/-- **Composition is substitution** (agent K): output `l` of `g ∘ f` comes from input
`φ_f(φ_g(l))`, with the term `t_g(l)[t_f(φ_g(l))/x]`. -/
def comp (g : FamHom γs εs) (f : FamHom δs γs) : FamHom δs εs :=
  TermCategory.Hom.comp g f

theorem id_comp (f : FamHom δs γs) : comp (id γs) f = f :=
  TermCategory.Hom.id_comp f

theorem comp_id (f : FamHom δs γs) : comp f (id δs) = f :=
  TermCategory.Hom.comp_id f

theorem comp_assoc (h : FamHom εs ζs) (g : FamHom γs εs) (f : FamHom δs γs) :
    comp h (comp g f) = comp (comp h g) f :=
  (TermCategory.Hom.comp_assoc h g f).symm

/-- **The first projection** `δs ++ δs' → δs`. -/
def fst (δs δs' : List Nat) : FamHom (δs ++ δs') δs where
  att k := ⟨k.val, by simp [ctxOfList]; omega⟩
  term _ := X
  typed k := TermCategory.M_X_iff.mpr (List.getElem_append_left k.isLt)

/-- **The second projection** `δs ++ δs' → δs'`. -/
def snd (δs δs' : List Nat) : FamHom (δs ++ δs') δs' where
  att k := ⟨δs.length + k.val, by
    show δs.length + k.val < (δs ++ δs').length
    rw [List.length_append]; exact Nat.add_lt_add_left k.isLt _⟩
  term _ := X
  typed k := TermCategory.M_X_iff.mpr (by
    show (δs ++ δs')[δs.length + k.val]'(by
      rw [List.length_append]; exact Nat.add_lt_add_left k.isLt _) = δs'[k.val]'k.isLt
    rw [List.getElem_append_right (by omega)]
    simp; rfl)

/-- **The pairing** `⟨f, g⟩ : δs → γs ++ γs'`. -/
def pair (f : FamHom δs γs) (g : FamHom δs γs') : FamHom δs (γs ++ γs') where
  att k := if h : k.val < γs.length then f.φ ⟨k.val, h⟩
    else g.φ ⟨k.val - γs.length, by have := k.isLt; simp [ctxOfList] at this; omega⟩
  term k := if h : k.val < γs.length then f.t ⟨k.val, h⟩
    else g.t ⟨k.val - γs.length, by have := k.isLt; simp [ctxOfList] at this; omega⟩
  typed k := by
    by_cases h : k.val < γs.length
    · simp only [h, ↓reduceDIte]
      have e : (γs ++ γs')[k.val]'k.isLt = γs[k.val] := List.getElem_append_left h
      show TermCategory.M _ ((γs ++ γs')[k.val]'k.isLt) _
      rw [e]
      exact TermCategory.Hom.typed f ⟨k.val, h⟩
    · simp only [h, ↓reduceDIte]
      have e : (γs ++ γs')[k.val]'k.isLt =
          γs'[k.val - γs.length]'(by have := k.isLt; simp [ctxOfList] at this; omega) :=
        List.getElem_append_right (by omega)
      show TermCategory.M _ ((γs ++ γs')[k.val]'k.isLt) _
      rw [e]
      exact TermCategory.Hom.typed g _

theorem fst_pair (f : FamHom δs γs) (g : FamHom δs γs') : comp (fst γs γs') (pair f g) = f := by
  refine ext (funext fun k => ?_) (funext fun k => ?_)
  · show (if h : k.val < γs.length then f.φ ⟨k.val, h⟩ else _) = f.φ k
    simp [k.isLt]
  · show TermCategory.inst (if h : k.val < γs.length then f.t ⟨k.val, h⟩ else _) X = f.t k
    simp [k.isLt]

theorem snd_pair (f : FamHom δs γs) (g : FamHom δs γs') : comp (snd γs γs') (pair f g) = g := by
  have hn : ∀ k : Fin γs'.length, ¬ (γs.length + k.val < γs.length) := fun k => by omega
  refine ext (funext fun k => ?_) (funext fun k => ?_)
  · show (if h : γs.length + k.val < γs.length then _ else
      g.φ ⟨γs.length + k.val - γs.length, _⟩) = g.φ k
    simp only [hn k, ↓reduceDIte]
    congr 1
    exact Fin.ext (by simp)
  · show TermCategory.inst (if h : γs.length + k.val < γs.length then _ else
      g.t ⟨γs.length + k.val - γs.length, _⟩) X = g.t k
    simp only [hn k, ↓reduceDIte, TermCategory.inst_X]
    congr 1
    exact Fin.ext (by simp)

/-- **Concatenation is a product**: a hom into `γs ++ γs'` is the pairing of its two projections.
With `fst_pair` and `snd_pair`, the bijection with pairs of homs. It holds for all lists: for
nonempty ones it is the binary product of `Fam_×(M)`, and with an empty list it concerns C⁺, not
R00's objects. -/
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
    · show (if h' : k.val < γs.length then TermCategory.inst (h.t ⟨k.val, _⟩) X else _) = h.t k
      simp [hk]
    · show (if h' : k.val < γs.length then _ else
        TermCategory.inst (h.t ⟨γs.length + (k.val - γs.length), _⟩) X) = h.t k
      simp only [hk, ↓reduceDIte, TermCategory.inst_X]
      congr 1
      exact Fin.ext (by simp; omega)

end FamHom

end Fam

/-! ## The identification -/

section Identification

/-- **K3's hom as TermCategory's**: the identity, `FamHom δs γs` being
`TermCategory.Hom (ctxOfList δs) (ctxOfList γs)`. -/
def homOfFamHom {δs γs : List Nat} (f : FamHom δs γs) :
    TermCategory.Hom (ctxOfList δs) (ctxOfList γs) :=
  f

/-- **TermCategory's hom as K3's**: the identity. -/
def famHomOfHom {δs γs : List Nat} (f : TermCategory.Hom (ctxOfList δs) (ctxOfList γs)) :
    FamHom δs γs :=
  f

/-- **TermCategory's `M` is K3's `InM`**, by definition: `InM` abbreviates `M`. -/
theorem mIffInM (i i' : Nat) (t : Term signature) : TermCategory.M i i' t ↔ InM i i' t :=
  Iff.rfl

/-- **`homOfFamHom` and `famHomOfHom` are inverse**, both ways by `rfl`. -/
theorem homFamHom_bijection (δs γs : List Nat) :
    (∀ f : FamHom δs γs, famHomOfHom (homOfFamHom f) = f) ∧
      ∀ g : TermCategory.Hom (ctxOfList δs) (ctxOfList γs), homOfFamHom (famHomOfHom g) = g :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **The identification preserves identities and composition**, by `rfl`: `FamHom.id` and
`FamHom.comp` are `TermCategory.Hom.id` and `TermCategory.Hom.comp`. -/
theorem homFamHom_functor :
    (∀ δs : List Nat, homOfFamHom (FamHom.id δs) = TermCategory.Hom.id (ctxOfList δs)) ∧
      ∀ (δs γs εs : List Nat) (f : FamHom δs γs) (g : FamHom γs εs),
        homOfFamHom (FamHom.comp g f) = (homOfFamHom g).comp (homOfFamHom f) :=
  ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- **TermCategory's composition term is K3's**: `inst w t`, every variable of `t` replaced by `w`,
is `substX t w`, by definition (`substX` abbreviates `inst` with its arguments exchanged). -/
theorem inst_eq_substX (w t : Term signature) : TermCategory.inst w t = substX t w :=
  rfl

end Identification

end TranscendentalSyntax.MLL.LocalisedStellar
