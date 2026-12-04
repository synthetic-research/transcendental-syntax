import Experiments.CaseTyped.ContextualCutContextsProofs

/-!
# R_c⁺: B1.5's observations under cut contexts, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the two calibration statements of
`CaseTyped.ContextualCutContexts`, after the review of #572 (6187045648, next item 1) and the
user's direction to state the preservation theorem as soundness. Nothing imports it, no statement
of any module is changed here, and every declaration is in the namespace `ContextualCutContexts`.
**The two are proved as stated, and neither was found false: `entryContextSeparator` and
`prePostAgreement`.**

**What it proves.**
- *The fixtures* are arrows of the fragment (`inFragment_of_caseConditions`): #570's identity of
  `1`, #572's `[(⋆, ⋆)]` at `1 → 1` and `h = [(inl x, x), (inr y, y)]` at `2 → 1`, and #570's
  `[(x, inl ⋆)]` read at `1 → 2`; the discrete split of `2` is an exhaustive disjoint split.
  `[(x, x)]` and `[(⋆, ⋆)]` have one guarded partition, every arrow to `1` having one function and
  both blocks being `⟦1⟧`, and different stars, a renaming sending no variable to `⋆`.
- *2. Entry support is not preserved* (`entryContextSeparator_holds`): the two arrows agree in
  entry support at every test of #564's class (#566's `entriesKernel`); the one-step context `h`
  has fillings under every `hMGU` (`fillingExists_holds`), and each filling is a presentation of a
  composite of `h` before the arrow (`filling_single_pre_iff`). Read through #572's
  `compositeStars_holds`, every filling of the first has `h`'s stars up to renaming, the principal
  unifier of `x` and `x` sending both to one variable, and every filling of the second
  `[(inl ⋆, ⋆), (inr ⋆, ⋆)]`, the principal unifier sending `x` to `⋆`; at `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)`
  the entries are #564's census's (`entryCensus_holds`), and the unmatched guard `[+i(inr y)]` of
  the first is no entry of the second. The fillings being presentations, no transport from the
  composites is needed.
- *3. A context with a pre-factor and a post-factor* (`prePostAgreement_holds`): its typing, the
  arrows' guarded partitions and stars, their relation in the five observations by soundness
  (`contextualSoundness_holds`), the split test's membership of the class, the fillings' existence
  (`fillingExists_holds`), and, for every two fillings, one guarded partition
  (`contextCongruence_holds`) and agreement at the split test, the relation at that context.

**Source contract.** The statements are `CaseTyped.ContextualCutContexts`'; its source contract is
theirs. The facts used, besides the proofs module's: from #572 (`CaseTyped.ContextualCutsProofs`):
`eq_var_of_subst_eq_var` and `compositeStars_holds` (ll. 169 and 808); from #564
(`CaseTyped.ContextualSufficiencyProofs`): `inFragment_of_caseConditions` and `entryCensus_holds`
(ll. 520 and 1727); from #566 (`CaseTyped.ContextualSufficiencyKernels`): `starEntry_eq_iff`,
`guardEntry_eq_iff`, `expectedEntry_of_starEntry_eq` and `entriesKernel_holds` (ll. 197, 236, 557
and 801); `valueFunction_arrowRel` (`CaseTyped.ArrowCategory`, l. 546);
`Fixtures.wellSorted_inl_inr` and `Fixtures.disjoint_inl_inr` (`CaseTyped.CoPoints`, ll. 994 and
1002).

**What is not claimed.** Nothing beyond the fixtures and the tests named: no category or quotient,
no completeness of the relation; the pair of #571's separators, the split identity and the swap of
`2`, the first candidate against completeness, is not studied here.

**Choices made here.**
- *The fixtures* are #570's and #572's (`idOne`, `unitOne`, `forkTwoOne`, `unitForkTwoOne`,
  `constTwo`, `discreteTwo`), and the specification's two contexts.
- *The separator reads the fillings' stars off `compositeStars_holds`*, through
  `filling_single_pre_iff`; the entries are computed at the fillings themselves.
- *The private helpers copy, since calibration modules cannot be imported*: from #572's
  calibration, `ground_unit`, `isValue_inl`, `isValue_inr`, `ground_inl`, `ground_inr`,
  `isValue_two_cases`, `not_unifiable_inl_inr_terms`, `unifiable_self`, `subst_ground`,
  `exists_perm_zero`, `principal_var_var`, `principal_var_ground`, `starEntry_inlVar`,
  `starEntry_inrVar`, `caseConditions_single`, `caseConditions_inlInr`, `inT_X_at`,
  `inFragment_idOne`, `inFragment_unitOne`, `inFragment_forkTwoOne`, `getElem?_single`,
  `getElem?_pair`, `pairs_fork`, `sharing_eq_of_pairs`, `functionOf_eq_one`, `forkId_presents`,
  `forkUnit_presents`, `expected_iff_of_sharing`, `guardEntry_ne_empty` and
  `not_expected_unitFork` (each itself a copy or a generalisation of #564's, #566's or #570's, as
  #572's header lists); from #570's calibration, `isSplit_discreteTwo`. New:
  `inFragment_constOneTwo`, `blockOf_one`, `guardedPartition_idOne_unitOne` and
  `sharing_idOne_ne_unitOne`.

**Choice.** The two theorems use `Classical.choice`, through `CompositeExecution`, the class
carrier and the presentations.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Calibration, proved:
`entryContextSeparator_holds` and `prePostAgreement_holds` (G1.comp, given S0.*, S1.wire and
L.hMGU). The private helpers have no rows.

**Imports.** `CaseTyped.ContextualCutContextsProofs`, for the proofs of the generated statements,
and through it the statements and #557's to #572's lemmas. Nothing imports this module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualCutContexts

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFull
  ContextualSufficiencyKernels ContextualCuts

/-! ## Terms and values at `1` and `2` -/

section Terms

/-- `⋆` is closed (a private helper; #572's calibration's, private there). -/
private theorem ground_unit : Term.Ground (unitTerm : Term signature) :=
  ground_of_isValue (S := genSignature) (τ := .one) InTWith.unit

private theorem isValue_inl : IsValue genSignature Fixtures.two (inlTerm unitTerm) :=
  InTWith.inl InTWith.unit

private theorem isValue_inr : IsValue genSignature Fixtures.two (inrTerm unitTerm) :=
  InTWith.inr InTWith.unit

private theorem ground_inl : Term.Ground (inlTerm unitTerm : Term signature) :=
  ground_of_isValue isValue_inl

private theorem ground_inr : Term.Ground (inrTerm unitTerm : Term signature) :=
  ground_of_isValue isValue_inr

/-- The values of `2` are `inl ⋆` and `inr ⋆` (a private helper; #572's calibration's, private
there). -/
private theorem isValue_two_cases {c : Term signature}
    (hc : IsValue genSignature Fixtures.two c) : c = inlTerm unitTerm ∨ c = inrTerm unitTerm := by
  have h := mem_genValues_iff.mpr hc
  rw [genValues_two] at h
  simpa using h

/-- `inl` and `inr` never unify (a private helper; #572's calibration's, private there). -/
private theorem not_unifiable_inl_inr_terms (u v : Term signature) :
    ¬ LocalisedStellar.Unifiable (inlTerm u) (inrTerm v) :=
  fun ⟨α, β, h⟩ => inlTerm_ne_inrTerm (u := Term.subst α u) (u' := Term.subst β v) h

/-- A term unifies with itself (a private helper; #572's calibration's, private there). -/
private theorem unifiable_self (t : Term signature) : LocalisedStellar.Unifiable t t :=
  ⟨Term.var, Term.var, rfl⟩

/-- A ground term is its own instance under every substitution (a private helper; #572's
calibration's, private there). -/
private theorem subst_ground {t : Term signature} (ht : Term.Ground t) (σ : Nat → Term signature) :
    Term.subst σ t = t :=
  Term.subst_of_ground ht σ

/-- A permutation sending the variable `0` to `m` (a private helper; #572's calibration's, private
there). -/
private theorem exists_perm_zero (m : Nat) : ∃ ρ : VariablePermutation, ρ.forward 0 = m := by
  obtain ⟨ρ, hρ⟩ := VariablePermutation.exists_extending [(0, m)] (by simp)
  exact ⟨ρ, hρ (0, m) List.mem_cons_self⟩

end Terms

/-! ## Principal unifiers of variables and closed terms -/

section Principal

/-- **Of `x` and `x`, a principal unifier sends both to one variable** (a private helper; #572's
calibration's, private there). -/
private theorem principal_var_var {σ τ : Nat → Term signature}
    (h : PrincipalUnifier X X σ τ) : ∃ m, σ 0 = .var m ∧ τ 0 = .var m := by
  obtain ⟨μ, hμ, -⟩ := h.2 Term.var Term.var rfl
  obtain ⟨m, hm⟩ := eq_var_of_subst_eq_var (hμ 0).symm
  exact ⟨m, hm, h.1.symm.trans hm⟩

/-- **Of `x` and a closed `v`, a principal unifier sends `x` to `v`** (a private helper; #572's
calibration's, private there). -/
private theorem principal_var_ground {σ τ : Nat → Term signature} {v : Term signature}
    (hv : Term.Ground v) (h : PrincipalUnifier X v σ τ) : σ 0 = v :=
  h.1.trans (subst_ground hv τ)

/-- **`[(inl x, x)]` up to renaming is `[(inl m, m)]`** (a private helper; #572's calibration's,
private there). -/
private theorem starEntry_inlVar (m : Nat) :
    starEntry (inlTerm X, X) = starEntry (inlTerm (.var m), .var m) := by
  obtain ⟨ρ, hρ⟩ := exists_perm_zero m
  refine starEntry_eq_iff.mpr ⟨ρ, ?_, ?_⟩
  · show inlTerm (.var (ρ.forward 0)) = _
    rw [hρ]
  · show Term.var (ρ.forward 0) = _
    rw [hρ]

private theorem starEntry_inrVar (m : Nat) :
    starEntry (inrTerm X, X) = starEntry (inrTerm (.var m), .var m) := by
  obtain ⟨ρ, hρ⟩ := exists_perm_zero m
  refine starEntry_eq_iff.mpr ⟨ρ, ?_, ?_⟩
  · show inrTerm (.var (ρ.forward 0)) = _
    rw [hρ]
  · show Term.var (ρ.forward 0) = _
    rw [hρ]

end Principal

/-! ## The fixtures in the fragment -/

section Fixtures

/-- **A presentation of one case whose guard matches every closed value** (a private helper;
#572's calibration's, private there). -/
private theorem caseConditions_single {A B : CaseSort genSignature.Base} {g t : Term signature}
    {Γ : SortCtx genSignature} (hg : InT genSignature Γ A g) (ht : InT genSignature Γ B t)
    (hd : ∀ x, t.HasVar x → g.HasVar x)
    (hex : ∀ c, IsValue genSignature A c → LocalisedStellar.Unifiable g c) :
    CaseConditions A B [(g, t)] where
  nonempty := List.cons_ne_nil _ _
  typed p hp := by
    rw [List.mem_singleton.mp hp]
    exact ⟨Γ, hg, ht⟩
  determinate p hp x hx := by
    rw [List.mem_singleton.mp hp] at hx ⊢
    exact hd x hx
  disjoint k k' p p' hk hk' hne := by
    have h1 := (List.getElem?_eq_some_iff.mp hk).1
    have h2 := (List.getElem?_eq_some_iff.mp hk').1
    simp only [List.length_cons, List.length_nil] at h1 h2
    omega
  exhaustive c hc := ⟨_, List.mem_cons_self, hex c hc⟩

/-- **The presentations `[(inl u₁, t₁), (inr u₂, t₂)]` at `2 → B`** (a private helper; #572's
calibration's, private there). -/
private theorem caseConditions_inlInr {B : CaseSort genSignature.Base}
    {u₁ u₂ t₁ t₂ : Term signature} {Γ₁ Γ₂ : SortCtx genSignature}
    (hu₁ : InT genSignature Γ₁ .one u₁) (ht₁ : InT genSignature Γ₁ B t₁)
    (hu₂ : InT genSignature Γ₂ .one u₂) (ht₂ : InT genSignature Γ₂ B t₂)
    (hd₁ : ∀ x, t₁.HasVar x → u₁.HasVar x) (hd₂ : ∀ x, t₂.HasVar x → u₂.HasVar x)
    (hm₁ : LocalisedStellar.Unifiable (inlTerm u₁) (inlTerm unitTerm))
    (hm₂ : LocalisedStellar.Unifiable (inrTerm u₂) (inrTerm unitTerm)) :
    CaseConditions Fixtures.two B [(inlTerm u₁, t₁), (inrTerm u₂, t₂)] where
  nonempty := List.cons_ne_nil _ _
  typed := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨Γ₁, InTWith.inl hu₁, ht₁⟩
    · exact ⟨Γ₂, InTWith.inr hu₂, ht₂⟩
  determinate := by
    intro p hp x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨⟨0, lt_arity_of_six_le (by decide)⟩, hd₁ x hx⟩
    · exact ⟨⟨0, lt_arity_of_six_le (by decide)⟩, hd₂ x hx⟩
  disjoint := by
    intro k k' p p' hk hk' hne
    rcases k with _ | _ | k
    · rcases k' with _ | _ | k'
      · exact absurd rfl hne
      · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hk hk'
        subst hk
        subst hk'
        exact not_unifiable_inl_inr_terms _ _
      · simp at hk'
    · rcases k' with _ | _ | k'
      · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hk hk'
        subst hk
        subst hk'
        exact fun hu => not_unifiable_inl_inr_terms _ _ hu.symm
      · exact absurd rfl hne
      · simp at hk'
    · simp at hk
  exhaustive := by
    intro c hc
    rcases isValue_two_cases hc with rfl | rfl
    · exact ⟨_, List.mem_cons_self, hm₁⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hm₂⟩

private theorem inT_X_at (τ : CaseSort genSignature.Base) :
    InT genSignature (fun y => if y = 0 then some τ else none) τ X :=
  inT_X (sortInhabited_gen τ)

private theorem inFragment_idOne : InFragment .one .one idOne :=
  inFragment_of_caseConditions (caseConditions_single (inT_X_at _) (inT_X_at _)
    (fun _ hx => hx) fun c _ => LocalisedStellar.unifiable_X c)

private theorem inFragment_unitOne : InFragment .one .one unitOne :=
  inFragment_of_caseConditions (caseConditions_single (Γ := fun _ => none) InTWith.unit
    InTWith.unit (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_unit x))
    fun c hc => by rw [eq_unitTerm_of_isValue_one hc]; exact unifiable_self _)

private theorem inFragment_forkTwoOne : InFragment Fixtures.two .one forkTwoOne :=
  inFragment_of_caseConditions (caseConditions_inlInr (inT_X_at _) (inT_X_at _) (inT_X_at _)
    (inT_X_at _) (fun _ hx => hx) (fun _ hx => hx)
    ⟨fun _ => unitTerm, Term.var, by rw [Term.subst_var]; rfl⟩
    ⟨fun _ => unitTerm, Term.var, by rw [Term.subst_var]; rfl⟩)

/-- **#570's `[(x, inl ⋆)]`, read at `1 → 2`, is an arrow of the fragment** (a private helper):
one typed case, `x : 1`, whose closed output is determinate and whose guard matches every value. -/
private theorem inFragment_constOneTwo : InFragment .one Fixtures.two constTwo :=
  inFragment_of_caseConditions (caseConditions_single (inT_X_at _)
    (InTWith.mono (fun _ _ h => h.elim) isValue_inl)
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_inl x))
    fun c _ => LocalisedStellar.unifiable_X c)

/-- **The discrete split of `2` is an exhaustive disjoint split** (a private helper; #570's
calibration's `isSplit_discreteTwo`, private there). -/
private theorem isSplit_discreteTwo : IsSplit Fixtures.two discreteTwo := by
  refine ⟨List.cons_ne_nil _ _, Fixtures.wellSorted_inl_inr, Fixtures.disjoint_inl_inr,
    fun v hv => ?_⟩
  rcases isValue_two_cases hv with rfl | rfl
  · exact ⟨_, List.mem_cons_self, Term.var, (fun _ _ h => by simp at h), Term.subst_var _⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Term.var,
      (fun _ _ h => by simp at h), Term.subst_var _⟩

/-- **Every arrow to `1` has one function** (a private helper; #572's calibration's
`functionOf_eq_one`, private there): `R_f` relates each closed value of the domain to `⋆`. -/
private theorem functionOf_eq_one {A : CaseSort genSignature.Base} {l : Cases}
    (hf : InFragment A .one l) :
    functionOf A .one l = fun c y => IsValue genSignature A c ∧ y = unitTerm := by
  have hV := valueFunction_arrowRel hf
  funext c y
  refine propext ⟨fun h => ⟨(hV.1 c y h).1, eq_unitTerm_of_isValue_one (hV.1 c y h).2⟩,
    fun ⟨hc, hy⟩ => ?_⟩
  obtain ⟨y', hy'⟩ := hV.2.1 c hc
  rw [hy, ← eq_unitTerm_of_isValue_one (hV.1 c y' hy').2]
  exact hy'

/-- **A guard that matches every value of `1` has the block `⟦1⟧`** (a private helper). -/
private theorem blockOf_one {g : Term signature}
    (hg : ∀ c, IsValue genSignature .one c → LocalisedStellar.Unifiable g c) :
    blockOf .one g = fun c => IsValue genSignature .one c :=
  funext fun c => propext ⟨fun h => h.1, fun h => ⟨h, hg c h⟩⟩

/-- **`[(x, x)]` and `[(⋆, ⋆)]` have one guarded partition** (a private helper): one function, as
every arrow to `1` (`functionOf_eq_one`), and one block, `⟦1⟧`, the guards `x` and `⋆` both
matching `⋆`, the one value of `1`. -/
private theorem guardedPartition_idOne_unitOne :
    guardedPartition .one .one idOne = guardedPartition .one .one unitOne := by
  have hb : blockOf .one X = blockOf .one unitTerm :=
    (blockOf_one fun c _ => LocalisedStellar.unifiable_X c).trans
      (blockOf_one fun c hc => by rw [eq_unitTerm_of_isValue_one hc]; exact unifiable_self _).symm
  refine Prod.ext ((functionOf_eq_one inFragment_idOne).trans
    (functionOf_eq_one inFragment_unitOne).symm) (funext fun β => propext ⟨?_, ?_⟩)
  · rintro ⟨p, hp, rfl⟩
    rw [List.mem_singleton.mp hp]
    exact ⟨_, List.mem_cons_self, hb⟩
  · rintro ⟨p, hp, rfl⟩
    rw [List.mem_singleton.mp hp]
    exact ⟨_, List.mem_cons_self, hb.symm⟩

/-- **`[(x, x)]` and `[(⋆, ⋆)]` have different stars** (a private helper): a renaming of
`[+i(x), −o(x)]` keeps a variable, and `⋆` is closed. -/
private theorem sharing_idOne_ne_unitOne : sharing idOne ≠ sharing unitOne := by
  intro h
  obtain ⟨p, hp, he⟩ := Eq.mp (congrFun h _) ⟨(X, X), List.mem_cons_self, rfl⟩
  rw [List.mem_singleton.mp hp] at he
  obtain ⟨ρ, h1, -⟩ := starEntry_eq_iff.mp he
  have hv : (Term.rename ρ.forward (X : Term signature)).HasVar (ρ.forward 0) :=
    Term.HasVar.rename ρ.forward rfl
  rw [h1] at hv
  exact Term.ground_iff_forall_not_hasVar.mp ground_unit _ hv

end Fixtures

/-! ## The composites after `h` -/

section Composites

/-- The element at `j` of a one-element list (a private helper; #572's calibration's, private
there). -/
private theorem getElem?_single {α : Type} {a x : α} {j : Nat} (h : [a][j]? = some x) :
    j = 0 ∧ x = a := by
  match j, h with
  | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
  | _ + 1, h => simp at h

/-- The element at `j` of a two-element list (a private helper; #572's calibration's, private
there). -/
private theorem getElem?_pair {α : Type} {a b x : α} {j : Nat} (h : [a, b][j]? = some x) :
    (j = 0 ∧ x = a) ∨ (j = 1 ∧ x = b) := by
  match j, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  | _ + 2, h => simp at h

/-- `h`'s outputs, the variable `x`, unify with the guard of every one-star arrow (a private
helper; #572's calibration's, private there). -/
private theorem pairs_fork (f : Cases) (hf1 : f.length = 1) (kj : Nat × Nat) :
    UnifiablePair forkTwoOne f kj ↔ kj = (0, 0) ∨ kj = (1, 0) := by
  constructor
  · rintro ⟨p, q, hp, hq, -⟩
    have hj : kj.2 = 0 := by
      have := (List.getElem?_eq_some_iff.mp hq).1
      omega
    rcases getElem?_pair hp with ⟨hk, -⟩ | ⟨hk, -⟩
    · exact .inl (Prod.ext hk hj)
    · exact .inr (Prod.ext hk hj)
  · have hq : f[0]? = some (f[0]'(by omega)) := List.getElem?_eq_getElem _
    have hu : LocalisedStellar.Unifiable X (f[0]'(by omega)).1 := LocalisedStellar.unifiable_X _
    rintro (rfl | rfl)
    · exact ⟨_, _, rfl, hq, hu⟩
    · exact ⟨_, _, rfl, hq, hu⟩

/-- **The sharing of a presentation from its principal cases** (a private helper; #572's
calibration's, private there). -/
private theorem sharing_eq_of_pairs {l m n t : Cases}
    (π : IndexBijection (Fin n.length) {kj : Nat × Nat // UnifiablePair l m kj})
    (hπ : ∀ i : Fin n.length, PrincipalCase l m (π.forward i).1 n[(i : Nat)])
    (F : {kj : Nat × Nat // UnifiablePair l m kj} → Term signature × Term signature)
    (hF : ∀ kj r, PrincipalCase l m kj.1 r → starEntry r = starEntry (F kj))
    (hFt : ∀ kj, F kj ∈ t) (ht : ∀ r ∈ t, ∃ kj, F kj = r) : sharing n = sharing t := by
  funext s
  refine propext ⟨?_, ?_⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨_, hFt (π.forward ⟨i, hi⟩), hF _ _ (hπ ⟨i, hi⟩)⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨kj, rfl⟩ := ht r hr
    have h := hF _ _ (hπ (π.backward kj))
    rw [π.rightInv] at h
    exact ⟨_, List.getElem_mem (π.backward kj).isLt, h.symm⟩

/-- **The presentations of the composites of `h` with `[(x, x)]`** (a private helper; #572's
calibration's `forkId_presents`, private there): in the fragment, with `h`'s stars up to
renaming. -/
private theorem forkId_presents {b : Nat} {E : RawConstellation signature}
    (hE : CompositeExecution b (caseStars forkTwoOne) (caseStars idOne) E) {n : Cases}
    (hn : Presents E n) : InFragment Fixtures.two .one n ∧ sharing n = sharing forkTwoOne := by
  obtain ⟨hnf, π, hπ⟩ := ((compositeStars_holds Fixtures.two .one .one _ _
    inFragment_forkTwoOne inFragment_idOne).2 b E hE).2 n hn
  refine ⟨hnf, sharing_eq_of_pairs π hπ (fun kj => if kj.1.1 = 0 then (inlTerm X, X)
    else (inrTerm X, X)) ?_ (fun kj => ?_) fun r hr => ?_⟩
  · rintro ⟨kj, hkj⟩ r ⟨p, q, σ, τ, hp, hq, hpu, rfl⟩
    dsimp only at hp hq ⊢
    obtain ⟨-, rfl⟩ := getElem?_single hq
    rcases getElem?_pair hp with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · obtain ⟨m, hσ, hτ⟩ := principal_var_var hpu
      show starEntry (inlTerm (σ 0), τ 0) = starEntry (if kj.1 = 0 then _ else _)
      rw [hσ, hτ, ite_eq_left hk]
      exact (starEntry_inlVar m).symm
    · obtain ⟨m, hσ, hτ⟩ := principal_var_var hpu
      have hk' : kj.1 ≠ 0 := by omega
      show starEntry (inrTerm (σ 0), τ 0) = starEntry (if kj.1 = 0 then _ else _)
      rw [hσ, hτ, ite_eq_right hk']
      exact (starEntry_inrVar m).symm
  · by_cases h : kj.1.1 = 0
    · simp only [h, ↓reduceIte]
      exact List.mem_cons_self
    · simp only [h, ↓reduceIte]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨⟨(0, 0), (pairs_fork idOne rfl _).mpr (.inl rfl)⟩, rfl⟩
    · rw [List.mem_singleton.mp hr]
      exact ⟨⟨(1, 0), (pairs_fork idOne rfl _).mpr (.inr rfl)⟩, rfl⟩

/-- **The presentations of the composites of `h` with `[(⋆, ⋆)]`** (a private helper; #572's
calibration's `forkUnit_presents`, private there): in the fragment, with the stars of
`[(inl ⋆, ⋆), (inr ⋆, ⋆)]`. -/
private theorem forkUnit_presents {b : Nat} {E : RawConstellation signature}
    (hE : CompositeExecution b (caseStars forkTwoOne) (caseStars unitOne) E) {n : Cases}
    (hn : Presents E n) : InFragment Fixtures.two .one n ∧ sharing n = sharing unitForkTwoOne := by
  obtain ⟨hnf, π, hπ⟩ := ((compositeStars_holds Fixtures.two .one .one _ _
    inFragment_forkTwoOne inFragment_unitOne).2 b E hE).2 n hn
  refine ⟨hnf, sharing_eq_of_pairs π hπ (fun kj => if kj.1.1 = 0 then (inlTerm unitTerm, unitTerm)
    else (inrTerm unitTerm, unitTerm)) ?_ (fun kj => ?_) fun r hr => ?_⟩
  · rintro ⟨kj, hkj⟩ r ⟨p, q, σ, τ, hp, hq, hpu, rfl⟩
    dsimp only at hp hq ⊢
    obtain ⟨-, rfl⟩ := getElem?_single hq
    rcases getElem?_pair hp with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · have hσ := principal_var_ground ground_unit hpu
      show starEntry (inlTerm (σ 0), Term.subst τ unitTerm) =
        starEntry (if kj.1 = 0 then _ else _)
      rw [hσ, subst_ground ground_unit, ite_eq_left hk]
    · have hσ := principal_var_ground ground_unit hpu
      have hk' : kj.1 ≠ 0 := by omega
      show starEntry (inrTerm (σ 0), Term.subst τ unitTerm) =
        starEntry (if kj.1 = 0 then _ else _)
      rw [hσ, subst_ground ground_unit, ite_eq_right hk']
  · by_cases h : kj.1.1 = 0
    · simp only [h, ↓reduceIte]
      exact List.mem_cons_self
    · simp only [h, ↓reduceIte]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨⟨(0, 0), (pairs_fork unitOne rfl _).mpr (.inl rfl)⟩, rfl⟩
    · rw [List.mem_singleton.mp hr]
      exact ⟨⟨(1, 0), (pairs_fork unitOne rfl _).mpr (.inr rfl)⟩, rfl⟩

end Composites

/-! ## 2. Entry support is not preserved -/

section EntryContext

/-- The entries that two presentations with one star set expect agree (a private helper; #572's
calibration's, private there). -/
private theorem expected_iff_of_sharing {n t : Cases} (h : sharing n = sharing t)
    {c : Term signature} (hc : Term.Ground c) {e : Bool} {s : UnorderedAlphaStar signature} :
    (∃ p ∈ n, ExpectedEntry p c e s) ↔ ∃ p ∈ t, ExpectedEntry p c e s := by
  have key : ∀ {n t : Cases}, sharing n = sharing t →
      (∃ p ∈ n, ExpectedEntry p c e s) → ∃ p ∈ t, ExpectedEntry p c e s := by
    rintro n t h ⟨p, hp, hE⟩
    obtain ⟨p', hp', he⟩ := Eq.mp (congrFun h _) ⟨p, hp, rfl⟩
    exact ⟨p', hp', expectedEntry_of_starEntry_eq hc he hE⟩
  exact ⟨key h, key h.symm⟩

/-- A guard entry is not the empty star (a private helper; #572's calibration's, private
there). -/
private theorem guardEntry_ne_empty (g : Term signature) :
    guardEntry g ≠ UnorderedAlphaStar.empty := fun h => by
  obtain ⟨π, -, -⟩ := Quotient.exact h
  exact (π.forward ⟨0, Nat.one_pos⟩).elim0

/-- **The unmatched guard `[+i(inr y)]` is no entry of `[(inl ⋆, ⋆), (inr ⋆, ⋆)]` at
`[−i(inl ⋆)] ⊎ (ε ⊎ ∅)`** (a private helper; #572's calibration's, private there). -/
private theorem not_expected_unitFork (p : Term signature × Term signature)
    (hp : p ∈ unitForkTwoOne) :
    ¬ ExpectedEntry p (inlTerm unitTerm) true (guardEntry (inrTerm X)) := by
  rintro (⟨σ, -, he⟩ | ⟨-, he⟩)
  · exact guardEntry_ne_empty _ he
  · obtain ⟨ρ, hρ⟩ := guardEntry_eq_iff.mp he
    have hg : Term.Ground p.1 := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ground_inl
      · rw [List.mem_singleton.mp hp]
        exact ground_inr
    have hv : (Term.rename ρ.forward (inrTerm X)).HasVar (ρ.forward 0) :=
      Term.HasVar.rename ρ.forward ⟨⟨0, lt_arity_of_six_le (by decide)⟩, rfl⟩
    rw [hρ] at hv
    exact Term.ground_iff_forall_not_hasVar.mp hg _ hv

/-- **Entry support is not preserved: #572's entry separator as a one-step context, proved**
(calibration; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement
`entryContextSeparator`): the arrows have one guarded partition
(`guardedPartition_idOne_unitOne`) and agree in entry support over #564's class
(`entriesKernel_holds`, one star and one function each); under every `hMGU` each has a filling
(`fillingExists_holds`); every filling is a presentation of a composite of `h` before the arrow
(`filling_single_pre_iff`), with `h`'s stars up to renaming or those of
`[(inl ⋆, ⋆), (inr ⋆, ⋆)]` (`forkId_presents`, `forkUnit_presents`); at the `ε` test the entries
are #564's census's (`entryCensus_holds`), and the unmatched guard `[+i(inr y)]` of the first is no
entry of the second (`not_expected_unitFork`). Choice: through the class carrier and
`CompositeExecution`. -/
theorem entryContextSeparator_holds : entryContextSeparator := by
  have hctx : CutContextAt .one .one Fixtures.two .one forkContext :=
    ⟨⟨inFragment_forkTwoOne, rfl⟩, rfl⟩
  have hfun : functionOf .one .one idOne = functionOf .one .one unitOne :=
    (functionOf_eq_one inFragment_idOne).trans (functionOf_eq_one inFragment_unitOne).symm
  refine ⟨hctx, inFragment_idOne, inFragment_unitOne, guardedPartition_idOne_unitOne,
    .inr ⟨fun _ => none, inlTerm unitTerm, true, InTWith.mono (fun _ _ h => h.elim) isValue_inl,
      rfl⟩, fun Asel hA hMGU => ⟨(entriesKernel_holds .one .one Asel hA hMGU _ _ inFragment_idOne
      inFragment_unitOne).mpr (.inl ⟨rfl, rfl, hfun⟩),
    fillingExists_holds hMGU _ _ _ _ _ hctx _ inFragment_idOne,
    fillingExists_holds hMGU _ _ _ _ _ hctx _ inFragment_unitOne, fun r r' hr hr' hagree => ?_⟩⟩
  obtain ⟨b, E, hE, hrE⟩ := filling_single_pre_iff.mp hr
  obtain ⟨b', E', hE', hrE'⟩ := filling_single_pre_iff.mp hr'
  obtain ⟨hnf, hsh⟩ := forkId_presents hE hrE
  obtain ⟨hnf', hsh'⟩ := forkUnit_presents hE' hrE'
  have h := hagree (guardEntry (inrTerm X))
  rw [entryCensus_holds Fixtures.two .one r hnf (inlTerm unitTerm) isValue_inl true Asel hA hMGU,
    entryCensus_holds Fixtures.two .one r' hnf' (inlTerm unitTerm) isValue_inl true Asel hA hMGU,
    expected_iff_of_sharing hsh ground_inl, expected_iff_of_sharing hsh' ground_inl] at h
  obtain ⟨p, hp, hpe⟩ := h.mp ⟨(inrTerm X, X), List.mem_cons_of_mem _ List.mem_cons_self,
    .inr ⟨fun hu => not_unifiable_inl_inr_terms _ _ hu.symm, rfl⟩⟩
  exact not_expected_unitFork p hp hpe

end EntryContext

/-! ## 3. A context with a pre-factor and a post-factor -/

section PrePost

/-- **A context with a pre-factor and a post-factor carries the preserved observations, proved**
(calibration; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement `prePostAgreement`):
the context is typed (`inFragment_forkTwoOne`, `inFragment_constOneTwo`); the arrows have one
guarded partition and different stars (`guardedPartition_idOne_unitOne`,
`sharing_idOne_ne_unitOne`), so they are contextually equivalent in the five observations
(`contextualSoundness_holds`); the split test is in the class (`isSplit_discreteTwo`); the fillings
exist under `HMGU` (`fillingExists_holds`); and every two fillings have one guarded partition
(`contextCongruence_holds`) and agree at the split test, the relation at this context. Choice:
through the class carrier and `CompositeExecution`. -/
theorem prePostAgreement_holds : prePostAgreement := by
  have hctx : CutContextAt .one .one Fixtures.two Fixtures.two forkConstContext :=
    ⟨⟨inFragment_forkTwoOne, rfl⟩, ⟨inFragment_constOneTwo, rfl⟩⟩
  have hrel : ∀ O : PreservedObservation, ContextuallyEquivalent O .one .one idOne unitOne :=
    fun O => contextualSoundness_holds O .one .one idOne unitOne inFragment_idOne
      inFragment_unitOne guardedPartition_idOne_unitOne
  have hX : SplitOrVarPointTestClass Fixtures.two Fixtures.two
      (splitTest (inlTerm unitTerm) discreteTwo) :=
    .inl ⟨_, _, isValue_inl, isSplit_discreteTwo, rfl⟩
  exact ⟨hctx, inFragment_idOne, inFragment_unitOne, guardedPartition_idOne_unitOne,
    sharing_idOne_ne_unitOne, hrel, hX, fun hMGU =>
      ⟨fillingExists_holds hMGU _ _ _ _ _ hctx _ inFragment_idOne,
        fillingExists_holds hMGU _ _ _ _ _ hctx _ inFragment_unitOne⟩,
    fun Asel hA r r' hr hr' => ⟨contextCongruence_holds _ _ _ _ _ hctx _ _ inFragment_idOne
      inFragment_unitOne guardedPartition_idOne_unitOne r r' hr hr',
      fun O => (hrel O).2.2 _ _ _ hctx r r' hr hr' _ hX Asel hA⟩⟩

end PrePost

end ContextualCutContexts

end TranscendentalSyntax.MLL.CaseTyped
