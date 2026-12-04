import Experiments.CaseTyped.ContextualCutsProofs

/-!
# R_c⁺: B1.5's interfaces under actual cut, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the three calibration statements of
`CaseTyped.ContextualCuts`, after the reviews of #564 (7404353405, item 2), #566 (7404349667) and
#570 (6184892318, item 2). Nothing imports it, no statement of any module is changed here, and
every declaration is in the namespace `ContextualCuts`. **The three are proved as stated, and none
was found false: `splitComposites`, `splitCutSeparator` and `entryCutSeparator`.**

**What it proves.**
- *The fixtures* are arrows of the fragment (`inFragment_of_caseConditions`): #570's one-star
  constant `inl ⋆`, one-star identity and split identity of `2`, its identity of `1`, and
  `[(⋆, ⋆)]` at `1 → 1` and `h = [(inl x, x), (inr y, y)]` at `2 → 1`; and their unifiable pairs.
- *3. A composite with a split second factor* (`splitComposites_holds`): read through
  `compositeStars_holds`, every presentation of every composite of the constant with the split
  identity has one star, `[+i(m), −o(inl ⋆)]` for a variable `m`, the constant's up to renaming,
  the principal unifier of `inl ⋆` with itself sending `x` to a variable; and every presentation of
  every composite of the identity with it has the split identity's two stars, each principal
  unifier sending `x` to the guard. One star set gives one guarded partition, as the law
  predicts.
- *2. The cut counterexample* (`splitCutSeparator_holds`): the constant and the identity agree at
  every test of #564's class in class multiplicity and `⊥1` counting classes (#564's
  `multiplicityKernel`, #566's `orthogonalOneKernel`); their composites with the split identity
  present one star and two, and an equivalence of presentations carries the classes one to one
  (`transportBijection`), #564's census counting one class per star; so one class against two at
  every test of the class.
- *4. The entry kernels under cut* (`entryCutSeparator_holds`): `[(x, x)]` and `[(⋆, ⋆)]` at
  `1 → 1` have one function, so one entry kernel and one entry support over the class (#566's
  `entriesKernel`); after `h`, every presentation of a composite with the first has `h`'s stars up
  to renaming, the principal unifier of `x` and `x` sending both to one variable, and with the
  second `[(inl ⋆, ⋆), (inr ⋆, ⋆)]`, the principal unifier sending `x` to `⋆`; through the
  presentations, the entries at `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)` are #564's census's
  (`rayInjectiveExecutionEntries_presentationEquiv`, `entryCensus_holds`), and the unmatched guard
  `[+i(inr y)]` of the first is no entry of the second.

**Source contract.** The statements are `CaseTyped.ContextualCuts`'; its source contract is theirs.
The facts used, besides the proofs module's: from #564 (`CaseTyped.ContextualSufficiencyProofs`):
`inFragment_of_caseConditions`, `classCensus_holds`, `entryCensus_holds` and
`multiplicityKernel_holds` (ll. 520, 1714, 1727 and 1778); from #566
(`CaseTyped.ContextualSufficiencyKernels`): `starEntry_eq_iff`, `guardEntry_eq_iff`,
`orthogonalOneKernel_holds`, `expectedEntry_of_starEntry_eq`, `entriesKernel_holds`,
`functionOf_eq_of_sharing` and `guardSet_eq_of_sharing` (ll. 197, 236, 458, 557, 801, 910 and 927);
from #570 (`CaseTyped.ContextualSufficiencyFullProofs`): `guardPartition_eq_of_guardSet` (l. 1703);
`exists_composite_arrowTyping` (`CaseTyped.ArrowCategory`, l. 453);
`RayInjectiveCorrectSaturatedDiagram.transportBijection`
(`TranscendentalSyntax.PresentationExecution`, l. 57);
`rayInjectiveExecutionEntries_presentationEquiv` (`TranscendentalSyntax.ExecutionEntries`,
l. 256); `IndexBijection.eq_of_fin`
(`TranscendentalSyntax.CyclicCovers`, l. 80).

**What is not claimed.** That the star count, `oneStar` or the entry kernels fail as direct-test
kernels: they are as #564 and #566 prove; the separators show only that none is a congruence for
composition. Nothing beyond the fixtures and the tests named; no category or quotient.

**Choices made here.**
- *The fixtures* are #570's where it has them (`constTwo`, `idTwo`, `splitIdTwo`, `idOne`), and the
  specification's three new ones.
- *The separators quantify over every composite, cut atom and presentation*, and read the
  presentations' stars off `compositeStars_holds`; the observations are transported along the
  presentations, never computed on a chosen execution.
- *The guarded partitions of `splitComposites` are compared through the stars up to renaming*
  (`functionOf_eq_of_sharing`, `guardSet_eq_of_sharing`, `guardPartition_eq_of_guardSet`), which
  the law then predicts.
- *The private helpers copy, since calibration modules cannot be imported*: from #564's proofs,
  `finCastBijection` and, as `indexBijectionOf`, `starsBijection`; from #566's calibration,
  `ground_unit`, `isValue_two_cases`, `not_unifiable_inl_inr_terms`, `functionOf_eq_one` and
  `caseConditions_inlInr`, the last with its guards' matching as hypotheses; from #570's
  calibration, `unifiable_self`, `getElem?_pair` and the fixtures' membership of the fragment
  (`caseConditions_single` generalises its `caseConditions_constTwo` and #566's
  `caseConditions_const`).

**Choice.** The three theorems use `Classical.choice`, through `CompositeExecution`, the class
carrier and the presentations.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Calibration, proved:
`splitComposites_holds`, `splitCutSeparator_holds` and `entryCutSeparator_holds` (G1.comp, given
S0.*, S1.wire and L.hMGU). The private helpers have no rows.

**Imports.** `CaseTyped.ContextualCutsProofs`, for `compositeStars_holds` and the presentations,
and through it the statements and #557's, #561's, #564's, #566's and #570's lemmas. Nothing imports
this module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualCuts

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFull
  ContextualSufficiencyKernels

/-! ## Terms and values at `1` and `2` -/

section Terms

/-- `⋆` is closed (a private helper; #566's calibration's, private there). -/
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

/-- The values of `2` are `inl ⋆` and `inr ⋆` (a private helper; #566's and #570's calibrations',
private there). -/
private theorem isValue_two_cases {c : Term signature}
    (hc : IsValue genSignature Fixtures.two c) : c = inlTerm unitTerm ∨ c = inrTerm unitTerm := by
  have h := mem_genValues_iff.mpr hc
  rw [genValues_two] at h
  simpa using h

/-- `inl` and `inr` never unify (a private helper; #566's and #570's calibrations', private
there). -/
private theorem not_unifiable_inl_inr_terms (u v : Term signature) :
    ¬ LocalisedStellar.Unifiable (inlTerm u) (inrTerm v) :=
  fun ⟨α, β, h⟩ => inlTerm_ne_inrTerm (u := Term.subst α u) (u' := Term.subst β v) h

/-- A term unifies with itself (a private helper; #570's calibration's, private there). -/
private theorem unifiable_self (t : Term signature) : LocalisedStellar.Unifiable t t :=
  ⟨Term.var, Term.var, rfl⟩

/-- A bijection from an index onto the classes (a private helper; #564's `starsBijection`, #570's
`indexBijection` and `indexBijectionOf`, private there). -/
private noncomputable def indexBijectionOf {α β : Type} (cls : α → β) (hs : ∀ d, ∃ i, d = cls i)
    (hi : ∀ i i', cls i = cls i' → i = i') : IndexBijection α β where
  forward := cls
  backward d := Classical.choose (hs d)
  leftInv i := hi _ _ (Classical.choose_spec (hs (cls i))).symm
  rightInv d := (Classical.choose_spec (hs d)).symm

/-- `Fin n` and `Fin m` for `n = m` (a private helper; #564's `finCastBijection`, private there). -/
private def finCastBijection {n m : Nat} (h : n = m) : IndexBijection (Fin n) (Fin m) where
  forward := Fin.cast h
  backward := Fin.cast h.symm
  leftInv _ := rfl
  rightInv _ := rfl

/-- A ground term is its own instance under every substitution (a private helper). -/
private theorem subst_ground {t : Term signature} (ht : Term.Ground t) (σ : Nat → Term signature) :
    Term.subst σ t = t :=
  Term.subst_of_ground ht σ

/-- A renaming fixes a ground term (a private helper). -/
private theorem rename_ground {t : Term signature} (ht : Term.Ground t) (ρ : Nat → Nat) :
    Term.rename ρ t = t :=
  Term.rename_eq_self fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ht x)

/-- A permutation sending the variable `0` to `m` (a private helper). -/
private theorem exists_perm_zero (m : Nat) : ∃ ρ : VariablePermutation, ρ.forward 0 = m := by
  obtain ⟨ρ, hρ⟩ := VariablePermutation.exists_extending [(0, m)] (by simp)
  exact ⟨ρ, hρ (0, m) List.mem_cons_self⟩

end Terms

/-! ## Principal unifiers of variables and closed terms -/

section Principal

/-- **Of `x` and `x`, a principal unifier sends both to one variable** (a private helper): the two
sides agree at `x`, and the identity unifier factors through it, so its image is a variable
(`eq_var_of_subst_eq_var`). -/
private theorem principal_var_var {σ τ : Nat → Term signature}
    (h : PrincipalUnifier X X σ τ) : ∃ m, σ 0 = .var m ∧ τ 0 = .var m := by
  obtain ⟨μ, hμ, -⟩ := h.2 Term.var Term.var rfl
  obtain ⟨m, hm⟩ := eq_var_of_subst_eq_var (hμ 0).symm
  exact ⟨m, hm, h.1.symm.trans hm⟩

/-- **Of `x` and a closed `v`, a principal unifier sends `x` to `v`** (a private helper). -/
private theorem principal_var_ground {σ τ : Nat → Term signature} {v : Term signature}
    (hv : Term.Ground v) (h : PrincipalUnifier X v σ τ) : σ 0 = v :=
  h.1.trans (subst_ground hv τ)

/-- **Of two equal closed terms, a principal unifier sends `x` to a variable** (a private helper):
the identity unifier factors through it. -/
private theorem principal_ground_ground {σ τ : Nat → Term signature} {v : Term signature}
    (h : PrincipalUnifier v v σ τ) : ∃ m, σ 0 = .var m := by
  obtain ⟨μ, hμ, -⟩ := h.2 Term.var Term.var rfl
  exact eq_var_of_subst_eq_var (hμ 0).symm

/-- **`[(inl x, x)]` up to renaming is `[(inl m, m)]`** (a private helper): the permutation sending
`0` to `m`. -/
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

/-- **`[(x, v)]`, `v` closed, up to renaming is `[(m, v)]`** (a private helper). -/
private theorem starEntry_varGround (m : Nat) {v : Term signature} (hv : Term.Ground v) :
    starEntry (X, v) = starEntry (.var m, v) := by
  obtain ⟨ρ, hρ⟩ := exists_perm_zero m
  refine starEntry_eq_iff.mpr ⟨ρ, ?_, rename_ground hv _⟩
  show Term.var (ρ.forward 0) = _
  rw [hρ]

end Principal

/-! ## The fixtures in the fragment -/

section Fixtures

/-- **A presentation of one case whose guard matches every closed value** (a private helper): one
typed, determinate case meets the fragment's conditions, its guard alone covering `A`. -/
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

/-- **The presentations `[(inl u₁, t₁), (inr u₂, t₂)]` at `2 → B`** (a private helper; #566's
calibration's `caseConditions_inlInr`, private there). -/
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

private theorem inFragment_constTwo : InFragment Fixtures.two Fixtures.two constTwo :=
  inFragment_of_caseConditions (caseConditions_single (inT_X_at _)
    (InTWith.mono (fun _ _ h => h.elim) isValue_inl)
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_inl x))
    fun c _ => LocalisedStellar.unifiable_X c)

private theorem inFragment_idTwo : InFragment Fixtures.two Fixtures.two idTwo :=
  inFragment_of_caseConditions (caseConditions_single (inT_X_at _) (inT_X_at _)
    (fun _ hx => hx) fun c _ => LocalisedStellar.unifiable_X c)

private theorem inFragment_splitIdTwo : InFragment Fixtures.two Fixtures.two splitIdTwo :=
  inFragment_of_caseConditions (caseConditions_inlInr (Γ₁ := fun _ => none)
    (Γ₂ := fun _ => none) InTWith.unit (InTWith.mono (fun _ _ h => h.elim) isValue_inl)
    InTWith.unit (InTWith.mono (fun _ _ h => h.elim) isValue_inr)
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_inl x))
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_inr x))
    (unifiable_self _) (unifiable_self _))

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

end Fixtures

/-! ## The unifiable pairs of the fixtures -/

section Pairs

/-- The element at `j` of a one-element list (a private helper). -/
private theorem getElem?_single {α : Type} {a x : α} {j : Nat} (h : [a][j]? = some x) :
    j = 0 ∧ x = a := by
  match j, h with
  | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
  | _ + 1, h => simp at h

/-- The element at `j` of a two-element list (a private helper; #570's calibration's, private
there). -/
private theorem getElem?_pair {α : Type} {a b x : α} {j : Nat} (h : [a, b][j]? = some x) :
    (j = 0 ∧ x = a) ∨ (j = 1 ∧ x = b) := by
  match j, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  | _ + 2, h => simp at h

private theorem pairs_constTwo_split (kj : Nat × Nat) :
    UnifiablePair constTwo splitIdTwo kj ↔ kj = (0, 0) := by
  constructor
  · rintro ⟨p, q, hp, hq, hu⟩
    obtain ⟨hk, rfl⟩ := getElem?_single hp
    rcases getElem?_pair hq with ⟨hj, rfl⟩ | ⟨-, rfl⟩
    · exact Prod.ext hk hj
    · exact absurd hu (not_unifiable_inl_inr_terms _ _)
  · rintro rfl
    exact ⟨_, _, rfl, rfl, unifiable_self _⟩

private theorem pairs_idTwo_split (kj : Nat × Nat) :
    UnifiablePair idTwo splitIdTwo kj ↔ kj = (0, 0) ∨ kj = (0, 1) := by
  constructor
  · rintro ⟨p, q, hp, hq, -⟩
    obtain ⟨hk, rfl⟩ := getElem?_single hp
    rcases getElem?_pair hq with ⟨hj, rfl⟩ | ⟨hj, rfl⟩
    · exact .inl (Prod.ext hk hj)
    · exact .inr (Prod.ext hk hj)
  · rintro (rfl | rfl)
    · exact ⟨_, _, rfl, rfl, LocalisedStellar.unifiable_X _⟩
    · exact ⟨_, _, rfl, rfl, LocalisedStellar.unifiable_X _⟩

/-- `h`'s outputs, the variable `x`, unify with the guard of every one-star arrow (a private
helper). -/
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

/-- One element (a private helper). -/
private def onePairBijection {P : Nat × Nat → Prop} {a : Nat × Nat} (h : ∀ kj, P kj ↔ kj = a) :
    IndexBijection {kj // P kj} (Fin 1) where
  forward _ := ⟨0, Nat.one_pos⟩
  backward _ := ⟨a, (h a).mpr rfl⟩
  leftInv x := Subtype.ext ((h x.1).mp x.2).symm
  rightInv y := Fin.ext (by have := y.isLt; show 0 = y.val; omega)

/-- Two elements (a private helper). -/
private def twoPairBijection {P : Nat × Nat → Prop} {a b : Nat × Nat} (hab : a ≠ b)
    (h : ∀ kj, P kj ↔ kj = a ∨ kj = b) : IndexBijection {kj // P kj} (Fin 2) where
  forward x := if x.1 = a then ⟨0, Nat.zero_lt_two⟩ else ⟨1, Nat.one_lt_two⟩
  backward y := if y.val = 0 then ⟨a, (h a).mpr (.inl rfl)⟩ else ⟨b, (h b).mpr (.inr rfl)⟩
  leftInv x := by
    by_cases hx : x.1 = a
    · simp only [hx, ↓reduceIte]
      exact Subtype.ext hx.symm
    · simp only [hx, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      exact Subtype.ext (((h x.1).mp x.2).resolve_left hx).symm
  rightInv y := by
    have := y.isLt
    by_cases hy : y.val = 0
    · simp only [hy, ↓reduceIte]
      exact Fin.ext hy.symm
    · simp only [hy, ↓reduceIte, Ne.symm hab]
      exact Fin.ext (by show 1 = y.val; omega)

end Pairs

/-! ## Reading the composites -/

section Composites

/-- **The sharing of a presentation from its principal cases** (a private helper): if each
unifiable pair's principal cases are variants of one case of `t`, and every case of `t` is one
pair's, the presentation has `t`'s stars up to renaming. -/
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

/-- **The classes against a test of the class, through a presentation** (a private helper): an
equivalence of presentations carries the classes one to one
(`RayInjectiveCorrectSaturatedDiagram.transportBijection`), and #564's census counts one class
per star (`classCensus_holds`). -/
private theorem classes_fin {A B : CaseSort genSignature.Base} {E : RawConstellation signature}
    {n : Cases} (hn : Presents E n) (hnf : InFragment A B n) {Asel : Bool → Nat → Prop}
    (hA : MatchesBoth Asel) {X : RawConstellation signature} (hX : TestClass A X) :
    Nonempty (IndexBijection (Classes Asel E X) (Fin n.length)) := by
  obtain ⟨e⟩ := hn
  obtain ⟨c, e', hc, rfl⟩ := hX
  obtain ⟨cls, hs, hi, -⟩ := ((classCensus_holds A B n hnf c hc e').2 Asel hA).2
  exact ⟨(RayInjectiveCorrectSaturatedDiagram.transportBijection
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl _))).trans
    (indexBijectionOf cls hs hi).symm⟩

/-- **The entries against a test, through a presentation** (a private helper):
`rayInjectiveExecutionEntries_presentationEquiv`. -/
private theorem entries_eq {E : RawConstellation signature} {n : Cases} (hn : Presents E n)
    (hMGU : HMGU) (Asel : Bool → Nat → Prop) (X : RawConstellation signature) :
    rayInjectiveExecutionEntries hMGU (E.disjointUnion X) Asel =
      rayInjectiveExecutionEntries hMGU ((caseStars n).disjointUnion X) Asel := by
  obtain ⟨e⟩ := hn
  exact rayInjectiveExecutionEntries_presentationEquiv hMGU
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl _))

/-- **One class or more** (a private helper): `⊥1` counting classes is one class. -/
private theorem singleClass_iff {α : Type} (b : IndexBijection α (Fin 1)) :
    ∃ d : α, ∀ d', d' = d :=
  ⟨b.backward ⟨0, Nat.one_pos⟩, fun d' => by
    rw [← b.leftInv d']
    exact congrArg b.backward (Fin.ext (by have := (b.forward d').isLt; omega))⟩

private theorem not_singleClass {α : Type} (b : IndexBijection α (Fin 2)) :
    ¬ ∃ d : α, ∀ d', d' = d := fun ⟨d, hd⟩ => by
  have h := congrArg b.forward ((hd (b.backward ⟨0, Nat.zero_lt_two⟩)).trans
    (hd (b.backward ⟨1, Nat.one_lt_two⟩)).symm)
  rw [b.rightInv, b.rightInv] at h
  exact absurd (congrArg Fin.val h) (by decide)

end Composites

/-! ## 3. A composite with a split second factor, and 2. the cut counterexample -/

section SplitComposites

/-- **The presentations of the constant's composites with the split identity** (a private helper):
in the fragment, with one star, a variant of the constant's `[+i(x), −o(inl ⋆)]`: the one
unifiable pair is the output `inl ⋆` with the split's first guard, whose principal unifier sends
`x` to a variable (`compositeStars_holds`). -/
private theorem constSplit_presents {b : Nat} {E : RawConstellation signature}
    (hE : CompositeExecution b (caseStars constTwo) (caseStars splitIdTwo) E) {n : Cases}
    (hn : Presents E n) : InFragment Fixtures.two Fixtures.two n ∧ n.length = 1 ∧
      sharing n = sharing constTwo := by
  obtain ⟨hnf, π, hπ⟩ := ((compositeStars_holds Fixtures.two Fixtures.two Fixtures.two _ _
    inFragment_constTwo inFragment_splitIdTwo).2 b E hE).2 n hn
  refine ⟨hnf, IndexBijection.eq_of_fin (π.trans (onePairBijection pairs_constTwo_split)),
    sharing_eq_of_pairs π hπ (fun _ => (X, inlTerm unitTerm)) ?_ (fun _ => List.mem_cons_self)
    fun r hr => ⟨⟨(0, 0), (pairs_constTwo_split _).mpr rfl⟩, (List.mem_singleton.mp hr).symm⟩⟩
  rintro ⟨kj, hkj⟩ r ⟨p, q, σ, τ, hp, hq, hpu, rfl⟩
  obtain rfl := (pairs_constTwo_split kj).mp hkj
  dsimp only at hp hq
  obtain ⟨-, rfl⟩ := getElem?_single hp
  obtain rfl := Option.some.inj hq
  obtain ⟨m, hm⟩ := principal_ground_ground hpu
  show starEntry (σ 0, Term.subst τ (inlTerm unitTerm)) = _
  rw [hm, subst_ground ground_inl]
  exact (starEntry_varGround m ground_inl).symm

/-- **The presentations of the identity's composites with the split identity** (a private helper):
in the fragment, with two stars, the split identity's: the output `x` unifies with both guards,
and each principal unifier sends `x` to the guard. -/
private theorem idSplit_presents {b : Nat} {E : RawConstellation signature}
    (hE : CompositeExecution b (caseStars idTwo) (caseStars splitIdTwo) E) {n : Cases}
    (hn : Presents E n) : InFragment Fixtures.two Fixtures.two n ∧ n.length = 2 ∧
      sharing n = sharing splitIdTwo := by
  obtain ⟨hnf, π, hπ⟩ := ((compositeStars_holds Fixtures.two Fixtures.two Fixtures.two _ _
    inFragment_idTwo inFragment_splitIdTwo).2 b E hE).2 n hn
  have hab : ((0, 0) : Nat × Nat) ≠ (0, 1) := by decide
  refine ⟨hnf, IndexBijection.eq_of_fin (π.trans (twoPairBijection hab pairs_idTwo_split)),
    sharing_eq_of_pairs π hπ (fun kj => if kj.1.2 = 0 then (inlTerm unitTerm, inlTerm unitTerm)
      else (inrTerm unitTerm, inrTerm unitTerm)) ?_ (fun kj => ?_) fun r hr => ?_⟩
  · rintro ⟨kj, hkj⟩ r ⟨p, q, σ, τ, hp, hq, hpu, rfl⟩
    dsimp only at hp hq ⊢
    obtain ⟨-, rfl⟩ := getElem?_single hp
    rcases getElem?_pair hq with ⟨hj, rfl⟩ | ⟨hj, rfl⟩
    · have h0 := principal_var_ground ground_inl hpu
      show starEntry (σ 0, Term.subst τ (inlTerm unitTerm)) =
        starEntry (if kj.2 = 0 then _ else _)
      rw [h0, subst_ground ground_inl, ite_eq_left hj]
    · have h0 := principal_var_ground ground_inr hpu
      have hj' : kj.2 ≠ 0 := by omega
      show starEntry (σ 0, Term.subst τ (inrTerm unitTerm)) =
        starEntry (if kj.2 = 0 then _ else _)
      rw [h0, subst_ground ground_inr, ite_eq_right hj']
  · by_cases h : kj.1.2 = 0
    · simp only [h, ↓reduceIte]
      exact List.mem_cons_self
    · simp only [h, ↓reduceIte]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨⟨(0, 0), (pairs_idTwo_split _).mpr (.inl rfl)⟩, rfl⟩
    · rw [List.mem_singleton.mp hr]
      exact ⟨⟨(0, 1), (pairs_idTwo_split _).mpr (.inr rfl)⟩, rfl⟩

/-- One star set gives one guarded partition (a private helper): #566's and #570's refinements. -/
private theorem guardedPartition_eq_of_sharing {A B : CaseSort genSignature.Base} {l l' : Cases}
    (hf : InFragment A B l) (hf' : InFragment A B l') (h : sharing l = sharing l') :
    guardedPartition A B l = guardedPartition A B l' :=
  Prod.ext (functionOf_eq_of_sharing hf hf' h)
    (guardPartition_eq_of_guardSet (guardSet_eq_of_sharing h))

/-- **Composition with a subsequent split, proved** (calibration; ledger G1.comp, given S0.*,
S1.wire and L.hMGU; the statement `splitComposites`): every presentation of a composite of the
constant with the split identity has one star, a variant of the constant's, and every presentation
of a composite of the identity with it the split identity's two stars (`compositeStars_holds`); one
star set gives one guarded partition (`functionOf_eq_of_sharing`, `guardSet_eq_of_sharing`,
`guardPartition_eq_of_guardSet`), as the law predicts. Choice: through `CompositeExecution`. -/
theorem splitComposites_holds : splitComposites := by
  refine ⟨inFragment_constTwo, inFragment_idTwo, inFragment_splitIdTwo, fun hMGU =>
    ⟨exists_composite_arrowTyping hMGU inFragment_constTwo inFragment_splitIdTwo,
      exists_composite_arrowTyping hMGU inFragment_idTwo inFragment_splitIdTwo⟩,
    fun b E => ⟨fun hE n hn => ?_, fun hE n hn => ?_⟩⟩
  · obtain ⟨hnf, hlen, hsh⟩ := constSplit_presents hE hn
    exact ⟨hlen, guardedPartition_eq_of_sharing hnf inFragment_constTwo hsh⟩
  · obtain ⟨hnf, hlen, hsh⟩ := idSplit_presents hE hn
    exact ⟨hlen, guardedPartition_eq_of_sharing hnf inFragment_splitIdTwo hsh⟩

/-- **The star count and `oneStar` are no congruence for composition, proved** (calibration; ledger
G1.comp, given S0.*, S1.wire and L.hMGU; the statement `splitCutSeparator`): the factors agree at
every test of the class (`multiplicityKernel_holds`, `orthogonalOneKernel_holds`), one star each;
every composite of the constant with the split identity presents one star, and every composite of
the identity with it two (`constSplit_presents`, `idSplit_presents`), and the classes are in
bijection with a presentation's stars (`classes_fin`). One class against two separates class
multiplicity (`IndexBijection.eq_of_fin`) and `⊥1` counting classes. Choice: through the class
carrier and `CompositeExecution`. -/
theorem splitCutSeparator_holds : splitCutSeparator := by
  refine ⟨inFragment_constTwo, inFragment_idTwo, inFragment_splitIdTwo, rfl, rfl, fun hMGU =>
    ⟨exists_composite_arrowTyping hMGU inFragment_constTwo inFragment_splitIdTwo,
      exists_composite_arrowTyping hMGU inFragment_idTwo inFragment_splitIdTwo⟩,
    fun Asel hA => ⟨fun X hX => ⟨(multiplicityKernel_holds _ _ Asel hA _ _ inFragment_constTwo
      inFragment_idTwo X hX).mpr rfl, ((orthogonalOneKernel_holds _ _ Asel hA _ _
      inFragment_constTwo inFragment_idTwo X hX).1).mpr rfl⟩,
    fun b b' E E' hE hE' X hX => ?_⟩⟩
  obtain ⟨n, hn⟩ := ((compositeStars_holds _ _ _ _ _ inFragment_constTwo
    inFragment_splitIdTwo).2 b E hE).1
  obtain ⟨n', hn'⟩ := ((compositeStars_holds _ _ _ _ _ inFragment_idTwo
    inFragment_splitIdTwo).2 b' E' hE').1
  obtain ⟨hnf, hlen, -⟩ := constSplit_presents hE hn
  obtain ⟨hnf', hlen', -⟩ := idSplit_presents hE' hn'
  obtain ⟨c₁⟩ := classes_fin hn hnf hA hX
  obtain ⟨c₂⟩ := classes_fin hn' hnf' hA hX
  have b₁ : IndexBijection (Classes Asel E X) (Fin 1) :=
    c₁.trans (finCastBijection hlen)
  have b₂ : IndexBijection (Classes Asel E' X) (Fin 2) :=
    c₂.trans (finCastBijection hlen')
  refine ⟨⟨b₁⟩, ⟨b₂⟩, fun ⟨f⟩ => ?_, fun h => ?_⟩
  · exact absurd (IndexBijection.eq_of_fin ((b₁.symm.trans f).trans b₂)) (by decide)
  · exact not_singleClass b₂ (h.mp (singleClass_iff b₁))

end SplitComposites

/-! ## 4. The entry kernels under cut -/

section EntryCut

/-- **Every arrow to `1` has one function** (a private helper; #566's calibration's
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

/-- **The presentations of the composites of `h` with `[(x, x)]`** (a private helper): in the
fragment, with `h`'s stars up to renaming; each output `x` of `h` unifies with the guard `x`, and
the principal unifier sends both to one variable (`compositeStars_holds`). -/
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

/-- **The presentations of the composites of `h` with `[(⋆, ⋆)]`** (a private helper): in the
fragment, with the stars of `[(inl ⋆, ⋆), (inr ⋆, ⋆)]`; each principal unifier sends `h`'s output
`x` to the guard `⋆`. -/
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

/-- The entries that two presentations with one star set expect agree (a private helper):
`expectedEntry_of_starEntry_eq`. -/
private theorem expected_iff_of_sharing {n t : Cases} (h : sharing n = sharing t)
    {c : Term signature} (hc : Term.Ground c) {e : Bool} {s : UnorderedAlphaStar signature} :
    (∃ p ∈ n, ExpectedEntry p c e s) ↔ ∃ p ∈ t, ExpectedEntry p c e s := by
  have key : ∀ {n t : Cases}, sharing n = sharing t →
      (∃ p ∈ n, ExpectedEntry p c e s) → ∃ p ∈ t, ExpectedEntry p c e s := by
    rintro n t h ⟨p, hp, hE⟩
    obtain ⟨p', hp', he⟩ := Eq.mp (congrFun h _) ⟨p, hp, rfl⟩
    exact ⟨p', hp', expectedEntry_of_starEntry_eq hc he hE⟩
  exact ⟨key h, key h.symm⟩

/-- A guard entry is not the empty star (a private helper): one ray against none. -/
private theorem guardEntry_ne_empty (g : Term signature) :
    guardEntry g ≠ UnorderedAlphaStar.empty := fun h => by
  obtain ⟨π, -, -⟩ := Quotient.exact h
  exact (π.forward ⟨0, Nat.one_pos⟩).elim0

/-- **The unmatched guard `[+i(inr y)]` is no entry of `[(inl ⋆, ⋆), (inr ⋆, ⋆)]` at
`[−i(inl ⋆)] ⊎ (ε ⊎ ∅)`** (a private helper): the matched entry is `[]`, and the unmatched guard
`inr ⋆` is closed, while `inr y` is not, so no renaming relates them. -/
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

/-- **The entry kernels are no congruence for composition, proved** (calibration; ledger G1.comp,
given S0.*, S1.wire and L.hMGU; the statement `entryCutSeparator`): `[(x, x)]` and `[(⋆, ⋆)]` have
one star and one function each (`functionOf_eq_one`), so they agree in entry support over the class
(`entriesKernel_holds`). After `h`, every composite with `[(x, x)]` presents `h`'s stars up to
renaming, and every composite with `[(⋆, ⋆)]` presents `[(inl ⋆, ⋆), (inr ⋆, ⋆)]`
(`forkId_presents`, `forkUnit_presents`); at `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)` the entries are #564's census's
(`entryCensus_holds`, through the presentations, `rayInjectiveExecutionEntries_presentationEquiv`),
and the unmatched guard `[+i(inr y)]` of the first is no entry of the second
(`not_expected_unitFork`). Choice: through the class carrier and `CompositeExecution`. -/
theorem entryCutSeparator_holds : entryCutSeparator := by
  have hfun : functionOf .one .one idOne = functionOf .one .one unitOne :=
    (functionOf_eq_one inFragment_idOne).trans (functionOf_eq_one inFragment_unitOne).symm
  refine ⟨inFragment_idOne, inFragment_unitOne, inFragment_forkTwoOne, hfun, .inl ⟨rfl, rfl, hfun⟩,
    .inl ⟨rfl, rfl⟩, ⟨inlTerm unitTerm, isValue_inl, rfl⟩, fun hMGU =>
    ⟨exists_composite_arrowTyping hMGU inFragment_forkTwoOne inFragment_idOne,
      exists_composite_arrowTyping hMGU inFragment_forkTwoOne inFragment_unitOne⟩,
    fun Asel hA hMGU => ⟨(entriesKernel_holds .one .one Asel hA hMGU _ _ inFragment_idOne
      inFragment_unitOne).mpr (.inl ⟨rfl, rfl, hfun⟩), fun b b' E E' hE hE' =>
      ⟨fun n hn => (forkId_presents hE hn).2, fun n' hn' => (forkUnit_presents hE' hn').2,
        fun hagree => ?_⟩⟩⟩
  obtain ⟨n, hn⟩ := ((compositeStars_holds _ _ _ _ _ inFragment_forkTwoOne
    inFragment_idOne).2 b E hE).1
  obtain ⟨n', hn'⟩ := ((compositeStars_holds _ _ _ _ _ inFragment_forkTwoOne
    inFragment_unitOne).2 b' E' hE').1
  obtain ⟨hnf, hsh⟩ := forkId_presents hE hn
  obtain ⟨hnf', hsh'⟩ := forkUnit_presents hE' hn'
  have h := hagree (guardEntry (inrTerm X))
  rw [entries_eq hn hMGU Asel, entries_eq hn' hMGU Asel,
    entryCensus_holds Fixtures.two .one n hnf (inlTerm unitTerm) isValue_inl true Asel hA hMGU,
    entryCensus_holds Fixtures.two .one n' hnf' (inlTerm unitTerm) isValue_inl true Asel hA hMGU,
    expected_iff_of_sharing hsh ground_inl, expected_iff_of_sharing hsh' ground_inl] at h
  obtain ⟨p, hp, hpe⟩ := h.mp ⟨(inrTerm X, X), List.mem_cons_of_mem _ List.mem_cons_self,
    .inr ⟨fun hu => not_unifiable_inl_inr_terms _ _ hu.symm, rfl⟩⟩
  exact not_expected_unitFork p hp hpe

end EntryCut

end ContextualCuts

end TranscendentalSyntax.MLL.CaseTyped
