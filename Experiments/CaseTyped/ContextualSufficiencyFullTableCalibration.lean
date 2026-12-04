import Experiments.CaseTyped.ContextualSufficiencyFullTable

/-!
# R_c⁺: positive B1.5 at the typed points and over the split tests or the typed points, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the separators of items 2 and 3 of
`CaseTyped.ContextualSufficiencyFull`, after the review of #570 (review 6184892318), item 1: "Prove
the variable-point census and separators and the full table as stated". Nothing imports it, no
statement of any module is changed here, each proof is `ContextualSufficiencyFull.X_holds` for its
statement `X`, and every other declaration is private. **Status: the three separators of items 2
and 3 are proved, as stated, and none was found false: `varPointEntriesSeparator`,
`varPointOneSeparator` and `splitOrVarPointSeparators`.**

**What it proves.**
- *At one star, the entries at the typed points need more than the function*
  (`varPointEntriesSeparator_holds`): at `1 → 1`, `[(x, x)]` and `[(x, ⋆)]` are arrows of the
  fragment with one function, every arrow to `1` having the constant function, and one guard; at
  the generic point `[−i(y)] ⊎ (∅ ⊎ ∅)`, `y : 1`, read off `varPointCensus_holds`, the first's entry
  is `[−o(xσ)]` for a principal unifier `σ` of its guard `x` and `y`, which sends `x` to a
  variable, and the second's `[−o(⋆)]`, which a closed output has as its only variant.
- *At the typed points, `⊥1` on sets of entries needs more than the guarded incidence*
  (`varPointOneSeparator_holds`): at `2 → 2`, `[(inl y, inl ⋆), (inr z, inl ⋆)]` and
  `[(inl y, inl y), (inr z, inl ⋆)]`, `y, z : 1`, are arrows of the fragment with the constant
  function `inl ⋆` and one guard set; at the generic point `[−i(x)] ⊎ (∅ ⊎ ∅)`, `x : 2`, every star
  matches, the first's entries are `{[−o(inl ⋆)]}` and the second's `[−o(inl σ(y))]`, `σ(y)` a
  variable, and `[−o(inl ⋆)]`, two.
- *Over the split tests or the typed points, `oneStar`, the star count and the guard set fail for
  `⊥1` and `⊥R`, and the guarded partition is not the kernel of class multiplicity*
  (`splitOrVarPointSeparators_holds`): at `[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)] ⊎ ∅)`, read off
  #570's `splitCensus_holds`, the one-star identity `[(x, x)]` of `2` has only its matched class,
  its output `x` meeting both consumers, and the one-star constant `[(x, inl ⋆)]` the lone consumer
  `inr ⋆` too: one class with entry `[]`, against two with entries `[]` and `[+o(inr ⋆)]`, so `⊥1`
  and `⊥R` (`splitRoots_iff`) hold for the first and fail for the second, in both readings. The
  split identity and the swap have two functions and agree in class multiplicity at every test of
  the class: two stars each at a typed point (`varPoint_starsBijection`), and at a split test
  closed outputs that cover `2` and one matching pattern, so their indices are in bijection.

**Source contract.** The statements are `CaseTyped.ContextualSufficiencyFull`'s; its source contract
is theirs. The facts used, besides the proofs module's: from #557
(`CaseTyped.ConstantSplitCensusProofs`): `genValues_two` and `not_singleEntry_of_two` (ll. 238 and
1125); from #564 (`CaseTyped.ContextualSufficiencyProofs`): `inFragment_of_caseConditions` (l. 520);
from #566 (`CaseTyped.ContextualSufficiencyKernels`): `eq_of_outputEntry_eq`, `exists_matched`,
`functionOf_of_matched` and `matched_of_functionOf` (ll. 253, 273, 512 and 528); from #570
(`CaseTyped.ContextualSufficiencyFullProofs`): `not_unifiable_of_disjointFamily`,
`exists_outputMeets`, `splitCensus_holds` and `splitMultiplicityAt_holds` (ll. 1227, 1268, 1632 and
1690); from the main library: `OrthogonalOneClasses.orthogonalOne`
(`TranscendentalSyntax.Orthogonality`, l. 280); from R_c⁺: `Fixtures.wellSorted_inl_inr` and
`Fixtures.disjoint_inl_inr` (`CaseTyped.CoPoints`, ll. 994 and 1002), `mem_genValues_iff` and
`eq_unitTerm_of_isValue_one` (`CaseTyped.PointBiorthogonals`, ll. 179 and 658), `inT_X`
(`CaseTyped.CopyLawExecutions`, l. 583), `inlTerm_ne_inrTerm` (`CaseTyped.Exactness`, l. 1237),
`valueFunction_arrowRel` (`CaseTyped.ArrowCategory`, l. 546), `ctorTerm_inj`,
`GenCtor.six_le_symbol` and `lt_arity_of_six_le` (`CaseTyped.Sorts`, ll. 240, 220 and 212); from
R00: `unifiable_X` and `Unifiable.symm` (`LocalisedStellar.Core`, ll. 514 and 510).

**What is not claimed.** Nothing beyond the arrows and the tests named. That a kernel is any stated
map: the kernel of class multiplicity over the class is strictly coarser than the guarded
partition, and no smaller interface is stated.

**Choices made here.**
- *The fixtures are the specification's*, at `1 → 1` and `2 → 2`; their conditions are checked by
  one lemma for the one-star presentations `[(x, t)]` and #566's calibration's lemma for
  `[(inl u₁, t₁), (inr u₂, t₂)]`.
- *A principal unifier with a variable sends every variable to a variable*
  (`var_of_principalUnifier_var`): the identity and the substitution of the term for the variable
  unify them, and factor through it.
- *An arrow each of whose cases sends its block's values to `v` is the constant `v`*
  (`functionOf_eq_const`), #566's calibration's `functionOf_const` for outputs that need not be
  closed.
- *The private helpers copy the calibrations' of #566* (`ground_unit`,
  `not_unifiable_inl_inr_terms`, `isValue_two_cases`, `exists_subst_eq_unit`, `unifiable_inl_unit`,
  `unifiable_inr_unit`, `guardSet_pair`, `functionOf_eq_one`, `caseConditions_inlInr`) *and of
  #570* (`ground_inr`, `isValue_inl`, `isValue_inr`, `getElem?_pair`, `caseConditions_closedPair`,
  `isSplit_discreteTwo`, `outputMeets_unique`, `splitIndex_closedOnto`), private there; calibration
  modules cannot be imported.

**Choice.** The three separators use `Classical.choice`, through the class carrier, the census and
#564's `inFragment_of_caseConditions`. The helpers are private, so not probed.

**Ledger** (plan §4). Scope: base. Calibration: `varPointEntriesSeparator`, `varPointOneSeparator`
and `splitOrVarPointSeparators` turn to proved, with their proofs `varPointEntriesSeparator_holds`,
`varPointOneSeparator_holds` and `splitOrVarPointSeparators_holds` (G1.eqc, given S0.* and L.hMGU).
The private helpers have no rows.

**Imports.** `CaseTyped.ContextualSufficiencyFullTable`, for the census at the typed points and
`⊥R`, and through it the statements and #557's, #561's, #564's, #566's and #570's lemmas. Nothing
imports this module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiencyFullTable

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyKernels
  ContextualSufficiencyFull

/-! ## Terms and values at `1` and `2` -/

section Terms

/-- `⋆` is closed (a private helper; #566's calibration's, private there). -/
private theorem ground_unit : Term.Ground (unitTerm : Term signature) :=
  ground_of_isValue (S := genSignature) (τ := .one) InTWith.unit

private theorem ground_inl : Term.Ground (inlTerm unitTerm : Term signature) :=
  ground_of_isValue (S := genSignature) (τ := Fixtures.two) (InTWith.inl InTWith.unit)

/-- `inl` and `inr` never unify (a private helper; #566's calibration's, private there). -/
private theorem not_unifiable_inl_inr_terms (u v : Term signature) :
    ¬ LocalisedStellar.Unifiable (inlTerm u) (inrTerm v) :=
  fun ⟨α, β, h⟩ => inlTerm_ne_inrTerm (u := Term.subst α u) (u' := Term.subst β v) h

/-- The values of `2` are `inl ⋆` and `inr ⋆` (a private helper; #566's calibration's, private
there). -/
private theorem isValue_two_cases {c : Term signature}
    (hc : IsValue genSignature Fixtures.two c) : c = inlTerm unitTerm ∨ c = inrTerm unitTerm := by
  have h := mem_genValues_iff.mpr hc
  rw [genValues_two] at h
  simpa using h

/-- A term of sort `1` has `⋆` as a closed instance (a private helper; #566's calibration's,
private there). -/
private theorem exists_subst_eq_unit {Γ : SortCtx genSignature} {u : Term signature}
    (hu : InT genSignature Γ .one u) : ∃ θ : Nat → Term signature, Term.subst θ u = unitTerm := by
  obtain ⟨θ, hθ⟩ := exists_closedSorted_gen Γ
  exact ⟨θ, eq_unitTerm_of_isValue_one (isValue_subst_of_closedSorted hθ hu)⟩

/-- `inl u`, `u` of sort `1`, matches `inl ⋆` (a private helper; #566's calibration's, private
there). -/
private theorem unifiable_inl_unit {Γ : SortCtx genSignature} {u : Term signature}
    (hu : InT genSignature Γ .one u) :
    LocalisedStellar.Unifiable (inlTerm u) (inlTerm unitTerm) := by
  obtain ⟨θ, hθ⟩ := exists_subst_eq_unit hu
  exact ⟨θ, Term.var, by rw [Term.subst_var]; exact congrArg inlTerm hθ⟩

/-- `inr u`, `u` of sort `1`, matches `inr ⋆` (a private helper; #566's calibration's, private
there). -/
private theorem unifiable_inr_unit {Γ : SortCtx genSignature} {u : Term signature}
    (hu : InT genSignature Γ .one u) :
    LocalisedStellar.Unifiable (inrTerm u) (inrTerm unitTerm) := by
  obtain ⟨θ, hθ⟩ := exists_subst_eq_unit hu
  exact ⟨θ, Term.var, by rw [Term.subst_var]; exact congrArg inrTerm hθ⟩

/-- **A principal unifier of a term and a variable sends every variable to a variable** (a private
helper): the identity on the term's side and the term on the variable's unify them, so they
factor through it, and only a variable is sent to a variable. -/
private theorem var_of_principalUnifier_var {t : Term signature} {y : Nat}
    {σ ρ : Nat → Term signature} (h : PrincipalUnifier t (.var y) σ ρ) (x : Nat) :
    ∃ v, σ x = .var v := by
  obtain ⟨μ, hμ, -⟩ := h.2 Term.var (fun _ => t) (Term.subst_var t)
  have hx := hμ x
  cases hσ : σ x with
  | var v => exact ⟨v, rfl⟩
  | app f args =>
      rw [hσ] at hx
      cases hx

/-- Every star matches a variable point (a private helper). -/
private theorem matchesAt_X {l : Cases} {k : Nat} (hk : k < l.length) : MatchesAt l X k :=
  ⟨l[k], List.getElem?_eq_getElem hk, (LocalisedStellar.unifiable_X _).symm⟩

end Terms

/-! ## The fixtures and their interfaces -/

section Fixtures

/-- **The one-star presentation `[(x, t)]`, `x : A`** (a private helper): one typed case, whose
output has no variable but `x`, and whose guard matches every value. -/
private theorem caseConditions_oneStar {A B : CaseSort genSignature.Base} {t : Term signature}
    (ht : InT genSignature (fun y => if y = 0 then some A else none) B t)
    (hdet : ∀ x, t.HasVar x → X.HasVar x) : CaseConditions A B [(X, t)] where
  nonempty := List.cons_ne_nil _ _
  typed := by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨_, inT_X (sortInhabited_gen A), ht⟩
  determinate := by
    intro p hp x hx
    rw [List.mem_singleton.mp hp] at hx ⊢
    exact hdet x hx
  disjoint := by
    intro k k' p p' hk hk' hne
    have h1 := (List.getElem?_eq_some_iff.mp hk).1
    have h2 := (List.getElem?_eq_some_iff.mp hk').1
    simp only [List.length_cons, List.length_nil] at h1 h2
    omega
  exhaustive := fun c _ => ⟨_, List.mem_cons_self, LocalisedStellar.unifiable_X c⟩

/-- **The presentations `[(inl u₁, t₁), (inr u₂, t₂)]` at `2 → B`** (a private helper; #566's
calibration's `caseConditions_inlInr`, private there): with `u₁` and `u₂` of sort `1`, typed and
determinate cases, they meet the fragment's conditions. -/
private theorem caseConditions_inlInr {B : CaseSort genSignature.Base}
    {u₁ u₂ t₁ t₂ : Term signature} {Γ₁ Γ₂ : SortCtx genSignature}
    (hu₁ : InT genSignature Γ₁ .one u₁) (ht₁ : InT genSignature Γ₁ B t₁)
    (hu₂ : InT genSignature Γ₂ .one u₂) (ht₂ : InT genSignature Γ₂ B t₂)
    (hd₁ : ∀ x, t₁.HasVar x → u₁.HasVar x) (hd₂ : ∀ x, t₂.HasVar x → u₂.HasVar x) :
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
    · exact ⟨_, List.mem_cons_self, unifiable_inl_unit hu₁⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, unifiable_inr_unit hu₂⟩

/-- `x` is a term of `1` under `x : 1`, and of `2` under `x : 2` (private helpers). -/
private theorem inT_X_one :
    InT genSignature (fun y => if y = 0 then some .one else none) .one X :=
  inT_X (sortInhabited_gen .one)

private theorem inT_X_two :
    InT genSignature (fun y => if y = 0 then some Fixtures.two else none) Fixtures.two X :=
  inT_X (sortInhabited_gen Fixtures.two)

private theorem inFragment_idOne : InFragment .one .one idOne :=
  inFragment_of_caseConditions (caseConditions_oneStar inT_X_one fun _ h => h)

private theorem inFragment_constOne : InFragment .one .one constOne :=
  inFragment_of_caseConditions (caseConditions_oneStar
    (InTWith.mono (fun _ _ h => h.elim) (InTWith.unit : IsValue genSignature .one unitTerm))
    fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_unit x))

private theorem inFragment_constGuardsTwo :
    InFragment Fixtures.two Fixtures.two constGuardsTwo :=
  inFragment_of_caseConditions (caseConditions_inlInr inT_X_one
    (InTWith.mono (fun _ _ h => h.elim) (InTWith.inl InTWith.unit :
      IsValue genSignature Fixtures.two (inlTerm unitTerm))) inT_X_one
    (InTWith.mono (fun _ _ h => h.elim) (InTWith.inl InTWith.unit :
      IsValue genSignature Fixtures.two (inlTerm unitTerm)))
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_inl x))
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_inl x)))

private theorem inFragment_sharedGuardsTwo :
    InFragment Fixtures.two Fixtures.two sharedGuardsTwo :=
  inFragment_of_caseConditions (caseConditions_inlInr inT_X_one (InTWith.inl inT_X_one) inT_X_one
    (InTWith.mono (fun _ _ h => h.elim) (InTWith.inl InTWith.unit :
      IsValue genSignature Fixtures.two (inlTerm unitTerm)))
    (fun _ ⟨_, hx⟩ => hx)
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_inl x)))

/-- **Every arrow to `1` has one function** (a private helper; #566's calibration's
`functionOf_eq_one`, private there). -/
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

/-- **An arrow each of whose cases sends the values of its block to `v` is the constant function
`v`** (a private helper; #566's calibration's `functionOf_const` for outputs that need not be
closed): its pairs are matched outputs (`matched_of_functionOf`), and every closed value is matched
(`exists_matched`, `functionOf_of_matched`). -/
private theorem functionOf_eq_const {A B : CaseSort genSignature.Base} {l : Cases}
    {v : Term signature} (hf : InFragment A B l)
    (hl : ∀ p ∈ l, ∀ σ : Nat → Term signature, IsValue genSignature A (Term.subst σ p.1) →
      Term.subst σ p.2 = v) :
    functionOf A B l = fun c y => IsValue genSignature A c ∧ y = v := by
  funext c y
  refine propext ⟨fun h => ⟨((valueFunction_arrowRel hf).1 c y h).1, ?_⟩, fun ⟨hc, hy⟩ => ?_⟩
  · obtain ⟨p, hp, σ, hσ, rfl⟩ := matched_of_functionOf h
    refine hl p hp σ ?_
    rw [hσ]
    exact ((valueFunction_arrowRel hf).1 c _ h).1
  · obtain ⟨p, hp, σ, hσ⟩ := exists_matched hf hc
    have h := functionOf_of_matched hf hc hp hσ
    rwa [hl p hp σ (by rw [hσ]; exact hc), ← hy] at h

/-- The guards up to renaming of a one-star and a two-star presentation (private helpers; #566's
calibration's `guardSet_pair`, private there). -/
private theorem guardSet_single (p : Term signature × Term signature) :
    guardSet [p] = fun s => s = guardEntry p.1 := by
  funext s
  exact propext (by simp [guardSet])

private theorem guardSet_pair (p q : Term signature × Term signature) :
    guardSet [p, q] = fun s => s = guardEntry p.1 ∨ s = guardEntry q.1 := by
  funext s
  exact propext (by simp [guardSet])

private theorem guardPartition_single (A : CaseSort genSignature.Base)
    (p : Term signature × Term signature) :
    guardPartition A [p] = fun β => β = blockOf A p.1 := by
  funext β
  exact propext (by simp [guardPartition])

end Fixtures

/-! ## The fixtures of item 3 at `2 → 2`, and the indices at a split test -/

section Table

private theorem ground_inr : Term.Ground (inrTerm unitTerm : Term signature) :=
  ground_of_isValue (S := genSignature) (τ := Fixtures.two) (InTWith.inr InTWith.unit)

private theorem isValue_inl : IsValue genSignature Fixtures.two (inlTerm unitTerm) :=
  InTWith.inl InTWith.unit

private theorem isValue_inr : IsValue genSignature Fixtures.two (inrTerm unitTerm) :=
  InTWith.inr InTWith.unit

/-- The element at `j` of a one-element and of a two-element list (private helpers; #570's
calibration's `getElem?_pair`, private there). -/
private theorem getElem?_single {α : Type} {a x : α} {j : Nat} (h : [a][j]? = some x) :
    j = 0 ∧ x = a := by
  match j, h with
  | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
  | _ + 1, h => simp at h

private theorem getElem?_pair {α : Type} {a b x : α} {j : Nat} (h : [a, b][j]? = some x) :
    (j = 0 ∧ x = a) ∨ (j = 1 ∧ x = b) := by
  match j, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  | _ + 2, h => simp at h

/-- **`[(inl ⋆, v), (inr ⋆, w)]` at `2 → 2`, `v` and `w` closed values** (a private helper; #570's
calibration's `caseConditions_closedPair`, private there). -/
private theorem caseConditions_closedPair {v w : Term signature}
    (hv : IsValue genSignature Fixtures.two v) (hw : IsValue genSignature Fixtures.two w) :
    CaseConditions Fixtures.two Fixtures.two [(inlTerm unitTerm, v), (inrTerm unitTerm, w)] :=
  caseConditions_inlInr (Γ₁ := fun _ => none) (Γ₂ := fun _ => none) InTWith.unit
    (InTWith.mono (fun _ _ h => h.elim) hv) InTWith.unit (InTWith.mono (fun _ _ h => h.elim) hw)
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue hv) x))
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue hw) x))

private theorem inFragment_idTwo : InFragment Fixtures.two Fixtures.two idTwo :=
  inFragment_of_caseConditions (caseConditions_oneStar inT_X_two fun _ h => h)

private theorem inFragment_constTwo : InFragment Fixtures.two Fixtures.two constTwo :=
  inFragment_of_caseConditions (caseConditions_oneStar
    (InTWith.mono (fun _ _ h => h.elim) isValue_inl)
    fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_inl x))

private theorem inFragment_splitIdTwo : InFragment Fixtures.two Fixtures.two splitIdTwo :=
  inFragment_of_caseConditions (caseConditions_closedPair isValue_inl isValue_inr)

private theorem inFragment_splitSwapTwo : InFragment Fixtures.two Fixtures.two splitSwapTwo :=
  inFragment_of_caseConditions (caseConditions_closedPair isValue_inr isValue_inl)

/-- **The discrete split of `2` is an exhaustive disjoint split** (a private helper; #570's
calibration's `isSplit_discreteTwo`, private there). -/
private theorem isSplit_discreteTwo : IsSplit Fixtures.two discreteTwo := by
  refine ⟨List.cons_ne_nil _ _, Fixtures.wellSorted_inl_inr, Fixtures.disjoint_inl_inr,
    fun v hv => ?_⟩
  rcases isValue_two_cases hv with rfl | rfl
  · exact ⟨_, List.mem_cons_self, Term.var, (fun _ _ h => by simp at h), Term.subst_var _⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Term.var,
      (fun _ _ h => by simp at h), Term.subst_var _⟩

/-- **Each closed output meets one consumer of a split** (a private helper; #570's calibration's
`outputMeets_unique`, private there). -/
private theorem outputMeets_unique {B : CaseSort genSignature.Base} {l : Cases}
    {G : GuardFamily genSignature} (hcl : ∀ p ∈ l, Term.Ground p.2) (hG : IsSplit B G)
    {j s s' : Nat} (h : OutputMeets l G j s) (h' : OutputMeets l G j s') : s = s' := by
  obtain ⟨p, g, hp, hs, α, β, e⟩ := h
  obtain ⟨p', g', hp', hs', α', β', e'⟩ := h'
  rw [hp] at hp'
  obtain rfl := Option.some.inj hp'
  have gp := hcl p (List.mem_of_getElem? hp)
  rw [Term.subst_of_ground gp] at e e'
  exact Classical.byContradiction fun hne =>
    not_unifiable_of_disjointFamily hG.2.2.1 hs hs' hne ⟨β, β', e.symm.trans e'⟩

/-- **At an arrow whose closed outputs cover `B`, the classes at a split test are the matched class
and one per unmatched star** (a private helper; #570's calibration's `splitIndex_closedOnto`,
private there). Choice: the consumer of each leg is chosen. -/
private theorem splitIndex_closedOnto {A B : CaseSort genSignature.Base} {l : Cases}
    {c : Term signature} {G : GuardFamily genSignature} (hf : InFragment A B l)
    (hcl : ∀ p ∈ l, Term.Ground p.2) (honto : ∀ w, IsValue genSignature B w → ∃ p ∈ l, p.2 = w)
    (hG : IsSplit B G) :
    Nonempty (IndexBijection (SplitIndex l c G)
      (Option {j : Nat // j < l.length ∧ ¬ MatchesAt l c j})) := by
  have hnolone : ∀ s : LoneIndex l G, False := by
    rintro ⟨s, hslt, hno⟩
    obtain ⟨g, hg⟩ : ∃ g, G[s]? = some g := ⟨G[s], List.getElem?_eq_getElem hslt⟩
    obtain ⟨θ, hθ⟩ := exists_closedSorted_gen g.1
    obtain ⟨p, hp, hpw⟩ :=
      honto _ (isValue_subst_of_closedSorted hθ (hG.2.1 g (List.mem_of_getElem? hg)))
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    exact hno k ⟨p, g, hk, hg, Term.var, θ, by rw [Term.subst_var, hpw]⟩
  have hlt : ∀ {j s : Nat}, OutputMeets l G j s → j < l.length :=
    fun ⟨_, _, hk, _, _⟩ => (List.getElem?_eq_some_iff.mp hk).1
  have hex : ∀ j, j < l.length → ∃ s, OutputMeets l G j s :=
    fun j hj => exists_outputMeets hf hG (List.getElem?_eq_getElem hj)
  let legF : IndexBijection (LegIndex l c G) {j : Nat // j < l.length ∧ ¬ MatchesAt l c j} :=
    { forward := fun q => ⟨q.1.1, hlt q.2.2, q.2.1⟩
      backward := fun j => ⟨(j.1, Classical.choose (hex j.1 j.2.1)), j.2.2,
        Classical.choose_spec (hex j.1 j.2.1)⟩
      leftInv := fun q => Subtype.ext (Prod.ext rfl
        (outputMeets_unique hcl hG (Classical.choose_spec (hex q.1.1 (hlt q.2.2))) q.2.2))
      rightInv := fun _ => rfl }
  let fwd : SplitIndex l c G → Option {j : Nat // j < l.length ∧ ¬ MatchesAt l c j}
    | none => none
    | some (.inl q) => some (legF.forward q)
    | some (.inr s) => (hnolone s).elim
  let bwd : Option {j : Nat // j < l.length ∧ ¬ MatchesAt l c j} → SplitIndex l c G
    | none => none
    | some j => some (.inl (legF.backward j))
  refine ⟨⟨fwd, bwd, ?_, ?_⟩⟩
  · rintro (_ | (q | s))
    · rfl
    · exact congrArg (some ∘ Sum.inl) (legF.leftInv q)
    · exact (hnolone s).elim
  · rintro (_ | j)
    · rfl
    · exact congrArg some (legF.rightInv j)

end Table

end ContextualSufficiencyFullTable

namespace ContextualSufficiencyFull

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyKernels
  ContextualSufficiencyFullTable

/-- **At one star, the entries at the typed points need more than the function, proved**
(calibration; ledger G1.eqc, given S0.* and L.hMGU; the statement `varPointEntriesSeparator`): both
presentations are arrows of the fragment (`inFragment_of_caseConditions`), with the one function of
every arrow to `1`, one guard and one block. At `[−i(y)] ⊎ (∅ ⊎ ∅)`, `y : 1`, by
`varPointCensus_holds`, the class of `[(x, x)]` has the entry `[−o(xσ)]` for a principal unifier
`σ` of `x` and `y`, which sends `x` to a variable (`var_of_principalUnifier_var`); the one class of
`[(x, ⋆)]` has the entry `[−o(⋆)]`, and a closed output is its own only variant
(`eq_of_outputEntry_eq`). Choice: through the class carrier. -/
theorem varPointEntriesSeparator_holds : varPointEntriesSeparator := by
  have hfun : functionOf .one .one idOne = functionOf .one .one constOne := by
    rw [functionOf_eq_one inFragment_idOne, functionOf_eq_one inFragment_constOne]
  have hgs : guardSet idOne = guardSet constOne := by
    rw [guardSet_single, guardSet_single]
  have hgp : guardPartition .one idOne = guardPartition .one constOne := by
    rw [guardPartition_single, guardPartition_single]
  have hTest : VarPointTestClass .one (inputTest X false) := ⟨_, X, false, inT_X_one, rfl⟩
  refine ⟨inFragment_idOne, inFragment_constOne, Prod.ext hfun hgs, Prod.ext hfun hgp, hTest,
    fun Asel hA hMGU => ?_⟩
  have hnot : ¬ AgreeEntries hMGU Asel (caseStars idOne) (caseStars constOne)
      (inputTest X false) := by
    obtain ⟨-, clsI, -, -, hspecI⟩ :=
      (varPointCensus_holds .one .one idOne inFragment_idOne _ X inT_X_one false).2 Asel hA
    obtain ⟨-, clsC, hsurjC, -, hspecC⟩ :=
      (varPointCensus_holds .one .one constOne inFragment_constOne _ X inT_X_one false).2 Asel hA
    obtain ⟨σ, ρ, hP, hE⟩ := (((hspecI ⟨0, by decide⟩ _ rfl).1
      (matchesAt_X (by decide))).2 hMGU).2 rfl
    obtain ⟨v, hv⟩ := var_of_principalUnifier_var hP 0
    intro hAgree
    obtain ⟨d, hd⟩ := (hAgree _).mp ⟨clsI ⟨0, by decide⟩, hE⟩
    obtain ⟨k, rfl⟩ := hsurjC d
    have hk : k = ⟨0, by decide⟩ := Fin.ext (by
      have h := k.isLt
      change (k : Nat) < 1 at h
      show (k : Nat) = 0
      omega)
    subst hk
    obtain ⟨σ', ρ', -, hE'⟩ := (((hspecC ⟨0, by decide⟩ _ rfl).1
      (matchesAt_X (by decide))).2 hMGU).2 rfl
    rw [hE', Term.subst_of_ground ground_unit] at hd
    have h := eq_of_outputEntry_eq ground_unit hd
    change unitTerm = σ 0 at h
    rw [hv] at h
    cases h
  exact ⟨hnot, fun hCtr => hnot (hCtr _ _ inFragment_idOne inFragment_constOne
      (Prod.ext hfun hgs) _ hTest),
    fun hCtr => hnot (hCtr _ _ inFragment_idOne inFragment_constOne (Prod.ext hfun hgp) _ hTest)⟩

/-- **At the typed points, `⊥1` on sets of entries needs more than the guarded incidence, proved**
(calibration; ledger G1.eqc, given S0.* and L.hMGU; the statement `varPointOneSeparator`): both
presentations are arrows of the fragment (`inFragment_of_caseConditions`) with the constant function
`inl ⋆`, each case sending the values of its block there, and the guards `inl y` and `inr z`. At
`[−i(x)] ⊎ (∅ ⊎ ∅)`, `x : 2`, every star matches the variable point, and by `varPointCensus_holds`
each class's entry is its star's output instantiated by a principal unifier: `[−o(inl ⋆)]` for both
stars of the first, so one entry; `[−o(inl σ(y))]`, `σ(y)` a variable
(`var_of_principalUnifier_var`), and `[−o(inl ⋆)]` for the second, two entries
(`not_singleEntry_of_two`). Choice: through the class carrier. -/
theorem varPointOneSeparator_holds : varPointOneSeparator := by
  have hfun : functionOf Fixtures.two Fixtures.two constGuardsTwo =
      functionOf Fixtures.two Fixtures.two sharedGuardsTwo := by
    have hC : ∀ p ∈ constGuardsTwo, ∀ σ : Nat → Term signature,
        IsValue genSignature Fixtures.two (Term.subst σ p.1) →
          Term.subst σ p.2 = inlTerm unitTerm := by
      intro p hp σ _
      simp only [constGuardsTwo, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl <;> exact Term.subst_of_ground ground_inl σ
    have hS : ∀ p ∈ sharedGuardsTwo, ∀ σ : Nat → Term signature,
        IsValue genSignature Fixtures.two (Term.subst σ p.1) →
          Term.subst σ p.2 = inlTerm unitTerm := by
      intro p hp σ hv
      simp only [sharedGuardsTwo, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · rcases isValue_two_cases hv with h | h
        · exact h
        · exact absurd h inlTerm_ne_inrTerm
      · exact Term.subst_of_ground ground_inl σ
    rw [functionOf_eq_const inFragment_constGuardsTwo hC,
      functionOf_eq_const inFragment_sharedGuardsTwo hS]
  have hgs : guardSet constGuardsTwo = guardSet sharedGuardsTwo := by
    rw [guardSet_pair, guardSet_pair]
  have hTest : VarPointTestClass Fixtures.two (inputTest X false) :=
    ⟨_, X, false, inT_X_two, rfl⟩
  refine ⟨inFragment_constGuardsTwo, inFragment_sharedGuardsTwo, Prod.ext hfun hgs, hTest,
    fun Asel hA hMGU => ?_⟩
  -- the first: one entry, `[−o(inl ⋆)]`
  have hOne : OrthogonalOne hMGU Asel (caseStars constGuardsTwo) (inputTest X false) := by
    obtain ⟨-, cls, hsurj, -, hspec⟩ := (varPointCensus_holds Fixtures.two Fixtures.two
      constGuardsTwo inFragment_constGuardsTwo _ X inT_X_two false).2 Asel hA
    have hentry : ∀ k : Fin constGuardsTwo.length,
        rayInjectiveExecution hMGU (cls k) = outputEntry (inlTerm unitTerm) := by
      intro k
      obtain ⟨σ, -, -, hE⟩ := (((hspec k _ (List.getElem?_eq_getElem k.isLt)).1
        (matchesAt_X k.isLt)).2 hMGU).2 rfl
      have h2 : (constGuardsTwo[(k : Nat)]).2 = inlTerm unitTerm := by
        rcases k with ⟨_ | _ | k, hk⟩
        · rfl
        · rfl
        · exact absurd hk (by change ¬ (k + 1 + 1 < 2); omega)
      rw [hE, h2, Term.subst_of_ground ground_inl]
    refine ⟨outputEntry (inlTerm unitTerm), fun s => ⟨?_, ?_⟩⟩
    · rintro ⟨d, rfl⟩
      obtain ⟨k, rfl⟩ := hsurj d
      exact hentry k
    · rintro rfl
      exact ⟨cls ⟨0, by decide⟩, hentry _⟩
  -- the second: two entries
  have hNot : ¬ OrthogonalOne hMGU Asel (caseStars sharedGuardsTwo) (inputTest X false) := by
    obtain ⟨-, cls, -, -, hspec⟩ := (varPointCensus_holds Fixtures.two Fixtures.two
      sharedGuardsTwo inFragment_sharedGuardsTwo _ X inT_X_two false).2 Asel hA
    obtain ⟨σ₀, ρ₀, hP₀, hE₀⟩ := (((hspec ⟨0, by decide⟩ _ rfl).1
      (matchesAt_X (by decide))).2 hMGU).2 rfl
    obtain ⟨σ₁, -, -, hE₁⟩ := (((hspec ⟨1, by decide⟩ _ rfl).1
      (matchesAt_X (by decide))).2 hMGU).2 rfl
    obtain ⟨v, hv⟩ := var_of_principalUnifier_var hP₀ 0
    refine not_singleEntry_of_two ⟨_, hE₀⟩ ⟨_, hE₁⟩ fun h => ?_
    change outputEntry (inlTerm (σ₀ 0)) = outputEntry (Term.subst σ₁ (inlTerm unitTerm)) at h
    rw [Term.subst_of_ground ground_inl, hv] at h
    have h' :=
      (ctorTerm_inj (GenCtor.six_le_symbol .inl) (eq_of_outputEntry_eq ground_inl h.symm)).2
    cases h'
  exact ⟨hOne, hNot, fun hCtr => hNot ((hCtr _ _ inFragment_constGuardsTwo
    inFragment_sharedGuardsTwo (Prod.ext hfun hgs) _ hTest).mp hOne)⟩

/-- **Over the split tests or the typed points, `oneStar`, the star count and the guard set do not
meet the contract for `⊥1` or `⊥R`, and the guarded partition is not the kernel of class
multiplicity, proved** (calibration; ledger G1.eqc, given S0.* and L.hMGU; the statement
`splitOrVarPointSeparators`): the one-star identity and constant are arrows of the fragment
(`inFragment_of_caseConditions`), with one guard. At
`[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)] ⊎ ∅)`, by `splitCensus_holds`, the identity's index has
only its matched class, its one star being matched and its output `x` meeting both consumers; the
constant's has the lone consumer `inr ⋆` too, which its output `inl ⋆` does not meet. So the
identity has one class, with entry `[]`, `⊥1` and `⊥R` holding in both readings (`splitRoots_iff`),
and the constant two, with the entries `[]` and `[+o(inr ⋆)]`, `⊥1` and `⊥R` failing in both. The
split identity and the swap have two functions (`functionOf_of_matched`, `valueFunction_arrowRel`)
and agree in class multiplicity at every test of the class: at a typed point both have two stars
(`varPoint_starsBijection`); at a split test, closed outputs that cover `2` and one matching
pattern, so their indices are in bijection (`splitIndex_closedOnto`, `splitMultiplicityAt_holds`).
Choice: through the class carrier. -/
theorem splitOrVarPointSeparators_holds : splitOrVarPointSeparators := by
  have hgs : guardSet idTwo = guardSet constTwo := by
    rw [guardSet_single, guardSet_single]
  have hT : SplitOrVarPointTestClass Fixtures.two Fixtures.two
      (splitTest (inlTerm unitTerm) discreteTwo) :=
    .inl ⟨_, _, isValue_inl, isSplit_discreteTwo, rfl⟩
  -- the identity's index: its matched class only
  have hId : ∀ i : SplitIndex idTwo (inlTerm unitTerm) discreteTwo, i = none := by
    rintro (_ | (⟨⟨j, s⟩, hnm, p, g, hp, -, -⟩ | ⟨s, hs, hno⟩))
    · rfl
    · obtain ⟨rfl, rfl⟩ := getElem?_single hp
      exact absurd ⟨_, rfl, LocalisedStellar.unifiable_X _⟩ hnm
    · obtain ⟨g, hg⟩ : ∃ g, discreteTwo[s]? = some g := ⟨_, List.getElem?_eq_getElem hs⟩
      exact absurd ⟨_, g, rfl, hg, LocalisedStellar.unifiable_X _⟩ (hno 0)
  -- the constant's lone consumer `inr ⋆`
  have hlone : (1 : Nat) < discreteTwo.length ∧ ∀ k, ¬ OutputMeets constTwo discreteTwo k 1 := by
    refine ⟨by decide, fun k ⟨p, g, hp, hg, hu⟩ => ?_⟩
    obtain ⟨rfl, rfl⟩ := getElem?_single hp
    rcases getElem?_pair hg with ⟨h1, -⟩ | ⟨-, rfl⟩
    · exact absurd h1 (by decide)
    · exact not_unifiable_inl_inr_terms _ _ hu
  refine ⟨inFragment_idTwo, inFragment_constTwo, hgs, fun Asel hA hMGU => ?_, ?_, ?_⟩
  · obtain ⟨-, hcI⟩ := splitCensus_holds _ _ _ inFragment_idTwo _ _ isValue_inl
      isSplit_discreteTwo
    obtain ⟨-, clsI, hsI, -, -, -, -⟩ := hcI Asel hA
    obtain ⟨⟨k₀, s₀, hpair, -⟩, hcC⟩ := splitCensus_holds _ _ _ inFragment_constTwo _ _
      isValue_inl isSplit_discreteTwo
    obtain ⟨-, clsC, -, hiC, hforkC, -, hloneC⟩ := hcC Asel hA
    let iL : SplitIndex constTwo (inlTerm unitTerm) discreteTwo := some (.inr ⟨1, hlone⟩)
    -- `⊥1` counting classes: one class for the identity, two for the constant
    have hOneI : OrthogonalOneClasses Asel (caseStars idTwo)
        (splitTest (inlTerm unitTerm) discreteTwo) :=
      ⟨clsI none, fun d => let ⟨i, hi⟩ := hsI d; hi.trans (congrArg clsI (hId i))⟩
    have hOneC : ¬ OrthogonalOneClasses Asel (caseStars constTwo)
        (splitTest (inlTerm unitTerm) discreteTwo) :=
      fun ⟨d, hd⟩ => nomatch hiC _ _ ((hd (clsC none)).trans (hd (clsC iL)).symm)
    -- `⊥1` on sets of entries: `[]` and `[+o(inr ⋆)]` for the constant
    have hEntC : ¬ OrthogonalOne hMGU Asel (caseStars constTwo)
        (splitTest (inlTerm unitTerm) discreteTwo) := by
      obtain ⟨h, -, hE⟩ := (hloneC ⟨1, hlone⟩).2 hMGU
      refine not_singleEntry_of_two ⟨clsC none, (hforkC k₀ s₀ hpair).2 hMGU⟩ ⟨clsC iL, hE⟩
        fun he => ?_
      have hs := congrArg UnorderedAlphaStar.size he
      change 0 = 1 at hs
      exact Nat.zero_ne_one hs
    -- `⊥R`, in both readings
    have RI := splitRoots_iff inFragment_idTwo isValue_inl isSplit_discreteTwo hA hMGU
    have RC := splitRoots_iff inFragment_constTwo isValue_inl isSplit_discreteTwo hA hMGU
    have hnotC : ¬ ∀ i : SplitIndex constTwo (inlTerm unitTerm) discreteTwo, i = none :=
      fun h => nomatch h iL
    have hnC : ∀ {ι : Type} (I : Cases → ι), I idTwo = I constTwo →
        ∀ Agree : RawConstellation signature → RawConstellation signature →
          RawConstellation signature → Prop,
        ¬ Agree (caseStars idTwo) (caseStars constTwo) (splitTest (inlTerm unitTerm) discreteTwo) →
        ¬ FragmentContract Fixtures.two Fixtures.two I
          (SplitOrVarPointTestClass Fixtures.two Fixtures.two) Agree :=
      fun I hI _ hn hC => hn (hC _ _ inFragment_idTwo inFragment_constTwo hI _ hT)
    have hnOC : ¬ AgreeOneClasses Asel (caseStars idTwo) (caseStars constTwo)
        (splitTest (inlTerm unitTerm) discreteTwo) := fun h => hOneC (h.mp hOneI)
    exact ⟨hnC oneStar rfl _ hnOC,
      hnC oneStar rfl _ fun h => hEntC (h.mp (OrthogonalOneClasses.orthogonalOne hMGU Asel hOneI)),
      hnC oneStar rfl _ fun h => hnotC (RC.1.mp (h.mp (RI.1.mpr hId))),
      hnC oneStar rfl _ fun h => hnotC (RC.2.mp (h.mp (RI.2.mpr hId))),
      hnC starCount rfl _ hnOC, hnC guardSet hgs _ hnOC⟩
  · intro h
    have h1 := functionOf_of_matched inFragment_splitIdTwo isValue_inl List.mem_cons_self
      (σ := Term.var) (Term.subst_var (inlTerm unitTerm))
    have h2 := functionOf_of_matched inFragment_splitSwapTwo isValue_inl List.mem_cons_self
      (σ := Term.var) (Term.subst_var (inlTerm unitTerm))
    rw [Term.subst_var] at h1 h2
    rw [h] at h1
    exact inlTerm_ne_inrTerm ((valueFunction_arrowRel inFragment_splitSwapTwo).2.2 _ _ _ h1 h2)
  · intro Asel hA X hX
    rcases hX with ⟨c, G, hc, hG, rfl⟩ | ⟨Δ, p, e, hp, rfl⟩
    · have hcl : ∀ {t t' : Term signature}, Term.Ground t → Term.Ground t' →
          ∀ q ∈ [(inlTerm unitTerm, t), (inrTerm unitTerm, t')], Term.Ground q.2 := by
        intro t t' gt gt' q hq
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact gt
        · exact gt'
      have hontoId : ∀ w, IsValue genSignature Fixtures.two w → ∃ q ∈ splitIdTwo, q.2 = w := by
        intro w hw
        rcases isValue_two_cases hw with rfl | rfl
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      have hontoSwap : ∀ w, IsValue genSignature Fixtures.two w →
          ∃ q ∈ splitSwapTwo, q.2 = w := by
        intro w hw
        rcases isValue_two_cases hw with rfl | rfl
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        · exact ⟨_, List.mem_cons_self, rfl⟩
      refine (splitMultiplicityAt_holds _ _ Asel hA _ _ inFragment_splitIdTwo
        inFragment_splitSwapTwo c G hc hG).mpr ?_
      obtain ⟨f⟩ := splitIndex_closedOnto (c := c) inFragment_splitIdTwo
        (hcl ground_inl ground_inr) hontoId hG
      obtain ⟨f'⟩ := splitIndex_closedOnto (c := c) inFragment_splitSwapTwo
        (hcl ground_inr ground_inl) hontoSwap hG
      have hm : ∀ j, MatchesAt splitIdTwo c j ↔ MatchesAt splitSwapTwo c j := by
        intro j
        constructor
        · rintro ⟨q, hq, hu⟩
          rcases getElem?_pair hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨_, rfl, hu⟩
          · exact ⟨_, rfl, hu⟩
        · rintro ⟨q, hq, hu⟩
          rcases getElem?_pair hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨_, rfl, hu⟩
          · exact ⟨_, rfl, hu⟩
      let g : IndexBijection
          (Option {j : Nat // j < splitIdTwo.length ∧ ¬ MatchesAt splitIdTwo c j})
          (Option {j : Nat // j < splitSwapTwo.length ∧ ¬ MatchesAt splitSwapTwo c j}) :=
        { forward := Option.map fun j => ⟨j.1, j.2.1, fun h => j.2.2 ((hm j.1).mpr h)⟩
          backward := Option.map fun j => ⟨j.1, j.2.1, fun h => j.2.2 ((hm j.1).mp h)⟩
          leftInv := by rintro (_ | j) <;> rfl
          rightInv := by rintro (_ | j) <;> rfl }
      exact ⟨(f.trans g).trans f'.symm⟩
    · obtain ⟨f⟩ := varPoint_starsBijection inFragment_splitIdTwo hp hA e
      obtain ⟨f'⟩ := varPoint_starsBijection inFragment_splitSwapTwo hp hA e
      exact ⟨f.symm.trans f'⟩

end ContextualSufficiencyFull

end TranscendentalSyntax.MLL.CaseTyped
