import Experiments.CaseTyped.ContextualSufficiencyKernels

/-!
# R_c⁺: positive B1.5, the separators of the stated interfaces, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the three separators that
`CaseTyped.ContextualSufficiency` states and #564 left targets, after the review of #557 (review
6177802951), item 5: two arrows of the fragment with one interface that an observation tells apart
against a test of the class. Nothing imports it. Each proof has the name that the statement's
docstring gives, in the namespace `ContextualSufficiency`; every other declaration is private, in
the namespace `ContextualSufficiencyKernels`. **Status: `functionSeparator`, `sharingSeparator` and
`guardSeparator` are proved, as stated, and none was found false.**

**What it proves.**
- *`functionSeparator`, the function against class multiplicity, `⊥1` and `⊥R`*: at `2 → B`, for
  every closed value `v` of `B`, #557's constant `[(x, v)]` and its split
  `[(inl ⋆, v), (inr ⋆, v)]` are arrows of the fragment (`inFragment_of_caseConditions`), with one
  function, every output being `v`; one star against two, so at `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)` they differ
  in class multiplicity (`multiplicityKernel_holds`), in `⊥1` in both readings
  (`orthogonalOneKernel_holds`) and in `⊥R` in both readings (`rootsKernel_holds`).
- *`sharingSeparator`, entries over the class against six stated maps*: at `2 → 1`, with `x : 1`,
  `[(inl x, x), (inr x, ⋆)]` and `[(inl x, ⋆), (inr x, ⋆)]` have one function (every arrow to `1`
  has), one guard set, so one guarded incidence and one guarded partition, two stars each, and
  different stars up to renaming, no renaming sending the variable `x` to `⋆`; so they are not
  related by `entriesKernel`'s relation, and some test of the class tells their entries apart
  (`entriesKernel_holds`).
- *`guardSeparator`, entries at `ε` against the guarded partition*: at `2 → 1`,
  `[(inl x, ⋆), (inr x, ⋆)]` and #557's split `[(inl ⋆, ⋆), (inr ⋆, ⋆)]` have one function and the
  blocks `{inl ⋆}` and `{inr ⋆}`, so one guarded partition, two stars each, and different guard
  sets, no renaming sending `inl x` to `inl ⋆`; so some `ε` test tells their entries apart
  (`epsilonEntriesKernel_holds`).

**Source contract.** The statements are `CaseTyped.ContextualSufficiency`'s (#564), from the review
of #557 (review 6177802951), item 5: "Prove a contextual sufficiency theorem or find a separator";
#58's B1.5: "Claim "minimum" only relative to a specified set of forgetting maps and matching
negative tests". The facts used: from this branch's `CaseTyped.ContextualSufficiencyKernels`, the
kernels and `functionOf_of_matched`, `matched_of_functionOf`, `exists_matched`, `starEntry_eq_iff`
and `guardEntry_eq_iff`; from #564 (`CaseTyped.ContextualSufficiencyProofs`):
`inFragment_of_caseConditions` and `multiplicityKernel_holds` (ll. 520 and 1778); from #557
(`CaseTyped.ConstantSplitCensusProofs`): `genValues_two` (l. 238). From R_c⁺: `inlTerm_inj` and
`inlTerm_ne_inrTerm` (`CaseTyped.Exactness`, ll. 1231 and 1237), `mem_genValues_iff` and
`eq_unitTerm_of_isValue_one` (`CaseTyped.PointBiorthogonals`, ll. 179 and 658),
`exists_closedSorted_gen` (`CaseTyped.NegativeGuardProofs`, l. 254), `isValue_subst_of_closedSorted`
and `ground_of_isValue` (`CaseTyped.Grounding`, ll. 1284 and 561), `valueFunction_arrowRel`
(`CaseTyped.ArrowCategory`, l. 546), `inT_X` (`CaseTyped.CopyLawExecutions`, l. 583),
`InTWith.mono`, `lt_arity_of_six_le` and `sortInhabited_gen` (`CaseTyped.Sorts`, ll. 463, 212 and
961). From R00: `unifiable_X` (`LocalisedStellar.Core`, l. 514). From the main library:
`Term.subst_of_ground` and `Term.ground_iff_forall_not_hasVar`
(`TranscendentalSyntax.TermVariables`, ll. 127 and 110).

**What is not claimed.** Anything beyond the fixtures, their sorts and the observations named; no
separator for compositionality here (`CaseTyped.ContextualCuts` has the separators under cut). No
closure of B1.5 or of C3, nothing about HoTT, dependent types or identity types, nothing at N.

**Choices made here.**
- *The tests used* are `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)` for the function's separator, where `⊥R` can hold,
  and, for the entries, the whole class or its `ε` part, through the kernels; each kernel's
  converse finds the separating test.
- *The fixtures are presented as #564 states them*; their conditions are checked by one lemma for
  the presentations `[(inl u₁, t₁), (inr u₂, t₂)]` with `u₁` and `u₂` of sort `1`.

**Choice.** As the axiom probe reports, the three proofs use `Classical.choice`, through the
kernels and the class carrier, and through #564's `inFragment_of_caseConditions`, which reaches it
by `memberIffExhaustive_holds`. The helpers are private, so not probed.

**Ledger** (plan §4). Scope: base. Calibration: `functionSeparator`, `sharingSeparator` and
`guardSeparator` turn to proved, with their proofs `functionSeparator_holds`,
`sharingSeparator_holds` and `guardSeparator_holds` (G1.eqc, given S0.* and L.hMGU). The private
helpers have no rows.

**Imports.** `CaseTyped.ContextualSufficiencyKernels`, for the kernels; through it #564's proofs,
the specification and the regime's definitions.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiencyKernels

open ContextualSufficiency ConstantSplitCensus BoundaryTestCensus

/-! ## Terms and values at `1` and `2` -/

/-- `⋆` is closed (a private helper). -/
private theorem ground_unit : Term.Ground (unitTerm : Term signature) :=
  ground_of_isValue (S := genSignature) (τ := .one) InTWith.unit

/-- `inl` and `inr` never unify (a private helper; #564's calibration's `not_unifiable_inl_inr'`,
private there). -/
private theorem not_unifiable_inl_inr_terms (u v : Term signature) :
    ¬ LocalisedStellar.Unifiable (inlTerm u) (inrTerm v) :=
  fun ⟨α, β, h⟩ => inlTerm_ne_inrTerm (u := Term.subst α u) (u' := Term.subst β v) h

/-- The values of `2` are `inl ⋆` and `inr ⋆` (a private helper; `mem_genValues_iff`,
`genValues_two`). -/
private theorem isValue_two_cases {c : Term signature}
    (hc : IsValue genSignature Fixtures.two c) : c = inlTerm unitTerm ∨ c = inrTerm unitTerm := by
  have h := mem_genValues_iff.mpr hc
  rw [genValues_two] at h
  simpa using h

/-- A term of sort `1` has `⋆` as a closed instance (a private helper). -/
private theorem exists_subst_eq_unit {Γ : SortCtx genSignature} {u : Term signature}
    (hu : InT genSignature Γ .one u) : ∃ θ : Nat → Term signature, Term.subst θ u = unitTerm := by
  obtain ⟨θ, hθ⟩ := exists_closedSorted_gen Γ
  exact ⟨θ, eq_unitTerm_of_isValue_one (isValue_subst_of_closedSorted hθ hu)⟩

/-- `inl u`, `u` of sort `1`, matches `inl ⋆` (a private helper). -/
private theorem unifiable_inl_unit {Γ : SortCtx genSignature} {u : Term signature}
    (hu : InT genSignature Γ .one u) :
    LocalisedStellar.Unifiable (inlTerm u) (inlTerm unitTerm) := by
  obtain ⟨θ, hθ⟩ := exists_subst_eq_unit hu
  exact ⟨θ, Term.var, by rw [Term.subst_var]; exact congrArg inlTerm hθ⟩

/-- `inr u`, `u` of sort `1`, matches `inr ⋆` (a private helper). -/
private theorem unifiable_inr_unit {Γ : SortCtx genSignature} {u : Term signature}
    (hu : InT genSignature Γ .one u) :
    LocalisedStellar.Unifiable (inrTerm u) (inrTerm unitTerm) := by
  obtain ⟨θ, hθ⟩ := exists_subst_eq_unit hu
  exact ⟨θ, Term.var, by rw [Term.subst_var]; exact congrArg inrTerm hθ⟩

/-- The block of `inl u`, `u` of sort `1`, at `2` is `{inl ⋆}` (a private helper). -/
private theorem blockOf_inl {Γ : SortCtx genSignature} {u : Term signature}
    (hu : InT genSignature Γ .one u) :
    blockOf Fixtures.two (inlTerm u) = fun c => c = inlTerm unitTerm := by
  funext c
  refine propext ⟨fun ⟨hc, hm⟩ => ?_, fun h => ?_⟩
  · rcases isValue_two_cases hc with rfl | rfl
    · rfl
    · exact absurd hm (not_unifiable_inl_inr_terms _ _)
  · subst h
    exact ⟨InTWith.inl InTWith.unit, unifiable_inl_unit hu⟩

/-- The block of `inr u`, `u` of sort `1`, at `2` is `{inr ⋆}` (a private helper). -/
private theorem blockOf_inr {Γ : SortCtx genSignature} {u : Term signature}
    (hu : InT genSignature Γ .one u) :
    blockOf Fixtures.two (inrTerm u) = fun c => c = inrTerm unitTerm := by
  funext c
  refine propext ⟨fun ⟨hc, hm⟩ => ?_, fun h => ?_⟩
  · rcases isValue_two_cases hc with rfl | rfl
    · exact absurd hm.symm (not_unifiable_inl_inr_terms _ _)
    · rfl
  · subst h
    exact ⟨InTWith.inr InTWith.unit, unifiable_inr_unit hu⟩

/-- The variable `x` is no renaming of `⋆` (a private helper). -/
private theorem rename_X_ne_unit (ρ : Nat → Nat) : Term.rename ρ X ≠ unitTerm := fun h => by
  cases h

/-- `x` is a term of `1` under `x : 1` (a private helper): `inT_X` (`CaseTyped.CopyLawExecutions`)
at `1`. -/
private theorem inT_X_one :
    InT genSignature (fun y => if y = 0 then some .one else none) .one X :=
  inT_X (sortInhabited_gen .one)

/-! ## The interfaces of two-star presentations -/

/-- The stated maps on a presentation of two stars (a private helper). -/
private theorem guardSet_pair (p q : Term signature × Term signature) :
    guardSet [p, q] = fun s => s = guardEntry p.1 ∨ s = guardEntry q.1 := by
  funext s
  exact propext (by simp [guardSet])

private theorem sharing_pair (p q : Term signature × Term signature) :
    sharing [p, q] = fun s => s = starEntry p ∨ s = starEntry q := by
  funext s
  exact propext (by simp [sharing])

private theorem guardPartition_pair (A : CaseSort genSignature.Base)
    (p q : Term signature × Term signature) :
    guardPartition A [p, q] = fun β => β = blockOf A p.1 ∨ β = blockOf A q.1 := by
  funext β
  exact propext (by simp [guardPartition])

/-- **Every arrow to `1` has one function** (a private helper; #564's calibration's
`functionOf_one`, private there, read as the graph): `R_f` relates each closed value of the domain
to `⋆`, a case-defined arrow's relation being a function (`valueFunction_arrowRel`) into
`V_1 = {⋆}`. -/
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

/-- **An arrow whose outputs are all the closed `v` is the constant function `v`** (a private
helper): its pairs are matched outputs (`matched_of_functionOf`), each `v`, and every closed value
is matched (`exists_matched`, `functionOf_of_matched`). -/
private theorem functionOf_const {A B : CaseSort genSignature.Base} {l : Cases} {v : Term signature}
    (hf : InFragment A B l) (hv : Term.Ground v) (hl : ∀ p ∈ l, p.2 = v) :
    functionOf A B l = fun c y => IsValue genSignature A c ∧ y = v := by
  funext c y
  refine propext ⟨fun h => ⟨((valueFunction_arrowRel hf).1 c y h).1, ?_⟩, fun ⟨hc, hy⟩ => ?_⟩
  · obtain ⟨p, hp, σ, -, rfl⟩ := matched_of_functionOf h
    rw [hl p hp]
    exact Term.subst_of_ground hv σ
  · obtain ⟨p, hp, σ, hσ⟩ := exists_matched hf hc
    have h := functionOf_of_matched hf hc hp hσ
    rwa [hl p hp, Term.subst_of_ground hv σ, ← hy] at h

/-! ## The fixtures -/

/-- **The presentations `[(inl u₁, t₁), (inr u₂, t₂)]` at `2 → B`** (a private helper): with `u₁`
and `u₂` of sort `1`, typed and determinate cases, they meet the fragment's conditions: the guards
`inl` and `inr` never unify, and they match `inl ⋆` and `inr ⋆`. -/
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

/-- **#557's constant `[(x, v)]` at `2 → B`** (a private helper): one typed case, `x : 2`, whose
closed output `v` is determinate and whose guard matches every value. -/
private theorem caseConditions_const {B : CaseSort genSignature.Base} {v : Term signature}
    (hv : IsValue genSignature B v) : CaseConditions Fixtures.two B [(X, v)] where
  nonempty := List.cons_ne_nil _ _
  typed := by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨fun x => if x = 0 then some Fixtures.two else none,
      InTWith.var ⟨rfl, sortInhabited_gen _⟩, InTWith.mono (fun _ _ h => h.elim) hv⟩
  determinate := by
    intro p hp x hx
    rw [List.mem_singleton.mp hp] at hx
    exact absurd hx (Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue hv) x)
  disjoint := by
    intro k k' p p' hk hk' hne
    have h1 := (List.getElem?_eq_some_iff.mp hk).1
    have h2 := (List.getElem?_eq_some_iff.mp hk').1
    simp only [List.length_cons, List.length_nil] at h1 h2
    omega
  exhaustive := fun c _ => ⟨_, List.mem_cons_self, LocalisedStellar.unifiable_X c⟩

/-- #557's split `[(inl ⋆, v), (inr ⋆, v)]` at `2 → B` (a private helper). -/
private theorem caseConditions_split {B : CaseSort genSignature.Base} {v : Term signature}
    (hv : IsValue genSignature B v) :
    CaseConditions Fixtures.two B [(inlTerm unitTerm, v), (inrTerm unitTerm, v)] :=
  caseConditions_inlInr (Γ₁ := fun _ => none) (Γ₂ := fun _ => none) InTWith.unit
    (InTWith.mono (fun _ _ h => h.elim) hv) InTWith.unit (InTWith.mono (fun _ _ h => h.elim) hv)
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue hv) x))
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue hv) x))

/-- `[(inl x, ⋆), (inr x, ⋆)]` at `2 → 1`, `x : 1` (a private helper). -/
private theorem caseConditions_unitOutputs :
    CaseConditions Fixtures.two .one [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] :=
  caseConditions_inlInr inT_X_one InTWith.unit inT_X_one InTWith.unit
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_unit x))
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_unit x))

/-- `[(inl x, x), (inr x, ⋆)]` at `2 → 1`, `x : 1`, the output sharing the guard's variable (a
private helper). -/
private theorem caseConditions_sharedOutput :
    CaseConditions Fixtures.two .one [(inlTerm X, X), (inrTerm X, unitTerm)] :=
  caseConditions_inlInr inT_X_one inT_X_one inT_X_one InTWith.unit (fun _ hx => hx)
    (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_unit x))

/-- The test `[−i(inl ⋆)] ⊎ (ε ⊎ ∅)` at `2` (a private helper). -/
private theorem isValue_inl_unit : IsValue genSignature Fixtures.two (inlTerm unitTerm) :=
  InTWith.inl InTWith.unit

/-- A contract fails at two arrows of the fragment with one interface that some admissible test
tells apart (a private helper; #557's `not_contract_of_witnesses`, for `FragmentContract`). -/
private theorem not_fragmentContract {ι : Type} {A B : CaseSort genSignature.Base}
    {I : Cases → ι} {Adm : RawConstellation signature → Prop}
    {Agree : RawConstellation signature → RawConstellation signature →
      RawConstellation signature → Prop} {l l' : Cases}
    (hf : InFragment A B l) (hf' : InFragment A B l') (hI : I l = I l')
    (hn : ¬ ∀ X, Adm X → Agree (caseStars l) (caseStars l') X) :
    ¬ FragmentContract A B I Adm Agree :=
  fun hC => hn (hC l l' hf hf' hI)

end ContextualSufficiencyKernels

/-! ## The separators -/

namespace ContextualSufficiency

open ContextualSufficiencyKernels ConstantSplitCensus BoundaryTestCensus

/-- **The function does not meet the contract for multiplicity, `⊥1` or `⊥R`, proved**
(calibration; ledger G1.eqc, given S0.* and L.hMGU; the statement `functionSeparator`): #557's
constant and its split are arrows of the fragment (`inFragment_of_caseConditions`) with one
function, the constant `v` (`functionOf_const`), and one star against two; so at
`[−i(inl ⋆)] ⊎ (ε ⊎ ∅)` their class counts differ (`multiplicityKernel_holds`), and so do `⊥1`
(`orthogonalOneKernel_holds`) and `⊥R` (`rootsKernel_holds`), in both readings. Choice: through the
kernels. -/
theorem functionSeparator_holds : functionSeparator := by
  intro B v hv
  have gv := ground_of_isValue hv
  have hf := inFragment_of_caseConditions (caseConditions_const hv)
  have hf' := inFragment_of_caseConditions (caseConditions_split hv)
  have hfun : functionOf Fixtures.two B [(X, v)] =
      functionOf Fixtures.two B [(inlTerm unitTerm, v), (inrTerm unitTerm, v)] := by
    rw [functionOf_const hf gv (by simp), functionOf_const hf' gv (by simp)]
  have hX : TestClass Fixtures.two (inputTest (inlTerm unitTerm) true) :=
    ⟨_, true, isValue_inl_unit, rfl⟩
  have hcount : starCount [(X, v)] ≠ starCount [(inlTerm unitTerm, v), (inrTerm unitTerm, v)] :=
    fun h => by
      change 1 = 2 at h
      omega
  have hone : oneStar [(X, v)] ≠ oneStar [(inlTerm unitTerm, v), (inrTerm unitTerm, v)] :=
    fun h => by
      change true = false at h
      cases h
  refine ⟨hf, hf', hfun, fun Asel hA => ⟨?_, ?_, fun hMGU => ⟨?_, ?_, ?_⟩⟩⟩ <;>
    refine not_fragmentContract hf hf' hfun fun h => ?_
  · exact hcount ((multiplicityKernel_holds _ _ Asel hA _ _ hf hf' _ hX).mp (h _ hX))
  · exact hone ((orthogonalOneKernel_holds _ _ Asel hA _ _ hf hf' _ hX).1.mp (h _ hX))
  · exact hone (((orthogonalOneKernel_holds _ _ Asel hA _ _ hf hf' _ hX).2 hMGU).mp (h _ hX))
  · exact hone ((rootsKernel_holds _ _ Asel hA _ _ hf hf' _ isValue_inl_unit true hMGU).1.mp
      (h _ hX) rfl)
  · exact hone ((rootsKernel_holds _ _ Asel hA _ _ hf hf' _ isValue_inl_unit true hMGU).2.mp
      (h _ hX) rfl)

/-- **Entries over the class need the variable sharing, proved** (calibration; ledger G1.eqc, given
S0.* and L.hMGU; the statement `sharingSeparator`): both presentations are arrows of the fragment
with one function, every arrow to `1` having one (`functionOf_eq_one`), and the same guards, so one
guard set, guarded incidence and guarded partition, and two stars each; their stars up to renaming
differ, since a renaming of `[+i(inl x), −o(x)]` keeps a variable as its output
(`starEntry_eq_iff`). So `entriesKernel`'s relation fails for them, and by `entriesKernel_holds`
some test of the class tells their entries apart, for each of the six maps. Choice: through
`entriesKernel_holds`. -/
theorem sharingSeparator_holds : sharingSeparator := by
  have hf := inFragment_of_caseConditions caseConditions_sharedOutput
  have hf' := inFragment_of_caseConditions caseConditions_unitOutputs
  have hfun : functionOf Fixtures.two .one [(inlTerm X, X), (inrTerm X, unitTerm)] =
      functionOf Fixtures.two .one [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] := by
    rw [functionOf_eq_one hf, functionOf_eq_one hf']
  have hguard : guardSet [(inlTerm X, X), (inrTerm X, unitTerm)] =
      guardSet [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] := by
    rw [guardSet_pair, guardSet_pair]
  have hpart : guardPartition Fixtures.two [(inlTerm X, X), (inrTerm X, unitTerm)] =
      guardPartition Fixtures.two [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] := by
    rw [guardPartition_pair, guardPartition_pair]
  have hsh : sharing [(inlTerm X, X), (inrTerm X, unitTerm)] ≠
      sharing [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] := fun h => by
    have hs := congrFun h (starEntry (inlTerm X, X))
    rw [sharing_pair, sharing_pair] at hs
    rcases hs.mp (.inl rfl) with he | he <;> obtain ⟨ρ, h1, h2⟩ := starEntry_eq_iff.mp he
    · exact rename_X_ne_unit ρ.forward h2
    · exact inlTerm_ne_inrTerm h1
  have hn : ∀ (Asel : Bool → Nat → Prop), MatchesBoth Asel → ∀ hMGU : HMGU,
      ¬ ∀ Y, TestClass Fixtures.two Y → AgreeEntries hMGU Asel
        (caseStars [(inlTerm X, X), (inrTerm X, unitTerm)])
        (caseStars [(inlTerm X, unitTerm), (inrTerm X, unitTerm)]) Y := fun Asel hA hMGU h => by
    rcases (entriesKernel_holds _ _ Asel hA hMGU _ _ hf hf').mp h with ⟨h1, -⟩ | ⟨-, -, hs⟩
    · exact absurd h1 (by decide)
    · exact hsh hs
  refine ⟨hf, hf', Prod.ext hfun hguard, hsh, fun Asel hA hMGU =>
    ⟨not_fragmentContract hf hf' (Prod.ext hfun hguard) (hn Asel hA hMGU),
      not_fragmentContract hf hf' (Prod.ext hfun hpart) (hn Asel hA hMGU),
      not_fragmentContract hf hf' hguard (hn Asel hA hMGU),
      not_fragmentContract hf hf' rfl (hn Asel hA hMGU),
      not_fragmentContract hf hf' hfun (hn Asel hA hMGU),
      not_fragmentContract hf hf' rfl (hn Asel hA hMGU)⟩⟩

/-- **Entries at `ε` need the guards up to renaming, not the guard partition, proved** (calibration;
ledger G1.eqc, given S0.* and L.hMGU; the statement `guardSeparator`): both presentations are arrows
of the fragment with one function (`functionOf_eq_one`) and the blocks `{inl ⋆}` and `{inr ⋆}`
(`blockOf_inl`, `blockOf_inr`), so one guarded partition, and two stars each; their guard sets
differ, no renaming sending `inl x` to `inl ⋆` (`guardEntry_eq_iff`). So
`epsilonEntriesKernel`'s relation fails for them, and by `epsilonEntriesKernel_holds` some `ε` test
tells their entries apart, for each of the four maps. Choice: through
`epsilonEntriesKernel_holds`. -/
theorem guardSeparator_holds : guardSeparator := by
  have hf := inFragment_of_caseConditions caseConditions_unitOutputs
  have hf' := inFragment_of_caseConditions (caseConditions_split (B := .one) InTWith.unit)
  have hfun : functionOf Fixtures.two .one [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] =
      functionOf Fixtures.two .one
        [(inlTerm unitTerm, unitTerm), (inrTerm unitTerm, unitTerm)] := by
    rw [functionOf_eq_one hf, functionOf_eq_one hf']
  have hpart : guardPartition Fixtures.two [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] =
      guardPartition Fixtures.two
        [(inlTerm unitTerm, unitTerm), (inrTerm unitTerm, unitTerm)] := by
    rw [guardPartition_pair, guardPartition_pair]
    show (fun β => β = blockOf Fixtures.two (inlTerm X) ∨ β = blockOf Fixtures.two (inrTerm X)) =
      fun β => β = blockOf Fixtures.two (inlTerm unitTerm) ∨
        β = blockOf Fixtures.two (inrTerm unitTerm)
    rw [blockOf_inl inT_X_one, blockOf_inr inT_X_one, blockOf_inl (Γ := fun _ => none) InTWith.unit,
      blockOf_inr (Γ := fun _ => none) InTWith.unit]
  have hguard : guardSet [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] ≠
      guardSet [(inlTerm unitTerm, unitTerm), (inrTerm unitTerm, unitTerm)] := fun h => by
    have hs := congrFun h (guardEntry (inlTerm X))
    rw [guardSet_pair, guardSet_pair] at hs
    rcases hs.mp (.inl rfl) with he | he <;> obtain ⟨ρ, h1⟩ := guardEntry_eq_iff.mp he
    · exact rename_X_ne_unit ρ.forward (inlTerm_inj h1)
    · exact inlTerm_ne_inrTerm h1
  have hn : ∀ (Asel : Bool → Nat → Prop), MatchesBoth Asel → ∀ hMGU : HMGU,
      ¬ ∀ Y, EpsilonTest Fixtures.two Y → AgreeEntries hMGU Asel
        (caseStars [(inlTerm X, unitTerm), (inrTerm X, unitTerm)])
        (caseStars [(inlTerm unitTerm, unitTerm), (inrTerm unitTerm, unitTerm)]) Y :=
    fun Asel hA hMGU h => by
      rcases (epsilonEntriesKernel_holds _ _ Asel hA hMGU _ _ hf hf').mp h with
        ⟨h1, -⟩ | ⟨-, -, hs⟩
      · exact absurd h1 (by decide)
      · exact hguard hs
  refine ⟨hf, hf', Prod.ext hfun hpart, hguard, fun Asel hA hMGU =>
    ⟨not_fragmentContract hf hf' (Prod.ext hfun hpart) (hn Asel hA hMGU),
      not_fragmentContract hf hf' hfun (hn Asel hA hMGU),
      not_fragmentContract hf hf' rfl (hn Asel hA hMGU),
      not_fragmentContract hf hf' rfl (hn Asel hA hMGU)⟩⟩

end ContextualSufficiency

end TranscendentalSyntax.MLL.CaseTyped
