import Experiments.CaseTyped.ContextualSufficiencyProofs

/-!
# R_c⁺: positive B1.5, the separators, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the separators that
`CaseTyped.ContextualSufficiency` states, after the review of #557 (review 6177802951), item 5:
two arrows of the fragment with one interface that an observation tells apart against a test of the
class. Nothing imports it. Every declaration is in the namespace `ContextualSufficiency`. **Status:
`countSeparator` is proved, as stated; `functionSeparator`, `sharingSeparator` and `guardSeparator`
are proved in `CaseTyped.ContextualSufficiencyKernelsCalibration`, the step after this one.**

**What it proves.**
- *`countSeparator`, class multiplicity against `oneStar` and the function*: at `(1 + 1) + 1 → 1`,
  the presentations `[(inl x, ⋆), (inr x, ⋆)]` (`x : 1 + 1`, then `x : 1`) and
  `[(inl (inl x), ⋆), (inl (inr x), ⋆), (inr x, ⋆)]` (`x : 1`) are arrows of the fragment
  (`fragmentCharacterised`, its converse `inFragment_of_caseConditions`): typed, determinate, with
  pairwise non-unifiable guards that cover the three closed values. Neither has one star, and both
  have the one function to `1` (`functionOf_one`). They have two stars against three, so against
  every test of the class their class counts differ (`multiplicityKernel`): neither `oneStar` nor
  the function meets the contract for class multiplicity. With `multiplicityKernel`, the star count
  is then the minimum for class multiplicity among the stated maps, and among all maps.

**Source contract.** The statements are `CaseTyped.ContextualSufficiency`'s, from the review of #557
(review 6177802951), item 5: "Prove a contextual sufficiency theorem or find a separator"; #58's
B1.5: "Claim "minimum" only relative to a specified set of forgetting maps and matching negative
tests". The library facts used: `valueFunction_arrowRel` (`CaseTyped.ArrowCategory`, l. 546),
`inlTerm_inj` and `inlTerm_ne_inrTerm` (`CaseTyped.Exactness`, ll. 1231 and 1237),
`sortInhabited_gen` and `ground_of_isValue` (`CaseTyped.Sorts`, `CaseTyped.Grounding`), and the
proofs module's `inFragment_of_caseConditions` and `multiplicityKernel_holds`.

**What is not claimed.** Anything beyond the two arrows, the sort `(1 + 1) + 1 → 1` and class
multiplicity; the other three separators are proved in
`CaseTyped.ContextualSufficiencyKernelsCalibration`, not here. No closure of B1.5 or of C3,
nothing about HoTT, dependent types or identity types, nothing at N.

**Choices made here.** The sort `(1 + 1) + 1`, "arrows out of 1 + 1 + 1" in the brief, is the
smallest generated type with arrows of two and of three stars, so the smallest where `oneStar` and
the star count part. The test used is `[−i(inr ⋆)] ⊎ (∅ ⊎ ∅)`, input evaluation; every test of the
class would do.

**Choice.** `countSeparator_holds` uses `Classical.choice`, through `multiplicityKernel_holds` and
the class carrier; the fixtures' conditions use none.

**Ledger** (plan §4). Scope: base. Calibration: `countSeparator` turns to proved, with its proof
`countSeparator_holds` (G1.eqc, given S0.*). The private helpers have no rows.

**Imports.** `CaseTyped.ContextualSufficiencyProofs`, for the converse of the fragment's
characterisation and the kernel of class multiplicity; through it the specification and the
regime's definitions.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiency

open ConstantSplitCensus BoundaryTestCensus

/-! ## Terms -/

/-- `inl` and `inr` never unify (a private helper). -/
private theorem not_unifiable_inl_inr' (u v : Term signature) :
    ¬ LocalisedStellar.Unifiable (inlTerm u) (inrTerm v) :=
  fun ⟨α, β, h⟩ => inlTerm_ne_inrTerm (u := Term.subst α u) (u' := Term.subst β v) h

/-- Nor `inl (inl _)` and `inl (inr _)` (a private helper). -/
private theorem not_unifiable_inlinl_inlinr (u v : Term signature) :
    ¬ LocalisedStellar.Unifiable (inlTerm (inlTerm u)) (inlTerm (inrTerm v)) :=
  fun ⟨α, β, h⟩ => inlTerm_ne_inrTerm (u := Term.subst α u) (u' := Term.subst β v)
    (inlTerm_inj (u := inlTerm (Term.subst α u)) (u' := inrTerm (Term.subst β v)) h)

/-- `⋆` has no variable (a private helper). -/
private theorem not_hasVar_unit (x : Nat) : ¬ (unitTerm : Term signature).HasVar x :=
  Term.ground_iff_forall_not_hasVar.mp
    (ground_of_isValue (S := genSignature) (τ := .one) InTWith.unit) x

/-- A pattern `C[x]` matches every instance `C[u]` (a private helper). -/
private theorem unifiable_of_inst {f : Term signature → Term signature}
    (hf : ∀ α t, Term.subst α (f t) = f (Term.subst α t)) (u : Term signature) :
    LocalisedStellar.Unifiable (f X) (f u) :=
  ⟨fun _ => u, Term.var, by rw [hf, hf, Term.subst_var]; rfl⟩

/-- The closed values of `1` (a private helper). -/
private theorem eq_unit_of_isValue {y : Term signature} (h : IsValue genSignature .one y) :
    y = unitTerm := by
  cases h with
  | var hv => exact hv.elim
  | unit => rfl

/-- **Every arrow to `1` has one function** (a private helper): `R_f` relates each closed value of
the domain to `⋆`, a case-defined arrow's relation being a function (`valueFunction_arrowRel`) into
`V_1 = {⋆}`. -/
private theorem functionOf_one {A : CaseSort genSignature.Base} {l l' : Cases}
    (hf : InFragment A .one l) (hf' : InFragment A .one l') :
    functionOf A .one l = functionOf A .one l' := by
  have key : ∀ {l : Cases}, InFragment A .one l → ∀ x y,
      functionOf A .one l x y ↔ IsValue genSignature A x ∧ y = unitTerm := by
    intro l hf x y
    have hV := valueFunction_arrowRel hf
    constructor
    · intro h
      obtain ⟨hx, hy⟩ := hV.1 x y h
      exact ⟨hx, eq_unit_of_isValue hy⟩
    · rintro ⟨hx, rfl⟩
      obtain ⟨y, hy⟩ := hV.2.1 x hx
      have hy' := eq_unit_of_isValue (hV.1 x y hy).2
      rw [hy'] at hy
      exact hy
  funext x y
  exact propext ((key hf x y).trans (key hf' x y).symm)

/-! ## Two presentations at `(1 + 1) + 1 → 1` -/

/-- **Two stars**, `x : 1 + 1` under `inl` and `x : 1` under `inr` (a private helper). -/
private theorem caseConditions_two :
    CaseConditions (.sum Fixtures.two .one) .one
      [(inlTerm X, unitTerm), (inrTerm X, unitTerm)] where
  nonempty := List.cons_ne_nil _ _
  typed := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨fun x => if x = 0 then some Fixtures.two else none,
        InTWith.inl (InTWith.var ⟨rfl, sortInhabited_gen _⟩), InTWith.unit⟩
    · exact ⟨fun x => if x = 0 then some .one else none,
        InTWith.inr (InTWith.var ⟨rfl, sortInhabited_gen _⟩), InTWith.unit⟩
  determinate := by
    intro p hp x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> exact absurd hx (not_hasVar_unit x)
  disjoint := by
    intro k k' p p' hk hk' hne
    rcases k with _ | _ | k
    · rcases k' with _ | _ | k'
      · exact absurd rfl hne
      · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hk hk'
        subst hk
        subst hk'
        exact not_unifiable_inl_inr' _ _
      · simp at hk'
    · rcases k' with _ | _ | k'
      · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hk hk'
        subst hk
        subst hk'
        exact fun hu => not_unifiable_inl_inr' _ _ hu.symm
      · exact absurd rfl hne
      · simp at hk'
    · simp at hk
  exhaustive := by
    intro c hc
    cases hc with
    | var hv => exact hv.elim
    | inl hu => exact ⟨_, List.mem_cons_self, unifiable_of_inst (f := inlTerm) (fun _ _ => rfl) _⟩
    | inr hu => exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        unifiable_of_inst (f := inrTerm) (fun _ _ => rfl) _⟩

/-- **Three stars**, `x : 1` in each (a private helper). -/
private theorem caseConditions_three :
    CaseConditions (.sum Fixtures.two .one) .one
      [(inlTerm (inlTerm X), unitTerm), (inlTerm (inrTerm X), unitTerm),
        (inrTerm X, unitTerm)] where
  nonempty := List.cons_ne_nil _ _
  typed := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨fun x => if x = 0 then some .one else none,
        InTWith.inl (InTWith.inl (InTWith.var ⟨rfl, sortInhabited_gen _⟩)), InTWith.unit⟩
    · exact ⟨fun x => if x = 0 then some .one else none,
        InTWith.inl (InTWith.inr (InTWith.var ⟨rfl, sortInhabited_gen _⟩)), InTWith.unit⟩
    · exact ⟨fun x => if x = 0 then some .one else none,
        InTWith.inr (InTWith.var ⟨rfl, sortInhabited_gen _⟩), InTWith.unit⟩
  determinate := by
    intro p hp x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact absurd hx (not_hasVar_unit x)
  disjoint := by
    intro k k' p p' hk hk' hne
    rcases k with _ | _ | _ | k <;> rcases k' with _ | _ | _ | k' <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hk hk'
    all_goals first
      | exact absurd rfl hne
      | (simp at hk)
      | (simp at hk')
      | (subst hk; subst hk'; exact not_unifiable_inlinl_inlinr _ _)
      | (subst hk; subst hk'; exact fun hu => not_unifiable_inlinl_inlinr _ _ hu.symm)
      | (subst hk; subst hk'; exact not_unifiable_inl_inr' _ _)
      | (subst hk; subst hk'; exact fun hu => not_unifiable_inl_inr' _ _ hu.symm)
  exhaustive := by
    intro c hc
    cases hc with
    | var hv => exact hv.elim
    | inl hu =>
        cases hu with
        | var hv => exact hv.elim
        | inl _ => exact ⟨_, List.mem_cons_self,
            unifiable_of_inst (f := fun t => inlTerm (inlTerm t)) (fun _ _ => rfl) _⟩
        | inr _ => exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
            unifiable_of_inst (f := fun t => inlTerm (inrTerm t)) (fun _ _ => rfl) _⟩
    | inr _ => exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        unifiable_of_inst (f := inrTerm) (fun _ _ => rfl) _⟩

/-! ## The separator -/

/-- **`oneStar` and the function do not meet the contract for class multiplicity, proved**
(calibration; ledger G1.eqc, given S0.*; the statement `countSeparator`): both presentations are
arrows of the fragment (`inFragment_of_caseConditions`) with one function to `1`
(`functionOf_one`) and neither with one star; their star counts, two and three, differ, so against
input evaluation at `inr ⋆` their class counts do (`multiplicityKernel_holds`). Choice: through
`multiplicityKernel_holds`. -/
theorem countSeparator_holds : countSeparator := by
  have h₂ := inFragment_of_caseConditions caseConditions_two
  have h₃ := inFragment_of_caseConditions caseConditions_three
  have hX : TestClass (.sum Fixtures.two .one) (inputTest (inrTerm unitTerm) false) :=
    ⟨inrTerm unitTerm, false, InTWith.inr InTWith.unit, rfl⟩
  refine ⟨h₂, h₃, fun Asel hA => ⟨fun hC => ?_, fun hC => ?_⟩⟩
  · exact absurd ((multiplicityKernel_holds _ _ Asel hA _ _ h₂ h₃ _ hX).mp
      (hC _ _ h₂ h₃ rfl _ hX)) (by decide)
  · exact absurd ((multiplicityKernel_holds _ _ Asel hA _ _ h₂ h₃ _ hX).mp
      (hC _ _ h₂ h₃ (functionOf_one h₂ h₃) _ hX)) (by decide)

end ContextualSufficiency

end TranscendentalSyntax.MLL.CaseTyped
