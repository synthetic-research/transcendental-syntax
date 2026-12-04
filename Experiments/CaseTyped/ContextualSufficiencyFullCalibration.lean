import Experiments.CaseTyped.ContextualSufficiencyFullProofs

/-!
# R_c⁺: positive B1.5 over the split tests and the typed points, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the separators of item 1 of
`CaseTyped.ContextualSufficiencyFull`, at `2 → 2`, after the review of #557 (review 6177802951),
item 5. Nothing imports it, no statement of any module is changed here, and every declaration is in
the namespace `ContextualSufficiencyFull`. **Two separators are proved, as stated, and none was
found false: `splitCountSeparator` and `splitKernelCoarser`. The calibration statements of items 2
and 3, `varPointEntriesSeparator`, `varPointOneSeparator` and `splitOrVarPointSeparators`
(`fullSeparators` when stated), are proved in the step after this one, in
`CaseTyped.ContextualSufficiencyFullTableCalibration`.**

**What it proves.**
- *The fixtures* are arrows of the fragment (`inFragment_of_caseConditions`): the split identity,
  the split constant `inl ⋆`, the swap and the one-star constant `inl ⋆` of `2`; and the discrete
  split `[+o(inl ⋆)] + [+o(inr ⋆)]` is an exhaustive disjoint split (CoPoints' fixtures).
- *#564's hand count, checked at its own example* (`splitCountSeparator_holds`): at
  `[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)] ⊎ ∅)` the split constant has three classes, its matched
  class, the leg of its second star to `inl ⋆` and the lone consumer `inr ⋆`, and the split identity
  two, its matched class and the leg of its second star to `inr ⋆`, read off `splitCensus_holds`.
  With one guard set and two stars each, the star count, `oneStar` and the guard set fail the
  contract for class multiplicity over the closed points with every co-point; the one-star constant
  and the split constant have one function and one star against two, so the function fails too.
- *The guarded partition is not the kernel* (`splitKernelCoarser_holds`): the split identity and the
  swap have closed outputs that cover `2`, so at every split test their classes are the matched
  class and one per unmatched star (`splitIndex_closedOnto`), and they have the same guards; so they
  agree in class multiplicity at every test of the class, with two functions.

**Source contract.** The statements are `CaseTyped.ContextualSufficiencyFull`'s; its source contract
is theirs. The facts used, besides the proofs module's: from #557
(`CaseTyped.ConstantSplitCensusProofs`): `genValues_two` (l. 238); from #564
(`CaseTyped.ContextualSufficiencyProofs`): `inFragment_of_caseConditions` and
`multiplicityKernel_holds` (ll. 520 and 1778); from #566 (`CaseTyped.ContextualSufficiencyKernels`):
`exists_matched`, `functionOf_of_matched` and `matched_of_functionOf` (ll. 273, 512 and 528); from
R_c⁺: `Fixtures.wellSorted_inl_inr` and `Fixtures.disjoint_inl_inr` (`CaseTyped.CoPoints`, ll. 994
and 1002), `mem_genValues_iff` (`CaseTyped.PointBiorthogonals`, l. 179), `inlTerm_ne_inrTerm`
(`CaseTyped.Exactness`, l. 1237) and `valueFunction_arrowRel` (`CaseTyped.ArrowCategory`, l. 546).

**What is not claimed.** That the kernel of class multiplicity over the class is any stated map:
`splitKernelCoarser` shows that it is strictly coarser than the guarded partition, and no smaller
interface is stated. Nothing beyond `2 → 2` and the tests named.

**Choices made here.**
- *The fixtures are at `2 → 2`*, the smallest types where a split has two blocks; #564's hand count
  names them.
- *The function's failure is shown at an `ε` test*, `ε` being the split with one guard.
- *The private helpers copy #566's calibration's* (`isValue_two_cases`,
  `not_unifiable_inl_inr_terms`, `functionOf_const`, `guardSet_pair`) and the proofs module's
  `indexBijection` (`indexBijectionOf`), private there; calibration modules cannot be imported.

**Choice.** Both separators use `Classical.choice`, through the class carrier, the census and the
bijections.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Calibration, proved:
`splitCountSeparator_holds` and `splitKernelCoarser_holds` (G1.eqc, given S0.*). The private helpers
have no rows.

**Imports.** `CaseTyped.ContextualSufficiencyFullProofs`, for the census and class multiplicity at
the split tests, and through it the statements and #557's, #561's, #564's and #566's lemmas.
Nothing imports this module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiencyFull

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyKernels

/-! ## Values and terms at `2` -/

section Terms

private theorem ground_inl : Term.Ground (inlTerm unitTerm : Term signature) :=
  ground_of_isValue (S := genSignature) (τ := Fixtures.two) (InTWith.inl InTWith.unit)

private theorem ground_inr : Term.Ground (inrTerm unitTerm : Term signature) :=
  ground_of_isValue (S := genSignature) (τ := Fixtures.two) (InTWith.inr InTWith.unit)

private theorem isValue_inl : IsValue genSignature Fixtures.two (inlTerm unitTerm) :=
  InTWith.inl InTWith.unit

private theorem isValue_inr : IsValue genSignature Fixtures.two (inrTerm unitTerm) :=
  InTWith.inr InTWith.unit

/-- The values of `2` are `inl ⋆` and `inr ⋆` (a private helper; #566's calibration's, private
there). -/
private theorem isValue_two_cases {c : Term signature}
    (hc : IsValue genSignature Fixtures.two c) : c = inlTerm unitTerm ∨ c = inrTerm unitTerm := by
  have h := mem_genValues_iff.mpr hc
  rw [genValues_two] at h
  simpa using h

/-- `inl` and `inr` never unify (a private helper; #566's calibration's, private there). -/
private theorem not_unifiable_inl_inr_terms (u v : Term signature) :
    ¬ LocalisedStellar.Unifiable (inlTerm u) (inrTerm v) :=
  fun ⟨α, β, h⟩ => inlTerm_ne_inrTerm (u := Term.subst α u) (u' := Term.subst β v) h

/-- A closed term unifies with itself (a private helper). -/
private theorem unifiable_self (t : Term signature) : LocalisedStellar.Unifiable t t :=
  ⟨Term.var, Term.var, rfl⟩

/-- A bijection from an index onto the classes (a private helper; the proofs module's
`indexBijection` and #564's `starsBijection`, private there). -/
private noncomputable def indexBijectionOf {α β : Type} (cls : α → β) (hs : ∀ d, ∃ i, d = cls i)
    (hi : ∀ i i', cls i = cls i' → i = i') : IndexBijection α β where
  forward := cls
  backward d := Classical.choose (hs d)
  leftInv i := hi _ _ (Classical.choose_spec (hs (cls i))).symm
  rightInv d := (Classical.choose_spec (hs d)).symm

/-- The element at `j` of a two-element list (a private helper). -/
private theorem getElem?_pair {α : Type} {a b x : α} {j : Nat} (h : [a, b][j]? = some x) :
    (j = 0 ∧ x = a) ∨ (j = 1 ∧ x = b) := by
  match j, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  | _ + 2, h => simp at h

end Terms

/-! ## The fixtures in the fragment -/

section Fixtures

/-- **`[(inl ⋆, v), (inr ⋆, w)]` at `2 → 2`, `v` and `w` closed values** (a private helper): typed,
determinate (closed outputs), with disjoint guards that cover `2`. -/
private theorem caseConditions_closedPair {v w : Term signature}
    (hv : IsValue genSignature Fixtures.two v) (hw : IsValue genSignature Fixtures.two w) :
    CaseConditions Fixtures.two Fixtures.two [(inlTerm unitTerm, v), (inrTerm unitTerm, w)] where
  nonempty := List.cons_ne_nil _ _
  typed := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨fun _ => none, InTWith.inl InTWith.unit, InTWith.mono (fun _ _ h => h.elim) hv⟩
    · exact ⟨fun _ => none, InTWith.inr InTWith.unit, InTWith.mono (fun _ _ h => h.elim) hw⟩
  determinate := by
    intro p hp x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact absurd hx (Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue hv) x)
    · exact absurd hx (Term.ground_iff_forall_not_hasVar.mp (ground_of_isValue hw) x)
  disjoint := by
    intro k k' p p' hk hk' hne
    rcases getElem?_pair hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases getElem?_pair hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · exact not_unifiable_inl_inr_terms _ _
    · exact fun hu => not_unifiable_inl_inr_terms _ _ hu.symm
    · exact absurd rfl hne
  exhaustive := by
    intro c hc
    rcases isValue_two_cases hc with rfl | rfl
    · exact ⟨_, List.mem_cons_self, unifiable_self _⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, unifiable_self _⟩

/-- **The one-star constant `[(x, inl ⋆)]` at `2 → 2`** (a private helper): one typed case, `x : 2`,
whose closed output is determinate and whose guard matches every value. -/
private theorem caseConditions_constTwo :
    CaseConditions Fixtures.two Fixtures.two [(X, inlTerm unitTerm)] where
  nonempty := List.cons_ne_nil _ _
  typed := by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨fun x => if x = 0 then some Fixtures.two else none,
      InTWith.var ⟨rfl, sortInhabited_gen _⟩, InTWith.mono (fun _ _ h => h.elim) isValue_inl⟩
  determinate := by
    intro p hp x hx
    rw [List.mem_singleton.mp hp] at hx
    exact absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_inl x)
  disjoint := by
    intro k k' p p' hk hk' hne
    have h1 := (List.getElem?_eq_some_iff.mp hk).1
    have h2 := (List.getElem?_eq_some_iff.mp hk').1
    simp only [List.length_cons, List.length_nil] at h1 h2
    omega
  exhaustive := fun c _ => ⟨_, List.mem_cons_self, LocalisedStellar.unifiable_X c⟩

private theorem inFragment_splitIdTwo : InFragment Fixtures.two Fixtures.two splitIdTwo :=
  inFragment_of_caseConditions (caseConditions_closedPair isValue_inl isValue_inr)

private theorem inFragment_splitConstTwo : InFragment Fixtures.two Fixtures.two splitConstTwo :=
  inFragment_of_caseConditions (caseConditions_closedPair isValue_inl isValue_inl)

private theorem inFragment_splitSwapTwo : InFragment Fixtures.two Fixtures.two splitSwapTwo :=
  inFragment_of_caseConditions (caseConditions_closedPair isValue_inr isValue_inl)

private theorem inFragment_constTwo : InFragment Fixtures.two Fixtures.two constTwo :=
  inFragment_of_caseConditions caseConditions_constTwo

/-- **The discrete split of `2` is an exhaustive disjoint split** (a private helper): CoPoints'
fixtures (`Fixtures.wellSorted_inl_inr`, `Fixtures.disjoint_inl_inr`), each value its own
instance. -/
private theorem isSplit_discreteTwo : IsSplit Fixtures.two discreteTwo := by
  refine ⟨List.cons_ne_nil _ _, Fixtures.wellSorted_inl_inr, Fixtures.disjoint_inl_inr,
    fun v hv => ?_⟩
  rcases isValue_two_cases hv with rfl | rfl
  · exact ⟨_, List.mem_cons_self, Term.var, (fun _ _ h => by simp at h),
      Term.subst_var _⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Term.var,
      (fun _ _ h => by simp at h), Term.subst_var _⟩

/-- **An arrow whose outputs are all the closed `v` is the constant function `v`** (a private
helper; #566's calibration's `functionOf_const`, private there). -/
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

/-- The guard sets of two two-star presentations (a private helper; #566's calibration's, private
there). -/
private theorem guardSet_pair (p q : Term signature × Term signature) :
    guardSet [p, q] = fun s => s = guardEntry p.1 ∨ s = guardEntry q.1 := by
  funext s
  exact propext (by simp [guardSet])

end Fixtures

/-! ## The indices at a split test -/

section Indices

/-- **Each closed output meets one consumer of a split** (a private helper): two consumers that a
closed output meets have unifiable guards. -/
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
and one per unmatched star** (a private helper): each unmatched output meets one consumer
(`exists_outputMeets`, `outputMeets_unique`), and every consumer is met, its guard having a closed
instance that some output is. Choice: the consumer of each leg is chosen. -/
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

end Indices

/-! ## The separators -/

/-- **At split tests the star count, `oneStar`, the guard set and the function do not meet the
contract for class multiplicity, proved** (calibration; ledger G1.eqc, given S0.*; the statement
`splitCountSeparator`): the three presentations are arrows of the fragment
(`inFragment_of_caseConditions`), and the discrete split of `2` is an exhaustive disjoint split. By
`splitCensus_holds`, at `[−i(inl ⋆)] ⊎ ([+o(inl ⋆)] + [+o(inr ⋆)] ⊎ ∅)` the classes of the split
constant are indexed by its matched class, its leg `(1, 0)` and its lone consumer `1`, three, and
those of the split identity by its matched class and its leg `(1, 1)`, two: #564's hand count. The
one-star constant and the split constant have one function (`functionOf_const`) and one star
against two (#564's `multiplicityKernel_holds`). Choice: through the class carrier. -/
theorem splitCountSeparator_holds : splitCountSeparator := by
  have hTest : SplitTestClass Fixtures.two Fixtures.two
      (splitTest (inlTerm unitTerm) discreteTwo) :=
    ⟨_, _, isValue_inl, isSplit_discreteTwo, rfl⟩
  have hguards : guardSet splitIdTwo = guardSet splitConstTwo := by
    rw [guardSet_pair, guardSet_pair]
  have hfun : functionOf Fixtures.two Fixtures.two constTwo =
      functionOf Fixtures.two Fixtures.two splitConstTwo := by
    rw [functionOf_const inFragment_constTwo ground_inl (by simp),
      functionOf_const inFragment_splitConstTwo ground_inl (by simp)]
  -- the census's indices for the two arrows at the discrete split
  have hmatch0 : ∀ {l : Cases} {t t' : Term signature},
      l = [(inlTerm unitTerm, t), (inrTerm unitTerm, t')] →
      ∀ j, MatchesAt l (inlTerm unitTerm) j ↔ j = 0 := by
    rintro l t t' rfl j
    constructor
    · rintro ⟨p, hp, hu⟩
      rcases getElem?_pair hp with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hu.symm (not_unifiable_inl_inr_terms _ _)
    · rintro rfl
      exact ⟨_, rfl, unifiable_self _⟩
  have hdisc : ∀ {s : Nat} {g : SortCtx genSignature × Term signature},
      discreteTwo[s]? = some g → (s = 0 ∧ g.2 = inlTerm unitTerm) ∨
        (s = 1 ∧ g.2 = inrTerm unitTerm) := by
    intro s g hg
    rcases getElem?_pair hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  have hmeets : ∀ {l : Cases} {t t' : Term signature},
      l = [(inlTerm unitTerm, t), (inrTerm unitTerm, t')] →
      Term.Ground t → Term.Ground t' →
      ∀ j s, OutputMeets l discreteTwo j s ↔ ∃ p g, l[j]? = some p ∧ discreteTwo[s]? = some g ∧
        p.2 = g.2 := by
    rintro l t t' rfl gt gt' j s
    constructor
    · rintro ⟨p, g, hp, hg, α, β, e⟩
      have gp : Term.Ground p.2 := by
        rcases getElem?_pair hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
      have gg : Term.Ground g.2 := by
        rcases hdisc hg with ⟨-, hg2⟩ | ⟨-, hg2⟩ <;> rw [hg2]
        · exact ground_inl
        · exact ground_inr
      rw [Term.subst_of_ground gp, Term.subst_of_ground gg] at e
      exact ⟨p, g, hp, hg, e⟩
    · rintro ⟨p, g, hp, hg, e⟩
      exact ⟨p, g, hp, hg, Term.var, Term.var, by rw [e]⟩
  -- the split constant: three indices
  have hC : ∀ (Asel : Bool → Nat → Prop), MatchesBoth Asel →
      Nonempty (IndexBijection
        (Classes Asel (caseStars splitConstTwo) (splitTest (inlTerm unitTerm) discreteTwo))
        (Fin 3)) := by
    intro Asel hA
    obtain ⟨-, cls, hs, hi, -⟩ := (splitCensus_holds Fixtures.two Fixtures.two splitConstTwo
      inFragment_splitConstTwo _ _ isValue_inl isSplit_discreteTwo).2 Asel hA
    have hm := hmatch0 (l := splitConstTwo) rfl
    have ho := hmeets (l := splitConstTwo) rfl ground_inl ground_inl
    have hleg10 : ¬ MatchesAt splitConstTwo (inlTerm unitTerm) 1 ∧
        OutputMeets splitConstTwo discreteTwo 1 0 :=
      ⟨fun h => absurd ((hm 1).mp h) (by decide), (ho 1 0).mpr ⟨_, _, rfl, rfl, rfl⟩⟩
    have hlone1 : (1 : Nat) < discreteTwo.length ∧
        ∀ k, ¬ OutputMeets splitConstTwo discreteTwo k 1 := by
      refine ⟨by decide, fun k hk => ?_⟩
      obtain ⟨p, g, hp, hg, e⟩ := (ho k 1).mp hk
      rcases hdisc hg with ⟨h1, -⟩ | ⟨-, hg2⟩
      · exact absurd h1 (by decide)
      · rcases getElem?_pair hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
          exact inlTerm_ne_inrTerm (e.trans hg2)
    let toFin : SplitIndex splitConstTwo (inlTerm unitTerm) discreteTwo → Fin 3
      | none => 0
      | some (.inl _) => 1
      | some (.inr _) => 2
    let ofFin : Fin 3 → SplitIndex splitConstTwo (inlTerm unitTerm) discreteTwo
      | ⟨0, _⟩ => none
      | ⟨1, _⟩ => some (.inl ⟨(1, 0), hleg10⟩)
      | _ => some (.inr ⟨1, hlone1⟩)
    have hlegq : ∀ q : LegIndex splitConstTwo (inlTerm unitTerm) discreteTwo,
        q = ⟨(1, 0), hleg10⟩ := by
      rintro ⟨⟨j, s⟩, hnm, hmt⟩
      obtain ⟨p, g, hp, hg, e⟩ := (ho j s).mp hmt
      have hj : j = 1 := by
        rcases getElem?_pair hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd ((hm 0).mpr rfl) hnm
        · rfl
      have hs : s = 0 := by
        rcases hdisc hg with ⟨rfl, -⟩ | ⟨-, hg2⟩
        · rfl
        · rcases getElem?_pair hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
            exact absurd (e.trans hg2) inlTerm_ne_inrTerm
      subst hj
      subst hs
      rfl
    have hloneq : ∀ s : LoneIndex splitConstTwo discreteTwo, s = ⟨1, hlone1⟩ := by
      rintro ⟨s, hslt, hno⟩
      have hs : s = 1 := by
        simp only [List.length_cons, List.length_nil] at hslt
        rcases Nat.lt_or_ge s 1 with h0 | h1
        · have hs0 : s = 0 := by omega
          subst hs0
          exact absurd ((ho 0 0).mpr ⟨_, _, rfl, rfl, rfl⟩) (hno 0)
        · omega
      subst hs
      rfl
    refine ⟨(indexBijectionOf cls hs hi).symm.trans
      ⟨toFin, ofFin, fun i => ?_, fun k => ?_⟩⟩
    · rcases i with _ | (q | s)
      · rfl
      · rw [hlegq q]
        rfl
      · rw [hloneq s]
        rfl
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
  -- the split identity: two indices
  have hI : ∀ (Asel : Bool → Nat → Prop), MatchesBoth Asel →
      Nonempty (IndexBijection
        (Classes Asel (caseStars splitIdTwo) (splitTest (inlTerm unitTerm) discreteTwo))
        (Fin 2)) := by
    intro Asel hA
    obtain ⟨-, cls, hs, hi, -⟩ := (splitCensus_holds Fixtures.two Fixtures.two splitIdTwo
      inFragment_splitIdTwo _ _ isValue_inl isSplit_discreteTwo).2 Asel hA
    have hm := hmatch0 (l := splitIdTwo) rfl
    have ho := hmeets (l := splitIdTwo) rfl ground_inl ground_inr
    have hleg11 : ¬ MatchesAt splitIdTwo (inlTerm unitTerm) 1 ∧
        OutputMeets splitIdTwo discreteTwo 1 1 :=
      ⟨fun h => absurd ((hm 1).mp h) (by decide), (ho 1 1).mpr ⟨_, _, rfl, rfl, rfl⟩⟩
    have hnolone : ∀ s : LoneIndex splitIdTwo discreteTwo, False := by
      rintro ⟨s, hslt, hno⟩
      simp only [List.length_cons, List.length_nil] at hslt
      rcases Nat.lt_or_ge s 1 with h0 | h1
      · have hs0 : s = 0 := by omega
        subst hs0
        exact hno 0 ((ho 0 0).mpr ⟨_, _, rfl, rfl, rfl⟩)
      · have hs1 : s = 1 := by omega
        subst hs1
        exact hno 1 ((ho 1 1).mpr ⟨_, _, rfl, rfl, rfl⟩)
    have hlegq : ∀ q : LegIndex splitIdTwo (inlTerm unitTerm) discreteTwo,
        q = ⟨(1, 1), hleg11⟩ := by
      rintro ⟨⟨j, s⟩, hnm, hmt⟩
      obtain ⟨p, g, hp, hg, e⟩ := (ho j s).mp hmt
      have hj : j = 1 := by
        rcases getElem?_pair hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd ((hm 0).mpr rfl) hnm
        · rfl
      subst hj
      have hs : s = 1 := by
        rcases getElem?_pair hp with ⟨h, -⟩ | ⟨-, rfl⟩
        · exact absurd h (by decide)
        · rcases hdisc hg with ⟨-, hg2⟩ | ⟨rfl, -⟩
          · exact absurd (e.trans hg2).symm inlTerm_ne_inrTerm
          · rfl
      subst hs
      rfl
    let toFin : SplitIndex splitIdTwo (inlTerm unitTerm) discreteTwo → Fin 2
      | none => 0
      | some (.inl _) => 1
      | some (.inr s) => (hnolone s).elim
    let ofFin : Fin 2 → SplitIndex splitIdTwo (inlTerm unitTerm) discreteTwo
      | ⟨0, _⟩ => none
      | _ => some (.inl ⟨(1, 1), hleg11⟩)
    refine ⟨(indexBijectionOf cls hs hi).symm.trans
      ⟨toFin, ofFin, fun i => ?_, fun k => ?_⟩⟩
    · rcases i with _ | (q | s)
      · rfl
      · rw [hlegq q]
        rfl
      · exact (hnolone s).elim
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  refine ⟨inFragment_splitIdTwo, inFragment_splitConstTwo, inFragment_constTwo,
    isSplit_discreteTwo, hguards, hfun, fun Asel hA => ?_⟩
  obtain ⟨fC⟩ := hC Asel hA
  obtain ⟨fI⟩ := hI Asel hA
  have hnot : ¬ AgreeMultiplicity Asel (caseStars splitIdTwo) (caseStars splitConstTwo)
      (splitTest (inlTerm unitTerm) discreteTwo) := by
    rintro ⟨f⟩
    have h23 := IndexBijection.eq_of_fin ((fI.symm.trans f).trans fC)
    omega
  have hnC : ∀ {ι : Type} (I : Cases → ι), I splitIdTwo = I splitConstTwo →
      ¬ FragmentContract Fixtures.two Fixtures.two I (ClosedTestClass Fixtures.two Fixtures.two)
        (AgreeMultiplicity Asel) :=
    fun I hI hCtr =>
      hnot (hCtr _ _ inFragment_splitIdTwo inFragment_splitConstTwo hI _ (.inr hTest))
  refine ⟨⟨fC⟩, ⟨fI⟩, hnC starCount rfl, hnC oneStar rfl, hnC guardSet hguards, fun hCtr => ?_⟩
  have hT : TestClass Fixtures.two (inputTest (inlTerm unitTerm) true) :=
    ⟨_, true, isValue_inl, rfl⟩
  have h := (multiplicityKernel_holds _ _ Asel hA _ _ inFragment_constTwo inFragment_splitConstTwo _
    hT).mp (hCtr _ _ inFragment_constTwo inFragment_splitConstTwo hfun _ (.inl hT))
  exact absurd h (by decide)

/-- **The guarded partition is not the kernel of class multiplicity, proved** (calibration; ledger
G1.eqc, given S0.*; the statement `splitKernelCoarser`): the split identity and the swap are arrows
of the fragment, with two functions, `inl ⋆` going to `inl ⋆` and to `inr ⋆`
(`functionOf_of_matched`, `valueFunction_arrowRel`). Against `∅` or `ε` both have two stars
(#564's `multiplicityKernel_holds`). At a split test, both have closed outputs that cover `2`, so
their indices are the matched class and one per unmatched star (`splitIndex_closedOnto`), and the
two have one guard each at each position, so the same unmatched stars; so their indices are in
bijection (`splitMultiplicityAt_holds`). Choice: through the class carrier. -/
theorem splitKernelCoarser_holds : splitKernelCoarser := by
  have hcl : ∀ {t t' : Term signature}, Term.Ground t → Term.Ground t' →
      ∀ p ∈ [(inlTerm unitTerm, t), (inrTerm unitTerm, t')], Term.Ground p.2 := by
    intro t t' gt gt' p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact gt
    · exact gt'
  have hontoId : ∀ w, IsValue genSignature Fixtures.two w → ∃ p ∈ splitIdTwo, p.2 = w := by
    intro w hw
    rcases isValue_two_cases hw with rfl | rfl
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  have hontoSwap : ∀ w, IsValue genSignature Fixtures.two w → ∃ p ∈ splitSwapTwo, p.2 = w := by
    intro w hw
    rcases isValue_two_cases hw with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_self, rfl⟩
  refine ⟨inFragment_splitIdTwo, inFragment_splitSwapTwo, fun h => ?_, fun Asel hA X hX => ?_⟩
  · have h1 := functionOf_of_matched inFragment_splitIdTwo isValue_inl List.mem_cons_self
      (σ := Term.var) (Term.subst_var (inlTerm unitTerm))
    have h2 := functionOf_of_matched inFragment_splitSwapTwo isValue_inl List.mem_cons_self
      (σ := Term.var) (Term.subst_var (inlTerm unitTerm))
    rw [Term.subst_var] at h1 h2
    rw [h] at h1
    exact inlTerm_ne_inrTerm ((valueFunction_arrowRel inFragment_splitSwapTwo).2.2 _ _ _ h1 h2)
  · rcases hX with hT | ⟨c, G, hc, hG, rfl⟩
    · exact (multiplicityKernel_holds _ _ Asel hA _ _ inFragment_splitIdTwo inFragment_splitSwapTwo
        _ hT).mpr rfl
    · refine (splitMultiplicityAt_holds _ _ Asel hA _ _ inFragment_splitIdTwo
        inFragment_splitSwapTwo c G hc hG).mpr ?_
      obtain ⟨f⟩ := splitIndex_closedOnto (c := c) inFragment_splitIdTwo
        (hcl ground_inl ground_inr) hontoId hG
      obtain ⟨f'⟩ := splitIndex_closedOnto (c := c) inFragment_splitSwapTwo
        (hcl ground_inr ground_inl) hontoSwap hG
      have hm : ∀ j, MatchesAt splitIdTwo c j ↔ MatchesAt splitSwapTwo c j := by
        intro j
        constructor
        · rintro ⟨p, hp, hu⟩
          rcases getElem?_pair hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨_, rfl, hu⟩
          · exact ⟨_, rfl, hu⟩
        · rintro ⟨p, hp, hu⟩
          rcases getElem?_pair hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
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

end ContextualSufficiencyFull

end TranscendentalSyntax.MLL.CaseTyped
