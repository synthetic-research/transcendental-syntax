import Experiments.CaseTyped.ContextualSharing
import Experiments.CaseTyped.ContextualCutsProofs

/-!
# R_c⁺: the sharing under actual cut, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense (role
X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the three calibration statements of
`CaseTyped.ContextualSharing`, after the review of #572 (6187045648), next research item 3. Nothing
imports it, no statement of any module is changed here, and every declaration is in the namespace
`ContextualSharing`. **The three are proved as stated, and none was found false:
`duplicatesOffFragment`, `entryCutSharing` and `varPointSeparatorsSharing`.**

**What it proves.**
- *The bridge needs the fragment* (`duplicatesOffFragment_holds`): `[(x, x), (x, x)]` at `1 → 1`
  is not an arrow of the fragment, its two guards unifying (`caseConditions_of_inFragment`); it
  has the sharing of `[(x, x)]`, both having the one star `[+i(x), −o(x)]` up to renaming; and an
  equivalence of presentations of the two constellations would give a bijection of their
  positions, `Fin 2` against `Fin 1` (`positionsOccurrences`, `IndexBijection.eq_of_fin`).
- *The sharing is finer than the entry kernels before the cut* (`entryCutSharing_holds`): #572's
  pair `[(x, x)]` and `[(⋆, ⋆)]` at `1 → 1` are arrows of the fragment with one star each and one
  function, every arrow to `1` sending each value to `⋆`, so they agree in both entry kernels; and
  no renaming sends the variable output `x` to the closed `⋆`, so the sharings differ, and so do
  those of `h = [(inl x, x), (inr y, y)]` and `[(inl ⋆, ⋆), (inr ⋆, ⋆)]`, the presentations of
  their composites after `h` (`entryCutSeparator`).
- *#571's variable-point separators still apply, unchanged* (`varPointSeparatorsSharing_holds`):
  the output `x` of `[(x, x)]` against the closed `⋆` of `[(x, ⋆)]`, and the output `inl y` of
  `[(inl y, inl y), (inr z, inl ⋆)]` against the closed `inl ⋆` of both stars of
  `[(inl y, inl ⋆), (inr z, inl ⋆)]`: no renaming sends a term with a variable to a closed one.
  The separators themselves are #571's statements, proved in its calibration, and unchanged.

**Source contract.** The statements are `CaseTyped.ContextualSharing`'s; its source contract is
theirs. The facts used, none changed: from #564
(`CaseTyped.ContextualSufficiencyProofs`): `caseConditions_of_inFragment` and
`inFragment_of_caseConditions` (ll. 432 and 520); from #566
(`CaseTyped.ContextualSufficiencyKernels`): `starEntry_eq_iff` (l. 197); from #572
(`CaseTyped.ContextualCutsProofs`): `positionsOccurrences` (l. 585); `valueFunction_arrowRel`
(`CaseTyped.ArrowCategory`, l. 546); `eq_unitTerm_of_isValue_one`
(`CaseTyped.PointBiorthogonals`, l. 658); `inT_X` (`CaseTyped.CopyLawExecutions`, l. 583);
`sortInhabited_gen` (`CaseTyped.Sorts`, l. 961); `ground_of_isValue` (`CaseTyped.Grounding`,
l. 561); `LocalisedStellar.unifiable_X` (`LocalisedStellar.Core`, l. 514);
`Term.ground_iff_forall_not_hasVar` and `Term.HasVar.rename` (`TranscendentalSyntax.TermVariables`,
ll. 110 and 72); `IndexBijection.eq_of_fin` (`TranscendentalSyntax.CyclicCovers`, l. 80).

**What is not claimed.** That the sharing compresses anything, or that its congruence has a
converse; nothing beyond the fixtures named. The separators of #571 and #572 are as they prove them,
and are not restated.

**Choices made here.**
- *The fixtures* are #570's, #571's and #572's where they have them (`idOne`, `constOne`,
  `constGuardsTwo`, `sharedGuardsTwo`, `unitOne`, `forkTwoOne`, `unitForkTwoOne`), and one new
  presentation, `[(x, x), (x, x)]`, written inline.
- *Different sharings are shown at one star's output*: a star with a variable in its output is no
  variant of a star with a closed output (`starEntry_ne_of_ground`).
- *The private helpers copy, since calibration modules cannot be imported*: from #572's
  calibration, `ground_unit`, `unifiable_self`, `caseConditions_single`, `inT_X_at`,
  `inFragment_idOne`, `inFragment_unitOne`, `ground_inl` and `functionOf_eq_one`, the last itself
  #566's calibration's. `starEntry_ne_of_ground` and `sharing_ne` are new.

**Choice.** `duplicatesOffFragment_holds` and `entryCutSharing_holds` use `Classical.choice`,
through `caseConditions_of_inFragment` and `valueFunction_arrowRel`;
`varPointSeparatorsSharing_holds` rests on `propext` and `Quot.sound`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Calibration, proved:
`duplicatesOffFragment_holds` and `varPointSeparatorsSharing_holds` (G1.eqc, given S0.*);
`entryCutSharing_holds` (G1.comp, given S0.*). The private helpers have no rows.

**Imports.** `CaseTyped.ContextualSharing`, the statements; `CaseTyped.ContextualCutsProofs`, for
`positionsOccurrences`, and through it #564's and #566's lemmas and the regime's terms. The
calibration uses no lemma of `CaseTyped.ContextualSharingProofs`, so it does not import it
(`CheckImports`). Nothing imports this module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSharing

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyKernels
  ContextualSufficiencyFull ContextualCuts

/-! ## Terms, the fragment and the sharing: private helpers -/

section Helpers

/-- `⋆` is closed (a private helper; #572's calibration's, private there). -/
private theorem ground_unit : Term.Ground (unitTerm : Term signature) :=
  ground_of_isValue (S := genSignature) (τ := .one) InTWith.unit

/-- `inl ⋆` is closed (a private helper; #572's calibration's, private there). -/
private theorem ground_inl : Term.Ground (inlTerm unitTerm : Term signature) :=
  ground_of_isValue (InTWith.inl InTWith.unit : IsValue genSignature Fixtures.two _)

/-- A term unifies with itself (a private helper; #570's and #572's calibrations', private there).
-/
private theorem unifiable_self (t : Term signature) : LocalisedStellar.Unifiable t t :=
  ⟨Term.var, Term.var, rfl⟩

/-- **A presentation of one case whose guard matches every closed value** (a private helper; #572's
calibration's, private there). -/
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

/-- The variable `x : τ` (a private helper; #572's calibration's, private there). -/
private theorem inT_X_at (τ : CaseSort genSignature.Base) :
    InT genSignature (fun y => if y = 0 then some τ else none) τ X :=
  inT_X (sortInhabited_gen τ)

/-- `[(x, x)]` at `1 → 1` is an arrow of the fragment (a private helper; #572's calibration's,
private there). -/
private theorem inFragment_idOne : InFragment .one .one idOne :=
  inFragment_of_caseConditions (caseConditions_single (inT_X_at _) (inT_X_at _)
    (fun _ hx => hx) fun c _ => LocalisedStellar.unifiable_X c)

/-- `[(⋆, ⋆)]` at `1 → 1` is an arrow of the fragment (a private helper; #572's calibration's,
private there). -/
private theorem inFragment_unitOne : InFragment .one .one unitOne :=
  inFragment_of_caseConditions (caseConditions_single (Γ := fun _ => none) InTWith.unit
    InTWith.unit (fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp ground_unit x))
    fun c hc => by rw [eq_unitTerm_of_isValue_one hc]; exact unifiable_self _)

/-- **Every arrow to `1` has one function** (a private helper; #566's and #572's calibrations'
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

/-- **A star whose output has a variable is no variant of one whose output is closed** (a private
helper): a renaming of the first output keeps a variable (`Term.HasVar.rename`). -/
private theorem starEntry_ne_of_ground {p q : Term signature × Term signature} {x : Nat}
    (hx : p.2.HasVar x) (hq : Term.Ground q.2) : starEntry p ≠ starEntry q := fun he => by
  obtain ⟨ρ, -, h2⟩ := starEntry_eq_iff.mp he
  have hv := Term.HasVar.rename ρ.forward hx
  rw [h2] at hv
  exact Term.ground_iff_forall_not_hasVar.mp hq _ hv

/-- **A star of one presentation that is no variant of any star of another separates their
sharings** (a private helper). -/
private theorem sharing_ne {l l' : Cases} {p : Term signature × Term signature} (hp : p ∈ l)
    (h : ∀ q ∈ l', starEntry p ≠ starEntry q) : sharing l ≠ sharing l' := fun he => by
  obtain ⟨q, hq, hpq⟩ := Eq.mp (congrFun he _) ⟨p, hp, rfl⟩
  exact h q hq hpq

end Helpers

/-! ## The bridge needs the fragment -/

/-- **Off the fragment, one sharing does not give equivalent presentations, proved** (calibration;
ledger G1.eqc, given S0.*; the statement `duplicatesOffFragment`): the guards of `[(x, x), (x, x)]`
unify, against the fragment's conditions (`caseConditions_of_inFragment`); both presentations have
the one star `[+i(x), −o(x)]` up to renaming; and an equivalence of presentations would give a
bijection between the positions, `Fin 2` and `Fin 1` (`positionsOccurrences`,
`IndexBijection.eq_of_fin`). Choice: through `caseConditions_of_inFragment`. -/
theorem duplicatesOffFragment_holds : duplicatesOffFragment := by
  refine ⟨fun hf => ?_, ?_, ?_⟩
  · exact (caseConditions_of_inFragment hf).disjoint 0 1 (X, X) (X, X) rfl rfl (by decide)
      (LocalisedStellar.unifiable_X X)
  · funext s
    refine propext ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' : p = (X, X) := by
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact List.mem_singleton.mp hp
      exact ⟨(X, X), List.mem_singleton_self _, by rw [hp']⟩
    · rintro ⟨p, hp, rfl⟩
      rw [List.mem_singleton.mp hp]
      exact ⟨(X, X), List.mem_cons_self, rfl⟩
  · rintro ⟨e⟩
    exact absurd (IndexBijection.eq_of_fin (((positionsOccurrences [(X, X), (X, X)]).trans
      e.occurrence).trans (positionsOccurrences idOne).symm)) (by decide)

/-! ## The sharing is finer than the entry kernels before the cut -/

/-- **The sharing is finer than the entry kernels before the cut, proved** (calibration; ledger
G1.comp, given S0.*; the statement `entryCutSharing`): `[(x, x)]` and `[(⋆, ⋆)]` are arrows of the
fragment (`inFragment_of_caseConditions`), each with one star and the function sending every value
of `1` to `⋆` (`functionOf_eq_one`), so they agree in both entry kernels; the output `x` of the
first is no renaming of the closed `⋆` of the second, and the output `x` of `h`'s star `(inl x, x)`
none of the closed `⋆` of either star of `[(inl ⋆, ⋆), (inr ⋆, ⋆)]` (`starEntry_ne_of_ground`).
Choice: through `valueFunction_arrowRel`. -/
theorem entryCutSharing_holds : entryCutSharing := by
  have hfun : functionOf .one .one idOne = functionOf .one .one unitOne :=
    (functionOf_eq_one inFragment_idOne).trans (functionOf_eq_one inFragment_unitOne).symm
  refine ⟨inFragment_idOne, inFragment_unitOne, .inl ⟨rfl, rfl, hfun⟩, .inl ⟨rfl, rfl⟩,
    sharing_ne (p := (X, X)) List.mem_cons_self fun q hq => ?_,
    sharing_ne (p := (inlTerm X, X)) List.mem_cons_self fun q hq => ?_⟩
  · rw [List.mem_singleton.mp hq]
    exact starEntry_ne_of_ground (x := 0) rfl ground_unit
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact starEntry_ne_of_ground (x := 0) rfl ground_unit
    · rw [List.mem_singleton.mp hq]
      exact starEntry_ne_of_ground (x := 0) rfl ground_unit

/-! ## #571's variable-point separators still apply -/

/-- **#571's variable-point separators still apply, unchanged, proved** (calibration; ledger G1.eqc,
given S0.*; the statement `varPointSeparatorsSharing`): the star `[+i(x), −o(x)]` of `[(x, x)]` is
no renaming of `[+i(x), −o(⋆)]`, the only star of `[(x, ⋆)]`, its output having a variable and `⋆`
none; and the star `[+i(inl y), −o(inl y)]` of `[(inl y, inl y), (inr z, inl ⋆)]` is no renaming
of either star of `[(inl y, inl ⋆), (inr z, inl ⋆)]`, whose outputs are the closed `inl ⋆`
(`starEntry_ne_of_ground`). No choice. -/
theorem varPointSeparatorsSharing_holds : varPointSeparatorsSharing := by
  refine ⟨sharing_ne (p := (X, X)) List.mem_cons_self fun q hq => ?_, fun he =>
    sharing_ne (p := (inlTerm X, inlTerm X)) List.mem_cons_self (fun q hq => ?_) he.symm⟩
  · rw [List.mem_singleton.mp hq]
    exact starEntry_ne_of_ground (x := 0) rfl ground_unit
  · have hv : (inlTerm X : Term signature).HasVar 0 := ⟨⟨0, lt_arity_of_six_le (by decide)⟩, rfl⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact starEntry_ne_of_ground hv ground_inl
    · rw [List.mem_singleton.mp hq]
      exact starEntry_ne_of_ground hv ground_inl

end ContextualSharing

end TranscendentalSyntax.MLL.CaseTyped
