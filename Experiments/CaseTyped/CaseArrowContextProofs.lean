import Experiments.CaseTyped.CaseArrowContexts
import Experiments.CaseTyped.CoproductEtaProofs
import Experiments.CaseTyped.PairingContextLawProofs

/-!
# R_c⁺: the case-defined arrows up to the contextual relations, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the seven statements of
`CaseTyped.CaseArrowContexts`, after the review of #546 (review 6173378116), items 5 and 8: part
1, the terminal obstruction, and part 2, the η condition, on the case-defined arrows; and part 3,
the adequacy and the totality of the one-hole grammar extended with copairing. **All seven are
proved as stated, and none was found false: the review's conjecture, that #546's η criterion
holds on a case-defined arrow out of a sum exactly when no star relates inputs under both tags,
holds.** The fixtures are proved in `CaseTyped.CaseArrowContextCalibration`. No statement of
`CaseTyped.CaseArrowContexts`, #534, #537, #541 or #546 is changed here, and every declaration is
in the namespace `CaseArrowContexts`.

**What it proves.**
- *Part 1* (`not_universal_of_symm_trans`, `noUniversalCaseArrowFromTwo_holds`,
  `noTerminalCaseArrow_holds`, `unitTerminalOnlyUpToEquivC_holds`): a relation that is symmetric
  and transitive through the case-defined arrows, and does not relate two of them, has no
  universal arrow among them. At `2 → T`, the two arrows are #546's constant `x ↦ v` and its
  split, at `v` the standard value of `T`; the relations are `ContextEquiv` and
  `PairingContextEquiv`, each symmetric with no hypothesis and transitive through a per-star
  arrow under `HMGU`; and a case-defined arrow is a per-star arrow (`perStarArrow_of_rcShaped`).
- *Part 2, the review's sketch, checked* (`exists_varGuard_of_bothTags`,
  `eq_of_occurs_of_varGuard`, `starRelates_of_varGuard`, `oneTotalStar_of_not_tagConfined`,
  `not_tagConfined_of_oneTotalStar`, `etaCriterion_of_tagConfined`,
  `not_etaCriterion_of_not_tagConfined`, `caseArrowTagDichotomy_holds`,
  `caseArrowEtaTagConfinement_holds`): a star that relates an input under each tag has a typed
  guard of the sum sort with instances under both tags, which is a variable of the sum sort; a
  variable unifies with every payload, and the guards of two stars of a case-defined arrow do not
  unify, so that star is the only one; it relates every value of the sum; and at the generic
  pattern of `(B + C) × A` it is the sole star that hits, through both tags, so the criterion
  fails. A tag-confined arrow passes the criterion, case-defined or not. #546's (H3) and (H4)
  carry the iff to `SameJointHitting` and `PairingContextEquiv`.
- *Part 3* (`CopairContext.ofPairing`, `CopairContext.sends_ofPairing`,
  `CopairContext.respected_of_sends`, `CopairContext.exists_sends`, `copairContextAdequacy_holds`,
  `copairContextTotality_holds`): a relation that the six formers keep is kept by every context
  of the extended grammar, by induction on the context; the invariant on the per-star arrows is
  one (#546's `jointHittingGreatestWithCopairing`, clause 2), inside `≃_c`, which is soundness;
  #537's grammar is inside the extended one, with the same results, so the equivalence in every
  extended context gives `PairingContextEquiv`, and #541's completeness with closed endpoints
  gives the invariant back. Under `HMGU` every context has a result, a per-star arrow.

**Where `HMGU` and the atoms enter.** In part 1, `HMGU` enters the transitivity of the two
relations through the universal arrow (`contextEquiv_trans`; `pairingContextEquivTyped_holds`,
clause 3) and #546's separation (`constantSplitApart_holds`, clause 3): every clause but the
contrast's first, which is at `≃_c`. No atom of sort `1` and no atom of a product sort. In part 2,
`HMGU` and an atom of sort `A × (B + C)` or `(B + C) × A` enter the last clause of
`caseArrowEtaTagConfinement_holds` only, through #546's (H4); the iff with the criterion, the
dichotomy and the other clauses take neither. In part 3, `HMGU` and an atom of sort `B × A` or
`A × B` enter completeness only, through #541's reading context, and `HMGU` enters totality, for
the selected executions of #537's four formers; soundness, the comparison with #537's grammar and
the induction for a respected relation take neither.

**Source contract.** The statements are `CaseTyped.CaseArrowContexts`', from the review of #546
(review 6173378116), items 5 and 8, and the brief of this step (porter C5, wave 6 of #58's C3
programme), items 1 to 3; its source contract is theirs. The library facts used:
`perStarArrow_of_rcShaped` and `isAlternative_arrow_iff` (`CaseTyped.ArrowPlacement`, ll. 416 and
434); `SplitsWellShaped.disjoint` (`CaseTyped.Constellations`, l. 341); `inT_of_rayTyped`
(`CaseTyped.Constellations`, l. 222); `LocalisedStellar.unifiable_var`
(`LocalisedStellar.TestFrames`, l. 180); `contextEquiv_symm` and `contextEquiv_trans`
(`CaseTyped.ContextualCongruenceProofs`, ll. 3125 and 3135), `starRelates_iff_of_typed`
(l. 1135), `starRelates_of_closedSorted` (l. 677), `StarRelates.isValue` (l. 2256),
`keyedJoin_of_selected` (l. 754) and `exists_selected_perStar` (l. 1084), in the same module;
`exists_closedSorted_gen` (`CaseTyped.NegativeGuardProofs`, l. 254); `injTerm_inj`,
`subst_injTerm` and `exists_copairOf` (`CaseTyped.Coproducts`, ll. 308, 303 and 564);
`CoproductContexts.copairOf_perStarArrow_typing` (`CaseTyped.CoproductContextProofs`, l. 648);
`inT_genericPoint` and `instanceSet_genericPoint_iff` (`CaseTyped.Exactness`, ll. 196 and 201);
#537's `selectedPairingsExist_holds` (`CaseTyped.PairingContextProofs`, l. 1231), whose
`PairingContexts.Context.respected_of_sends` (l. 1694) the induction of part 3 follows; #541's
`pairingContextEquivTyped_holds` and `pairingContextCompletenessClosedEndpoints_holds`
(`CaseTyped.PairingContextReadingProofs`, ll. 1039 and 1147), whose
`PairingContextReading.exists_sends` (l. 945) the totality follows; and #546's
`constantSplitApart_holds`, `terminalForReadsUnit_holds`, `etaCriterionJointHitting_holds` and
`etaPairingContextEquiv_holds` (`CaseTyped.CoproductEtaProofs`, ll. 889, 799, 617 and 632) and
`PairingContextLaws.jointHittingGreatestWithCopairing_holds`
(`CaseTyped.PairingContextLawProofs`, l. 386).

**What is not claimed.**
- Anything beyond the statements proved. Part 1 is about the class of the case-defined arrows
  and two relations; part 2 is η for the supplied injections and copairing on the case-defined
  arrows. No category is constructed, and no terminal object or coproduct is refuted in one.
- That the iff of part 2 holds on the per-star arrows: it does not
  (`fixtureTwiceCriterion`, in the calibration); what it uses of a case-defined arrow is that
  two of its guards do not unify.
- That part 3's completeness holds at every assignment: it is full abstraction where the
  assignment has an atom of sort `B × A` or `A × B`. That the six formers keep the equivalence in
  every extended context is not stated: no context is plugged into another here.
- A count: "one star" is a star and no other, on the indices; "two" is two at least.
- A quotient type, an identity type, univalence, a context with more than one hole, or N.

**Choices made here.**
- *The abstract step of part 1 is a lemma of its own* (`not_universal_of_symm_trans`), with the
  symmetry and the transitivity through the class as hypotheses, so that the premises of each
  relation are discharged where they are used.
- *The closed value of `T` is `genValue T`*, the standard value of a generated type.
- *The failing pattern of part 2 is the variable of the product sort* `(B + C) × A`, the generic
  point, whose instances are all pairs of values: the sole star hits it through both tags.
- *A variable's unifier is the library's* (`LocalisedStellar.unifiable_var`); no helper is
  added for it.
- *Part 3's completeness goes through #537's grammar* (`CopairContext.ofPairing`), where #541's
  reading context is, and not through `RespectedBySixFormers` of the new relation, which would
  need contexts plugged into contexts: the reading context uses no copairing.

**Choice.** Of the 19 public declarations, these use `Classical.choice`: the three `_holds`
theorems of part 1, through #546's separation, the transitivity of the two relations and #529's
terminal object; `oneTotalStar_of_not_tagConfined`, whose step from "not confined" to a star
that relates both tags is classical, and through it `not_etaCriterion_of_not_tagConfined`,
`caseArrowTagDichotomy_holds` and `caseArrowEtaTagConfinement_holds`; and the five theorems of
part 3, through the execution predicates in `CopairContext.Sends`. The others use `propext` and
`Quot.sound` at most: `not_universal_of_symm_trans`, `exists_varGuard_of_bothTags`,
`eq_of_occurs_of_varGuard`, `starRelates_of_varGuard`, `not_tagConfined_of_oneTotalStar`,
`etaCriterion_of_tagConfined` and `CopairContext.ofPairing`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved: the seven
`_holds` theorems, with their statements' items and given ids. Support, proved:
`not_universal_of_symm_trans` (S0.interface); `exists_varGuard_of_bothTags`,
`starRelates_of_varGuard`, `oneTotalStar_of_not_tagConfined`,
`not_tagConfined_of_oneTotalStar`, `etaCriterion_of_tagConfined` and
`not_etaCriterion_of_not_tagConfined` (S0.sequent); `eq_of_occurs_of_varGuard` (S0.H3c);
`CopairContext.ofPairing`, `CopairContext.sends_ofPairing`, `CopairContext.respected_of_sends`
and `CopairContext.exists_sends` (S0.interface).

**Imports.** `CaseTyped.CaseArrowContexts`, for the statements; through it
`CaseTyped.CoproductEta`. `CaseTyped.CoproductEtaProofs`, for #546's proofs; through it
`CaseTyped.CoproductJointContextProofs`, `CaseTyped.PairingContextReadingProofs` (#541's typed
bundle and completeness) and `CaseTyped.ContextualCongruenceProofs` (#526's laws of
`ContextEquiv`). `CaseTyped.PairingContextLawProofs`, for #546's six formers. No calibration
module, and not `CaseTyped.ConstantArrowsAt` by its path.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CaseArrowContexts

/-! ## Part 1: no generated type is terminal for the case-defined arrows -/

section Terminal

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a t : Nat}

/-- **No universal arrow for a relation that is symmetric and transitive through the class, at
two arrows of the class that it does not relate** (support; ledger S0.interface; the review of
#546, item 5: "use typed symmetry/transitivity to contradict a common universal arrow"): if `R`
is symmetric, transitive through every case-defined arrow at `(a, t)`, and does not relate the
case-defined arrows `g₁` and `g₂`, then no case-defined arrow `f` at `(a, t)` has every
case-defined arrow related to it: `g₁` and `g₂` would be, and `g₁`, `f`, `g₂` would chain. The
premises are the hypotheses: no `HMGU` here, the relations' transitivity being where it enters.
No choice. -/
theorem not_universal_of_symm_trans
    {R : RawConstellation signature → RawConstellation signature → Prop}
    (hsymm : ∀ F F', R F F' → R F' F)
    (htrans : ∀ F F' F'', CaseArrow κ a t F' → R F F' → R F' F'' → R F F'')
    {g₁ g₂ : RawConstellation signature} (h₁ : CaseArrow κ a t g₁) (h₂ : CaseArrow κ a t g₂)
    (hne : ¬ R g₁ g₂) :
    ¬ ∃ f, CaseArrow κ a t f ∧ ∀ g, CaseArrow κ a t g → R g f :=
  fun ⟨f, hf, hall⟩ => hne (htrans g₁ f g₂ hf (hall g₁ h₁) (hsymm _ _ (hall g₂ h₂)))

end Terminal

/-- **No case-defined arrow from `2` is universal up to `ContextEquiv` or `PairingContextEquiv`,
proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`noUniversalCaseArrowFromTwo`). At `v = genValue T`, the standard closed value of `T`, #546's
`constantSplitApart_holds` gives the constant and its split, two case-defined arrows that are
neither `ContextEquiv` nor `PairingContextEquiv` under `HMGU`; then
`not_universal_of_symm_trans`, with the premises checked:
- a case-defined arrow is a per-star arrow at its typing: `perStarArrow_of_rcShaped`
  (`CaseTyped.ArrowPlacement`, l. 416), at the input's sort, from the arrow's R_c-shape;
- `ContextEquiv`: symmetric with no hypothesis (`contextEquiv_symm`), transitive through a
  per-star arrow under `HMGU`, at the sorted atoms `a` and `t` (`contextEquiv_trans`);
- `PairingContextEquiv`: symmetric with no hypothesis, transitive through a per-star arrow under
  `HMGU`, at sorted atoms (#541's `pairingContextEquivTyped_holds`, clauses 2 and 3). -/
theorem noUniversalCaseArrowFromTwo_holds : noUniversalCaseArrowFromTwo := by
  intro hMGU κ a t T ha ht
  obtain ⟨⟨h₁, h₂, -⟩, -, hsep⟩ :=
    CoproductEta.constantSplitApart_holds κ a t T (genValue T) ha ht (isValue_genValue T)
  obtain ⟨hnC, hnP⟩ := hsep hMGU
  have hper : ∀ {f : RawConstellation signature}, CaseArrow κ a t f → PerStarArrow κ a t f :=
    fun hf => perStarArrow_of_rcShaped ha hf.1.toRcShaped
  exact ⟨not_universal_of_symm_trans (fun _ _ h => contextEquiv_symm h)
      (fun _ _ _ hF' h h' => contextEquiv_trans hMGU ha ht (hper hF') h h') h₁ h₂ hnC,
    not_universal_of_symm_trans (fun F F' h => (pairingContextEquivTyped_holds κ).2.1 a t F F' h)
      (fun F F' F'' hF' h h' => (pairingContextEquivTyped_holds κ).2.2.1 hMGU a t _ _ F F' F''
        ha ht (hper hF') h h') h₁ h₂ hnP⟩

/-- **No generated type is terminal for the case-defined arrows, up to `ContextEquiv` or up to
`PairingContextEquiv`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; the statement `noTerminalCaseArrow`): `TerminalFor` read at the assignment
`arrowTyping 2 T`, from its atom `0` of sort `2` to its atom `1` of sort `T`, is refuted by
`noUniversalCaseArrowFromTwo_holds` there. One assignment, with an atom of sort `2` and one of
sort `T`, suffices; no other sort is asked. -/
theorem noTerminalCaseArrow_holds : noTerminalCaseArrow := fun hMGU T =>
  have h := noUniversalCaseArrowFromTwo_holds hMGU (arrowTyping Fixtures.two T) 0 1 T rfl rfl
  ⟨fun hT => h.1 (hT (arrowTyping Fixtures.two T) 0 1 Fixtures.two rfl rfl),
    fun hT => h.2 (hT (arrowTyping Fixtures.two T) 0 1 Fixtures.two rfl rfl)⟩

/-- **The contrast, proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; the statement `unitTerminalOnlyUpToEquivC`): #546's `terminalForReadsUnit_holds`, which is
#529's `toUnitArrow_terminal_at`, and `noTerminalCaseArrow_holds` at `1`. -/
theorem unitTerminalOnlyUpToEquivC_holds : unitTerminalOnlyUpToEquivC :=
  ⟨CoproductEta.terminalForReadsUnit_holds, fun hMGU => noTerminalCaseArrow_holds hMGU .one⟩

/-! ## Part 2: the η condition on the case-defined arrows -/

section Dichotomy

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B C : CaseSort genSignature.Base} {h : RawConstellation signature}

/-- **A star of a per-star arrow out of a sum that relates an input under each tag has a variable
of the sum sort for its guard** (support; ledger S0.sequent; the review of #546, item 5: "a
sum-typed variable guard can cover both tags"): the star's guard is a typed pattern of `B + C`
under the context that types the star (`inT_of_rayTyped`), and it has the two inputs for
instances (`starRelates_iff_of_typed`); a typed pattern of a sum is a variable of the sum sort,
`inl P₀` or `inr P₀`, and the last two have instances under one tag only (`injTerm_inj`). The
star's rays and typing context are returned with the variable. No choice. -/
theorem exists_varGuard_of_bothTags (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : PerStarArrow κ a b h) {k : Nat} {u₁ z₁ u₂ z₂ : Term signature}
    (h₁ : StarRelates κ a b h k (injTerm false u₁) z₁)
    (h₂ : StarRelates κ a b h k (injTerm true u₂) z₂) :
    ∃ (s : RawStar signature) (p q x : Nat) (t : Term signature) (Γ : SortCtx genSignature),
      h k = some s ∧
      h.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) (.var x)) ∧
      h.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) ∧
      (∀ j, RayTyped genSignature (arrowLocation κ a b) Γ (s.2 j)) ∧
      Γ x = some (.sum B C) := by
  obtain ⟨s, hs, -⟩ := id h₁
  obtain ⟨p, π, hp⟩ := hh.shape.input k h₁.occurs
  obtain ⟨q, t, hq⟩ := hh.shape.output k h₁.occurs
  obtain ⟨Γ, hΓ⟩ := hh.typed k s hs
  obtain ⟨jp, hjp, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  have hπ : InT genSignature Γ (.sum B C) π :=
    inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hjp ▸ hΓ jp)
  obtain ⟨σ₁, -, e₁, -⟩ :=
    (starRelates_iff_of_typed ha hb hh.shape hs hp hq hΓ _ _).mp h₁
  obtain ⟨σ₂, -, e₂, -⟩ :=
    (starRelates_iff_of_typed ha hb hh.shape hs hp hq hΓ _ _).mp h₂
  have hπ' := hπ
  unfold InT at hπ'
  cases hπ' with
  | var hv => exact ⟨s, p, q, _, t, Γ, hs, hp, hq, hΓ, hv.1⟩
  | inl hP =>
      exact absurd ((subst_injTerm σ₂ false _).symm.trans e₂)
        fun e => absurd (injTerm_inj e).1 (by decide)
  | inr hP =>
      exact absurd ((subst_injTerm σ₁ true _).symm.trans e₁)
        fun e => absurd (injTerm_inj e).1 (by decide)

/-- **A case-defined arrow one of whose guards is a variable has that star only** (support;
ledger S0.H3c; the review of #546, item 5: "disjointness precludes other inhabited guards"): two
distinct stars of an R_c-shaped arrow are alternatives of its split at the input
(`isAlternative_arrow_iff`), whose guards do not unify (`SplitsWellShaped.disjoint`), and a
variable unifies with every payload (`LocalisedStellar.unifiable_var`, the variables of the two
payloads being kept apart). So every star that occurs is the one whose guard is the variable. No
choice: whether two indices are equal is decidable. -/
theorem eq_of_occurs_of_varGuard (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : CaseArrow κ a b h) {k p x : Nat}
    (hp : h.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) (.var x)))
    {k' : Nat} (hk' : Occurs h k') : k' = k := by
  have hr := hh.1.toRcShaped
  have hk : Occurs h k := RawConstellation.isSome_of_rayRef hp
  refine Decidable.byContradiction fun hne => ?_
  obtain ⟨p', π', hp'⟩ := (perStarArrow_of_rcShaped ha hr).shape.input k' hk'
  have alt : IsAlternative (arrowLocation κ a b) h k (rootSite 0) :=
    (isAlternative_arrow_iff ha hb hr).mpr ⟨rfl, hk, k', hne, hk'⟩
  have alt' : IsAlternative (arrowLocation κ a b) h k' (rootSite 0) :=
    (isAlternative_arrow_iff ha hb hr).mpr ⟨rfl, hk', k, fun e => hne e.symm, hk⟩
  exact hr.splits.disjoint k k' (rootSite 0) alt alt' (fun e => hne e.symm) p p' (.var x) π' hp
    hp' (LocalisedStellar.unifiable_var x π')

/-- **A star whose guard is a variable of sort `D` relates every value of `D`** (support; ledger
S0.sequent; the review of #546, item 5: "if it covers all inputs"): for each closed value `v` of
`D`, a closed sorted substitution for the star's context, the generated types' values off the
variable and `v` at it (`exists_closedSorted_gen`), sends the guard to `v`
(`starRelates_of_closedSorted`). No choice. -/
theorem starRelates_of_varGuard (hh : PerStarArrow κ a b h) {k p q x : Nat}
    {s : RawStar signature} {t : Term signature} {Γ : SortCtx genSignature}
    {D : CaseSort genSignature.Base} (hs : h k = some s)
    (hp : h.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) (.var x)))
    (hq : h.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t))
    (hΓ : ∀ j, RayTyped genSignature (arrowLocation κ a b) Γ (s.2 j)) (hx : Γ x = some D)
    {v : Term signature} (hv : IsValue genSignature D v) : ∃ z, StarRelates κ a b h k v z := by
  obtain ⟨θ, hθ⟩ := exists_closedSorted_gen Γ
  have hσ : ClosedSorted genSignature Γ (fun n => if n = x then v else θ n) := by
    intro n s' hn
    by_cases hnx : n = x
    · subst hnx
      obtain rfl : D = s' := Option.some.inj (hx.symm.trans hn)
      show IsValue genSignature D (if n = n then v else θ n)
      rw [ite_eq_left rfl]
      exact hv
    · show IsValue genSignature s' (if n = x then v else θ n)
      rw [ite_eq_right hnx]
      exact hθ n s' hn
  have hr := starRelates_of_closedSorted hh.shape hs hp hq hΓ hσ
  have e : Term.subst (fun n => if n = x then v else θ n) (.var x) = v := ite_eq_left rfl
  rw [e] at hr
  exact ⟨_, hr⟩

/-- **A case-defined arrow out of a sum that is not tag-confined has one star, which relates
every input** (support; ledger S0.sequent; the review of #546, item 5): some star relates an
input under each tag; its guard is a variable of the sum sort (`exists_varGuard_of_bothTags`);
so it is the only star (`eq_of_occurs_of_varGuard`) and relates every value of the sum
(`starRelates_of_varGuard`). Classical in the step from "not confined" to the star. -/
theorem oneTotalStar_of_not_tagConfined (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : CaseArrow κ a b h) (hn : ¬ TagConfined κ a b h) :
    OneTotalStar κ a b (.sum B C) h := by
  have hp := perStarArrow_of_rcShaped ha hh.1.toRcShaped
  obtain ⟨k, ⟨u₁, z₁, h₁⟩, ⟨u₂, z₂, h₂⟩⟩ : ∃ k, (∃ u z, StarRelates κ a b h k (injTerm false u) z) ∧
      ∃ u z, StarRelates κ a b h k (injTerm true u) z :=
    Classical.byContradiction fun hno => hn fun k hk => hno ⟨k, hk⟩
  obtain ⟨s, p, q, x, t, Γ, hs, hpx, hq, hΓ, hx⟩ := exists_varGuard_of_bothTags ha hb hp h₁ h₂
  exact ⟨k, h₁.occurs, fun k' hk' => eq_of_occurs_of_varGuard ha hb hh hpx hk',
    fun v hv => starRelates_of_varGuard hp hs hpx hq hΓ hx hv⟩

/-- **One star that relates every value of the sum is not tag-confined** (support; ledger
S0.sequent): it relates `inl` of `genValue B` and `inr` of `genValue C`, the generated types being
inhabited. For every constellation. No choice. -/
theorem not_tagConfined_of_oneTotalStar (h₁ : OneTotalStar κ a b (.sum B C) h) :
    ¬ TagConfined κ a b h := fun hc =>
  let ⟨k, _, _, hall⟩ := h₁
  let ⟨z₁, r₁⟩ := hall (injTerm false (genValue B)) (.inl (isValue_genValue B))
  let ⟨z₂, r₂⟩ := hall (injTerm true (genValue C)) (.inr (isValue_genValue C))
  hc k ⟨⟨_, z₁, r₁⟩, ⟨_, z₂, r₂⟩⟩

/-- **A tag-confined arrow passes #546's criterion** (support; ledger S0.sequent): the obstruction
asks a star that hits a pattern through both tags, so one that relates an input under each tag.
For every constellation, case-defined or not. No choice. -/
theorem etaCriterion_of_tagConfined (hc : TagConfined κ a b h) :
    CoproductEta.EtaCriterion κ a b h :=
  fun _ _ _ _ _ _ _ _ ⟨k, ⟨u, z, _, r⟩, ⟨u', z', _, r'⟩, _⟩ => hc k ⟨⟨u, z, r⟩, ⟨u', z', r'⟩⟩

/-- **A case-defined arrow out of a sum that is not tag-confined fails #546's criterion**
(support; ledger S0.sequent; the review of #546, item 5: "Keep this a conjecture until
checked"): it has one star, which relates every input (`oneTotalStar_of_not_tagConfined`); at the
generic pattern of `(B + C) × A`, the variable of the product sort, whose instances are every pair
of values, that star hits through `inl` and through `inr`, and it is the only star, so the only
one that hits (`CoproductEta.SoleStarThroughBothTags`). -/
theorem not_etaCriterion_of_not_tagConfined (ha : κ a = some (.sum B C)) (hb : κ b = some A)
    (hh : CaseArrow κ a b h) (hn : ¬ TagConfined κ a b h) :
    ¬ CoproductEta.EtaCriterion κ a b h := by
  have hp := perStarArrow_of_rcShaped ha hh.1.toRcShaped
  obtain ⟨k, -, hsole, hall⟩ := oneTotalStar_of_not_tagConfined ha hb hh hn
  intro hcrit
  obtain ⟨z₁, r₁⟩ := hall (injTerm false (genValue B)) (.inl (isValue_genValue B))
  obtain ⟨z₂, r₂⟩ := hall (injTerm true (genValue C)) (.inr (isValue_genValue C))
  have inst : ∀ {x z : Term signature}, StarRelates κ a b h k x z →
      InstanceSet genSignature (genericCtx (.prod (.sum B C) A)) (.var 0) (pairTerm x z) :=
    fun r => (instanceSet_genericPoint_iff (sortInhabited_gen _) _).mpr
      (.pair (r.isValue ha hb hp.shape).1 (r.isValue ha hb hp.shape).2)
  exact hcrit A B C ha hb _ _ (inT_genericPoint (sortInhabited_gen _))
    ⟨k, ⟨_, _, inst r₁, r₁⟩, ⟨_, _, inst r₂, r₂⟩, fun k' ⟨_, _, _, r⟩ => hsole k' r.occurs⟩

end Dichotomy

/-- **The dichotomy, proved** (generated; ledger G1.comp, given S0.*; the statement
`caseArrowTagDichotomy`): `oneTotalStar_of_not_tagConfined` and
`not_tagConfined_of_oneTotalStar`. -/
theorem caseArrowTagDichotomy_holds : caseArrowTagDichotomy :=
  fun _ _ _ _ _ _ ha hb _ hh =>
    ⟨oneTotalStar_of_not_tagConfined ha hb hh, not_tagConfined_of_oneTotalStar⟩

/-- **The η condition on the case-defined arrows, proved: the conjecture holds as stated**
(generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`caseArrowEtaTagConfinement`). The first clause: `etaCriterion_of_tagConfined` and, by
contradiction, `not_etaCriterion_of_not_tagConfined`. The others: #546's (H3)
(`etaCriterionJointHitting_holds`) and (H4) (`etaPairingContextEquiv_holds`), read through the
first, a case-defined arrow being a per-star arrow (`perStarArrow_of_rcShaped`). `HMGU` and the
product atom enter the last clause only, through (H4)'s completeness. -/
theorem caseArrowEtaTagConfinement_holds : caseArrowEtaTagConfinement := by
  intro κ a b A B C ha hb h hh
  have hp := perStarArrow_of_rcShaped ha hh.1.toRcShaped
  have hiff : CoproductEta.EtaCriterion κ a b h ↔ TagConfined κ a b h :=
    ⟨fun hc => Classical.byContradiction fun hn =>
      not_etaCriterion_of_not_tagConfined ha hb hh hn hc, etaCriterion_of_tagConfined⟩
  refine ⟨hiff, fun E₁ E₂ F h₁ h₂ hF => ?_⟩
  obtain ⟨hS, -⟩ :=
    CoproductEta.etaCriterionJointHitting_holds κ a b A B C ha hb h E₁ E₂ F hp h₁ h₂ hF
  obtain ⟨hsound, hcomplete⟩ :=
    CoproductEta.etaPairingContextEquiv_holds κ a b A B C ha hb h E₁ E₂ F hp h₁ h₂ hF
  exact ⟨hS.trans hiff, fun hc => hsound (hiff.mpr hc),
    fun hMGU d hd hP => hiff.mp (hcomplete hMGU d hd hP)⟩

/-! ## Part 3: the one-hole grammar extended with copairing -/

section Grammar

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {F F' : RawConstellation signature}

/-- **#537's contexts, as contexts of the extended grammar** (support; ledger S0.interface): each
former of `PairingContexts.Context` read as the same former of `CopairContext`, with its typing,
the hole kept. So the extended grammar contains the old one. -/
def CopairContext.ofPairing :
    {a' b' : Nat} → PairingContexts.Context κ a b a' b' → CopairContext κ a b a' b'
  | _, _, .hole => .hole
  | _, _, .compLeft x U p hx hp C => .compLeft x U p hx hp (CopairContext.ofPairing C)
  | _, _, .compRight c V h hc hh C => .compRight c V h hc hh (CopairContext.ofPairing C)
  | _, _, .pairLeft c d B' V G hb hc hd hG C =>
      .pairLeft c d B' V G hb hc hd hG (CopairContext.ofPairing C)
  | _, _, .pairRight c d B' V G hb hc hd hG C =>
      .pairRight c d B' V G hb hc hd hG (CopairContext.ofPairing C)

/-- **An old context and its image send an arrow to the same constellations** (support; ledger
S0.interface): by induction on the context, each former's results being the same execution's.
No choice beyond the execution predicates'. -/
theorem CopairContext.sends_ofPairing :
    ∀ {a' b' : Nat} (C : PairingContexts.Context κ a b a' b') {E : RawConstellation signature},
      (CopairContext.ofPairing C).Sends F E ↔ C.Sends F E := by
  intro a' b' C
  induction C with
  | hole => exact fun {_} => Iff.rfl
  | compLeft x U p hx hp C ih => exact fun {_} => exists_congr fun _ => and_congr ih Iff.rfl
  | compRight c V h hc hh C ih => exact fun {_} => exists_congr fun _ => and_congr ih Iff.rfl
  | pairLeft c d B' V G hb hc hd hG C ih =>
      exact fun {_} => exists_congr fun _ => and_congr ih Iff.rfl
  | pairRight c d B' V G hb hc hd hG C ih =>
      exact fun {_} => exists_congr fun _ => and_congr ih Iff.rfl

/-- **A relation that the six formers keep is kept by every context of the extended grammar**
(support; ledger S0.interface): if `R` is of #546's `PairingContextLaws.RespectedBySixFormers`
and relates `F` and `F'` at `(a, b)`, it relates every result of `F` and every result of `F'` in
every context of `CopairContext`. By induction on the context, one clause of
`RespectedBySixFormers` for each former, as #537's `PairingContexts.Context.respected_of_sends`
for four. Nothing is asked of `F` and `F'`, and no `HMGU`. -/
theorem CopairContext.respected_of_sends
    {R : Nat → Nat → RawConstellation signature → RawConstellation signature → Prop}
    (hR : PairingContextLaws.RespectedBySixFormers κ R) (h : R a b F F') :
    ∀ {a' b' : Nat} (C : CopairContext κ a b a' b') {D D' : RawConstellation signature},
      C.Sends F D → C.Sends F' D' → R a' b' D D' := by
  intro a' b' C
  induction C with
  | hole =>
      intro D D' hD hD'
      have e : D = F := hD
      have e' : D' = F' := hD'
      rw [e, e']
      exact h
  | compLeft x' U p hx hp C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      exact hR.1.1.2.1 _ _ _ U p E₁ E₁' D D' hx hp (ih h₁ h₁') hD hD'
  | compRight c V g hc hh C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      exact hR.1.1.2.2 _ _ _ V g E₁ E₁' D D' hc hh (ih h₁ h₁') hD hD'
  | pairLeft c d B' V G hb hc hd hG C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      exact hR.1.2.1 _ _ c d B' V G E₁ E₁' D D' hb hc hd hG (ih h₁ h₁') hD hD'
  | pairRight c d B' V G hb hc hd hG C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      exact hR.1.2.2 _ _ c d B' V G E₁ E₁' D D' hb hc hd hG (ih h₁ h₁') hD hD'
  | copairLeft c e B₀ C₀ g ha hc he hg C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      exact hR.2.1 _ _ c e B₀ C₀ g E₁ E₁' D D' ha hc he hg (ih h₁ h₁') hD hD'
  | copairRight c e B₀ C₀ g ha hc he hg C ih =>
      rintro D D' ⟨E₁, h₁, hD⟩ ⟨E₁', h₁', hD'⟩
      exact hR.2.2 _ _ c e B₀ C₀ g E₁ E₁' D D' ha hc he hg (ih h₁ h₁') hD hD'

/-- **Every context of the extended grammar has a result at a per-star arrow between generated
types, and that result is one, with principal unifiers** (support; ledger S0.interface): under
`HMGU`, by induction on the context, as #541's `PairingContextReading.exists_sends`. A composition
has a selected composite (`exists_selected_perStar`), a per-star arrow (`keyedJoin_of_selected`);
a pairing has a selected pairing, one (`selectedPairingsExist_holds`); and a copairing exists with
no hypothesis (`exists_copairOf`) and is one at the sum (`copairOf_perStarArrow_typing`). `HMGU`
is the hypothesis of existence at the four formers of #537. -/
theorem CopairContext.exists_sends (hMGU : HMGU) {A B : CaseSort genSignature.Base}
    (ha : κ a = some A) (hb : κ b = some B) (hF : PerStarArrow κ a b F) :
    ∀ {a' b' : Nat} (C : CopairContext κ a b a' b'), ∃ E, C.Sends F E ∧
      ∃ A' B', κ a' = some A' ∧ κ b' = some B' ∧ PerStarArrow κ a' b' E := by
  intro a' b' C
  induction C with
  | hole => exact ⟨F, rfl, A, B, ha, hb, hF⟩
  | compLeft x' U p hx hp C ih =>
      obtain ⟨E₁, h₁, A', B', ha', hb', hE₁⟩ := ih
      obtain ⟨E, hE⟩ := exists_selected_perStar hMGU hx ha' hb' hp hE₁
      exact ⟨E, ⟨E₁, h₁, hE⟩, U, B', hx, hb', (keyedJoin_of_selected hx ha' hb' hp hE₁ hE).1⟩
  | compRight c V g hc hh C ih =>
      obtain ⟨E₁, h₁, A', B', ha', hb', hE₁⟩ := ih
      obtain ⟨E, hE⟩ := exists_selected_perStar hMGU ha' hb' hc hE₁ hh
      exact ⟨E, ⟨E₁, h₁, hE⟩, A', V, ha', hc, (keyedJoin_of_selected ha' hb' hc hE₁ hh hE).1⟩
  | pairLeft c d B'' V G hb'' hc hd hG C ih =>
      obtain ⟨E₁, h₁, A', B', ha', -, hE₁⟩ := ih
      obtain ⟨hex, hall⟩ := selectedPairingsExist_holds κ _ _ c d A' B'' V ha' hb'' hc hd E₁ G
        hE₁ hG
      obtain ⟨E, hE⟩ := hex hMGU
      exact ⟨E, ⟨E₁, h₁, hE⟩, A', .prod B'' V, ha', hd, (hall E hE).1⟩
  | pairRight c d B'' V G hb'' hc hd hG C ih =>
      obtain ⟨E₁, h₁, A', B', ha', -, hE₁⟩ := ih
      obtain ⟨hex, hall⟩ := selectedPairingsExist_holds κ _ c _ d A' V B'' ha' hc hb'' hd G E₁
        hG hE₁
      obtain ⟨E, hE⟩ := hex hMGU
      exact ⟨E, ⟨E₁, h₁, hE⟩, A', .prod V B'', ha', hd, (hall E hE).1⟩
  | copairLeft c e B₀ C₀ g ha₀ hc he hg C ih =>
      obtain ⟨E₁, h₁, -, B', -, hb', hE₁⟩ := ih
      obtain ⟨E, hE⟩ := exists_copairOf (rootSite 0) E₁ g
      exact ⟨E, ⟨E₁, h₁, hE⟩, .sum B₀ C₀, B', he, hb',
        CoproductContexts.copairOf_perStarArrow_typing ha₀ hb' hc hb' he hb' hE₁ hg hE⟩
  | copairRight c e B₀ C₀ g ha₀ hc he hg C ih =>
      obtain ⟨E₁, h₁, -, B', -, hb', hE₁⟩ := ih
      obtain ⟨E, hE⟩ := exists_copairOf (rootSite 0) g E₁
      exact ⟨E, ⟨E₁, h₁, hE⟩, .sum C₀ B₀, B', he, hb',
        CoproductContexts.copairOf_perStarArrow_typing hc hb' ha₀ hb' he hb' hg hE₁ hE⟩

end Grammar

/-- **Adequacy of the grammar with copairing, proved** (generated; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the statement `copairContextAdequacy`).
1. *Soundness*: the invariant, restricted to the per-star arrows between generated types, is
   kept by the six formers (#546's `jointHittingGreatestWithCopairing_holds`, clause 2), so by
   every context of the extended grammar (`CopairContext.respected_of_sends`), and lies inside
   `≃_c` (#537's (J2), the first clause of `RespectedInsideEquivC`). No hypothesis.
2. *The old grammar is inside*: each context of #537's grammar is one of the extended grammar
   with the same results (`CopairContext.ofPairing`, `CopairContext.sends_ofPairing`). No
   hypothesis.
3. *Completeness*: by 2, then #541's `pairingContextCompletenessClosedEndpoints_holds`, under
   `HMGU` and with an atom of sort `B × A` or `A × B`. The reading context uses no copairing. -/
theorem copairContextAdequacy_holds : copairContextAdequacy := by
  intro κ a b A B ha hb F F' hF hF'
  have hR := (PairingContextLaws.jointHittingGreatestWithCopairing_holds κ).2.1
  have toPairing : CopairContextEquiv κ a b F F' → PairingContextEquiv κ a b F F' :=
    fun h a' b' C E E' hE hE' => h a' b' (CopairContext.ofPairing C) E E'
      ((CopairContext.sends_ofPairing C).mpr hE) ((CopairContext.sends_ofPairing C).mpr hE')
  exact ⟨fun hSJ a' b' C E E' hE hE' => hR.1.1.1 a' b' E E'
      (CopairContext.respected_of_sends hR ⟨⟨A, ha⟩, ⟨B, hb⟩, hF, hF', hSJ⟩ C hE hE'),
    toPairing, fun hMGU d hd hC => pairingContextCompletenessClosedEndpoints_holds κ a b d A B
      ha hb hd F F' hF hF' hMGU (toPairing hC)⟩

/-- **Totality and closure of the grammar with copairing, proved** (generated; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU; the statement `copairContextTotality`):
`CopairContext.exists_sends`. -/
theorem copairContextTotality_holds : copairContextTotality :=
  fun hMGU _ _ _ _ _ ha hb _ hF _ _ C => CopairContext.exists_sends hMGU ha hb hF C

end CaseArrowContexts

end TranscendentalSyntax.MLL.CaseTyped
