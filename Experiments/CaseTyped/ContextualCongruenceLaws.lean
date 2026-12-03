import Experiments.CaseTyped.ContextualCongruenceProofs

/-!
# R_c⁺: the contextual congruence of per-star arrows, its laws

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module holds the follow-ups that the review of #526 lists
for the contextual congruence track (`CaseTyped.ContextualCongruence`, with its proofs in
`CaseTyped.ContextualCongruenceProofs`), in its items 7, 8 and 9. Everything here is derived from
that track's theorems and the library's: no statement of the track's three modules changes, and no
pole, observation or execution is defined. The calibrations are in
`CaseTyped.ContextualCongruenceLawsCalibration`.

**What it proves.**
- *One bundled theorem* (`contextEquiv_greatestCongruence`; the review's item 7): on the per-star
  arrows between generated types, context equivalence lies inside `≃_c`, is reflexive, symmetric
  and, under `HMGU`, transitive; under `HMGU` composition by the selected execution respects it,
  one side at a time and both at once; it contains every relation inside `≃_c` that composition
  respects (`RespectedInsideEquivC`), with neither `HMGU` nor an atom of sort `1`; and the same
  capped hitting function gives it, with neither, and is equivalent to it under `HMGU` with an atom
  of sort `1`. Each clause carries the hypotheses it takes and no other. Under `HMGU`, context
  equivalence on those arrows (`PerStarContextEquiv`) is itself one of the relations that it
  contains, so it is the greatest of them there.
- *Associativity up to context equivalence* (`contextEquiv_bracketings`; item 7): any supplied
  selected executions of the two bracketings of three per-star arrows are context-equivalent, and
  have the same capped hitting function, with no `HMGU`.
- *The masked-branch lemma* (`contextEquiv_of_maskedBranch`, from `contextEquiv_of_maskedStar` and
  `pointCover_of_maskedStar`; item 8): a star each of whose pairs two distinct other stars relate
  can be added to a per-star arrow, or removed from it, without leaving its context-equivalence
  class; in particular a star whose relation lies inside those of two distinct other stars. T5,
  a further copy of a repeated star, and the track's third fixture are instances.
- *What the selection does* (`selected_perStar_cases`, `selected_eq_empty_iff`): the selected
  composites of two per-star arrows are the ordinary composites when each has a star, and the empty
  constellation alone otherwise; and a selected composite has no star iff no star of the first
  factor relates a value to one that a star of the second relates on.
- *Anti-unifiers up to their instances* (`IsAntiUnifier.instanceSet_iff`; item 2): two
  anti-unifiers of the same two values have the same instances. Nothing is said of their syntax.
- *Tables of typed rows* (`perStarArrow_rowTable_of_typed`, `starRelates_rowTable_iff`,
  `starRelates_rowTable_value_iff`): H3c's `rowTable`, with rows that are typed patterns, is a
  per-star arrow whose stars' relations are read row by row. Unlike `groundSplit`, a table may
  give one guard two outputs, which the pair of the product-context note needs.
- *What each clause of the pole does* (`overlap_rejected_by_universe`,
  `not_equivC_empty_of_not_splitsWellShaped`; item 9). `P_sh` is two clauses: the pair is in the
  universe, and its diagrams form one shadow class. A per-star arrow two of whose stars relate one
  input has exactly one shadow class against the point of that input, as an arrow with one star
  there has, and fails that test, and every other, by the universe clause alone: H3_c's split
  condition. So the pole's "several" is the universe's, and its shadow count does not tell one
  star from two. And the empty constellation is not `≃_c` to such an arrow, which the
  product-context note leaves without a theorem.
- *Soundness of the hitting function, before the pole reads it*
  (`sameHitsAtPoints_of_sameHitting`; item 9): two per-star arrows with the same capped hitting
  function hit alike the windows of pairs and of inputs (`SameHitsAtPoints`), and so do their
  selected composites in every left, right and two-sided context. The statement names no test, no
  `P_sh` and no `≃_c`. Mathematically, T6 is this statement followed by
  `equivC_of_sameHitsAt_points`; T6's own proof is unchanged, and does not call this theorem.
- *Ordinary execution where no factor is empty* (`keyedJoin_of_composite`; item 9): with a star in
  each factor, an ordinary composite of per-star arrows is a per-star arrow and a keyed join, with
  no selection.

**What the track uses of the split condition, of D1-b and of the selection** (the review's item 9:
"the 0/1/many distinction in C1 is driven by supplied H3c split condition and selected cut, not
newly derived identity or multiplicity from the shadow pole alone. Prove independence/scope of
these premises"). Read off the proof terms of the built modules: a declaration *uses* a fact when
its proof names it, and *rests on* it when it reaches it through other declarations of the
track's modules. `CaseTyped.ContextualCongruenceProofs` has 131 public declarations. The counts
are references in the proof terms as built at the head db86bf50, read by the scripts `deps.lean`,
`depsum.py` and `deps_raw.lean` of the porter's notes. They are not statements of logical
independence, and no check maintains them: a refactoring can change them with no change of meaning.
- *The split condition*, H3_c (i). An arrow with ill-shaped splits is rejected through HD4a's
  `not_psh_of_not_splitsWellShaped` and `equivC_of_not_splitsWellShaped`, and, once, through D1-a
  (`rcShaped_of_arrowSequent`: a member's splits are well-shaped). Four lemmas of that module use
  these: `equivC_of_poleView` (two arrows with ill-shaped splits are `≃_c`, their relations not
  being compared), `guardSeparatedAt_of_covers` (T3's second composite fails every test),
  `not_equivC_of_rcShaped_of_not_splitsWellShaped` and `sameHitsAt_unit_of_equivC` (the pole
  tells "several" from "one" and from "none"; it is the one that uses D1-a so). On the other
  side, an arrow with a star and no two stars at one input is shown to meet the condition, with
  the rest of R_c-shapedness, by `rcShaped_of_no_overlap`, before D1-b or membership is applied
  to it (`equivC_of_poleView`, `guardSeparation_core`, `unit_arrow_cases`). Seventeen more
  lemmas rest on the four. Through `equivC_of_poleView`: the lemmas whose conclusion is `≃_c` or
  a context equivalence (`equivC_of_pointCover`, `equivC_of_sameHitsAt_points`,
  `contextEquiv_of_pointCover`, `equivC_selected_right_of_pointCover`,
  `contextEquiv_of_sameRel_sameGuards`, `contextEquiv_refl`, T2, T4, T5, T6 and T8,
  `contextEquiv_iff_sameHitting`, `contextEquiv_selected_left`, `contextEquiv_selected_right`,
  `contextEquiv_selected`). Through the second and the fourth: T3 and T7. So do the three
  fixtures. The other 110 declarations rest on none of the four: T1 with its support, the keyed
  join (`keyedJoin_of_selected`), covering and its composition (`pointCover_composite`,
  `pointCover_bracketings`, `sameHitting_of_pointCover`), existence, the counting step and the
  windows, `hits_between_oneStars`, `unit_arrow_cases`, `psh_empty_point`, `contextEquiv_symm`,
  `contextEquiv_trans` and `contextEquiv_of_respected`. Four of these derive that a split is
  ill-shaped and conclude nothing of the pole from it (`not_splitsWellShaped_of_starRelates`,
  `splitsWellShaped_iff_admitsInput_apart`, `guardSeparation_core`, `unit_arrow_cases`).
- *D1-b* (`equivC_iff_arrowRel`), where the count of shadow classes enters: `equivC_of_poleView`
  uses it for two R_c-shaped arrows, and `contextCharacterisationShaped_holds` (T4) for `SameRel`
  from `≃_c`. Fourteen lemmas rest on it, the seventeen above without T3, T7 and T4, and two of
  the fixtures. D-1 (`psh_graphProbe_iff`) is used once, by
  `not_equivC_of_rcShaped_of_not_splitsWellShaped`, on which T4 rests.
- *Where each theorem meets the pole.* Each soundness proof is a statement about the stars'
  relations, which names no test, followed by one reading by the pole. T2, T5 and T8, and the
  masked-branch lemmas here: mutual covering, kept by composition (`pointCover_composite`), then
  `equivC_of_pointCover`. T6: `sameHitsAtPoints_of_sameHitting`, then
  `equivC_of_sameHitsAt_points`. Both readings are `equivC_of_poleView`, whose three cases take
  nothing (both empty), the split condition alone (both ill-split) and D1-b (both R_c-shaped).
  T3: `guardSeparation_core` gives one star against two at one input; the pole then makes a
  member of the first (`arrowSequent_iff_rcShaped_exhaustiveAt`) and rejects the second by the
  split condition. T7: `hits_between_oneStars` counts stars; `sameHitsAt_unit_of_equivC` then
  tells none, one and several apart, by a point test, by membership and by the split condition.
  The proofs of `keyedJoin_of_selected`, `pointCover_composite`, `pointCover_bracketings`,
  `hits_between_oneStars` and `sameHitsAtPoints_of_sameHitting` reach neither `P_sh` nor `≃_c`,
  even through the library's own proofs.
- *The selection.* Empty absorption (`selectedEmptyAbsorbs_holds`) is used by
  `keyedJoin_of_selected` and `exists_selected_of_not_occurs`, and nonempty conservativity
  (`selectedConservativeNonempty_holds`) by `keyedJoin_of_selected` and
  `exists_selected_of_occurs`. Twenty-three lemmas rest on both, through the keyed join or the
  existence lemmas: every statement about a composite; and the three fixtures. With a star in
  each factor the selected execution is ordinary execution, so each of these holds of the
  ordinary composites of two such arrows (`keyedJoin_of_composite`). Absorption is needed where a
  factor has no star, which happens in a two-sided context as soon as the first composite is
  empty, though every arrow has a star (`calIncompatibleJoin`, in the calibration module). Under
  ordinary execution a cut with an empty factor keeps a star, with a frozen cut ray (H3b's
  fixtures in `CaseTyped.EmptyTypeCalibration`, and `Fixtures.selectedConservativeNeedsStars_holds`
  in `CaseTyped.CutDischargeCalibration`), where the selected composite has none.
- *In this module*, of its 19 public declarations: the bundled theorem, associativity and
  `contextEquiv_of_maskedStar` with its corollary rest on the split condition, on D1-b and on
  both facts about the selection; `sameHitsAtPoints_of_sameHitting`, `selected_eq_empty_iff` and
  `keyedJoin_of_composite` on the two facts about the selection alone, which
  `selected_perStar_cases` states; `overlap_rejected_by_universe` and
  `not_equivC_empty_of_not_splitsWellShaped` use the split condition and no fact about
  composites; the other nine rest on none of these.

**Source contract.**
- The review of #526 (review 6164129859), whose follow-ups these are.
  - Item 7: "Recommend one bundled theorem restricted to typed PerStarArrow homs, combining
    equivalence, closure, inclusion in EquivC and greatestness; the current separate results
    suffice."
  - Item 1: "The iff needs HMGU and a unit atom; soundness does not. The greatest-congruence
    result itself does not need the unit atom. Keep these qualifications wherever the abstract
    result is summarized."
  - Item 7: "Also expose associativity up to ContextEquiv directly from pointCover_bracketings +
    contextEquiv_of_pointCover (no global HMGU for supplied bracketings)".
  - Item 8: "Add a general masked-branch lemma (T relation contained in two distinct existing
    stars)".
  - Item 3: "Empty-factor absorption is handled separately, and nonempty incompatible factors are
    allowed to have no output occurrence."
  - Item 2: "avoid claiming a unique syntactic normal form or a general syntactic MGU."
  - Item 9: "A key foundational caveat: the 0/1/many distinction in C1 is driven by supplied H3c
    split condition and selected cut, not newly derived identity or multiplicity from the shadow
    pole alone. Prove independence/scope of these premises and compare to the finer class-count
    observers."
  - Item 5, on T6: "only needs point/input windows transported right then left".
- The brief of this step (porter C1B, wave 6 of #58's C3 programme), which fixes the order and
  the wording of the items.
- The track's record on #58, the C1 note, 7355264998, l. 4: "what is the coarsest equivalence,
  finer than `≃_c`, that composition respects?"
- The product-context note, #58 record 7357204609, "Which clause of the pole does the work",
  ll. 55–60: "In C1 as fixed, every rejection comes from the universe's split condition … The
  count of shadow classes enters through D1-b only"; and l. 63: "The empty constellation against
  an ill-split one … No single theorem states the comparison".
- H3c.2, #58 record 7327471280, l. 19, for the two clauses of the selected execution ("on any cut
  with both nonempty per-star shaped factors every saturated diagram discharges, so selected
  execution and IsExecution have the same admissible outputs"), in `CaseTyped.CutDischarge`.
- HD4a, #58 record 7327782545, l. 7, for the pole on a member with ill-shaped splits ("every PSh L
  M T is false … the alternatives at a common input have identical shadow vertex/port profiles, so
  duplicate matches can collapse into one shadow class"), in `CaseTyped.AnchoredProbes`.
- The library facts used are named in each docstring.

**What is not claimed.**
- An identity type, a quotient type, a higher structure or a category, or anything about
  univalence. The bundled theorem is about one relation between raw constellations;
  `PerStarContextEquiv` restricts it and quotients nothing.
- Anything with pairing or products in the contexts. Contexts are per-star arrows on the left, on
  the right, or on both, as the track fixes them.
- A new pole or observation. `P_sh`, `≃_c`, `SelectedCompositeExecution`, Gate 0, the targets and
  every existing statement are unchanged; no class count enters a definition.
- A unique or syntactically normal anti-unifier: `IsAntiUnifier.instanceSet_iff` compares instance
  sets only.
- That the split condition could be dropped, or what the track's results would be under another
  universe: the scope above reports what the existing proofs use, and
  `overlap_rejected_by_universe` what the two existing clauses give at one test.
- That the empty constellation is not `≃_c` to an R_c-shaped arrow with a star, outside `1 → 1`
  (there it is `sameHitsAt_unit_of_equivC`).

**Choices made here.**
- *The bundled theorem's domain*: one assignment `κ`, and the per-star arrows between atoms that
  `κ` sorts. `PerStarContextEquiv` writes that restriction into the relation, so that it can be
  one of the relations of the greatest-relation clause, whose statement
  (`RespectedInsideEquivC`, the three hypotheses of `contextEquiv_of_respected`) asks nothing of
  the related constellations.
- *The description by the hitting function is in the bundle*, as its last two clauses, so that
  the one statement shows where an atom of sort `1` is taken: there, and nowhere in the four laws
  that the review names.
- *Associativity* concludes `ContextEquiv` and `SameHitting` together: both follow from the two
  covers, and the second needs no `HMGU` either.
- *A masked star* is stated pointwise: each pair that the star relates is related by two distinct
  other stars, which may depend on the pair. The review's form, one pair of stars for all pairs,
  is the corollary `contextEquiv_of_maskedBranch`. "Added or removed" is the two orientations of
  the conclusion; the new star stands at an index where the arrow has none, as in T5.
- *A table of typed rows* is taken to be a per-star arrow where a star's relation is read
  (`starRelates_rowTable_iff`), for its shape, which `perStarArrow_rowTable_of_typed` gives.
- *The scope paragraph* counts a declaration once, under its own name, and leaves out the
  compiler's auxiliaries; its lists were computed from the built modules' proof terms.

**Choice.** `PerStarContextEquiv` and `RespectedInsideEquivC` mention a selected composite, whose
definition depends on `Classical.choice`. Eight theorems use it, through
`CaseTyped.ContextualCongruenceProofs` or the selected execution:
`contextEquiv_greatestCongruence`, `contextEquiv_bracketings`, `contextEquiv_of_maskedStar`,
`contextEquiv_of_maskedBranch`, `selected_perStar_cases`, `selected_eq_empty_iff`,
`keyedJoin_of_composite` and `sameHitsAtPoints_of_sameHitting`. The other nine declarations use
`propext` and `Quot.sound` at most: `SameHitting.symm`, `pointCover_of_maskedStar`,
`IsAntiUnifier.instanceSet_iff`, `perStarArrow_rowTable_of_typed`, `starRelates_rowTable_iff`,
`starRelates_rowTable_value_iff`, `overlap_rejected_by_universe`,
`not_equivC_empty_of_not_splitsWellShaped` and `SameHitsAtPoints`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`contextEquiv_greatestCongruence` (G1.comp, given S0.*, S1.wire and L.hMGU);
`contextEquiv_bracketings`, `contextEquiv_of_maskedStar`, `contextEquiv_of_maskedBranch`,
`keyedJoin_of_composite` and `sameHitsAtPoints_of_sameHitting` (G1.comp, given S0.* and S1.wire).
Support, proved: `PerStarContextEquiv` and `RespectedInsideEquivC` (S0.interface);
`SameHitting.symm`, `pointCover_of_maskedStar`, `SameHitsAtPoints` and the tables' three lemmas
(S0.sequent); `selected_perStar_cases` and `selected_eq_empty_iff` (S0.exec);
`overlap_rejected_by_universe` and `not_equivC_empty_of_not_splitsWellShaped` (S0.H3c);
`IsAntiUnifier.instanceSet_iff` (S0.pres).

**Imports.** `CaseTyped.ContextualCongruenceProofs`, for the track's theorems; through it
`CaseTyped.ContextualCongruence` (the statements and definitions), `CaseTyped.CutDischarge`
(`selectedConservativeNonempty_holds`, `selectedEmptyAbsorbs_holds`,
`PlainArrowShape.of_perStarArrow`, and `rowTable` with `rowTable_apply`, `occurs_rowTable`,
`rayRef_rowTable` and `plainArrowShape_rowTable`), `CaseTyped.AnchoredProbes`
(`not_psh_of_not_splitsWellShaped`, `shadowClassCount_probe_one`), `CaseTyped.Shadows` (`PSh`,
`PairUniverse`, `ShadowClassCount`), `CaseTyped.CoPoints` (`isValue_genValue`) and
`CaseTyped.InternalCompleteness` (`rootSite_zero_ne_one`). No calibration module;
`CaseTyped.ContextualCongruenceLawsCalibration` imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The greatest relation inside `≃_c` that composition respects, as one statement -/

section Greatest

variable (κ : Nat → Option (CaseSort genSignature.Base))

/-- **Context equivalence on the per-star arrows between generated types** (support; ledger
S0.interface; the review of #526, item 7: "restricted to typed PerStarArrow homs"): `F` and `F'`
are per-star arrows from `a` to `b`, atoms that `κ` sorts, and are context-equivalent. The
restriction is written into the relation so that it can be compared with the relations of
`RespectedInsideEquivC`, of which, under `HMGU`, it is the greatest among those that hold only
between such arrows (`contextEquiv_greatestCongruence`). A relation between raw constellations: no
quotient is taken. -/
def PerStarContextEquiv (a b : Nat) (F F' : RawConstellation signature) : Prop :=
  (∃ A, κ a = some A) ∧ (∃ B, κ b = some B) ∧ PerStarArrow κ a b F ∧ PerStarArrow κ a b F' ∧
    ContextEquiv κ a b F F'

/-- **A relation inside `≃_c` that composition respects** (support; ledger S0.interface; the
track's question, in the C1 note, #58 record 7355264998, l. 4: "what is the coarsest equivalence,
finer than `≃_c`, that composition respects?"): a relation `R` between constellations, at each
pair of atoms, such that
- constellations that it relates are `≃_c` at the arrows' location;
- every selected composite with a per-star arrow on the left keeps it;
- every selected composite with a per-star arrow on the right keeps it.

The three hypotheses of `contextEquiv_of_respected`, named. Nothing is asked of the related
constellations, and `R` need not be an equivalence relation. Composition is the selected
execution, for every execution of each side. -/
def RespectedInsideEquivC
    (R : Nat → Nat → RawConstellation signature → RawConstellation signature → Prop) : Prop :=
  (∀ a b F F', R a b F F' → EquivC (arrowLocation κ a b) F F') ∧
    (∀ x a b X p F F' E E', κ x = some X → PerStarArrow κ x a p → R a b F F' →
      SelectedCompositeExecution a p F E → SelectedCompositeExecution a p F' E' → R x b E E') ∧
    ∀ a b c C g F F' E E', κ c = some C → PerStarArrow κ b c g → R a b F F' →
      SelectedCompositeExecution b F g E → SelectedCompositeExecution b F' g E' → R a c E E'

/-- **Context equivalence of per-star arrows is the greatest relation inside `≃_c` that
composition respects** (generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the review of
#526, item 7: "Recommend one bundled theorem restricted to typed PerStarArrow homs, combining
equivalence, closure, inclusion in EquivC and greatestness"; item 1: "The greatest-congruence
result itself does not need the unit atom"): for one assignment `κ` of generated types to atoms,
nine clauses, each with the hypotheses it takes and no other.
1. *Inside `≃_c`*: context-equivalent constellations are `≃_c`, by definition. No hypothesis.
2. *Reflexive* on the per-star arrows between generated types (`contextEquiv_refl`). No `HMGU`.
3. *Symmetric* (`contextEquiv_symm`). No hypothesis.
4. *Transitive* through a per-star arrow between generated types (`contextEquiv_trans`).
   **`HMGU`**: the middle arrow's composites must exist.
5. *Composition respects it, one side at a time*: restricted to the per-star arrows between
   generated types (`PerStarContextEquiv`), it is one of the relations of clause 7
   (`RespectedInsideEquivC`): inside `≃_c`, and kept by every selected composite with a per-star
   arrow on the left and on the right (`contextEquiv_selected_left`,
   `contextEquiv_selected_right`; the composites are per-star arrows by
   `keyedJoin_of_selected`). **`HMGU`**.
6. *Composition respects it, both sides at once* (`contextEquiv_selected`). **`HMGU`**.
7. *Greatest*: every relation inside `≃_c` that composition respects is inside it
   (`contextEquiv_of_respected`). Neither `HMGU` nor an atom of sort `1`, and nothing is asked of
   the constellations that the relation relates.
8. *The hitting function is sound*: per-star arrows between generated types with the same capped
   hitting function are context-equivalent (T6, `contextSoundnessHitting_holds`). Neither `HMGU`
   nor an atom of sort `1`.
9. *The hitting function is complete*: for such arrows, context equivalence is the same capped
   hitting function (`contextEquiv_iff_sameHitting`). **`HMGU` and an atom of sort `1`**: the
   separating contexts start from `1` and end at `1`, and their composites must exist.

So clauses 1, 2, 3, 7 and 8 take neither hypothesis; clauses 4, 5 and 6 take `HMGU` alone; and
clause 9 alone takes an atom of sort `1`, with `HMGU`. By 5 and 7, under `HMGU`, context
equivalence is the greatest relation of clause 7's kind on the per-star arrows between generated
types: one of them, and containing every other. Every clause about composites is for every
selected execution of each side; that they exist is `contextCompositesExist_holds`. The equality
is `ContextEquiv`, a relation between raw constellations: no quotient is taken, no category is
claimed, and the contexts hold no pairing. -/
theorem contextEquiv_greatestCongruence :
    (∀ a b F F', ContextEquiv κ a b F F' → EquivC (arrowLocation κ a b) F F') ∧
    (∀ a b A B F, κ a = some A → κ b = some B → PerStarArrow κ a b F →
      ContextEquiv κ a b F F) ∧
    (∀ a b F F', ContextEquiv κ a b F F' → ContextEquiv κ a b F' F) ∧
    (HMGU → ∀ a b A B F F' F'', κ a = some A → κ b = some B → PerStarArrow κ a b F' →
      ContextEquiv κ a b F F' → ContextEquiv κ a b F' F'' → ContextEquiv κ a b F F'') ∧
    (HMGU → RespectedInsideEquivC κ (PerStarContextEquiv κ)) ∧
    (HMGU → ∀ a b c A B C F F' G G' E E', κ a = some A → κ b = some B → κ c = some C →
      PerStarArrow κ a b F → PerStarArrow κ a b F' → PerStarArrow κ b c G →
      PerStarArrow κ b c G' → ContextEquiv κ a b F F' → ContextEquiv κ b c G G' →
      SelectedCompositeExecution b F G E → SelectedCompositeExecution b F' G' E' →
        ContextEquiv κ a c E E') ∧
    (∀ R, RespectedInsideEquivC κ R → ∀ a b F F', R a b F F' → ContextEquiv κ a b F F') ∧
    (∀ a b A B F F', κ a = some A → κ b = some B → PerStarArrow κ a b F →
      PerStarArrow κ a b F' → SameHitting κ a b F F' → ContextEquiv κ a b F F') ∧
    (HMGU → ∀ u a b A B F F', κ u = some .one → κ a = some A → κ b = some B →
      PerStarArrow κ a b F → PerStarArrow κ a b F' →
        (ContextEquiv κ a b F F' ↔ SameHitting κ a b F F')) := by
  refine ⟨fun a b F F' h => h.1, fun a b A B F ha hb hF => contextEquiv_refl ha hb hF,
    fun a b F F' h => contextEquiv_symm h,
    fun hMGU a b A B F F' F'' ha hb hF' h₁ h₂ => contextEquiv_trans hMGU ha hb hF' h₁ h₂,
    fun hMGU => ⟨fun a b F F' h => h.2.2.2.2.1, ?_, ?_⟩,
    fun hMGU a b c A B C F F' G G' E E' ha hb hc hF hF' hG hG' hFF hGG hE hE' =>
      contextEquiv_selected hMGU ha hb hc hF hF' hG hG' hFF hGG hE hE',
    fun R hR a b F F' h => contextEquiv_of_respected hR.1 hR.2.1 hR.2.2 h,
    fun a b A B F F' ha hb hF hF' h => contextSoundnessHitting_holds κ a b A B ha hb F F' hF hF' h,
    fun hMGU u a b A B F F' hu ha hb hF hF' => contextEquiv_iff_sameHitting hMGU hu ha hb hF hF'⟩
  · rintro x a b X p F F' E E' hx hp ⟨⟨A, ha⟩, ⟨B, hb⟩, hF, hF', hce⟩ hE hE'
    exact ⟨⟨X, hx⟩, ⟨B, hb⟩, (keyedJoin_of_selected hx ha hb hp hF hE).1,
      (keyedJoin_of_selected hx ha hb hp hF' hE').1,
      contextEquiv_selected_left hMGU hx ha hb hp hF hF' hce hE hE'⟩
  · rintro a b c C g F F' E E' hc hg ⟨⟨A, ha⟩, ⟨B, hb⟩, hF, hF', hce⟩ hE hE'
    exact ⟨⟨A, ha⟩, ⟨C, hc⟩, (keyedJoin_of_selected ha hb hc hF hg hE).1,
      (keyedJoin_of_selected ha hb hc hF' hg hE').1,
      contextEquiv_selected_right hMGU ha hb hc hF hF' hg hce hE hE'⟩

end Greatest

/-! ## Associativity up to context equivalence -/

section Associativity

variable {κ : Nat → Option (CaseSort genSignature.Base)} {x a b c : Nat}
  {X A B C : CaseSort genSignature.Base} {p F h E E' E₁ E₂ : RawConstellation signature}

/-- **The two bracketings of three per-star arrows are context-equivalent** (generated; ledger
G1.comp, given S0.* and S1.wire; the review of #526, item 7: "expose associativity up to
ContextEquiv directly from pointCover_bracketings + contextEquiv_of_pointCover (no global HMGU for
supplied bracketings)"): for per-star arrows `p : X → A`, `F : A → B` and `h : B → C` between
generated types, with or without stars, and any supplied selected executions `E₁` of `p` then `F`,
`E` of `E₁` then `h`, `E₂` of `F` then `h` and `E'` of `p` then `E₂`, the two composites `E` and
`E'` are context-equivalent and have the same capped hitting function. Both are per-star arrows
that cover each other (`pointCover_bracketings`), which gives the first
(`contextEquiv_of_pointCover`) and the second (`sameHitting_of_pointCover`). No `HMGU`: the four
executions are supplied; that they exist under `HMGU` is T8's second clause
(`contextBracketing_holds`). T8 is this theorem's first component, `≃_c`. The equality proved is
`ContextEquiv`: nothing is said of the two constellations themselves, and no associativity of raw
execution is claimed. -/
theorem contextEquiv_bracketings (hx : κ x = some X) (ha : κ a = some A) (hb : κ b = some B)
    (hc : κ c = some C) (hp : PerStarArrow κ x a p) (hF : PerStarArrow κ a b F)
    (hh : PerStarArrow κ b c h) (hE₁ : SelectedCompositeExecution a p F E₁)
    (hE : SelectedCompositeExecution b E₁ h E) (hE₂ : SelectedCompositeExecution b F h E₂)
    (hE' : SelectedCompositeExecution a p E₂ E') :
    ContextEquiv κ x c E E' ∧ SameHitting κ x c E E' := by
  obtain ⟨c₁, c₂, hpE, hpE'⟩ := pointCover_bracketings hx ha hb hc hp hF hh hE₁ hE hE₂ hE'
  exact ⟨contextEquiv_of_pointCover hx hc hpE hpE' c₁ c₂, sameHitting_of_pointCover c₁ c₂⟩

end Associativity

/-! ## A star inside two others

The track's third fixture, `(R, R, T)` against `(R, R)` with `T` inside `R`, in general: a star
that cannot be reached without reaching two other stars is not observable. -/

section Masked

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F F' : RawConstellation signature}

/-- **Having the same capped hitting function is symmetric** (support; ledger S0.sequent): both
clauses of `SameHitting` are equivalences. -/
theorem SameHitting.symm (h : SameHitting κ a b F F') : SameHitting κ a b F' F :=
  fun A B ha hb ΓP P ΓQ Q hP hQ =>
    ⟨(h A B ha hb ΓP P ΓQ Q hP hQ).1.symm, (h A B ha hb ΓP P ΓQ Q hP hQ).2.symm⟩

/-- **An arrow and the same arrow with a masked star cover each other** (support; ledger
S0.sequent): let `F'` be `F` with the star `t` also at an index `n` where `F` has none, and let
each pair that this star relates be related by two distinct stars of `F`, which may depend on the
pair. Then `F'` covers `F`, by the same indices, and `F` covers `F'` (`PointCover`): a pair of the
new star goes to one of its two stars of `F`, and to the other one when the second star of a pair
of stars is the first. No typing and no shape is asked, and no choice is used. T5's proof is the
case where the two stars are two copies of `t`. -/
theorem pointCover_of_maskedStar {t : RawStar signature} {n : Nat} (hn : F n = none)
    (hF' : ∀ m, F' m = if m = n then some t else F m)
    (hmask : ∀ x z, StarRelates κ a b F' n x z →
      ∃ k₁ k₂, k₁ ≠ k₂ ∧ StarRelates κ a b F k₁ x z ∧ StarRelates κ a b F k₂ x z) :
    PointCover κ a b F F' ∧ PointCover κ a b F' F := by
  have hFm : ∀ m, m ≠ n → F' m = F m := fun m hm => by
    rw [hF' m]
    exact ite_eq_right hm
  have hne : ∀ {m : Nat} {x z : Term signature}, StarRelates κ a b F m x z → m ≠ n :=
    fun {m x z} h e => by
      obtain ⟨s', hs', -⟩ := h
      rw [e, hn] at hs'
      cases hs'
  have img : ∀ {m : Nat} {x z : Term signature}, m ≠ n → StarRelates κ a b F' m x z →
      StarRelates κ a b F m x z := fun hm h => (starRelates_congr (hFm _ hm) _ _).mp h
  refine ⟨⟨fun m x z h => ⟨m, (starRelates_congr (hFm m (hne h)) x z).mpr h⟩,
      fun m₁ m₂ x₁ z₁ x₂ z₂ hmm g₁ g₂ => ⟨m₁, m₂, hmm,
        (starRelates_congr (hFm m₁ (hne g₁)) x₁ z₁).mpr g₁,
        (starRelates_congr (hFm m₂ (hne g₂)) x₂ z₂).mpr g₂⟩⟩,
    ⟨fun m x z h => ?_, fun m₁ m₂ x₁ z₁ x₂ z₂ hmm g₁ g₂ => ?_⟩⟩
  · by_cases hm : m = n
    · rw [hm] at h
      obtain ⟨k₁, -, -, h₁, -⟩ := hmask x z h
      exact ⟨k₁, h₁⟩
    · exact ⟨m, img hm h⟩
  · by_cases hm₁ : m₁ = n
    · have hm₂ : m₂ ≠ n := fun e => hmm (hm₁.trans e.symm)
      rw [hm₁] at g₁
      obtain ⟨k₁, k₂, hkk, h₁, h₂⟩ := hmask x₁ z₁ g₁
      by_cases hk : k₁ = m₂
      · exact ⟨k₂, m₂, fun e => hkk (hk.trans e.symm), h₂, img hm₂ g₂⟩
      · exact ⟨k₁, m₂, hk, h₁, img hm₂ g₂⟩
    · by_cases hm₂ : m₂ = n
      · rw [hm₂] at g₂
        obtain ⟨k₁, k₂, hkk, h₁, h₂⟩ := hmask x₂ z₂ g₂
        by_cases hk : k₁ = m₁
        · exact ⟨m₁, k₂, fun e => hkk (hk.trans e), img hm₁ g₁, h₂⟩
        · exact ⟨m₁, k₁, fun e => hk e.symm, img hm₁ g₁, h₁⟩
      · exact ⟨m₁, m₂, hmm, img hm₁ g₁, img hm₂ g₂⟩

/-- **A masked star can be added or removed** (generated; ledger G1.comp, given S0.* and S1.wire;
the review of #526, item 8, in its pointwise form): let `F` and `F'` be per-star arrows `A → B`
between generated types, `F'` being `F` with one more star, at an index where `F` has none, each
of whose pairs two distinct stars of `F` relate. Then `F` and `F'` are context-equivalent, each
way round, and have the same capped hitting function: they cover each other
(`pointCover_of_maskedStar`, `contextEquiv_of_pointCover`, `sameHitting_of_pointCover`). The two
orientations are "added" and "removed". For every selected execution of each side; no `HMGU`.
The equality proved is `ContextEquiv`, with the equality of the two hitting functions; between
the stars it is a mutual covering, not a bijection, and the two arrows need not have the same
guards (`SameGuards`), as the track's third fixture shows. -/
theorem contextEquiv_of_maskedStar (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F') {t : RawStar signature} {n : Nat}
    (hn : F n = none) (hFF' : ∀ m, F' m = if m = n then some t else F m)
    (hmask : ∀ x z, StarRelates κ a b F' n x z →
      ∃ k₁ k₂, k₁ ≠ k₂ ∧ StarRelates κ a b F k₁ x z ∧ StarRelates κ a b F k₂ x z) :
    ContextEquiv κ a b F F' ∧ ContextEquiv κ a b F' F ∧ SameHitting κ a b F F' := by
  obtain ⟨c₁, c₂⟩ := pointCover_of_maskedStar hn hFF' hmask
  exact ⟨contextEquiv_of_pointCover ha hb hF hF' c₁ c₂,
    contextEquiv_of_pointCover ha hb hF' hF c₂ c₁, sameHitting_of_pointCover c₁ c₂⟩

/-- **The masked-branch lemma** (generated; ledger G1.comp, given S0.* and S1.wire; the review of
#526, item 8: "Add a general masked-branch lemma (T relation contained in two distinct existing
stars)"): let `F` and `F'` be per-star arrows `A → B` between generated types, `F'` being `F`
with one more star `T`, at an index where `F` has none, whose relation lies inside the relations
of two distinct stars `k₁` and `k₂` of `F`. Then `F` and `F'` are context-equivalent, each way
round, and have the same capped hitting function (`contextEquiv_of_maskedStar`, with the same two
stars for every pair). The track's third fixture is the instance `T = [+i(l), −o(⋆)]` inside two
generic stars (`calContainedBranch_masked`, in the calibration module), and T5 the instance where
`T` is a third copy of a star that occurs twice. For every selected execution of each side; no
`HMGU`. -/
theorem contextEquiv_of_maskedBranch (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F') {t : RawStar signature}
    {n k₁ k₂ : Nat} (hn : F n = none) (hFF' : ∀ m, F' m = if m = n then some t else F m)
    (hkk : k₁ ≠ k₂)
    (hsub : ∀ x z, StarRelates κ a b F' n x z →
      StarRelates κ a b F k₁ x z ∧ StarRelates κ a b F k₂ x z) :
    ContextEquiv κ a b F F' ∧ ContextEquiv κ a b F' F ∧ SameHitting κ a b F F' :=
  contextEquiv_of_maskedStar ha hb hF hF' hn hFF' fun x z h =>
    ⟨k₁, k₂, hkk, (hsub x z h).1, (hsub x z h).2⟩

end Masked

/-! ## What the selection does

The two facts about the selected execution that the track uses, for per-star arrows, and what
they give when no two stars of the factors meet. -/

section Selection

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
  {A B C : CaseSort genSignature.Base} {f g E : RawConstellation signature}

/-- **The two clauses of the selected execution, for per-star arrows** (support; ledger S0.exec;
the review of #526, item 9: "driven by supplied H3c split condition and selected cut"; H3c.2, #58
record 7327471280): for per-star arrows `f` and `g`,
- with a star in each, the selected composites are the ordinary composites
  (`selectedConservativeNonempty_holds`);
- with no star in one, the one selected composite is the empty constellation
  (`selectedEmptyAbsorbs_holds`).

Both through `PlainArrowShape.of_perStarArrow`, with no sort asked and no `HMGU`. These two facts
are all that the track uses of the selection, in `keyedJoin_of_selected` and in its existence
lemmas; the second is where the selected execution differs from ordinary execution. -/
theorem selected_perStar_cases (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g) :
    (((∃ k, Occurs f k) ∧ ∃ j, Occurs g j) →
      ∀ E, SelectedCompositeExecution b f g E ↔ CompositeExecution b f g E) ∧
    (((∀ k, ¬ Occurs f k) ∨ ∀ j, ¬ Occurs g j) →
      ∀ E, SelectedCompositeExecution b f g E ↔ E = emptyConstellation signature) :=
  ⟨fun ⟨hfne, hgne⟩ => (selectedConservativeNonempty_holds b f g
      (PlainArrowShape.of_perStarArrow hf) (PlainArrowShape.of_perStarArrow hg) hfne hgne).2,
    fun hemp => (selectedEmptyAbsorbs_holds b f g (PlainArrowShape.of_perStarArrow hf)
      (PlainArrowShape.of_perStarArrow hg) hemp).2⟩

/-- **With a star in each factor, an ordinary composite is a keyed join** (generated; ledger
G1.comp, given S0.* and S1.wire; the review of #526, item 9: "Prove independence/scope of these
premises"): for per-star arrows `f : A → B` and `g : B → C` between generated types, each with a
star, every ordinary composite (`CompositeExecution`) is a per-star arrow `A → C` and the join of
`f` and `g` under some key, a correspondence of its occurrences with the pairs of stars whose
relations meet. It is a selected composite (`selected_perStar_cases`), so `keyedJoin_of_selected`
applies; its proof then takes the branch that does not use empty absorption. So what the track
proves of the selected composites of two arrows with a star each holds of their ordinary
composites. With an empty factor it does not: ordinary execution then keeps a star (H3b's
fixtures, `CaseTyped.EmptyTypeCalibration`), where the selected composite has none
(`selected_perStar_cases`). -/
theorem keyedJoin_of_composite (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g) (hfne : ∃ k, Occurs f k)
    (hgne : ∃ j, Occurs g j) (hE : CompositeExecution b f g E) :
    PerStarArrow κ a c E ∧ ∃ key, KeyedJoin κ a b c f g E key :=
  keyedJoin_of_selected ha hb hc hf hg
    (((selected_perStar_cases hf hg).1 ⟨hfne, hgne⟩ E).mpr hE)

/-- **A selected composite has no star iff no two stars of its factors meet** (support; ledger
S0.exec; the review of #526, item 3: "nonempty incompatible factors are allowed to have no output
occurrence"): for per-star arrows `f : A → B` and `g : B → C` between generated types and a
selected composite `E`, `E` is the empty constellation iff no star of `f` relates a value to one
that a star of `g` relates on. By the keyed join (`keyedJoin_of_selected`): a meeting pair of
stars keys a star of `E`, and a star of `E` relates some pair
(`exists_starRelates_of_occurs`), through a meeting pair. An empty factor is one way to have no
meeting pair, and not the only one. -/
theorem selected_eq_empty_iff (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g)
    (hE : SelectedCompositeExecution b f g E) :
    E = emptyConstellation signature ↔
      ∀ k j x y z, StarRelates κ a b f k x y → ¬ StarRelates κ b c g j y z := by
  obtain ⟨hEp, key, hrel, -, honto⟩ := keyedJoin_of_selected ha hb hc hf hg hE
  constructor
  · intro hE0 k j x y z hxy hyz
    obtain ⟨o, ho, -⟩ := honto k j x y z hxy hyz
    rw [hE0] at ho
    exact not_occurs_empty signature o ho
  · intro hno
    refine eq_emptyConstellation_of_forall_not_occurs fun o ho => ?_
    obtain ⟨x, z, hr⟩ := exists_starRelates_of_occurs hEp ho
    obtain ⟨y, hxy, hyz⟩ := (hrel o ho x z).mp hr
    exact hno _ _ x y z hxy hyz

end Selection

/-! ## What the split condition does, and what the shadow count does

`P_sh` asks two things of a pair: that it be in the universe, whose H3_c asks the member's splits
to be well-shaped, and that its correct saturated diagrams form exactly one shadow class. On a
per-star arrow with two stars at one input the two come apart. -/

section PoleClauses

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {E : RawConstellation signature}

/-- **Two stars at one input: one shadow class, and outside the universe** (support; ledger
S0.H3c; the review of #526, item 9: "the 0/1/many distinction in C1 is driven by supplied H3c
split condition and selected cut, not newly derived identity or multiplicity from the shadow pole
alone"; the product-context note, #58 record 7357204609, ll. 55–57: "In C1 as fixed, every
rejection comes from the universe's split condition … So the cap at two is H3c's"): let two
distinct stars of a per-star arrow `E : A → B` between generated types relate one input `x`. Then,
against the point `[−i(x)]`,
- the point is an interface test at `⊢ A^⊥, B`;
- the correct saturated diagrams of `E ⊎ [−i(x)]` form exactly one shadow class, as they do when
  one star admits `x` (`shadowClassCount_probe_one`, HD4a's remark): the count clause of `P_sh`
  holds;
- the pair is not in the universe, its splits being ill-shaped
  (`not_splitsWellShaped_of_starRelates`): the universe clause fails;
- so `E` fails this test, and every other (`not_psh_of_not_splitsWellShaped`).

The pole's verdict "several stars" is therefore the universe's split condition, a supplied
clause, and not a count of shadow classes: at this test the count is one for one star and for
several. No choice. This reports on the two clauses of `P_sh` as they are; no other pole is
defined. -/
theorem overlap_rejected_by_universe (ha : κ a = some A) (hb : κ b = some B)
    (hE : PerStarArrow κ a b E) {k₁ k₂ : Nat} {x z₁ z₂ : Term signature} (hne : k₁ ≠ k₂)
    (h₁ : StarRelates κ a b E k₁ x z₁) (h₂ : StarRelates κ a b E k₂ x z₂) :
    TestUniverse (arrowLocation κ a b) (point (rootSite 0) x) ∧
      ShadowClassCount (arrowLocation κ a b) E (point (rootSite 0) x) 1 ∧
      ¬ PairUniverse (arrowLocation κ a b) E (point (rootSite 0) x) ∧
      ∀ T, ¬ PSh (arrowLocation κ a b) E T := by
  have hx : IsValue genSignature A x := (h₁.isValue ha hb hE.shape).1
  have hsw := not_splitsWellShaped_of_starRelates ha hE hne h₁ h₂
  exact ⟨(psh_empty_point (κ := κ) (b := b) ha hx).1,
    shadowClassCount_probe_one rootSite_zero_ne_one
      ⟨A, arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩ hE.shape
      hE.typed (InTWith.plainTerm hx) (ground_of_isValue hx) (h₁.admitsInput hE.shape),
    fun hu => hsw hu.core.h3c.splitsMember, fun _ => not_psh_of_not_splitsWellShaped hsw⟩

/-- **The empty constellation is not `≃_c` to a constellation with ill-shaped splits** (support;
ledger S0.H3c; the product-context note, #58 record 7357204609, l. 63: "The empty constellation
against an ill-split one. The model keeps them apart, and Lean supports it … No single theorem
states the comparison"): at `⊢ A^⊥, B` with `A` a generated type, the empty constellation passes
the point of a value of `A` (`psh_empty_point`), and a constellation with ill-shaped splits passes
no test (`not_psh_of_not_splitsWellShaped`). Nothing is asked of the second constellation but its
splits. So "no star" and "several stars at one input" are apart under the pole, at any types. -/
theorem not_equivC_empty_of_not_splitsWellShaped (ha : κ a = some A)
    (hE : ¬ SplitsWellShaped (arrowLocation κ a b) E) :
    ¬ EquivC (arrowLocation κ a b) (emptyConstellation signature) E := by
  obtain ⟨hT, hpass⟩ := psh_empty_point (κ := κ) (b := b) ha (isValue_genValue A)
  exact fun heq => not_psh_of_not_splitsWellShaped hE ((heq _ hT).mp hpass)

end PoleClauses

/-! ## Soundness of the hitting function, before the pole reads it

T6's proof in two steps, the first of which names no pole: the same capped hitting function is
carried through every context to the windows of pairs and of inputs. The pole then reads those
windows (`equivC_of_sameHitsAt_points`), and only there do the split condition and D1-b enter. -/

section BeforeThePole

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F F' : RawConstellation signature}

/-- **`E` and `E'` hit alike the windows of pairs and of inputs** (support; ledger S0.sequent):
at each pair of closed values and at each closed input, the stars inside the window are none for
both, one for both, or several for both (`SameHitsAt`). The two hypotheses of
`equivC_of_sameHitsAt_points`, named: data that suffice for the pole's verdict on two per-star
arrows. It mentions no test and no pole. -/
def SameHitsAtPoints (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (E E' : RawConstellation signature) : Prop :=
  (∀ x₀ z₀, SameHitsAt κ a b E E' (pointWindow x₀ z₀)) ∧
    ∀ x₀, SameHitsAt κ a b E E' (inputWindow x₀)

/-- **The same capped hitting function, carried through every context, with no pole** (generated;
ledger G1.comp, given S0.* and S1.wire; the review of #526, item 9: "Prove independence/scope of
these premises"; item 5 on T6: "only needs point/input windows transported right then left"): for
per-star arrows `F` and `F'` from `A` to `B`, generated types, with the same capped hitting
function,
- `F` and `F'` hit alike the windows of pairs and of inputs;
- so do every selected composite of a per-star `p` then `F` and every one of `p` then `F'`;
- so do every selected composite of `F` then a per-star `h` and every one of `F'` then `h`;
- so do the two-sided composites, `p` first and then `h`.

This is T6's proof without its last step: the composites are keyed joins
(`keyedJoin_of_selected`), the counting step carries hitting alike through a context
(`sameHitsAt_keyedJoin_left`, `sameHitsAt_keyedJoin_right`), and the transported windows are
rectangles of typed patterns, where `SameHitting` applies (`sameHitsAt_of_sameHitting`). No test,
no `P_sh` and no `≃_c` is named, so neither the split condition nor D1-b is used. Mathematically,
T6 is this statement followed by `equivC_of_sameHitsAt_points`, four times; T6's own proof is
unchanged, and does not call this theorem. Of the selection it uses what the
keyed join uses. What is proved is agreement of the stars' hits at those windows, none, one or
several alike; no equivalence under the pole is concluded here. For every selected execution of
each side; no `HMGU`. -/
theorem sameHitsAtPoints_of_sameHitting (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F') (hSH : SameHitting κ a b F F') :
    SameHitsAtPoints κ a b F F' ∧
    (∀ (x : Nat) (X : CaseSort genSignature.Base) (p E E' : RawConstellation signature),
      κ x = some X → PerStarArrow κ x a p → SelectedCompositeExecution a p F E →
      SelectedCompositeExecution a p F' E' → SameHitsAtPoints κ x b E E') ∧
    (∀ (c : Nat) (C : CaseSort genSignature.Base) (h E E' : RawConstellation signature),
      κ c = some C → PerStarArrow κ b c h → SelectedCompositeExecution b F h E →
      SelectedCompositeExecution b F' h E' → SameHitsAtPoints κ a c E E') ∧
    ∀ (x c : Nat) (X C : CaseSort genSignature.Base)
      (p h E₁ E₁' E E' : RawConstellation signature), κ x = some X → κ c = some C →
      PerStarArrow κ x a p → PerStarArrow κ b c h → SelectedCompositeExecution a p F E₁ →
      SelectedCompositeExecution a p F' E₁' → SelectedCompositeExecution b E₁ h E →
      SelectedCompositeExecution b E₁' h E' → SameHitsAtPoints κ x c E E' := by
  have hpat : ∀ W, IsPatternWindow A B W → SameHitsAt κ a b F F' W :=
    fun W hW => sameHitsAt_of_sameHitting ha hb hF hF' hSH hW
  refine ⟨⟨fun x₀ z₀ => hpat _ (isPointedWindow_pointWindow A B x₀ z₀).isPatternWindow,
    fun x₀ => hpat _ (isPointedWindow_inputWindow A B x₀).isPatternWindow⟩, ?_, ?_, ?_⟩
  · intro x X p E E' hx hp hE hE'
    obtain ⟨-, key, hk⟩ := keyedJoin_of_selected hx ha hb hp hF hE
    obtain ⟨-, key', hk'⟩ := keyedJoin_of_selected hx ha hb hp hF' hE'
    have hW : ∀ W, IsPointedWindow X B W → SameHitsAt κ x b E E' W := fun W hW =>
      sameHitsAt_keyedJoin_left hk hk' W fun i =>
        hpat _ (isPatternWindow_transportLeft hx ha hp i hW)
    exact ⟨fun x₀ z₀ => hW _ (isPointedWindow_pointWindow X B x₀ z₀),
      fun x₀ => hW _ (isPointedWindow_inputWindow X B x₀)⟩
  · intro c C h E E' hc hh hE hE'
    obtain ⟨-, key, hk⟩ := keyedJoin_of_selected ha hb hc hF hh hE
    obtain ⟨-, key', hk'⟩ := keyedJoin_of_selected ha hb hc hF' hh hE'
    exact ⟨fun x₀ z₀ => sameHitsAt_keyedJoin_right hk hk' _ fun j => hpat _
        (isPointedWindow_transportRight_pointWindow A hb hc hh j x₀ z₀).isPatternWindow,
      fun x₀ => sameHitsAt_keyedJoin_right hk hk' _ fun j => hpat _
        (isPointedWindow_transportRight_inputWindow A hb hc hh j x₀).isPatternWindow⟩
  · intro x c X C p h E₁ E₁' E E' hx hc hp hh hE₁ hE₁' hE hE'
    obtain ⟨hp₁, key₁, hk₁⟩ := keyedJoin_of_selected hx ha hb hp hF hE₁
    obtain ⟨hp₁', key₁', hk₁'⟩ := keyedJoin_of_selected hx ha hb hp hF' hE₁'
    obtain ⟨-, key, hk⟩ := keyedJoin_of_selected hx hb hc hp₁ hh hE
    obtain ⟨-, key', hk'⟩ := keyedJoin_of_selected hx hb hc hp₁' hh hE'
    have hW₁ : ∀ W, IsPointedWindow X B W → SameHitsAt κ x b E₁ E₁' W := fun W hW =>
      sameHitsAt_keyedJoin_left hk₁ hk₁' W fun i =>
        hpat _ (isPatternWindow_transportLeft hx ha hp i hW)
    exact ⟨fun x₀ z₀ => sameHitsAt_keyedJoin_right hk hk' _ fun j =>
        hW₁ _ (isPointedWindow_transportRight_pointWindow X hb hc hh j x₀ z₀),
      fun x₀ => sameHitsAt_keyedJoin_right hk hk' _ fun j =>
        hW₁ _ (isPointedWindow_transportRight_inputWindow X hb hc hh j x₀)⟩

end BeforeThePole

/-! ## Anti-unifiers up to their instances -/

section AntiUnifiers

/-- **Two anti-unifiers of the same two values have the same instances** (support; ledger
S0.pres; the review of #526, item 2: "avoid claiming a unique syntactic normal form or a general
syntactic MGU"): if `ℓ` under `Γ` and `ℓ'` under `Γ'` are both anti-unifiers of `u` and `v` at
`τ`, a closed value is an instance of one iff it is an instance of the other: each is a typed
pattern that contains both values, and each lies inside every such pattern. So an anti-unifier is
determined up to its instance set, which is all that `IsAntiUnifier` reads. Nothing is said of the
two terms: they may differ in their variables' names and in their contexts, and no normal form is
chosen. -/
theorem IsAntiUnifier.instanceSet_iff {τ : CaseSort genSignature.Base} {u v : Term signature}
    {Γ Γ' : SortCtx genSignature} {ℓ ℓ' : Term signature} (h : IsAntiUnifier τ u v Γ ℓ)
    (h' : IsAntiUnifier τ u v Γ' ℓ') (w : Term signature) :
    InstanceSet genSignature Γ ℓ w ↔ InstanceSet genSignature Γ' ℓ' w :=
  ⟨h.2.2.2 Γ' ℓ' h'.1 h'.2.1 h'.2.2.1 w, h'.2.2.2 Γ ℓ h.1 h.2.1 h.2.2.1 w⟩

end AntiUnifiers

/-! ## Tables of typed rows

`groundSplit dom u` gives each guard one output, `u` being a function of the guard. H3c's
`rowTable` takes a list of rows, so two rows may share a guard; with rows that are typed patterns
it is a per-star arrow, as a split of typed patterns is (`perStarArrow_groundSplit`). -/

section Tables

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {rows : List (Term signature × Term signature)}

/-- **A table of typed rows is a per-star arrow** (support; ledger S0.sequent): H3c's `rowTable`,
the star `[+i(c), −o(d)]` for each row `(c, d)`, with each row's guard in `T_A` and its output in
`T_B` under a sort context of its own. The guards need not be closed, distinct or disjoint, and
two rows may have one guard. `perStarArrow_groundSplit` is the case of one output for each guard. -/
theorem perStarArrow_rowTable_of_typed (ha : κ a = some A) (hb : κ b = some B)
    (h : ∀ r ∈ rows, ∃ Γ : SortCtx genSignature, InT genSignature Γ A r.1 ∧
      InT genSignature Γ B r.2) : PerStarArrow κ a b (rowTable rows) where
  support := ⟨rows.length, fun _ hk => occurs_rowTable.mp hk⟩
  typed k s hs := by
    rw [rowTable_apply] at hs
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨Γ, hπ, ht⟩ := h r (List.mem_of_getElem? hr)
    exact ⟨Γ, rayTyped_patternStar ha hb hπ ht⟩
  shape := (plainArrowShape_rowTable fun r hr =>
    let ⟨_, hπ, ht⟩ := h r hr
    ⟨hπ.plainTerm, ht.plainTerm⟩).shape

/-- **The relation of a star of a table of typed rows** (support; ledger S0.sequent): the star at
`k`, of the row `r = rows[k]`, typed under `Γ`, relates `x` to `z` exactly when a closed sorted
substitution for `Γ` sends the row's guard to `x` and its output to `z`
(`starRelates_iff_of_typed`). The table is taken to be a per-star arrow, for its shape. -/
theorem starRelates_rowTable_iff (ha : κ a = some A) (hb : κ b = some B)
    (hT : PerStarArrow κ a b (rowTable rows)) {k : Nat} {r : Term signature × Term signature}
    (hr : rows[k]? = some r) {Γ : SortCtx genSignature} (hπ : InT genSignature Γ A r.1)
    (ht : InT genSignature Γ B r.2) (x z : Term signature) :
    StarRelates κ a b (rowTable rows) k x z ↔
      ∃ σ, ClosedSorted genSignature Γ σ ∧ Term.subst σ r.1 = x ∧ Term.subst σ r.2 = z :=
  starRelates_iff_of_typed ha hb hT.shape
    (by rw [rowTable_apply, hr]; rfl)
    (rayRef_rowTable.mpr ⟨r, hr, .inl ⟨rfl, rfl⟩⟩) (rayRef_rowTable.mpr ⟨r, hr, .inr ⟨rfl, rfl⟩⟩)
    (rayTyped_patternStar ha hb hπ ht) x z

/-- **The star of a row of closed values relates that pair alone** (support; ledger S0.sequent):
for a row `(c, d)` of a value of `A` and a value of `B`, the star at its index relates `x` to `z`
iff `x = c` and `z = d` (`starRelates_rowTable_iff` under the empty context, closed terms being
fixed by every substitution). -/
theorem starRelates_rowTable_value_iff (ha : κ a = some A) (hb : κ b = some B)
    (hT : PerStarArrow κ a b (rowTable rows)) {k : Nat} {r : Term signature × Term signature}
    (hr : rows[k]? = some r) (hc : IsValue genSignature A r.1) (hd : IsValue genSignature B r.2)
    (x z : Term signature) :
    StarRelates κ a b (rowTable rows) k x z ↔ x = r.1 ∧ z = r.2 := by
  rw [starRelates_rowTable_iff ha hb hT hr (isValue_iff_inT_none.mp hc)
    (isValue_iff_inT_none.mp hd)]
  constructor
  · rintro ⟨σ, -, rfl, rfl⟩
    exact ⟨LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc) σ,
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hd) σ⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun y => .var y, (fun _ _ h => by cases h),
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc) _,
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hd) _⟩

end Tables

end TranscendentalSyntax.MLL.CaseTyped
