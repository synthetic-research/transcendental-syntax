import Experiments.CaseTyped.CoproductContextCalibration
import Experiments.CaseTyped.CoproductJointContextProofs
import Experiments.CaseTyped.CoproductEtaProofs

/-!
# R_c⁺: η and the mediating arrow's uniqueness up to the contexts with pairing, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module joins two results about one pair of arrows, the
arrow `2 → 1` and a copairing of its two restrictions: #534's fixture
(`CaseTyped.CoproductContextCalibration`), which separates them by a context of selected
composition, and #541's theorem that their composites with each injection are equivalent in every
one-hole context with pairing (`CaseTyped.CoproductJointContextProofs`). It is the "downstream
calibration importing both" that the review of #541 asks for in its item 7, so that no proof
module imports a calibration. It also proves the two fixtures of the exact η criterion
(`CaseTyped.CoproductEta`, (H5)). Nothing imports this module.

**What it proves, in two parts.** *Part 1, the joint fixture.* Let `h = toUnitArrow`, the arrow
`2 → 1`, the one generic star `x ↦ ⋆`; let
`E₁` and `E₂` be any selected composites of `ι₁` and of `ι₂` then `h`, its two restrictions; and
let `F` be any copairing of `E₁` and `E₂`. Every statement is for every such `E₁`, `E₂` and `F`,
at every typing with an atom `a` of sort `2`, an atom `b` of sort `1`, and an atom `u` of sort
`1`, which may be `b`.
- *The separator is a context of the grammar* (`genericPointContext`,
  `sends_genericPointContext`): #534's separating context, the generic point `[+i(⋆), −o(x)]` in
  front, is `PairingContexts.Context.compLeft` around the hole. It is built by composition alone,
  so it asks for no atom of a product sort.
- *The joined statement* (`calEtaMediator_joined`), six clauses, each with what it takes.
  1. `h` and `F` are case-defined arrows `2 → 1`, and `F ≃_c h` (#529's η). No `HMGU`.
  2. They do not have the same capped hitting function on joint patterns. No `HMGU`.
  3. *Every execution of the separator*: a result at `h` is a member of `⊢ 1^⊥, 1`, a result at
     `F` fails every test, and the two are not `≃_c`. No `HMGU`.
  4. *η fails up to `PairingContextEquiv`*: under `HMGU`, `h` and `F` are not equivalent in the
     one-hole contexts with pairing, in either order. By inclusion: `PairingContextEquiv` lies
     inside `ContextEquiv`, up to which #534 separates them.
  5. *The restrictions agree up to `PairingContextEquiv`*: every selected composite of an
     injection then `h` is `PairingContextEquiv` to every selected composite of that injection
     then `F`. No `HMGU`: #541's `copairRestrictionsPairingContext_holds`.
  6. *Existence, apart, under `HMGU`*: the separator has a result at each of `h` and `F`, and
     each injection has a selected composite with each.
- *η fails up to `PairingContextEquiv`, gathered* (`calEtaNotPairingContextual`): under `HMGU`,
  at every typing with an atom of sort `2` and an atom of sort `1`, there are restrictions and a
  copairing `F` of them such that `F` is a case-defined arrow, `F ≃_c h`, and `F` and `h` are not
  `PairingContextEquiv`.
- *The mediating arrow is not unique up to `PairingContextEquiv`, gathered*
  (`calMediatorNotUniquePairingContext`): under `HMGU`, there are two case-defined arrows
  `2 → 1` whose composites with each injection are `PairingContextEquiv`, exist, and which are
  not `PairingContextEquiv`.

*Part 2, the fixtures of the exact η criterion* (`CaseTyped.CoproductEta`'s (H5)).
- *Where it fails* (`fixtureEtaCriterionFails_holds`): at the arrow `2 → 1` the pattern
  `pair(x, ⋆)` is hit by exactly one star, through both tags; so the criterion fails, the arrow
  and every copairing of its restrictions do not have the same capped hitting function on joint
  patterns, by (H3), and, under `HMGU` with an atom of sort `1 × 2` or `2 × 1`, they are not
  `PairingContextEquiv`, by (H4). This is clause 4 of the joined statement again, read off the
  criterion; there it takes no atom of a product sort, and here it takes one, the reading
  context's.
- *Where it holds* (`perStarArrow_fullDiag`, `starRelates_fullDiag_iff`,
  `jointWindow_two_antidiagonal`, `etaCriterion_fullDiag`, `fixtureEtaCriterionHolds_holds`): at
  `2 → 2`, the table of the rows `(x, y)` and `(x, x)`, the stars `x ↦ y` and `x ↦ x`. Its star
  `x ↦ y` relates an input under each tag, so it is a copairing of no two per-star arrows. The
  criterion holds: a typed pattern of `2 × 2` that holds `(inl ⋆, inr ⋆)` and `(inr ⋆, inl ⋆)`
  holds every pair, by the minimality of their anti-unifier (#526's T1), so a pattern that
  `x ↦ y` hits through both tags is hit by `x ↦ x` too. So the table and every copairing of its
  two restrictions have the same capped hitting function on joint patterns and are
  `PairingContextEquiv`, with no `HMGU`. The equivalence is not between two arrows that the pole
  rejects at every window: the closed pattern `pair(inl ⋆, inr ⋆)` is hit by one star only.

**Which atoms each clause takes.** The inequivalence (clauses 3 and 4, and the two gathered
statements' last clauses) takes an atom of sort `2`, an atom of sort `1` where the arrows end,
and an atom of sort `1` where the separator starts, which may be the same one. *No atom of a
product sort is asked*: the separator is a context by composition, and `PairingContextEquiv`
quantifies over the contexts that the assignment allows, of which it is one at every assignment.
The equivalence of the restrictions (clause 5) takes the same atoms. `HMGU` is a hypothesis of
existence only: of clause 6, and of clause 4 and the gathered statements, whose separating
results must exist.

**What this is, exactly.** A failure of η and of the mediating arrow's uniqueness *for the
supplied injections `ι₁`, `ι₂` and the supplied copairing* (`injArrow`, `CopairOf`), up to
`PairingContextEquiv`, at the smallest sum. **It is not the nonexistence of every coproduct**
up to that relation: no other candidate injections or copairing are considered, and no universal
property is refuted beyond these two clauses of the supplied construction.

**Source contract.**
- The review of #541 (review 6170615542), item 7: "Non-equivalence under a coarser relation
  implies non-equivalence under the finer relation, but equality of the restricted mediators
  under the coarser relation does not imply equality under the finer one.
  copairRestrictionsPairingContext_holds supplies the latter independently. Join it with #534's
  actual generic vs split terminal fixture in a downstream calibration importing both
  calibrations if needed, with actual existence separated under HMGU. Be explicit about the
  assignment: the #534 composition-only separator is available in the new grammar via compLeft,
  so the inequivalence need not assume a product atom. This yields a failure of uniqueness for
  the supplied injections/copair construction, not nonexistence of all possible coproducts."
- The brief of this step (porter C4, wave 6 of #58's C3 programme), item 1 (a); and item 1 (b),
  (H5), for the two fixtures: "At #534's fixture the criterion fails, which gives (a)'s first
  clause again; and one fixture where it holds and η holds, with an arrow that is no copairing by
  construction." Their statements are `CoproductEta.fixtureEtaCriterionFails` and
  `CoproductEta.fixtureEtaCriterionHolds` (`CaseTyped.CoproductEta`).
- #534, in the library: `CoproductContexts.fixtureGenericRestrictions` (l. 357),
  `CoproductContexts.fixtureGenericRestrictions_separated` (l. 397),
  `CoproductContexts.fixtureGenericRestrictions_exist` (l. 446),
  `CoproductContexts.copairEtaNotContextual` (l. 470) and
  `CoproductContexts.copairMediatorNotUnique` (l. 490), of `CaseTyped.CoproductContexts`, proved
  in `CaseTyped.CoproductContextCalibration`.
- #541, in the library: `CoproductJointContexts.copairRestrictionsPairingContext`
  (`CaseTyped.CoproductJointContexts`, l. 369), proved in
  `CaseTyped.CoproductJointContextProofs`.
- #537, in the library: `PairingContexts.Context` (`CaseTyped.PairingContexts`, l. 698),
  `PairingContextEquiv` (l. 760) and `pairingContextGreatest` (l. 817), whose third clause is
  the inclusion in `ContextEquiv`; (J1), `jointHittingRefinesRectangles` (l. 378).

**What is not claimed.**
- The nonexistence of a coproduct up to `PairingContextEquiv`, or of a terminal object up to it:
  this is about the supplied injections, copairing and unit arrow.
- A general statement: every theorem here is about named arrows. That η fails at every sum is
  not claimed; the criterion that says where it holds is `CaseTyped.CoproductEta`'s, proved in
  `CaseTyped.CoproductEtaProofs`.
- Anything about the laws of the case-defined arrows up to `≃_c` (#529), which hold: both arrows
  of part 1 are case-defined and `≃_c`, and the context that separates them is a per-star arrow
  that is not case-defined. The table of part 2 is ill-split, its two stars relating one input,
  and is no member. The distinction from `CaseHom` stays.
- A category, a quotient type or an identity type, anything about univalence, a context with
  more than one hole, or anything at N.
- A count of shadow classes: "fails every test" is #534's verdict, the universe's split
  condition.

**Choices made here.**
- *The statements are theorems of this module*, as #537's joined statement is: they are about
  one pair of arrows, and no specification module states them.
- *The joined statement is for every restriction and every copairing*, with existence apart;
  the two gathered statements choose one, under `HMGU`, in the form of #534's
  `copairEtaNotContextual` and `copairMediatorNotUnique`, with `PairingContextEquiv` in the place
  of `ContextEquiv`.
- *The atom `u`* of sort `1` is kept apart from `b` in the joined statement and in the gathered
  statement on the mediating arrow, as in #534's fixture; `calEtaNotPairingContextual` takes
  `u = b`, to say that two atoms are enough.
- *Clause 4 is proved by inclusion*, as the brief sets it; clause 3 exhibits the separator as a
  context of the grammar, so that the same conclusion is read off the grammar's own contexts.
- *The arrow of the fixture where the criterion holds* is two stars at `2 → 2`, `x ↦ y` and
  `x ↦ x`, and not the generic star twice at `2 → 1`, which #534's remark names. By hand, not
  in Lean: that one passes too, but every pattern that it hits it hits twice, so nothing is read
  of it but "none" and "several". Here some patterns are hit once.
- *The typed patterns of `2 × 2` through the two points of the anti-diagonal* are read through
  the anti-unifier of the two pairs, whose two variables differ, as #537 reads a pulled-back
  window; no case analysis on the pattern is made.
- *Namespace.* Every declaration here is in `CoproductEta`.

**Choice.** `Classical.choice` enters through `SelectedCompositeExecution`,
`PairingContexts.Context.Sends`, `PairingContextEquiv` and the theorems applied. Its users here:
`sends_genericPointContext`, `calEtaMediator_joined`, `calEtaNotPairingContextual`,
`calMediatorNotUniquePairingContext`, `fixtureEtaCriterionFails_holds` and
`fixtureEtaCriterionHolds_holds`; and `not_equivC_of_member_of_fails`, through D1-a
(`rcShaped_of_arrowSequent`). `genericPointContext`, `perStarArrow_fullDiag`,
`starRelates_fullDiag_iff`, `jointWindow_two_antidiagonal` and `etaCriterion_fullDiag` use
`propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here: nothing. Calibration,
proved: `calEtaMediator_joined`, `calEtaNotPairingContextual`,
`calMediatorNotUniquePairingContext` and `fixtureEtaCriterionFails_holds` (G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU); `fixtureEtaCriterionHolds_holds` (G1.comp, given S0.*, S1.syntax
and S1.wire); `sends_genericPointContext` (G1.comp, given S0.* and S1.wire);
`perStarArrow_fullDiag`, `starRelates_fullDiag_iff`, `jointWindow_two_antidiagonal` and
`etaCriterion_fullDiag` (G1.comp, given S0.*); with the data `genericPointContext` (G1.comp).
Support, proved: `not_equivC_of_member_of_fails` (S0.interface).

**Imports.** `CaseTyped.CoproductContextCalibration`, for #534's fixture
(`fixtureGenericRestrictions_holds`, `fixtureGenericRestrictions_separated_holds`,
`fixtureGenericRestrictions_exist_holds`, `perStarArrow_toUnitArrow`,
`starRelates_toUnitArrow`, `perStarArrow_genericPoint`).
`CaseTyped.CoproductJointContextProofs`, for `copairRestrictionsPairingContext_holds`; through
it `CaseTyped.PairingContextProofs` (`pairingContextGreatest_holds`,
`jointHittingRefinesRectangles_holds`, `jointWindow_genericPair_iff`) and
`CaseTyped.PairingContexts` (`PairingContexts.Context`, `PairingContextEquiv`).
`CaseTyped.CoproductEtaProofs`, for (H3) and (H4) (`etaCriterionJointHitting_holds`,
`etaPairingContextEquiv_holds`); through it `CaseTyped.CoproductEta`, whose two fixtures are
proved here. The first is a calibration module, and this is one: no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

open PairingContexts CoproductContexts CoproductJointContexts

namespace CoproductEta

/-! ## A member against a constellation that fails every test -/

section Members

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {D D' : RawConstellation signature}

/-- **A member is not `≃_c` to a constellation that fails every test** (support; ledger
S0.interface): a member of `⊢ A^⊥, B` is R_c-shaped (D1-a, `rcShaped_of_arrowSequent`) with a
star, so it relates some pair, whose graph probe it passes (`psh_graphProbe_iff`); the graph
probe is an interface test (`testUniverse_graphProbe`), and the other constellation passes none.
#526's `not_equivC_of_rcShaped_of_not_splitsWellShaped`, with "fails every test" for its
hypothesis on the splits, which is how #534's fixture states its verdict. -/
theorem not_equivC_of_member_of_fails (ha : κ a = some A) (hb : κ b = some B)
    (hD : arrowSequent κ a b D) (hno : ∀ T, ¬ PSh (arrowLocation κ a b) D' T) :
    ¬ EquivC (arrowLocation κ a b) D D' := by
  have hrc := rcShaped_of_arrowSequent ha hb hD
  have hne := exists_occurs_of_rcShaped hrc
  obtain ⟨x, y, hxy⟩ := exists_arrowRel_of_rcShaped ha hb hrc hne
  obtain ⟨hx, hy⟩ := isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
    (arrowLocation_sortAt_output.trans hb) hxy
  intro heq
  exact hno _ ((heq _ (testUniverse_graphProbe ha hb hx hy)).mp
    ((psh_graphProbe_iff SortOracle.gen ha hb hrc hne hx hy).mpr hxy))

end Members

/-! ## #534's separator, as a context of the grammar -/

section JointFixture

variable {κ : Nat → Option (CaseSort genSignature.Base)} {u a b : Nat}
  {E₁ E₂ F : RawConstellation signature}

/-- **#534's separating context, as a context of #537's grammar** (calibration; ledger G1.comp;
the review of #541, item 7: "the #534 composition-only separator is available in the new grammar
via compLeft"): the selected composition with the generic point `[+i(⋆), −o(x)] : 1 → 2` in
front, around the hole. A context from `(a, b)`, where an arrow out of `2` stands, to `(u, b)`,
of depth one, with one hole. It has no pairing, so it asks for no atom of a product sort: an atom
`u` of sort `1` and the atom `a` of sort `2` are all it reads of the assignment. -/
def genericPointContext (b : Nat) (hu : κ u = some .one) (ha : κ a = some Fixtures.two) :
    Context κ a b u b :=
  .compLeft u .one (oneStarArrow unitTerm X) hu (perStarArrow_genericPoint hu ha) .hole

/-- **What the separator sends an arrow to** (calibration; ledger G1.comp, given S0.* and
S1.wire): the selected composites of the generic point then the arrow, by definition of
`PairingContexts.Context.Sends`. So #534's statements about those composites are statements
about the results of a context of the grammar. -/
theorem sends_genericPointContext (hu : κ u = some .one) (ha : κ a = some Fixtures.two)
    (G D : RawConstellation signature) :
    (genericPointContext b hu ha).Sends G D ↔
      SelectedCompositeExecution a (oneStarArrow unitTerm X) G D := by
  constructor
  · rintro ⟨G₀, hG₀, hD⟩
    obtain rfl : G₀ = G := hG₀
    exact hD
  · exact fun hD => ⟨G, rfl, hD⟩

/-! ## The joined statement -/

/-- **η and the mediating arrow's uniqueness, up to the one-hole contexts with pairing, at the
arrow `2 → 1`** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the
review of #541, item 7: "Join it with #534's actual generic vs split terminal fixture in a
downstream calibration …, with actual existence separated under HMGU. Be explicit about the
assignment"). At a typing with an atom `a` of sort `2`, an atom `b` of sort `1` and an atom `u`
of sort `1`, which may be `b`, let `h = toUnitArrow`, `E₁` and `E₂` be any selected composites of
`ι₁` and of `ι₂` then `h`, and `F` be any copairing of `E₁` and `E₂`.
1. *The two arrows*: `h` and `F` are case-defined arrows `2 → 1`, and `F ≃_c h`, by #529's η
   (`fixtureGenericRestrictions_holds`). No `HMGU`.
2. *The invariant tells them apart*: they do not have the same capped hitting function on joint
   patterns, not having it on rectangles (#534's fixture, with #537's (J1)). No `HMGU`.
3. *Every execution of the separator*, the context `genericPointContext` of the grammar: every
   result at `h` is a member of `⊢ 1^⊥, 1`, every result at `F` fails every test, and no result
   at `h` is `≃_c` to a result at `F` (`fixtureGenericRestrictions_separated_holds`,
   `not_equivC_of_member_of_fails`). No `HMGU`. **Atoms: `u : 1`, `a : 2` and `b : 1`; none of a
   product sort.**
4. *η fails up to `PairingContextEquiv`*: with principal unifiers (`HMGU`), `h` and `F` are not
   equivalent in the one-hole contexts with pairing, in either order. By inclusion:
   `PairingContextEquiv` lies inside `ContextEquiv` (`pairingContextGreatest_holds`, clause 3),
   and they are not context-equivalent (#534). `HMGU` makes the separating results exist. The
   same atoms as clause 3.
5. *The restrictions agree up to `PairingContextEquiv`*: for either injection `ι`, every
   selected composite of `ι` then `h` is `PairingContextEquiv`, at `1 → 1`, to every selected
   composite of `ι` then `F` (#541's `copairRestrictionsPairingContext_holds`). No `HMGU`, no
   atom of a product sort.
6. *Existence, apart, under `HMGU`*: the separator has a result at `h` and one at `F`; and each
   injection has a selected composite with `h` and one with `F`
   (`fixtureGenericRestrictions_exist_holds`). A copairing of any two constellations exists with
   no hypothesis (`exists_copairOf`).

So, under `HMGU`, by 1 and 4 η fails up to `PairingContextEquiv` at `h`; and by 4, 5 and 6 `h`
and `F` are two mediating arrows of one pair of arrows `1 → 1` that are not equivalent.
**This is a failure for the supplied injections and the supplied copairing. It is not the
nonexistence of every coproduct up to `PairingContextEquiv`.** Both arrows are case-defined, and
#529's laws up to `≃_c` are not touched: the separating context is a per-star arrow that is not
case-defined. -/
theorem calEtaMediator_joined (hu : κ u = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) (h₁ : SelectedCompositeExecution a (injArrow false) toUnitArrow E₁)
    (h₂ : SelectedCompositeExecution a (injArrow true) toUnitArrow E₂)
    (hF : CopairOf (rootSite 0) E₁ E₂ F) :
    (CaseArrow κ a b toUnitArrow ∧ CaseArrow κ a b F ∧
      EquivC (arrowLocation κ a b) F toUnitArrow) ∧
    ¬ SameJointHitting κ a b toUnitArrow F ∧
    (∀ D D', (genericPointContext b hu ha).Sends toUnitArrow D →
      (genericPointContext b hu ha).Sends F D' →
        arrowSequent κ u b D ∧ (∀ T, ¬ PSh (arrowLocation κ u b) D' T) ∧
          ¬ EquivC (arrowLocation κ u b) D D') ∧
    (HMGU → ¬ PairingContextEquiv κ a b toUnitArrow F ∧
      ¬ PairingContextEquiv κ a b F toUnitArrow) ∧
    (∀ (c₀ : Bool) D D', SelectedCompositeExecution a (injArrow c₀) toUnitArrow D →
      SelectedCompositeExecution a (injArrow c₀) F D' → PairingContextEquiv κ u b D D') ∧
    (HMGU → ((∃ D, (genericPointContext b hu ha).Sends toUnitArrow D) ∧
        ∃ D', (genericPointContext b hu ha).Sends F D') ∧
      ∀ c₀ : Bool, (∃ D, SelectedCompositeExecution a (injArrow c₀) toUnitArrow D) ∧
        ∃ D', SelectedCompositeExecution a (injArrow c₀) F D') := by
  obtain ⟨⟨hhc, hFc⟩, -, -, ⟨hη, -⟩, -, hnS, -⟩ :=
    fixtureGenericRestrictions_holds κ a b ha hb E₁ E₂ F h₁ h₂ hF
  obtain ⟨-, hmem, hfail, -, hnot⟩ :=
    fixtureGenericRestrictions_separated_holds κ u a b hu ha hb E₁ E₂ F h₁ h₂ hF
  have hex := fun hMGU => fixtureGenericRestrictions_exist_holds hMGU a
  refine ⟨⟨hhc, hFc, hη⟩,
    fun hSJ => hnS (jointHittingRefinesRectangles_holds κ a b _ _ hSJ),
    fun D D' hD hD' => ?_, fun hMGU => ⟨fun h => ?_, fun h => ?_⟩,
    fun c₀ D D' hD hD' => ?_, fun hMGU => ?_⟩
  · have mD := (hmem D ((sends_genericPointContext hu ha _ _).mp hD)).1
    have fD' := (hfail D' ((sends_genericPointContext hu ha _ _).mp hD')).1
    exact ⟨mD, fD', not_equivC_of_member_of_fails hu hb mD fD'⟩
  · exact hnot hMGU ((pairingContextGreatest_holds κ).2.2.1 a b _ _ h)
  · exact hnot hMGU (contextEquiv_symm ((pairingContextGreatest_holds κ).2.2.1 a b _ _ h))
  · refine copairRestrictionsPairingContext_holds κ u a b .one .one .one c₀ ?_ ha hb toUnitArrow
      E₁ E₂ F (perStarArrow_toUnitArrow ha hb) h₁ h₂ hF D D' hD hD'
    cases c₀ <;> exact hu
  · obtain ⟨e₁, e₂, -, hall⟩ := hex hMGU
    obtain ⟨g₁, g₂, ⟨D, hD⟩, ⟨D', hD'⟩⟩ := hall E₁ E₂ F h₁ h₂ hF
    refine ⟨⟨⟨D, (sends_genericPointContext hu ha _ _).mpr hD⟩,
      ⟨D', (sends_genericPointContext hu ha _ _).mpr hD'⟩⟩, fun c₀ => ?_⟩
    cases c₀
    · exact ⟨e₁, g₁⟩
    · exact ⟨e₂, g₂⟩

/-! ## The two failures, gathered -/

/-- **η fails up to the one-hole contexts with pairing, at the arrow `2 → 1`** (calibration;
ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the brief of this step, item 1 (a):
"at #534's fixture, the copairing of the restrictions of x ↦ ⋆ is ≃_c to it and not
PairingContextEquiv to it"): with principal unifiers (`HMGU`), at every typing with an atom `a`
of sort `2` and an atom `b` of sort `1`, there are selected composites `E₁` and `E₂` of the two
injections with the arrow `2 → 1` and a copairing `F` of them such that `F` is a case-defined
arrow `2 → 1`, `F ≃_c toUnitArrow`, and `F` and `toUnitArrow` are not equivalent in the one-hole
contexts with pairing. #534's `copairEtaNotContextual`, with `PairingContextEquiv` for
`ContextEquiv`, which contains it. **Atoms: `a : 2` and `b : 1` only**, the separator starting
at `b`; none of a product sort. By `calEtaMediator_joined` it is so for every such `E₁`, `E₂`
and `F`; this statement gathers one, with its existence. It is a failure for the supplied
injections and copairing, and not the nonexistence of every coproduct. -/
theorem calEtaNotPairingContextual : HMGU →
    ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat), κ a = some Fixtures.two →
      κ b = some .one →
      ∃ E₁ E₂ F, SelectedCompositeExecution a (injArrow false) toUnitArrow E₁ ∧
        SelectedCompositeExecution a (injArrow true) toUnitArrow E₂ ∧
        CopairOf (rootSite 0) E₁ E₂ F ∧ CaseArrow κ a b F ∧
        EquivC (arrowLocation κ a b) F toUnitArrow ∧
        ¬ PairingContextEquiv κ a b F toUnitArrow := by
  intro hMGU κ a b ha hb
  obtain ⟨⟨E₁, h₁⟩, ⟨E₂, h₂⟩, hcop, -⟩ := fixtureGenericRestrictions_exist_holds hMGU a
  obtain ⟨F, hF⟩ := hcop E₁ E₂
  obtain ⟨⟨-, hFc, hη⟩, -, -, hnot, -⟩ := calEtaMediator_joined hb ha hb h₁ h₂ hF
  exact ⟨E₁, E₂, F, h₁, h₂, hF, hFc, hη, (hnot hMGU).2⟩

/-- **Up to the one-hole contexts with pairing a mediating arrow is not unique** (calibration;
ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the brief of this step, item 1 (a):
"#534's two arrows have PairingContextEquiv composites with each injection, by
copairRestrictionsPairingContext_holds, and are not PairingContextEquiv"): with principal
unifiers (`HMGU`), at every typing with atoms of the sorts `1`, `2` and `1`, there are two
case-defined arrows `k, k' : 2 → 1` such that
- every selected composite of `ι₁` then `k` is equivalent, in every one-hole context with
  pairing, to every selected composite of `ι₁` then `k'`, at `1 → 1`, and the same with `ι₂`;
- those four composites exist;
- `k` and `k'` are not equivalent in the one-hole contexts with pairing.

They are the arrow `2 → 1` and a copairing of its two restrictions. #534's
`copairMediatorNotUnique`, with `PairingContextEquiv` for `ContextEquiv`. The first clause does
not follow from #534's by inclusion, the relation being finer: it is #541's
`copairRestrictionsPairingContext_holds`. The last does. **Atoms: `u : 1`, where the restricted
composites start, `a : 2` and `b : 1`; `u` may be `b`; none of a product sort.** `HMGU` is a
hypothesis of the existence clause and of the last clause, whose separating results must exist.
So the uniqueness clause of #529's coproduct (`copairOf_unique`), which holds up to `≃_c`, fails
with `PairingContextEquiv` in its place, at the smallest sum, *for the supplied injections and
copairing*. No universal property up to `PairingContextEquiv` is claimed, and the nonexistence
of a coproduct up to it is not. -/
theorem calMediatorNotUniquePairingContext : HMGU →
    ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (u a b : Nat), κ u = some .one →
      κ a = some Fixtures.two → κ b = some .one →
      ∃ k k', CaseArrow κ a b k ∧ CaseArrow κ a b k' ∧
        (∀ D D', SelectedCompositeExecution a (injArrow false) k D →
          SelectedCompositeExecution a (injArrow false) k' D' →
          PairingContextEquiv κ u b D D') ∧
        (∀ D D', SelectedCompositeExecution a (injArrow true) k D →
          SelectedCompositeExecution a (injArrow true) k' D' →
          PairingContextEquiv κ u b D D') ∧
        ((∃ D, SelectedCompositeExecution a (injArrow false) k D) ∧
          (∃ D, SelectedCompositeExecution a (injArrow true) k D) ∧
          (∃ D', SelectedCompositeExecution a (injArrow false) k' D') ∧
          ∃ D', SelectedCompositeExecution a (injArrow true) k' D') ∧
        ¬ PairingContextEquiv κ a b k k' := by
  intro hMGU κ u a b hu ha hb
  obtain ⟨⟨E₁, h₁⟩, ⟨E₂, h₂⟩, hcop, -⟩ := fixtureGenericRestrictions_exist_holds hMGU a
  obtain ⟨F, hF⟩ := hcop E₁ E₂
  obtain ⟨⟨hhc, hFc, -⟩, -, -, hnot, hres, hex⟩ := calEtaMediator_joined hu ha hb h₁ h₂ hF
  obtain ⟨-, hexι⟩ := hex hMGU
  exact ⟨toUnitArrow, F, hhc, hFc, hres false, hres true,
    ⟨(hexι false).1, (hexι true).1, (hexι false).2, (hexι true).2⟩, (hnot hMGU).1⟩

end JointFixture

/-! ## (H5): the fixtures of the η criterion -/

section EtaFixtures

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **Fixture, proved: at #534's arrow `2 → 1` the criterion fails** (calibration; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement
`CoproductEta.fixtureEtaCriterionFails`). The one star of `toUnitArrow` relates every value of
`2` to `⋆` (#534's `starRelates_toUnitArrow`): it hits the pattern `pair(x, ⋆)` at
`(inl ⋆, ⋆)` and at `(inr ⋆, ⋆)`, and it is the only star. So `SoleStarThroughBothTags` holds
there and the criterion fails. The two consequences are (H3) and (H4) of
`CaseTyped.CoproductEtaProofs`, read from right to left: the arrow and a copairing of its
restrictions do not have the same capped hitting function on joint patterns; and, under `HMGU`
with an atom of sort `1 × 2` or `2 × 1`, they are not equivalent in the one-hole contexts with
pairing. `calEtaMediator_joined` proves that last clause with no atom of a product sort. A
failure for the supplied injections and copairing. -/
theorem fixtureEtaCriterionFails_holds : fixtureEtaCriterionFails := by
  intro κ a b ha hb
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hW : InT genSignature (genericCtx Fixtures.two) (.prod Fixtures.two .one)
      (pairTerm X unitTerm) := .pair (inT_genericPoint (sortInhabited_gen _)) .unit
  have hin : ∀ {v : Term signature}, IsValue genSignature Fixtures.two v →
      InstanceSet genSignature (genericCtx Fixtures.two) (pairTerm X unitTerm)
        (pairTerm v unitTerm) := fun hv => by
    obtain ⟨σ, hσ, hσ0⟩ := (instanceSet_genericPoint_iff (sortInhabited_gen _) _).mpr hv
    exact instanceSet_pair_iff.mpr ⟨σ, hσ, hσ0, subst_unitTerm σ⟩
  have hsole : SoleStarThroughBothTags κ a b toUnitArrow (genericCtx Fixtures.two)
      (pairTerm X unitTerm) :=
    ⟨0, ⟨unitTerm, unitTerm, hin hl, (starRelates_toUnitArrow ha hb _ _).mpr ⟨rfl, hl, rfl⟩⟩,
      ⟨unitTerm, unitTerm, hin hr, (starRelates_toUnitArrow ha hb _ _).mpr ⟨rfl, hr, rfl⟩⟩,
      fun k' ⟨x, z, _, hk⟩ => ((starRelates_toUnitArrow ha hb x z).mp hk).1⟩
  have hnc : ¬ EtaCriterion κ a b toUnitArrow := fun hc =>
    hc .one .one .one ha hb _ _ hW hsole
  refine ⟨hW, hsole, hnc, fun E₁ E₂ F h₁ h₂ hF => ?_⟩
  have hh := perStarArrow_toUnitArrow ha hb
  exact ⟨fun hS => hnc ((etaCriterionJointHitting_holds κ a b .one .one .one ha hb toUnitArrow
      E₁ E₂ F hh h₁ h₂ hF).1.mp hS),
    fun hMGU d hd hPC => hnc ((etaPairingContextEquiv_holds κ a b .one .one .one ha hb
      toUnitArrow E₁ E₂ F hh h₁ h₂ hF).2 hMGU d hd hPC)⟩

/-- **The two stars `x ↦ y` and `x ↦ x` are a per-star arrow `2 → 2`** (calibration; ledger
G1.comp, given S0.*): the table of the rows `(x, y)` and `(x, x)`, the first typed under the
context of the generic pair and the second under the generic point's
(`perStarArrow_rowTable_of_typed`). No choice. -/
theorem perStarArrow_fullDiag (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two) :
    PerStarArrow κ a b (rowTable [(X, .var 1), (X, X)]) :=
  perStarArrow_rowTable_of_typed ha hb fun r hr => by
    rcases List.mem_cons.mp hr with h | h
    · rw [h]
      exact ⟨_, (inT_genericPair Fixtures.two Fixtures.two).1,
        (inT_genericPair Fixtures.two Fixtures.two).2⟩
    · rw [List.mem_singleton.mp h]
      exact ⟨_, inT_genericPoint (sortInhabited_gen Fixtures.two),
        inT_genericPoint (sortInhabited_gen Fixtures.two)⟩

/-- **The relations of the two stars `x ↦ y` and `x ↦ x`** (calibration; ledger G1.comp, given
S0.*): the star at `0` relates every value of `2` to every value of `2`, the star at `1` relates
each value of `2` to itself, and there is no other star (`starRelates_rowTable_iff`,
`jointWindow_genericPair_iff`). No choice. -/
theorem starRelates_fullDiag_iff (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two)
    (k : Nat) (x z : Term signature) :
    StarRelates κ a b (rowTable [(X, .var 1), (X, X)]) k x z ↔
      (k = 0 ∧ IsValue genSignature Fixtures.two x ∧ IsValue genSignature Fixtures.two z) ∨
        (k = 1 ∧ IsValue genSignature Fixtures.two x ∧ z = x) := by
  have hT := perStarArrow_fullDiag ha hb
  have hX : InT genSignature (genericCtx Fixtures.two) Fixtures.two X :=
    inT_genericPoint (sortInhabited_gen _)
  have h0 : ∀ x z, StarRelates κ a b (rowTable [(X, .var 1), (X, X)]) 0 x z ↔
      IsValue genSignature Fixtures.two x ∧ IsValue genSignature Fixtures.two z := fun x z =>
    ((starRelates_rowTable_iff ha hb hT (r := (X, .var 1)) rfl
      (inT_genericPair Fixtures.two Fixtures.two).1 (inT_genericPair Fixtures.two Fixtures.two).2
      x z).trans instanceSet_pair_iff.symm).trans (jointWindow_genericPair_iff x z)
  have h1 : ∀ x z, StarRelates κ a b (rowTable [(X, .var 1), (X, X)]) 1 x z ↔
      IsValue genSignature Fixtures.two x ∧ z = x := fun x z => by
    rw [starRelates_rowTable_iff ha hb hT (r := (X, X)) rfl hX hX]
    constructor
    · rintro ⟨σ, hσ, rfl, rfl⟩
      exact ⟨hσ 0 _ (ite_eq_left rfl), rfl⟩
    · rintro ⟨hx, rfl⟩
      obtain ⟨σ, hσ, hσ0⟩ := (instanceSet_genericPoint_iff (sortInhabited_gen _) _).mpr hx
      exact ⟨σ, hσ, hσ0, hσ0⟩
  constructor
  · intro hk
    have hlt : k < 2 := occurs_rowTable.mp hk.occurs
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact .inl ⟨rfl, (h0 x z).mp hk⟩
    · exact .inr ⟨rfl, (h1 x z).mp hk⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact (h0 x z).mpr h
    · exact (h1 x z).mpr h

/-- **A typed pattern of `2 × 2` through the two points of the anti-diagonal holds every pair**
(calibration; ledger G1.comp, given S0.*; #537's `PairingContexts.IsTwoPointPatternWindow`, whose
docstring gives the anti-diagonal of `2 × 2` as a set with no two-point property, by hand): if
`(inl ⋆, inr ⋆)` and `(inr ⋆, inl ⋆)` are in the window of a typed pattern `W` of `2 × 2`, every
pair of values of `2` is. The anti-unifier of the two pairs (#526's T1,
`isAntiUnifier_antiUnify`) is a pair of two variables, the two components disagreeing
(`antiUnify_pair`, `antiUnify_inl_inr`, `antiUnify_inr_inl`, by definition); the two variables
differ, one substitution sending them to `inl ⋆` and `inr ⋆`; so every pair of values is an
instance of it, and so of `W`, by minimality. So no typed pattern of `2 × 2` has the
anti-diagonal for its window. No unification and no choice. -/
theorem jointWindow_two_antidiagonal {Γ : SortCtx genSignature} {W : Term signature}
    (hW : InT genSignature Γ (.prod Fixtures.two Fixtures.two) W)
    (h₁ : jointWindow Γ W (inlTerm unitTerm) (inrTerm unitTerm))
    (h₂ : jointWindow Γ W (inrTerm unitTerm) (inlTerm unitTerm)) {x z : Term signature}
    (hx : IsValue genSignature Fixtures.two x) (hz : IsValue genSignature Fixtures.two z) :
    jointWindow Γ W x z := by
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  obtain ⟨ΓM, ⟨hM, -, -, hmin⟩, θ, -, hθ, -, e, -, -, -⟩ :=
    isAntiUnifier_antiUnify (τ := .prod Fixtures.two Fixtures.two)
      (u := pairTerm (inlTerm unitTerm) (inrTerm unitTerm))
      (v := pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) (.pair hl hr) (.pair hr hl)
  refine hmin Γ W hW h₁ h₂ _ ?_
  have hM' : InT genSignature ΓM (.prod Fixtures.two Fixtures.two)
      (pairTerm (.var (disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm)))
        (.var (disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm)))) := hM
  have e' : Term.subst θ
      (pairTerm (.var (disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm)))
        (.var (disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm)))) =
      pairTerm (inlTerm unitTerm) (inrTerm unitTerm) := e
  rw [subst_pairTerm] at e'
  obtain ⟨e₁, e₂⟩ := pairTerm_inj e'
  obtain ⟨m₁, m₂⟩ := InTWith.prod_pairTerm_inv hM'
  have hd : disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm) ≠
      disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm) := fun ed =>
    inlTerm_ne_inrTerm (e₁.symm.trans ((congrArg θ ed).trans e₂))
  cases m₁ with
  | var v₁ =>
    cases m₂ with
    | var v₂ =>
      show InstanceSet genSignature ΓM (pairTerm _ _) (pairTerm x z)
      refine instanceSet_pair_iff.mpr
        ⟨fun n => if n = disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm)
          then x else if n = disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm)
          then z else θ n, fun n s hn => ?_, ite_eq_left rfl, ?_⟩
      · show IsValue genSignature s (if n = _ then x else if n = _ then z else θ n)
        by_cases h1 : n = disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm)
        · rw [ite_eq_left h1]
          rw [h1, v₁.1] at hn
          cases hn
          exact hx
        · rw [ite_eq_right h1]
          by_cases h2 : n = disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm)
          · rw [ite_eq_left h2]
            rw [h2, v₂.1] at hn
            cases hn
            exact hz
          · rw [ite_eq_right h2]
            exact hθ n s hn
      · show (if disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm) =
            disagreementVar Fixtures.two (inlTerm unitTerm) (inrTerm unitTerm) then x
          else if disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm) =
            disagreementVar Fixtures.two (inrTerm unitTerm) (inlTerm unitTerm) then z
          else θ _) = z
        rw [ite_eq_right hd.symm, ite_eq_left rfl]

/-- **The two stars `x ↦ y` and `x ↦ x` pass the η criterion** (calibration; ledger G1.comp,
given S0.*): for no typed pattern `W` of `2 × 2` does exactly one of the two stars hit `W` and
hit it through both tags.
- If the star `x ↦ y` hits `W` at `(inl ⋆, z₁)` and at `(inr ⋆, z₂)`: where `z₁ = inl ⋆` or
  `z₂ = inr ⋆` the star `x ↦ x` hits `W` there; otherwise `W` holds `(inl ⋆, inr ⋆)` and
  `(inr ⋆, inl ⋆)`, so every pair (`jointWindow_two_antidiagonal`), and `x ↦ x` hits it at
  `(inl ⋆, inl ⋆)`.
- If the star `x ↦ x` hits `W`, the star `x ↦ y` hits it at the same pair.

Either way a second star hits `W`. The values of `2` are `inl ⋆` and `inr ⋆`
(`isValue_sum_inv`). No execution, and no choice. -/
theorem etaCriterion_fullDiag (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two) :
    EtaCriterion κ a b (rowTable [(X, .var 1), (X, X)]) := by
  rintro A B C ha' hb' Γ W hW ⟨k, ⟨u₁, z₁, i₁, r₁⟩, ⟨u₂, z₂, i₂, r₂⟩, sole⟩
  cases Option.some.inj (ha.symm.trans ha')
  obtain rfl : Fixtures.two = A := Option.some.inj (hb.symm.trans hb')
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hT := perStarArrow_fullDiag ha hb
  have two : ∀ {v : Term signature}, IsValue genSignature Fixtures.two v →
      v = inlTerm unitTerm ∨ v = inrTerm unitTerm := fun hv => by
    rcases isValue_sum_inv hv with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
    · rw [eq_unitTerm_of_isValue_one hu]
      exact .inl rfl
    · rw [eq_unitTerm_of_isValue_one hu]
      exact .inr rfl
  obtain ⟨hv₁, hz₁⟩ := r₁.isValue ha hb hT.shape
  obtain ⟨hv₂, hz₂⟩ := r₂.isValue ha hb hT.shape
  obtain rfl : u₁ = unitTerm :=
    eq_unitTerm_of_isValue_one ((inTWith_injTerm_iff (B := .one) (C := .one) false).mp hv₁)
  obtain rfl : u₂ = unitTerm :=
    eq_unitTerm_of_isValue_one ((inTWith_injTerm_iff (B := .one) (C := .one) true).mp hv₂)
  -- a star that is not `k` and hits the pattern contradicts "exactly one"
  have other : ∀ {k' : Nat} {x z : Term signature}, k' ≠ k →
      InstanceSet genSignature Γ W (pairTerm x z) →
      StarRelates κ a b (rowTable [(X, .var 1), (X, X)]) k' x z → False :=
    fun hne hi hk' => hne (sole _ ⟨_, _, hi, hk'⟩)
  rcases (starRelates_fullDiag_iff ha hb k _ _).mp r₁ with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
  · -- the star `x ↦ y`: the star `x ↦ x` hits the pattern at `(l, l)` or at `(r, r)`
    have diag : ∀ {v : Term signature}, IsValue genSignature Fixtures.two v →
        InstanceSet genSignature Γ W (pairTerm v v) → False := fun hv hi =>
      other (k' := 1) (by decide) hi ((starRelates_fullDiag_iff ha hb 1 _ _).mpr
        (.inr ⟨rfl, hv, rfl⟩))
    rcases two hz₁ with rfl | rfl
    · exact diag hl i₁
    · rcases two hz₂ with rfl | rfl
      · exact diag hl (jointWindow_two_antidiagonal hW i₁ i₂ hl hl)
      · exact diag hr i₂
  · -- the star `x ↦ x`: the star `x ↦ y` hits the pattern wherever it does
    exact other (k' := 0) (by decide) i₁ ((starRelates_fullDiag_iff ha hb 0 _ _).mpr
      (.inl ⟨rfl, hv₁, hz₁⟩))

/-- **Fixture, proved: an arrow that is no copairing, at which the criterion and η hold**
(calibration; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the statement
`CoproductEta.fixtureEtaCriterionHolds`).
- *A per-star arrow*: `perStarArrow_fullDiag`.
- *No copairing*: the star `x ↦ y` relates `inl ⋆` to `inr ⋆` and `inr ⋆` to `inl ⋆`
  (`starRelates_fullDiag_iff`); a star of a copairing of two per-star arrows relates inputs
  under its one tag (#534's `taggedJoin_of_copairOf`), and `inl ⋆` and `inr ⋆` are under two.
- *The criterion*: `etaCriterion_fullDiag`.
- *η*: (H3) and (H4) of `CaseTyped.CoproductEtaProofs`, from the criterion; no `HMGU`.
- *Not degenerate*: the closed pattern `pair(inl ⋆, inr ⋆)` has the one pair `(inl ⋆, inr ⋆)`
  in its window (`instanceSet_value_iff`), which the star `x ↦ y` relates and the star `x ↦ x`
  does not.

The arrow is ill-split, and no member. That the restrictions exist under `HMGU` is
`etaCopairingsExist_holds`. -/
theorem fixtureEtaCriterionHolds_holds : fixtureEtaCriterionHolds := by
  intro κ a b ha hb
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hT := perStarArrow_fullDiag ha hb
  have hlr : StarRelates κ a b (rowTable [(X, .var 1), (X, X)]) 0 (inlTerm unitTerm)
      (inrTerm unitTerm) := (starRelates_fullDiag_iff ha hb 0 _ _).mpr (.inl ⟨rfl, hl, hr⟩)
  have hrl : StarRelates κ a b (rowTable [(X, .var 1), (X, X)]) 0 (inrTerm unitTerm)
      (inlTerm unitTerm) := (starRelates_fullDiag_iff ha hb 0 _ _).mpr (.inl ⟨rfl, hr, hl⟩)
  have hcrit := etaCriterion_fullDiag ha hb
  have hv : IsValue genSignature (.prod Fixtures.two Fixtures.two)
      (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) := .pair hl hr
  refine ⟨hT, ⟨hlr, hrl⟩, fun f g hf hg hF => ?_, hcrit, fun E₁ E₂ F h₁ h₂ hF => ?_,
    ⟨0, _, _, (instanceSet_value_iff hv).mpr rfl, hlr⟩, ?_⟩
  · -- a star of a copairing relates inputs under one tag
    obtain ⟨src, hrelT, -, -⟩ := taggedJoin_of_copairOf (A := Fixtures.two) (B := .one)
      (C := .one) hf hg hF
    rcases hs : src 0 with ⟨c₀, k⟩
    obtain ⟨-, hiff⟩ := hrelT 0 c₀ k hlr.occurs hs
    obtain ⟨u, hu, -⟩ := (hiff _ _).mp ((starRelates_typing ha hb 0 _ _).mp hlr)
    obtain ⟨u', hu', -⟩ := (hiff _ _).mp ((starRelates_typing ha hb 0 _ _).mp hrl)
    have e₁ : false = c₀ := (injTerm_inj (c := false) hu).1
    have e₂ : true = c₀ := (injTerm_inj (c := true) hu').1
    exact absurd (e₁.trans e₂.symm) (by decide)
  · exact ⟨(etaCriterionJointHitting_holds κ a b Fixtures.two .one .one ha hb _ E₁ E₂ F hT h₁
        h₂ hF).1.mpr hcrit,
      (etaPairingContextEquiv_holds κ a b Fixtures.two .one .one ha hb _ E₁ E₂ F hT h₁ h₂
        hF).1 hcrit⟩
  · rintro ⟨k, k', hkk, ⟨x, z, hi, hk⟩, ⟨x', z', hi', hk'⟩⟩
    obtain ⟨rfl, rfl⟩ := pairTerm_inj ((instanceSet_value_iff hv).mp hi)
    obtain ⟨rfl, rfl⟩ := pairTerm_inj ((instanceSet_value_iff hv).mp hi')
    have only : ∀ {j : Nat}, StarRelates κ a b (rowTable [(X, .var 1), (X, X)]) j
        (inlTerm unitTerm) (inrTerm unitTerm) → j = 0 := fun hj => by
      rcases (starRelates_fullDiag_iff ha hb _ _ _).mp hj with ⟨rfl, -⟩ | ⟨-, -, e⟩
      · rfl
      · exact absurd e.symm inlTerm_ne_inrTerm
    exact hkk ((only hk).trans (only hk').symm)

end EtaFixtures

end CoproductEta

end TranscendentalSyntax.MLL.CaseTyped
