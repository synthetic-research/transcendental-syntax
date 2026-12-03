import Experiments.CaseTyped.CoproductContextCalibration
import Experiments.CaseTyped.CoproductJointContextProofs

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
module imports a calibration. Nothing imports this module.

**What it proves.** Let `h = toUnitArrow`, the arrow `2 → 1`, the one generic star `x ↦ ⋆`; let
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
- The brief of this step (porter C4, wave 6 of #58's C3 programme), item 1 (a).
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
- Anything beyond this instance at `2 → 1`: that η fails at every sum, or a criterion for it.
- Anything about the laws of the case-defined arrows up to `≃_c` (#529), which hold: both arrows
  here are case-defined and `≃_c`, and the context that separates them is a per-star arrow that
  is not case-defined. The distinction from `CaseHom` stays.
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
- *Namespace.* Every declaration here is in `CoproductEta`.

**Choice.** `Classical.choice` enters through `SelectedCompositeExecution`,
`PairingContexts.Context.Sends`, `PairingContextEquiv` and the theorems applied. Its users here:
`sends_genericPointContext`, `calEtaMediator_joined`, `calEtaNotPairingContextual` and
`calMediatorNotUniquePairingContext`; and `not_equivC_of_member_of_fails`, through D1-a
(`rcShaped_of_arrowSequent`). `genericPointContext` uses `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here: nothing. Calibration,
proved: `calEtaMediator_joined`, `calEtaNotPairingContextual` and
`calMediatorNotUniquePairingContext` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
`sends_genericPointContext` (G1.comp, given S0.* and S1.wire); with the data
`genericPointContext` (G1.comp). Support, proved: `not_equivC_of_member_of_fails`
(S0.interface).

**Imports.** `CaseTyped.CoproductContextCalibration`, for #534's fixture
(`fixtureGenericRestrictions_holds`, `fixtureGenericRestrictions_separated_holds`,
`fixtureGenericRestrictions_exist_holds`, `perStarArrow_toUnitArrow`,
`perStarArrow_genericPoint`). `CaseTyped.CoproductJointContextProofs`, for
`copairRestrictionsPairingContext_holds`; through it `CaseTyped.PairingContextProofs`
(`pairingContextGreatest_holds`, `jointHittingRefinesRectangles_holds`) and
`CaseTyped.PairingContexts` (`PairingContexts.Context`, `PairingContextEquiv`). The first is a
calibration module, and this is one: no module imports it.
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

end CoproductEta

end TranscendentalSyntax.MLL.CaseTyped
