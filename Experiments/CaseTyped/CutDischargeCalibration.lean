import Experiments.CaseTyped.CutDischarge

/-!
# R_c⁺: cut discharge, calibrated (H3c.3's blank bystander, H3c.2's regressions)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of `CaseTyped.CutDischarge`,
H3c's exit item 2 (#58 record 7327471280): the counterexample to cut discharge alone as an
execution rule, and the selected execution's regressions; the regressions of the follow-ups of
the review of #504 (issuecomment-7339542342), at the closed tables' smallest instances; and two
regressions of the review of #512 (review 6149883564): nonempty incompatible tables, and a mixed
selection. Each is stated first, as a `Fixtures.… : Prop`, and then proved.

**What it proves.**
- *The blank bystander* (`Fixtures.blankBystanderDischarges_holds`): `id_1` with a blank star beside
  it (`calBystander`), outside the per-star arrow-shaped fragment
  (`not_plainArrowShape_calBystander`), cut against `id_1`, at any relocations of a composite: the
  blank star alone is a correct saturated diagram with no port (`calBystander_single`), so it
  discharges the cut vacuously, and no free port carries the input or the output. So off the
  fragment cut discharge does not give external boundary coverage, the equivalence that
  `cutUnionDischarge` proves on it; and under the selected execution every selected execution of
  that cut has a star with no ray (`Fixtures.blankBystanderSelected_holds`): cut discharge alone is
  no execution rule.
- *From an empty source* (`Fixtures.selectedEmptySource_holds`): over any sort signature, a table
  of closed values of an uninhabited sort has no row (`eq_nil_of_values_uninhabited`), and every
  selected composite of it is empty; `id_1 ∘ !_{0,1}`, the empty table then `id_1` (`calIdOne`), has
  exactly the empty constellation as selected composite, with no `HMGU`.
- *The bare wire is rejected* (`Fixtures.selectedBareWireRejected_holds`): for two empty tables the
  bare wire is correct and saturated, so every ordinary execution covers it, but it does not
  discharge the cut, and every selected execution is empty.
- *Through an empty intermediate* (`Fixtures.selectedEmptyIntermediate_holds`): tables whose
  intermediate values lie in an uninhabited sort have no row, and every selected composite of them
  is empty.
- *The review of #504's follow-ups*, at the smallest instances, `id_1`'s one-row table and the empty
  table:
  - *nonempty conservativity at `id_1 ∘ id_1`* (`Fixtures.selectedConservativeIdOne_holds`): the
    composites are the selected composites; one exists under `HMGU`; and every composite has exactly
    one star, `[+(0)(⋆), −(1)(⋆)]`, the selected conservation carried to ordinary execution;
  - *its hypothesis is needed* (`Fixtures.selectedConservativeNeedsStars_holds`): at
    `id_1 ∘ !_{0,1}` no composite is a selected composite, and a composite exists under `HMGU`;
  - *empty absorption* (`Fixtures.selectedEmptyAbsorbsSmallest_holds`): `E` is a selected composite
    iff it is the empty constellation, with no `HMGU`, at `id_1 ∘ !_{0,1}`, at `id_1`'s table then
    the empty table, at the bare wire, and beyond closed tables at the identity `[+i(x), −o(x)]`
    (`Fixtures.idArrow`, `plainArrowShape_idArrow`) against the empty constellation on either side;
  - *table executions and the restriction* (`Fixtures.tableExecutionsSmallest_holds`): for `F` and
    `G` each `id_1`'s table or the empty table, an ordinary execution exists under `HMGU`, every one
    has a star, and an occurrence's representative discharges the cut iff both tables are nonempty:
    the restriction keeps every index at `id_1 ∘ id_1` and none at the three incomplete cuts.
- *The review of #512's regressions* (review 6149883564, item 5):
  - *nonempty incompatible tables* (`Fixtures.incompatibleTablesEmpty_holds`): `id_1`'s table then
    `[(inl ⋆, ⋆)]` (`calInlOne`), each with a star and with no compatible pair, have exactly the
    empty constellation as execution and as selected execution, in composite form too, with no
    `HMGU`: an empty execution does not need an empty factor;
  - *a mixed selection* (`Fixtures.mixedSelection_holds`): a blank bystander cut against the empty
    table has two classes, the blank alone, which discharges the cut, and the bare wire, which does
    not; so every execution has exactly two occurrences, and the restriction, with its bijection
    onto the discharged occurrences (`isSelectedExecution_restrict_bijection`), keeps the
    bystander's index, whose star has no ray, and rejects the wire's. An execution exists under
    `HMGU`.

**Source contract.** The record 7327471280 (H3c/HD2e), lines of the comment body: H3c.3, l. 25
("Adding a blank bystander gives a saturated singleton with no free cut ray, hence it discharges
vacuously but fails external boundary coverage. This is outside the per-star arrow-shaped fragment
and shows why a general execution rule cannot simply be CutDischarged alone"); H3c.2, l. 21 ("For
source 0, every selected output is empty; in particular id_1 ∘ !_{0,1} is empty. Through an empty
intermediate sort a total first factor must itself be empty; the bare wire is rejected even though
ordinary untyped execution includes it"); the exit list, l. 48 ("explicit empty source/empty
intermediate regressions, plus blank-bystander counterexample"). The record 7327009857 (H3b), §3,
l. 21 (the bare wire under ordinary execution). The review of #504 (issuecomment-7339542342), its
first three non-blocking follow-ups, for the regressions of `CaseTyped.CutDischarge`'s
`selectedConservativeNonempty_holds`, `selectedEmptyAbsorbs_holds`,
`isSelectedExecution_restrict_reps` and `tableExecutionExists_holds`. The review of #512 (review
6149883564), item 5, for its two regressions ("nonempty incompatible tables whose ordinary and
selected executions are both empty; and mixed selection with some retained and some rejected
indices"), with item 2's correction ("nonempty incompatible factors can also yield an empty
execution"), and item 6, for the given ids of the regressions' ledger rows.

**What is not claimed.** The ordinary executions of these cuts: H3b's fixtures, the empty table
against `id_1` and the bare wire under ordinary execution, with their exact output stars, are #500's
`EmptyTypeCalibration`, which this module does not import and does not restate; here only the bare
wire's correctness and saturation are shown, for the contrast, and, for the regressions of the
review of #504, that an execution exists and has a star at the smallest tables, from the class
counts, at the tables `rowTable []` and `rowTable calIdOne` rather than #500's `∅` and `id_1` table.
No typed boundary obligation (H3c.3: "Need a typed boundary obligation/context"), no claim about
finite-set comparison or identities, and no instance of an uninhabited sort: the regressions hold
for every uninhabited sort of every signature, such as `EmptySortCalibration`'s, which no module
may import. No mixed selection inside the per-star fragment, where a cut keeps every class or none
(`cutUnionDischarge_holds`): the mixed one is the bystander's, outside it.

**Choices made here.**
- *The bystander* is the blank star `[]` (`blankStar`), after `id_1`'s star in the first factor, so
  at the cut union's index `4 · 1`; the second factor is `id_1`, the table `calIdOne`.
- *`id_1`* is the closed table `[(⋆, ⋆)]` and `!_{0,1}` the empty table, at any atom of the cut.
- *"Source 0" and "empty intermediate"* are read through the rows' values: closed values of an
  uninhabited sort `Z`, at the inputs of the first table, or at the first table's outputs and the
  second's inputs.
- *"Every selected output is empty"* is stated as: the selected composite has no star.
- *The smallest instances* of the review of #504's regressions are `id_1`'s one-row table and the
  empty table, in the four presence cases; *beyond closed tables* is the identity
  `[+i(x), −o(x)]` (`Fixtures.idArrow`), the smallest factor whose payloads are not closed.
- *The restriction's kept indices* are stated through the representatives: an occurrence's
  representative discharges the cut iff both tables are nonempty, which is what
  `isSelectedExecution_restrict_reps`'s correspondence keeps.
- *The incompatible tables* are `id_1`'s `[(⋆, ⋆)]` then `[(inl ⋆, ⋆)]`, the smallest nonempty
  closed tables with no compatible pair: `id_1`'s output `⋆` is not the input `inl ⋆`.
- *The mixed selection* is the smallest: the blank bystander alone (`blanks 1`), with no `id_1`
  beside it, as the first factor, and the empty table as the second. Its cut union has no link, so
  its two classes are its two stars. Its execution exists under `HMGU`, as the review of #504's
  regressions state existence; the kept and rejected indices are stated for every execution and
  every representatives `IsExecution` admits, and the restriction through
  `isSelectedExecution_restrict_bijection`.

**Choice.** Every statement about the cut union uses `Classical.choice`, through
`SiteRelocation.relocate` (as in `CaseTyped.Composition`), and so do the selected executions,
through `freezeRay`: `rayRef_calBystander_union`, `calBystander_single`,
`selectedComposite_empty_of_incomplete`, the ten `Fixtures` statements and proofs of H3c, the
eight of the review of #504, and the review of #512's four, `rayRef_bystanderWire`,
`occurs_bystanderWire`, `bystanderWire_noLink`, `bystanderWire_single_discharged`, and
`LinkDiagram.isoRel_of_noLink`, whose edge bijection `LinkDiagram.isoRel_of_vertexBijection`
chooses. Choice-free: `calBystander`, `calIdOne`, `rayRef_calBystander_one`,
`not_plainArrowShape_calBystander`, `closedRows_calIdOne`, `closedRows_nil`,
`eq_nil_of_values_uninhabited`, `getElem?_calIdOne`, `tableCompatible_calIdOne`,
`plainArrowShape_idArrow`, `calInlOne`, `closedRows_calInlOne` and
`not_tableCompatible_calIdOne_calInlOne`: 13 of the 43 public declarations.

**Ledger** (plan §4). Scope: base. Calibration: the data `calBystander`, `calIdOne` and
`calInlOne`, and the fixtures and theorems (G1.comp, the nearest item, given S0.*; the regressions
of the review of #504 and of #512, which execute the wired cut, given S1.wire too, as the review of
#512, item 6, asks; and L.hMGU where a fixture states existence). Support: the rays and the
closedness of the data, `id_1`'s row and compatible pairs, the incompatible pair, the identity's
place in the fragment, `selectedComposite_empty_of_incomplete` and the bystander's cut against the
empty table (S0.sequent, S0.pres, S0.exec), and `LinkDiagram.isoRel_of_noLink` (S0.psh). Supplied
here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.CutDischarge`, for cut discharge, the structural theorem
(`cutUnion_cutDischarged_iff`, `cutUnion_wire_witness`, `cutUnionDischarge_holds`), the tables
(`rowTable`, `ClosedRows`, `occurs_rowTable`, `TableCompatible`, the four class counts) and the
selected execution (`IsSelectedExecution`, `SelectedCompositeExecution`,
`cutTable_selected_incomplete`, `selectedExecutionExists_holds`,
`selectedExecutionConserves_holds`), with the review of #504's results
(`selectedConservativeNonempty_holds`, `selectedEmptyAbsorbs_holds`, `tableExecutionExists_holds`)
and the review of #512's (`isSelectedExecution_restrict_bijection`,
`eq_some_iff_of_indexBijection`), and the generic `isSelectedExecution_iff_eq_empty`,
`exists_isExecution`, `cutDischargedIsoInvariant_holds`, `LinkDiagram.cutDischarged_iff`,
`LinkDiagram.isoRel_of_vertexBijection` and `cutTableClassesComplete_holds`; through it
`CaseTyped.Composition` (`compositeUnion`, `compositeRelocations_root`, `compositeUnion_isSome` and
its cases, `compositeUnion_rayRef_wire_zero`, the identity's `idArrow_eq_listStar`, `idArrow_apply`
and `rayRef_idArrow`), `CaseTyped.CopyLawExecutions` (`cutUnion_rayRef`, `wire_negAtom_rayRef`),
`CaseTyped.CopyLaw` (`starAt_eq_of_eq_some`), `CaseTyped.Realisation` (`groundStar`),
`CaseTyped.Sorts` (`unitTerm`, `inlTerm`, `ctorTerm_ne_of_ne`, `IsValue`, `SortInhabited`,
`InTWith.plainTerm`, `eq_nil_of_forall_not_mem`), `CaseTyped.Constellations` (`blankStar`,
`blanks`), `CaseTyped.CoPoints` (`occurs_blanks`, `rayRef_blanks`), `CaseTyped.PointTests`
(`LinkDiagram.vertex_eq_of_noLink`, `LinkDiagram.noEdge`), `CaseTyped.Grounding`
(`ground_of_isValue`) and the library's `fin_le_of_injective`, `rayRef_ofList_listStar`,
`not_occurs_empty`, `IndexBijection.eq_of_fin` and `LocalisedStellar.dual_siteRay_iff`. It is a
calibration module: no module imports it, and it imports no other calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The blank bystander (H3c.3) -/

/-- **`id_1` with a blank bystander** (calibration; ledger G1.comp; #58 record 7327471280, H3c.3:
"Adding a blank bystander"): the closed star `[+i(⋆), −o(⋆)]` and the blank star `[]`, at `0` and
`1`. The blank star has no input and no output, so the constellation is outside the per-star
arrow-shaped fragment (`not_plainArrowShape_calBystander`). -/
def calBystander : RawConstellation signature :=
  RawConstellation.ofList [groundStar unitTerm unitTerm, blankStar]

/-- **The table of `id_1`, `[+i(⋆), −o(⋆)]`** (calibration; ledger G1.comp): the one row `(⋆, ⋆)`.
-/
def calIdOne : List (Term signature × Term signature) := [(unitTerm, unitTerm)]

/-- **The bystander has no ray** (support; ledger S0.sequent). -/
theorem rayRef_calBystander_one (p : Nat) : calBystander.rayRef 1 p = none := by
  simp [RawConstellation.rayRef, calBystander, RawConstellation.ofList, blankStar]

/-- **`id_1` with a blank bystander is outside the fragment** (calibration; ledger G1.comp): its
blank star has no input. -/
theorem not_plainArrowShape_calBystander : ¬ PlainArrowShape calBystander := fun h => by
  obtain ⟨p, π, hp⟩ := h.shape.input 1 rfl
  rw [rayRef_calBystander_one] at hp
  cases hp

namespace Fixtures

/-- **The statement: a blank bystander discharges the cut and misses the boundary** (H3c.3; stated
before its proof, `Fixtures.blankBystanderDischarges_holds`; #58 record 7327471280, H3c.3: "Adding a
blank bystander gives a saturated singleton with no free cut ray, hence it discharges vacuously
but fails external boundary coverage … shows why a general execution rule cannot simply be
CutDischarged alone"): the counterexample to "cut discharge alone is an execution rule". In the
cut union of `id_1` with a blank bystander (`calBystander`) against `id_1`, at the relocations of
a composite, some correct saturated diagram discharges the cut, and no free port carries the input
`+(0)` or the output `−(1)`: off the fragment, the equivalence of `cutUnionDischarge` fails. -/
def blankBystanderDischarges : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ calBystander (rowTable calIdOne)) DualD,
      δ.CorrectSaturated ∧ δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ∧
      (¬ ∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 true (rootSite 0)) ∧
      ¬ ∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 false (rootSite 1)

end Fixtures

section Bystander

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation} {g : RawConstellation signature}

/-- **The bystander's star in the cut union has no ray** (support; ledger S0.exec): at `4 · 1`,
relocated, still blank. -/
theorem rayRef_calBystander_union (p : Nat) :
    (compositeUnion b ρ₀ ρ₁ calBystander g).rayRef (4 * 1) p = none := by
  rw [compositeUnion_rayRef_first]
  change (calBystander.mapRays ρ₀.ray).rayRef 1 p = none
  rw [RawConstellation.rayRef_mapRays, rayRef_calBystander_one]
  rfl

/-- **The bystander alone is a correct saturated diagram with no port** (support; ledger S0.exec):
no equation, and no ray to link or to leave free. -/
theorem calBystander_single :
    (LinkDiagram.single (compositeUnion b ρ₀ ρ₁ calBystander g) DualD (4 * 1)
        (compositeUnion_isSome_first (j := 1) rfl)).CorrectSaturated ∧
      ((LinkDiagram.single (compositeUnion b ρ₀ ρ₁ calBystander g) DualD (4 * 1)
        (compositeUnion_isSome_first (j := 1) rfl)).Port → False) := by
  have noRay : ∀ (k : Nat) (r : IndexedRay (compositeUnion b ρ₀ ρ₁ calBystander g) k),
      k = 4 * 1 → False := fun k r hk => by
    subst hk
    have e := r.rayRef_eq
    rw [rayRef_calBystander_union] at e
    cases e
  refine ⟨⟨LinkDiagram.single_correct _ _, LinkDiagram.single_saturated _ fun d =>
    ⟨fun h => noRay _ d.left h, fun h => noRay _ d.right h⟩⟩, fun q => ?_⟩
  · have e := LinkDiagram.rayRef_starAt _ q.1 q.2
    rw [show (LinkDiagram.single (compositeUnion b ρ₀ ρ₁ calBystander g) DualD (4 * 1)
        (compositeUnion_isSome_first (j := 1) rfl)).map.vertex q.1 = 4 * 1 from rfl,
      rayRef_calBystander_union] at e
    cases e

end Bystander

/-- **A blank bystander discharges the cut and misses the boundary** (H3c.3; calibration; ledger
G1.comp, given S0.*; the statement `Fixtures.blankBystanderDischarges`): the bystander alone
(`calBystander_single`) is correct and saturated, and has no port at all, so no free cut ray, and
no free input or output. -/
theorem Fixtures.blankBystanderDischarges_holds : Fixtures.blankBystanderDischarges := by
  intro b ρ₀ ρ₁ _
  obtain ⟨hcs, hnoport⟩ := calBystander_single (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁)
    (g := rowTable calIdOne)
  exact ⟨_, hcs, fun q _ => (hnoport q).elim, fun ⟨q, _, _⟩ => hnoport q,
    fun ⟨q, _, _⟩ => hnoport q⟩

/-! ## The selected execution's regressions (H3c.2), and the bystander under it (H3c.3) -/

namespace Fixtures

/-- **The statement: from an empty source every selected composite is empty; in particular
`id_1 ∘ !_{0,1}` is empty** (H3c.2; stated before its proof, `Fixtures.selectedEmptySource_holds`;
#58 record 7327471280, H3c.2: "For source 0, every selected output is empty; in particular
id_1 ∘ !_{0,1} is empty"): over any sort signature, a table whose inputs are closed values of an
uninhabited sort `Z` has no row, and every selected composite of it with a closed table has no
star. The table `!_{0,1}` is the empty table, and its selected composites with `id_1` are exactly
the empty constellation: it is one, with no `HMGU`, and every one is empty. -/
def selectedEmptySource : Prop :=
  (∀ (S : SortSignature) (Z : CaseSort S.Base), ¬ SortInhabited S Z →
    ∀ (b : Nat) (F G : List (Term signature × Term signature)), ClosedRows G →
      (∀ r ∈ F, IsValue S Z r.1) →
        F = [] ∧ ∀ E, SelectedCompositeExecution b (rowTable F) (rowTable G) E → ∀ k, E k = none) ∧
    ∀ b : Nat, SelectedCompositeExecution b (rowTable []) (rowTable calIdOne)
        (emptyConstellation signature) ∧
      ∀ E, SelectedCompositeExecution b (rowTable []) (rowTable calIdOne) E → ∀ k, E k = none

/-- **The statement: the bare wire is rejected** (H3c.2; stated before its proof,
`Fixtures.selectedBareWireRejected_holds`; H3c.2: "the bare wire is rejected even though ordinary
untyped execution includes it"): for two empty tables, at the relocations of a composite, the bare
wire is a correct saturated diagram, so every ordinary execution covers it, but it does not
discharge the cut, and every selected execution is empty. -/
def selectedBareWireRejected : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    (LinkDiagram.single (compositeUnion b ρ₀ ρ₁ (rowTable []) (rowTable [])) DualD 2
        compositeUnion_isSome_wire).CorrectSaturated ∧
      ¬ (LinkDiagram.single (compositeUnion b ρ₀ ρ₁ (rowTable []) (rowTable [])) DualD 2
        compositeUnion_isSome_wire).CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ∧
      ∀ E, IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
        (compositeUnion b ρ₀ ρ₁ (rowTable []) (rowTable [])) E → ∀ k, E k = none

/-- **The statement: through an empty intermediate every selected composite is empty** (H3c.2;
stated before its proof, `Fixtures.selectedEmptyIntermediate_holds`; H3c.2: "Through an empty
intermediate sort a total first factor must itself be empty"): over any sort signature, tables
whose outputs, for the first, and inputs, for the second, are closed values of an uninhabited
sort `Z` have no row, and every selected composite of them is empty. -/
def selectedEmptyIntermediate : Prop :=
  ∀ (S : SortSignature) (Z : CaseSort S.Base), ¬ SortInhabited S Z →
    ∀ (b : Nat) (F G : List (Term signature × Term signature)),
      (∀ r ∈ F, IsValue S Z r.2) → (∀ r ∈ G, IsValue S Z r.1) →
        F = [] ∧ G = [] ∧
          ∀ E, SelectedCompositeExecution b (rowTable F) (rowTable G) E → ∀ k, E k = none

/-- **The statement: under the selected execution, the bystander gives a star with no ray** (H3c.3;
stated before its proof, `Fixtures.blankBystanderSelected_holds`; H3c.3: "shows why a general
execution rule cannot simply be CutDischarged alone"): selecting by cut discharge alone, every
selected execution of `id_1` with a blank bystander, cut against `id_1`, has a star with no ray, no
arrow's output. -/
def blankBystanderSelected : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    ∀ E, IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
        (compositeUnion b ρ₀ ρ₁ calBystander (rowTable calIdOne)) E →
      ∃ o : E.Occurrence, (E.starAt o).1 = 0

end Fixtures

/-- **The table of `id_1` is closed** (support; ledger S0.pres): `⋆` is a closed value. -/
theorem closedRows_calIdOne : ClosedRows calIdOne := by
  have hv : IsValue genSignature .one unitTerm := .unit
  intro r hr
  rw [calIdOne, List.mem_singleton] at hr
  subst hr
  exact ⟨⟨InTWith.plainTerm hv, ground_of_isValue hv⟩, ⟨InTWith.plainTerm hv, ground_of_isValue hv⟩⟩

/-- **The empty table is closed** (support; ledger S0.sequent). -/
theorem closedRows_nil : ClosedRows ([] : List (Term signature × Term signature)) :=
  fun _ h => absurd h (List.not_mem_nil)

/-- **A selected composite with an empty table is empty** (support; ledger S0.exec): for every
choice of relocations (`cutTable_selected_incomplete`). -/
theorem selectedComposite_empty_of_incomplete {b : Nat}
    {F G : List (Term signature × Term signature)} (hF : ClosedRows F) (hG : ClosedRows G)
    (h : F = [] ∨ G = []) {E : RawConstellation signature}
    (hE : SelectedCompositeExecution b (rowTable F) (rowTable G) E) : ∀ k, E k = none := by
  obtain ⟨ρ₀, ρ₁, hρ, hsel⟩ := hE
  exact (cutTable_selected_incomplete hρ hF hG h).2 E hsel

/-- **A table of values of an uninhabited sort is empty** (support; ledger S0.pres): a row would
give a closed value. -/
theorem eq_nil_of_values_uninhabited {S : SortSignature} {Z : CaseSort S.Base}
    (hZ : ¬ SortInhabited S Z) {F : List (Term signature × Term signature)}
    {v : Term signature × Term signature → Term signature} (h : ∀ r ∈ F, IsValue S Z (v r)) :
    F = [] :=
  eq_nil_of_forall_not_mem fun r hr => hZ ⟨_, h r hr⟩

/-- **From an empty source every selected composite is empty; in particular `id_1 ∘ !_{0,1}`**
(H3c.2; calibration; ledger G1.comp, given S0.*; the statement `Fixtures.selectedEmptySource`): a
table of closed values of an uninhabited sort has no row (`eq_nil_of_values_uninhabited`), and
then no diagram discharges the cut (`cutTable_selected_incomplete`). -/
theorem Fixtures.selectedEmptySource_holds : Fixtures.selectedEmptySource := by
  refine ⟨fun S Z hZ b F G hG hF => ?_, fun b => ?_⟩
  · obtain rfl := eq_nil_of_values_uninhabited hZ hF
    exact ⟨rfl, fun E hE => selectedComposite_empty_of_incomplete closedRows_nil hG (.inl rfl) hE⟩
  · refine ⟨⟨_, _, compositeRelocations_root,
      (cutTable_selected_incomplete compositeRelocations_root closedRows_nil closedRows_calIdOne
        (.inl rfl)).1⟩, fun E hE =>
      selectedComposite_empty_of_incomplete closedRows_nil closedRows_calIdOne (.inl rfl) hE⟩

/-- **The bare wire is rejected** (H3c.2; calibration; ledger G1.comp, given S0.*; the statement
`Fixtures.selectedBareWireRejected`): the bare wire is correct and saturated
(`cutUnion_wire_witness`), it has no `f` vertex, so it does not discharge the cut
(`cutUnion_cutDischarged_iff`), and every selected execution is empty
(`cutTable_selected_incomplete`). -/
theorem Fixtures.selectedBareWireRejected_holds : Fixtures.selectedBareWireRejected := by
  intro b ρ₀ ρ₁ hρ
  have hf := closedRows_nil.plainArrowShape
  have hfe : ∀ k, ¬ Occurs (rowTable ([] : List (Term signature × Term signature))) k :=
    fun k hk => Nat.not_lt_zero _ (occurs_rowTable.mp hk)
  obtain ⟨hcs, -⟩ := cutUnion_wire_witness (b := b) hρ hf hf hfe hfe
  refine ⟨hcs, fun hd => ?_, (cutTable_selected_incomplete hρ closedRows_nil closedRows_nil
    (.inl rfl)).2⟩
  obtain ⟨⟨v, hv⟩, -⟩ := (cutUnion_cutDischarged_iff hρ hf hf hcs.2).mp hd
  exact absurd (show (2 : Nat) % 4 = 0 from hv) (by decide)

/-- **Through an empty intermediate every selected composite is empty** (H3c.2; calibration;
ledger G1.comp, given S0.*; the statement `Fixtures.selectedEmptyIntermediate`): both tables have
no row (`eq_nil_of_values_uninhabited`), and then every selected composite is empty
(`cutTable_selected_incomplete`). -/
theorem Fixtures.selectedEmptyIntermediate_holds : Fixtures.selectedEmptyIntermediate := by
  intro S Z hZ b F G hF hG
  obtain rfl := eq_nil_of_values_uninhabited hZ hF
  obtain rfl := eq_nil_of_values_uninhabited hZ hG
  exact ⟨rfl, rfl, fun E hE =>
    selectedComposite_empty_of_incomplete closedRows_nil closedRows_nil (.inl rfl) hE⟩

/-- **Under the selected execution, the bystander gives a star with no ray** (H3c.3; calibration;
ledger G1.comp, given S0.*; the statement `Fixtures.blankBystanderSelected`): the bystander alone is
a correct saturated diagram that discharges the cut (`Fixtures.blankBystanderDischarges_holds`'s
diagram), so a representative is isomorphic to it; that representative's vertices are all at the
blank star, so it has no port, and its output star, and every variant of it, has no ray. -/
theorem Fixtures.blankBystanderSelected_holds : Fixtures.blankBystanderSelected := by
  intro b ρ₀ ρ₁ _ E ⟨rep, _, _, hcov, hvar⟩
  obtain ⟨hcs, hnoport⟩ := calBystander_single (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁)
    (g := rowTable calIdOne)
  obtain ⟨o, ho⟩ := hcov _ hcs fun q _ => (hnoport q).elim
  refine ⟨o, ?_⟩
  -- the representative's vertices are all at the bystander
  have hst : (rep o).VertexStars [4 * 1] := (ho.vertexStars_iff _).mp
    ⟨fun _ => List.mem_singleton.mpr rfl, fun k hk => ⟨⟨0, Nat.one_pos⟩,
      (List.mem_singleton.mp hk).symm⟩⟩
  have noPort : (rep o).Port → False := fun q => by
    have e := (rep o).rayRef_starAt q.1 q.2
    rw [List.mem_singleton.mp (hst.1 q.1), rayRef_calBystander_union] at e
    cases e
  obtain ⟨u, π, -, -⟩ := hvar o
  have hzero : ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))).1 = 0 := by
    show ((rep o).freePorts.map _).length = 0
    rw [List.length_map,
      @eq_nil_of_forall_not_mem _ (rep o).freePorts fun q _ => noPort q]
    rfl
  rw [hzero] at π
  exact Nat.le_zero.mp (fin_le_of_injective π.forward fun x y h => by
    rw [← π.leftInv x, ← π.leftInv y, h])

/-! ## The review of #504's follow-ups, at the smallest closed tables

The regressions of `CaseTyped.CutDischarge`'s follow-ups (the review of #504,
issuecomment-7339542342), each stated first, at the closed tables' smallest instances: `id_1`'s
one-row table (`calIdOne`) and the empty table. -/

namespace Fixtures

/-- **The statement: at `id_1 ∘ id_1` the composites are the selected composites, each the one star
`[+i(⋆), −o(⋆)]`** (the review of #504, "explicit nonempty conservativity"; calibration statement;
ledger G1.comp, given S0.*, S1.wire and L.hMGU; stated before its proof,
`Fixtures.selectedConservativeIdOne_holds`): at the smallest closed tables with both factors
nonempty, `id_1`'s table twice, and at any atom of the cut,
- `E` is a composite (`CompositeExecution`) iff it is a selected composite;
- with principal unifiers a composite exists;
- every composite has exactly one star, with two rays, `+(0)(⋆)` and `−(1)(⋆)`: through
  conservativity, the conservation proved for selected executions
  (`selectedExecutionConserves_holds`) holds for ordinary ones. -/
def selectedConservativeIdOne : Prop :=
  ∀ b : Nat,
    (∀ E, SelectedCompositeExecution b (rowTable calIdOne) (rowTable calIdOne) E ↔
      CompositeExecution b (rowTable calIdOne) (rowTable calIdOne) E) ∧
    (HMGU → ∃ E, CompositeExecution b (rowTable calIdOne) (rowTable calIdOne) E) ∧
    ∀ E, CompositeExecution b (rowTable calIdOne) (rowTable calIdOne) E →
      (∃ k, Occurs E k) ∧ (∀ k k', Occurs E k → Occurs E k' → k = k') ∧
      ∀ k s, E k = some s → s.1 = 2 ∧
        (∃ i, s.2 i = LocalisedStellar.siteRay true (rootSite 0) unitTerm) ∧
        ∃ i, s.2 i = LocalisedStellar.siteRay false (rootSite 1) unitTerm

/-- **The statement: with an empty factor, the selected composite is the empty constellation, at the
smallest instances, closed tables or not** (the review of #504, "Generalize empty-factor absorption
beyond closed tables … selected execution iff empty residual, without HMGU"; calibration
statement; ledger G1.comp, given S0.* and S1.wire; stated before its proof,
`Fixtures.selectedEmptyAbsorbsSmallest_holds`): at any atom of the cut, `E` is a selected
composite iff `E` is the empty constellation, with no `HMGU`, for
- the closed tables `id_1 ∘ !_{0,1}` (the empty table, then `id_1`'s), `id_1`'s table then the
  empty table, and the empty table twice (the bare wire);
- beyond closed tables, the empty constellation then the identity `[+i(x), −o(x)]`
  (`Fixtures.idArrow`), whose payloads are a variable, and the identity then the empty
  constellation. -/
def selectedEmptyAbsorbsSmallest : Prop :=
  ∀ (b : Nat) (E : RawConstellation signature),
    (SelectedCompositeExecution b (rowTable []) (rowTable calIdOne) E ↔
      E = emptyConstellation signature) ∧
    (SelectedCompositeExecution b (rowTable calIdOne) (rowTable []) E ↔
      E = emptyConstellation signature) ∧
    (SelectedCompositeExecution b (rowTable []) (rowTable []) E ↔
      E = emptyConstellation signature) ∧
    (SelectedCompositeExecution b (emptyConstellation signature) Fixtures.idArrow E ↔
      E = emptyConstellation signature) ∧
    (SelectedCompositeExecution b Fixtures.idArrow (emptyConstellation signature) E ↔
      E = emptyConstellation signature)

/-- **The statement: at the smallest closed tables an ordinary execution exists in all four presence
cases, and its restriction keeps every index or none** (the review of #504, "Strengthen
isSelectedExecution_restrict with explicit representative-index correspondence; separate ordinary
table execution existence in all four cases under HMGU"; calibration statement; ledger G1.comp,
given S0.*, S1.wire and L.hMGU; stated before its proof, `Fixtures.tableExecutionsSmallest_holds`):
for `F` and `G` each `id_1`'s table or the empty table,
at any relocations of a composite and any atom of the cut,
- with principal unifiers, the cut union has an execution (`IsExecution`);
- every execution has a star, and, for every representatives that `IsExecution` admits, an
  occurrence's representative discharges the cut iff both tables are nonempty. So the restriction
  of `isSelectedExecution_restrict_reps`, which keeps an index iff its representative discharges
  the cut, keeps every index at `id_1 ∘ id_1` and none at the three incomplete cuts, where the
  execution has a star. -/
def tableExecutionsSmallest : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature)),
    CompositeRelocations ρ₀ ρ₁ → (F = calIdOne ∨ F = []) → (G = calIdOne ∨ G = []) →
    (HMGU → ∃ E, IsExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
      (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) E) ∧
    ∀ (E : RawConstellation signature)
      (rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD),
      (∀ o, (rep o).CorrectSaturated) →
      (∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
        δ.CorrectSaturated → ∃ o, δ.IsoRel (rep o)) →
      (∃ k, Occurs E k) ∧
      ∀ o, ((rep o).CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ↔ F ≠ [] ∧ G ≠ [])

/-- **The statement: without a star in each factor, the composites are not the selected
composites** (the review of #504, the hypothesis of "explicit nonempty conservativity";
calibration statement; ledger G1.comp, given S0.*, S1.wire and L.hMGU; stated before its proof,
`Fixtures.selectedConservativeNeedsStars_holds`): at `id_1 ∘ !_{0,1}`, the empty
table then `id_1`'s, and at any atom of the cut, no composite (`CompositeExecution`) is a selected
composite, and with principal unifiers a composite exists. So `selectedConservativeNonempty`'s
nonempty factors cannot be dropped. -/
def selectedConservativeNeedsStars : Prop :=
  ∀ b : Nat,
    (∀ E, CompositeExecution b (rowTable []) (rowTable calIdOne) E →
      ¬ SelectedCompositeExecution b (rowTable []) (rowTable calIdOne) E) ∧
    (HMGU → ∃ E, CompositeExecution b (rowTable []) (rowTable calIdOne) E)

end Fixtures

/-- **The one row of `id_1`'s table** (support; ledger S0.sequent): `(⋆, ⋆)`, at `0`. -/
theorem getElem?_calIdOne {i : Nat} {r : Term signature × Term signature} :
    calIdOne[i]? = some r ↔ i = 0 ∧ r = (unitTerm, unitTerm) := by
  constructor
  · intro h
    match i, h with
    | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
    | n + 1, h => simp [calIdOne] at h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **The compatible pairs of `id_1`'s table with itself** (support; ledger S0.exec): `(0, 0)`
alone. -/
theorem tableCompatible_calIdOne {k j : Nat} :
    TableCompatible calIdOne calIdOne k j ↔ k = 0 ∧ j = 0 := by
  constructor
  · rintro ⟨r, r', hk, hj, -⟩
    exact ⟨(getElem?_calIdOne.mp hk).1, (getElem?_calIdOne.mp hj).1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, rfl, rfl, rfl⟩

/-- **At `id_1 ∘ id_1` the composites are the selected composites, each the one star
`[+i(⋆), −o(⋆)]`** (the review of #504; calibration; ledger G1.comp, given S0.*, S1.wire and
L.hMGU; the statement `Fixtures.selectedConservativeIdOne`): both tables have a star, so nonempty
conservativity applies
(`selectedConservativeNonempty_holds`); a selected composite exists under `HMGU`
(`selectedExecutionExists_holds`); and a composite, a selected one, has one occurrence for each
compatible pair (`selectedExecutionConserves_holds`), of which there is one, `(0, 0)`
(`tableCompatible_calIdOne`), its star the two ground external rays. -/
theorem Fixtures.selectedConservativeIdOne_holds : Fixtures.selectedConservativeIdOne := by
  intro b
  have hf := closedRows_calIdOne.plainArrowShape
  have hne : ∃ k, Occurs (rowTable calIdOne) k := ⟨0, occurs_rowTable.mpr Nat.one_pos⟩
  obtain ⟨-, hcomp⟩ := selectedConservativeNonempty_holds b _ _ hf hf hne hne
  refine ⟨hcomp, fun hMGU => ?_, fun E hE => ?_⟩
  · obtain ⟨E, hE⟩ := selectedExecutionExists_holds b _ _ calIdOne calIdOne
      compositeRelocations_root closedRows_calIdOne closedRows_calIdOne hMGU
    exact ⟨E, (hcomp E).mp ⟨_, _, compositeRelocations_root, hE⟩⟩
  · obtain ⟨ρ₀, ρ₁, hρ, hsel⟩ := (hcomp E).mpr hE
    obtain ⟨key, hinj, hQ, hstar⟩ := (selectedExecutionConserves_holds b ρ₀ ρ₁ calIdOne calIdOne
      hρ closedRows_calIdOne closedRows_calIdOne).2 E hsel
    have hkey : ∀ o, key o = (0, 0) := fun o => by
      have h := tableCompatible_calIdOne.mp ((hQ (key o).1 (key o).2).mpr ⟨o, rfl⟩)
      exact Prod.ext h.1 h.2
    refine ⟨?_, fun k k' hk hk' => ?_, fun k s hs => ?_⟩
    · obtain ⟨o, -⟩ := (hQ 0 0).mp (tableCompatible_calIdOne.mpr ⟨rfl, rfl⟩)
      exact ⟨o.val, o.property⟩
    · exact congrArg Subtype.val (hinj ⟨k, hk⟩ ⟨k', hk'⟩ ((hkey _).trans (hkey _).symm))
    · obtain ⟨r, r', hr, hr', hsize, hin, hout⟩ := hstar ⟨k, by rw [hs]; rfl⟩
      rw [starAt_eq_of_eq_some hs] at hsize hin hout
      obtain ⟨-, rfl⟩ := getElem?_calIdOne.mp hr
      obtain ⟨-, rfl⟩ := getElem?_calIdOne.mp hr'
      exact ⟨hsize, hin, hout⟩

/-- **The identity `[+i(x), −o(x)]` is a factor in the fragment** (support; ledger S0.sequent): one
star, its input `+i(x)` at `0` and its output `−o(x)` at `1`, the payload the variable `x`, plain
(`rayRef_idArrow`). Its payloads are a variable, so it is no closed table. Read off its rays, with
no typing, so with no choice. -/
theorem plainArrowShape_idArrow : PlainArrowShape Fixtures.idArrow where
  shape :=
    { sign := fun h => by
        rcases (rayRef_idArrow h).2 with ⟨-, he⟩ | ⟨-, he⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inl ⟨rfl, rfl⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inr ⟨rfl, rfl⟩
      input := fun k hk => by
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
        obtain ⟨rfl, -⟩ := idArrow_apply hs
        exact ⟨0, X, by rw [idArrow_eq_listStar, rayRef_ofList_listStar]; rfl⟩
      output := fun k hk => by
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
        obtain ⟨rfl, -⟩ := idArrow_apply hs
        exact ⟨1, X, by rw [idArrow_eq_listStar, rayRef_ofList_listStar]; rfl⟩
      uniq := fun h h' => by
        rcases (rayRef_idArrow h).2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
          rcases (rayRef_idArrow h').2 with ⟨rfl, he'⟩ | ⟨rfl, he'⟩
        · rfl
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · rfl }
  plain h := by
    rcases (rayRef_idArrow h).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inr ⟨true, _, X, rfl, .var 0⟩
    · exact .inr ⟨false, _, X, rfl, .var 0⟩

/-- **With an empty factor, the selected composite is the empty constellation, at the smallest
instances, closed tables or not** (the review of #504; calibration; ledger G1.comp, given S0.* and
S1.wire; the statement `Fixtures.selectedEmptyAbsorbsSmallest`): each instance of
`selectedEmptyAbsorbs_holds`,
the empty table and the empty constellation having no star, and `id_1`'s table and the identity
being in the fragment (`ClosedRows.plainArrowShape`, `plainArrowShape_idArrow`). -/
theorem Fixtures.selectedEmptyAbsorbsSmallest_holds : Fixtures.selectedEmptyAbsorbsSmallest := by
  intro b E
  have hid := closedRows_calIdOne.plainArrowShape
  have hnil := closedRows_nil.plainArrowShape
  have hnilE : ∀ k, ¬ Occurs (rowTable ([] : List (Term signature × Term signature))) k :=
    fun k hk => Nat.not_lt_zero _ (occurs_rowTable.mp hk)
  exact ⟨(selectedEmptyAbsorbs_holds b _ _ hnil hid (.inl hnilE)).2 E,
    (selectedEmptyAbsorbs_holds b _ _ hid hnil (.inr hnilE)).2 E,
    (selectedEmptyAbsorbs_holds b _ _ hnil hnil (.inl hnilE)).2 E,
    (selectedEmptyAbsorbs_holds b _ _ plainArrowShape_empty plainArrowShape_idArrow
      (.inl (not_occurs_empty signature))).2 E,
    (selectedEmptyAbsorbs_holds b _ _ plainArrowShape_idArrow plainArrowShape_empty
      (.inr (not_occurs_empty signature))).2 E⟩

/-- **At the smallest closed tables an ordinary execution exists in all four presence cases, and its
restriction keeps every index or none** (the review of #504; calibration; ledger G1.comp, given
S0.*, S1.wire and L.hMGU; the statement `Fixtures.tableExecutionsSmallest`): existence is
`tableExecutionExists_holds`; each case has a correct saturated diagram, by its class count
(`cutTableClassesComplete_holds` at the pair `(0, 0)`, `cutTableClassesFirstEmpty_holds`,
`cutTableClassesSecondEmpty_holds`, `cutTableClassesBothEmpty_holds`), which coverage puts in a
class of the execution; and a saturated diagram discharges the cut iff both tables have a star
(`cutUnionDischarge_holds`). -/
theorem Fixtures.tableExecutionsSmallest_holds : Fixtures.tableExecutionsSmallest := by
  intro b ρ₀ ρ₁ F G hρ hFc hGc
  have closed : ∀ H : List (Term signature × Term signature), (H = calIdOne ∨ H = []) →
      ClosedRows H := by
    rintro H (rfl | rfl)
    · exact closedRows_calIdOne
    · exact closedRows_nil
  have hF := closed F hFc
  have hG := closed G hGc
  have occ : ∀ H : List (Term signature × Term signature),
      (∃ k, Occurs (rowTable H) k) ↔ H ≠ [] := fun H =>
    ⟨fun ⟨k, hk⟩ => List.length_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le k)
      (occurs_rowTable.mp hk)), fun h => ⟨0, occurs_rowTable.mpr (List.length_pos_iff.mpr h)⟩⟩
  -- a correct saturated diagram, in each of the four cases
  have hex : ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
      δ.CorrectSaturated := by
    by_cases hFe : F = []
    · by_cases hGe : G = []
      · obtain ⟨δ₀, ⟨h, -⟩, -⟩ := cutTableClassesBothEmpty_holds b ρ₀ ρ₁ F G hρ hF hG hFe hGe
        exact ⟨δ₀, h⟩
      · obtain ⟨D, hD, -, -⟩ := cutTableClassesFirstEmpty_holds b ρ₀ ρ₁ F G hρ hF hG hFe hGe
        exact ⟨D ⟨0, List.length_pos_iff.mpr hGe⟩, (hD _).1⟩
    · by_cases hGe : G = []
      · obtain ⟨D, hD, -, -⟩ := cutTableClassesSecondEmpty_holds b ρ₀ ρ₁ F G hρ hF hG hGe hFe
        exact ⟨D ⟨0, List.length_pos_iff.mpr hFe⟩, (hD _).1⟩
      · obtain ⟨D, hD, -, -⟩ := cutTableClassesComplete_holds b ρ₀ ρ₁ F G hρ hF hG hFe hGe
        have hc : TableCompatible F G 0 0 := by
          rcases hFc with rfl | rfl
          · rcases hGc with rfl | rfl
            · exact tableCompatible_calIdOne.mpr ⟨rfl, rfl⟩
            · exact absurd rfl hGe
          · exact absurd rfl hFe
        exact ⟨D ⟨(0, 0), hc⟩, (hD _).1⟩
  refine ⟨fun hMGU => tableExecutionExists_holds b ρ₀ ρ₁ F G hρ hF hG hMGU,
    fun E rep hcs hcov => ⟨?_, fun o => ?_⟩⟩
  · obtain ⟨δ, hδ⟩ := hex
    obtain ⟨o, -⟩ := hcov δ hδ
    exact ⟨o.val, o.property⟩
  · exact (cutUnionDischarge_holds b ρ₀ ρ₁ _ _ hρ hF.plainArrowShape hG.plainArrowShape (rep o)
      (hcs o).2).2.2.trans (and_congr (occ F) (occ G))

/-- **Without a star in each factor, the composites are not the selected composites** (the review of
#504; calibration; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement
`Fixtures.selectedConservativeNeedsStars`): at `id_1 ∘ !_{0,1}` every composite has a star
(`Fixtures.tableExecutionsSmallest_holds`) and every selected composite is empty
(`Fixtures.selectedEmptyAbsorbsSmallest_holds`); a composite exists under `HMGU`, at R00's root
relocations. -/
theorem Fixtures.selectedConservativeNeedsStars_holds :
    Fixtures.selectedConservativeNeedsStars := by
  intro b
  refine ⟨fun E hE hsel => ?_, fun hMGU => ?_⟩
  · obtain ⟨ρ₀, ρ₁, hρ, rep, hcs, -, hcov, -⟩ := hE
    obtain ⟨⟨k, hk⟩, -⟩ := (Fixtures.tableExecutionsSmallest_holds b ρ₀ ρ₁ [] calIdOne hρ
      (.inr rfl) (.inl rfl)).2 E rep hcs hcov
    rw [(Fixtures.selectedEmptyAbsorbsSmallest_holds b E).1.mp hsel] at hk
    exact not_occurs_empty signature k hk
  · obtain ⟨E, hE⟩ := (Fixtures.tableExecutionsSmallest_holds b _ _ [] calIdOne
      compositeRelocations_root (.inr rfl) (.inl rfl)).1 hMGU
    exact ⟨E, _, _, compositeRelocations_root, hE⟩

/-! ## The review of #512's follow-ups: incompatible tables, and a mixed selection

The review of #512, item 5, asks for two regressions: "nonempty incompatible tables whose ordinary
and selected executions are both empty; and mixed selection with some retained and some rejected
indices (e.g. an appropriate extension of the blank-bystander machinery), exercising the full
restriction correspondence rather than all/none only". Each is stated first, then proved. -/

/-- **The table `[(inl ⋆, ⋆)]`, of the star `[+i(inl ⋆), −o(⋆)]`** (calibration; ledger G1.comp):
one row, whose input `inl ⋆` is not `id_1`'s output `⋆`. -/
def calInlOne : List (Term signature × Term signature) := [(inlTerm unitTerm, unitTerm)]

namespace Fixtures

/-- **The statement: nonempty incompatible tables have only the empty execution, ordinary and
selected** (the review of #512, item 5: "nonempty incompatible tables whose ordinary and selected
executions are both empty"; item 2: "nonempty incompatible factors can also yield an empty
execution … for closed tables the exact criterion is absence of compatible pairs"; calibration
statement; ledger G1.comp, given S0.* and S1.wire; stated before its proof,
`Fixtures.incompatibleTablesEmpty_holds`): `id_1`'s table `[(⋆, ⋆)]` then the table
`[(inl ⋆, ⋆)]` (`calInlOne`), each with a star, have no compatible pair; so, at every relocations
of a composite and any atom of the cut, `E` is an execution iff it is the empty constellation, and
a selected execution iff it is the empty constellation; and so for the composite forms. With no
`HMGU`. -/
def incompatibleTablesEmpty : Prop :=
  ∀ b : Nat,
    (∃ k, Occurs (rowTable calIdOne) k) ∧ (∃ j, Occurs (rowTable calInlOne) j) ∧
    (∀ k j, ¬ TableCompatible calIdOne calInlOne k j) ∧
    (∀ (ρ₀ ρ₁ : SiteRelocation) (E : RawConstellation signature), CompositeRelocations ρ₀ ρ₁ →
      (IsExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
          (compositeUnion b ρ₀ ρ₁ (rowTable calIdOne) (rowTable calInlOne)) E ↔
        E = emptyConstellation signature) ∧
      (IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
          (compositeUnion b ρ₀ ρ₁ (rowTable calIdOne) (rowTable calInlOne)) E ↔
        E = emptyConstellation signature)) ∧
    ∀ E, (CompositeExecution b (rowTable calIdOne) (rowTable calInlOne) E ↔
        E = emptyConstellation signature) ∧
      (SelectedCompositeExecution b (rowTable calIdOne) (rowTable calInlOne) E ↔
        E = emptyConstellation signature)

/-- **The statement: a mixed selection, which keeps the bystander's index and rejects the bare
wire's** (the review of #512, item 5: "mixed selection with some retained and some rejected
indices (e.g. an appropriate extension of the blank-bystander machinery), exercising the full
restriction correspondence"; calibration statement; ledger G1.comp, given S0.*, S1.wire and
L.hMGU; stated before its proof, `Fixtures.mixedSelection_holds`): a blank
bystander `[]` (`blanks 1`) as the first factor, cut against the empty table, at every relocations
of a composite and any atom of the cut. The cut union is the blank star, at `0`, and the bare wire,
at `2`, with no link, so two classes: the blank alone, which discharges the cut vacuously, and the
wire alone, which does not. Then
- with principal unifiers an execution exists;
- for every execution `E` and every representatives `rep` that `IsExecution` admits for it, `E`
  has exactly two occurrences, `ok`, whose representative discharges the cut and whose star has no
  ray, and `on`, whose representative does not; and the restriction of
  `isSelectedExecution_restrict_bijection`, with its bijection onto the discharged occurrences, is
  a selected execution that keeps `E`'s star at `ok`'s index and has a star at no other index. -/
def mixedSelection : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    (HMGU → ∃ E, IsExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
      (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])) E) ∧
    ∀ (E : RawConstellation signature)
      (rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])) DualD),
      (∀ o, (rep o).CorrectSaturated) → (∀ o o', (rep o).IsoRel (rep o') → o = o') →
      (∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])) DualD,
        δ.CorrectSaturated → ∃ o, δ.IsoRel (rep o)) →
      (∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
        (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, [])))) →
      ∃ ok on : E.Occurrence, ok ≠ on ∧ (∀ o, o = ok ∨ o = on) ∧
        (rep ok).CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ∧
        ¬ (rep on).CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ∧ (E.starAt ok).1 = 0 ∧
        ∃ (E' : RawConstellation signature) (bij : IndexBijection E'.Occurrence
            {o : E.Occurrence // (rep o).CutDischarged (cutSites (.negAtom b) (2, []) (3, []))}),
          (∀ o', (bij.forward o').1.val = o'.val ∧ E'.starAt o' = E.starAt (bij.forward o').1) ∧
          IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
            (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])) E' ∧
          E' ok.val = E ok.val ∧ ∀ k, Occurs E' k ↔ k = ok.val

end Fixtures

/-- **The table `[(inl ⋆, ⋆)]` is closed** (support; ledger S0.pres): `inl ⋆` and `⋆` are closed
values. -/
theorem closedRows_calInlOne : ClosedRows calInlOne := by
  have hu : IsValue genSignature .one unitTerm := .unit
  have hl : IsValue genSignature (.sum .one .one) (inlTerm unitTerm) := .inl .unit
  intro r hr
  rw [calInlOne, List.mem_singleton] at hr
  subst hr
  exact ⟨⟨InTWith.plainTerm hl, ground_of_isValue hl⟩, ⟨InTWith.plainTerm hu, ground_of_isValue hu⟩⟩

/-- **`id_1`'s table and `[(inl ⋆, ⋆)]` have no compatible pair** (support; ledger S0.exec):
`id_1`'s output `⋆` is not the input `inl ⋆`, their constructors being distinct
(`ctorTerm_ne_of_ne`). -/
theorem not_tableCompatible_calIdOne_calInlOne (k j : Nat) :
    ¬ TableCompatible calIdOne calInlOne k j := by
  rintro ⟨r, r', hk, hj, he⟩
  obtain ⟨-, rfl⟩ := getElem?_calIdOne.mp hk
  match j, hj with
  | 0, hj =>
      obtain rfl := Option.some.inj hj
      exact ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inl) (by decide) he
  | n + 1, hj => simp [calInlOne] at hj

/-- **Nonempty incompatible tables have only the empty execution, ordinary and selected** (the
review of #512; calibration; ledger G1.comp, given S0.* and S1.wire; the statement
`Fixtures.incompatibleTablesEmpty`): both tables have a star, so a correct saturated diagram would
be in the class of a compatible pair (`cutTableClassesComplete_holds`), of which there is none; so
no selected execution has a star (`isSelectedExecution_iff_eq_empty`), and, both factors being
nonempty, the executions are the selected ones (`selectedConservativeNonempty_holds`). The
composite forms are these at some relocations, and at R00's root ones. -/
theorem Fixtures.incompatibleTablesEmpty_holds : Fixtures.incompatibleTablesEmpty := by
  intro b
  have hF := closedRows_calIdOne
  have hG := closedRows_calInlOne
  have hfn : ∃ k, Occurs (rowTable calIdOne) k := ⟨0, occurs_rowTable.mpr Nat.one_pos⟩
  have hgn : ∃ j, Occurs (rowTable calInlOne) j := ⟨0, occurs_rowTable.mpr Nat.one_pos⟩
  have hrel : ∀ (ρ₀ ρ₁ : SiteRelocation) (E : RawConstellation signature),
      CompositeRelocations ρ₀ ρ₁ →
      (IsExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
          (compositeUnion b ρ₀ ρ₁ (rowTable calIdOne) (rowTable calInlOne)) E ↔
        E = emptyConstellation signature) ∧
      (IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
          (compositeUnion b ρ₀ ρ₁ (rowTable calIdOne) (rowTable calInlOne)) E ↔
        E = emptyConstellation signature) := by
    intro ρ₀ ρ₁ E hρ
    obtain ⟨D, -, -, hcov⟩ := cutTableClassesComplete_holds b ρ₀ ρ₁ calIdOne calInlOne hρ hF hG
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    have hsel : IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
        (compositeUnion b ρ₀ ρ₁ (rowTable calIdOne) (rowTable calInlOne)) E ↔
        E = emptyConstellation signature :=
      isSelectedExecution_iff_eq_empty fun δ hδ _ => by
        obtain ⟨q, -⟩ := hcov δ hδ
        exact not_tableCompatible_calIdOne_calInlOne _ _ q.2
    exact ⟨((selectedConservativeNonempty_holds b _ _ hF.plainArrowShape hG.plainArrowShape hfn
      hgn).1 ρ₀ ρ₁ E hρ).symm.trans hsel, hsel⟩
  refine ⟨hfn, hgn, not_tableCompatible_calIdOne_calInlOne, hrel, fun E => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨ρ₀, ρ₁, hρ, hE⟩
    exact (hrel ρ₀ ρ₁ E hρ).1.mp hE
  · exact fun hE => ⟨_, _, compositeRelocations_root,
      (hrel _ _ E compositeRelocations_root).1.mpr hE⟩
  · rintro ⟨ρ₀, ρ₁, hρ, hE⟩
    exact (hrel ρ₀ ρ₁ E hρ).2.mp hE
  · exact fun hE => ⟨_, _, compositeRelocations_root,
      (hrel _ _ E compositeRelocations_root).2.mpr hE⟩

section Mixed

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation}

/-- **The rays of a blank bystander cut against the empty table** (support; ledger S0.exec): the
wire's `+(2)(X)` and `−(3)(X)`, at the star `2`; the blank star, at `0`, has none, and the empty
table has no star. -/
theorem rayRef_bystanderWire {k p : Nat} {x : Term signature}
    (h : (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])).rayRef k p = some x) :
    k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 2) X) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 3) X)) := by
  unfold compositeUnion at h
  rw [cutUnion_rayRef] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at h
    change ((rowTable []).mapRays ρ₁.ray).rayRef (k / 2) p = some x at h
    rw [RawConstellation.rayRef_mapRays] at h
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r, hr, -⟩ := rayRef_rowTable.mp hy
    simp at hr
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h
      change ((blanks 1).mapRays ρ₀.ray).rayRef (k / 4) p = some x at h
      rw [RawConstellation.rayRef_mapRays, rayRef_blanks] at h
      cases h
    · rw [ite_eq_right h₂] at h
      obtain ⟨hj, hp⟩ := wire_negAtom_rayRef b (2, []) (3, []) h
      exact ⟨by omega, hp⟩

/-- **The stars of a blank bystander cut against the empty table** (support; ledger S0.exec): the
blank, at `0`, and the wire, at `2`. -/
theorem occurs_bystanderWire {k : Nat}
    (h : Occurs (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])) k) : k = 0 ∨ k = 2 := by
  rcases compositeUnion_isSome h with ⟨h4, h0⟩ | h2 | ⟨-, h1⟩
  · have := occurs_blanks.mp h0
    exact .inl (by omega)
  · exact .inr h2
  · exact absurd (occurs_rowTable.mp h1) (Nat.not_lt_zero _)

/-- **A blank bystander cut against the empty table has no link** (support; ledger S0.exec): its
only rays are the wire's, at two sites. -/
theorem bystanderWire_noLink :
    LinkEdge (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])) DualD → False := fun d => by
  have hd := d.link
  obtain ⟨-, ⟨-, hl⟩ | ⟨-, hl⟩⟩ := rayRef_bystanderWire d.left.rayRef_eq <;>
    obtain ⟨-, ⟨-, hr⟩ | ⟨-, hr⟩⟩ := rayRef_bystanderWire d.right.rayRef_eq <;>
    rw [hl, hr] at hd <;>
    obtain ⟨hb, hℓ, -⟩ := (LocalisedStellar.dual_siteRay_iff plainTerm_X plainTerm_X).mp hd <;>
    first | exact absurd hb (by decide) | exact absurd hℓ (by decide)

/-- **The bystander alone discharges the cut, and the wire alone does not** (support; ledger
S0.exec): the blank star has no ray, so no free cut ray; the wire's `+(2)(X)` is a free port, the
diagram having no edge, at the cut site `(2, [])`. -/
theorem bystanderWire_single_discharged
    (hb0 : Occurs (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])) 0)
    (hw : Occurs (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])) 2) :
    (LinkDiagram.single _ DualD 0 hb0).CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ∧
      ¬ (LinkDiagram.single _ DualD 2 hw).CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) :=
  ⟨((LinkDiagram.single _ DualD 0 hb0).cutDischarged_iff _).mpr fun _ _ _ _ _ hr _ => by
      have h : (0 : Nat) = 2 := (rayRef_bystanderWire hr).1
      exact absurd h (by decide),
    fun hd => ((LinkDiagram.single _ DualD 2 hw).cutDischarged_iff _).mp hd ⟨0, Nat.one_pos⟩ 0
      true (rootSite 2) X compositeUnion_rayRef_wire_zero (fun ⟨e, _, _⟩ => e.elim0) (.inl rfl)⟩

end Mixed

/-- **With no link, two diagrams whose vertices carry one star are in one class** (support; ledger
S0.psh): each has one vertex and no edge (`LinkDiagram.vertex_eq_of_noLink`,
`LinkDiagram.noEdge`), so the bijection of their one vertices keeps the star, and there is no edge
to carry (`LinkDiagram.isoRel_of_vertexBijection`). -/
theorem LinkDiagram.isoRel_of_noLink {X : RawConstellation signature} {R : LinkRelation}
    (hR : LinkEdge X R → False) {δ ε : LinkDiagram X R} {v : Fin δ.graph.vertexCount}
    {w : Fin ε.graph.vertexCount} (h : δ.map.vertex v = ε.map.vertex w) : δ.IsoRel ε :=
  LinkDiagram.isoRel_of_vertexBijection
    ⟨fun _ => w, fun _ => v, fun _ => LinkDiagram.vertex_eq_of_noLink hR δ _ _,
      fun _ => LinkDiagram.vertex_eq_of_noLink hR ε _ _⟩
    (fun v' => by rw [LinkDiagram.vertex_eq_of_noLink hR δ v' v]; exact h)
    (fun e => (LinkDiagram.noEdge hR δ e).elim) (fun e' => (LinkDiagram.noEdge hR ε e').elim)

/-- **With no link, diagrams in one class carry one star** (support; no ledger item). -/
private theorem vertex_eq_of_isoRel_noLink {X : RawConstellation signature} {R : LinkRelation}
    (hR : LinkEdge X R → False) {δ ε : LinkDiagram X R} (h : δ.IsoRel ε)
    (v : Fin δ.graph.vertexCount) (w : Fin ε.graph.vertexCount) :
    δ.map.vertex v = ε.map.vertex w := by
  obtain ⟨i⟩ := h
  rw [i.starLabel v, LinkDiagram.vertex_eq_of_noLink hR ε (i.vertex.forward v) w]

/-- **A mixed selection, which keeps the bystander's index and rejects the bare wire's** (the review
of #512; calibration; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement
`Fixtures.mixedSelection`): the cut union has no link (`bystanderWire_noLink`), so every diagram
is one vertex, at the blank (`0`) or at the wire (`2`), and diagrams with one star are in one class
(`LinkDiagram.isoRel_of_noLink`); the blank alone discharges the cut and the wire alone does not
(`bystanderWire_single_discharged`), and discharge is a property of the class
(`cutDischargedIsoInvariant_holds`). An execution exists under `HMGU` (`exists_isExecution`), with
the two as representatives. Every execution covers both classes, at two occurrences, and has no
other, its representatives being in distinct classes; the bystander's star has no ray, its
representative having no port. The restriction (`isSelectedExecution_restrict_bijection`) keeps
exactly the discharged occurrence, `ok` (`eq_some_iff_of_indexBijection`). -/
theorem Fixtures.mixedSelection_holds : Fixtures.mixedSelection := by
  intro b ρ₀ ρ₁ _
  have hb0 : Occurs (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])) 0 :=
    compositeUnion_isSome_first (j := 0) (occurs_blanks.mpr Nat.one_pos)
  have hw : Occurs (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])) 2 :=
    compositeUnion_isSome_wire
  have hδb := LinkDiagram.single_correctSaturated bystanderWire_noLink 0 hb0
  have hδw := LinkDiagram.single_correctSaturated bystanderWire_noLink 2 hw
  obtain ⟨hdb, hdw⟩ := bystanderWire_single_discharged hb0 hw
  -- a diagram discharges the cut iff its vertex is the blank
  have hdisc : ∀ (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])) DualD)
      (v : Fin δ.graph.vertexCount),
      δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ↔ δ.map.vertex v = 0 := by
    intro δ v
    rcases occurs_bystanderWire (δ.map.vertexDefined v) with h | h
    · exact ⟨fun _ => h, fun _ => (cutDischargedIsoInvariant_holds _ _ _ δ _
        (LinkDiagram.isoRel_of_noLink bystanderWire_noLink
          (ε := LinkDiagram.single _ DualD 0 hb0) (w := ⟨0, Nat.one_pos⟩) h)).mpr hdb⟩
    · refine ⟨fun hd => absurd ((cutDischargedIsoInvariant_holds _ _ _ δ _
        (LinkDiagram.isoRel_of_noLink bystanderWire_noLink
          (ε := LinkDiagram.single _ DualD 2 hw) (w := ⟨0, Nat.one_pos⟩) h)).mp hd) hdw,
        fun h' => ?_⟩
      rw [h] at h'
      exact absurd h' (by decide)
  refine ⟨fun hMGU => ?_, fun E rep hcs hiso hcov hvar => ?_⟩
  · -- the two classes as representatives: the diagram of the star `2 * m`, for `m < 2`
    have hocc : ∀ m, m < 2 → Occurs (compositeUnion b ρ₀ ρ₁ (blanks 1) (rowTable [])) (2 * m)
      | 0, _ => hb0
      | 1, _ => hw
    refine exists_isExecution hMGU (valid := fun m => m < 2)
      (fun m h => LinkDiagram.single _ DualD (2 * m) (hocc m h))
      (fun m h => LinkDiagram.single_correctSaturated bystanderWire_noLink _ (hocc m h))
      (fun m m' h h' hmm => ?_) (fun δ hδ => ?_)
    · have key : 2 * m = 2 * m' :=
        vertex_eq_of_isoRel_noLink bystanderWire_noLink hmm ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩
      omega
    · rcases occurs_bystanderWire (δ.map.vertexDefined ⟨0, δ.connected.1⟩) with h | h
      · exact ⟨0, Nat.zero_lt_two, LinkDiagram.isoRel_of_noLink bystanderWire_noLink
          (ε := LinkDiagram.single _ DualD (2 * 0) (hocc 0 Nat.zero_lt_two))
          (w := ⟨0, Nat.one_pos⟩) h⟩
      · exact ⟨1, Nat.one_lt_two, LinkDiagram.isoRel_of_noLink bystanderWire_noLink
          (ε := LinkDiagram.single _ DualD (2 * 1) (hocc 1 Nat.one_lt_two))
          (w := ⟨0, Nat.one_pos⟩) h⟩
  -- the two occurrences
  obtain ⟨ok, hok⟩ := hcov _ hδb
  obtain ⟨on, hon⟩ := hcov _ hδw
  have hokv : ∀ v, (rep ok).map.vertex v = 0 := fun v =>
    (vertex_eq_of_isoRel_noLink bystanderWire_noLink hok ⟨0, Nat.one_pos⟩ v).symm
  have honv : ∀ v, (rep on).map.vertex v = 2 := fun v =>
    (vertex_eq_of_isoRel_noLink bystanderWire_noLink hon ⟨0, Nat.one_pos⟩ v).symm
  have hdok : (rep ok).CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) :=
    (hdisc (rep ok) ⟨0, (rep ok).connected.1⟩).mpr (hokv _)
  have hdon : ¬ (rep on).CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) := fun h => by
    have h' := (hdisc (rep on) ⟨0, (rep on).connected.1⟩).mp h
    rw [honv] at h'
    exact absurd h' (by decide)
  have hne : ok ≠ on := fun h => hdon (h ▸ hdok)
  have hall : ∀ o, o = ok ∨ o = on := by
    intro o
    have v₀ : Fin (rep o).graph.vertexCount := ⟨0, (rep o).connected.1⟩
    rcases occurs_bystanderWire ((rep o).map.vertexDefined v₀) with h | h
    · exact .inl (hiso o ok (LinkDiagram.isoRel_of_noLink bystanderWire_noLink
        (w := ⟨0, (rep ok).connected.1⟩) (h.trans (hokv _).symm)))
    · exact .inr (hiso o on (LinkDiagram.isoRel_of_noLink bystanderWire_noLink
        (w := ⟨0, (rep on).connected.1⟩) (h.trans (honv _).symm)))
  -- the bystander's star has no ray: its representative has no port
  have hzero : (E.starAt ok).1 = 0 := by
    have noPort : (rep ok).Port → False := fun q => by
      have e := (rep ok).rayRef_starAt q.1 q.2
      rw [hokv q.1] at e
      have h : (0 : Nat) = 2 := (rayRef_bystanderWire e).1
      exact absurd h (by decide)
    obtain ⟨u, π, -, -⟩ := hvar ok
    have h0 : ((rep ok).outputStar u (cutSites (.negAtom b) (2, []) (3, []))).1 = 0 := by
      show ((rep ok).freePorts.map _).length = 0
      rw [List.length_map, @eq_nil_of_forall_not_mem _ (rep ok).freePorts fun q _ => noPort q]
      rfl
    exact (IndexBijection.eq_of_fin π).trans h0
  -- the restriction keeps exactly `ok`'s index
  obtain ⟨E', bij, hidx, -, hsub, h₁, h₂, h₃, h₄⟩ :=
    isSelectedExecution_restrict_bijection hcs hiso hcov hvar
  have hkeep : E' ok.val = some (E.starAt ok) :=
    (eq_some_iff_of_indexBijection hidx ok.val _).mpr ⟨⟨ok, hdok⟩, rfl, rfl⟩
  refine ⟨ok, on, hne, hall, hdok, hdon, hzero, E', bij, hidx, ⟨fun o' => rep (bij.forward o').1,
    h₁, h₂, h₃, h₄⟩, hkeep.trans (Option.some_get ok.property), fun k => ⟨fun hk => ?_, ?_⟩⟩
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨o, rfl, -⟩ := (eq_some_iff_of_indexBijection hidx k s).mp hs
    rcases hall o.1 with h | h
    · rw [h]
    · exact absurd (h ▸ o.2) hdon
  · rintro rfl
    show (E' ok.val).isSome = true
    rw [hkeep]
    rfl

end TranscendentalSyntax.MLL.CaseTyped
