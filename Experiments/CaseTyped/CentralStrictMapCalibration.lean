import Experiments.CaseTyped.CentralStrictMapProofs
import Experiments.CaseTyped.SelectorCalibration

/-!
# R_c⁺: strict maps between validated tables, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the four fixtures that the specification
`CaseTyped.CentralStrictMaps` states, each by its `_holds` theorem, and states and proves two of
its own: the audit of `CommutesOnTyped`, and #543's regression read through the validated
interface, which reads #543's calibration. No module imports it, and no Gate 0 definition, base
target, existing statement or checker changes.

**What it proves,** each fixture saying which equalities it proves.
- *The audit* (`CentralStrictMaps.fixtureAudit`, stated here): `CentralStrictMaps.Commutes` is
  #543's `CentralRestriction.TableMap.CommutesOnTyped`, and `CentralStrictMaps.Strict` is it with
  equal moduli, at every map and every two tables: one proposition each, by `Iff.rfl`. Since the
  consolidation after #549 (the review of #549, review 6174340533, item 8), `CommutesOnTyped` is
  defined as `Commutes`, in the specification, and the proof is unchanged.
- *(C1) #543's two inclusions* (`CentralStrictMaps.fixtureInclusions_holds`): fixture 1 with its
  unit 1-cell and fixture 2 with its identity 2-cell are strict maps of well-formed tables, by the
  kernel's evaluation of #544's `validate` and of `strict`; so their `Respects` follows from (B1).
  #543 proved the same two propositions by evaluating the seven families' equations
  (`CentralRestriction.fixtureOneUnit_respects`, `CentralRestriction.fixtureTwoTrivial_respects`):
  the two proofs agree, being proofs of one proposition.
- *(C2) #543's regression, read through the interface*
  (`CentralStrictMaps.fixtureUnvalidatedRejected`, stated here): the source tables of #543's
  `CentralRestriction.fixtureUnvalidated` are rejected by `validate`. Their lists have their
  lengths and ranges, and *the ninth clause of `CentralTables.Incident` rejects them*, the
  composite of two composable arrows: the composite of the loop `2` with itself is the arrow `3`,
  whose target is not the loop's, and the composite of `3` after `2` is the identity `0`, whose
  target is not `3`'s. With those two entries
  corrected, the tables are well-formed. The target, fixture 2 cut to its identity 2-cell, is
  well-formed. #543's map is strict, `Commutes` being its `CommutesOnTyped` and the moduli equal,
  and it does not satisfy `Respects`. So the bridge does not apply there, and the source's
  well-formedness cannot be dropped from (B1). And at the corrected tables the map is no longer
  strict: it sends the loop of order two to an arrow of order three.
- *(C3) The composite's counterexample* (`CentralStrictMaps.fixtureComposite_holds`): with
  `pathTables` and `parallelTables`, both identity maps respect the tables, vacuously, and the
  composite's reindexing reads the coordinate `0` where `composeSources` reads the literal zero,
  by the kernel's evaluation. Neither table is well-formed, and neither map commutes with the
  tables.
- *(C4) Two strict maps that make an ill-typed unknown a coordinate*
  (`CentralStrictMaps.fixtureFold_holds`, `CentralStrictMaps.fixtureEmptySource_holds`): the
  fold of two loops at two points onto one loop, not injective, sends `c(2, 3)`, two loops that
  are not composable, to the coordinate `c(1, 1)`, while its `Respects` follows from (B1); and the
  map from the tables with no cell sends `c(0, 0)`, ill-typed and normalised by `Normalised`'s
  reading of the indices, to the coordinate `c(2, 2)`.

**Findings.**
- *(D1)'s orders agree*: no read list needed a rearrangement (`centralStrictMaps_reads_holds` is
  `rfl`, in `CaseTyped.CentralStrictMapProofs`).
- *#543's regression is excluded by the source's well-formedness alone*: its map is strict, with
  equal moduli, and its target is well-formed. Only the ninth incidence clause fails at its
  source.
- *The composite's counterexample is excluded twice over*: by well-formedness, neither table
  being well-formed, and by strictness, neither map commuting with the tables. Strictness at a
  sized first source gives the composition's premise (B2), and `Respects` alone does not.
- *A strict map does not keep what an ill-typed unknown is*: at well-formed tables that satisfy
  the strict laws, a map that is not injective makes two arrows that are not composable
  composable, so an unknown that the source reads as the literal zero, and that no instance
  reads, goes to a coordinate. And `Normalised`, read on the indices alone, holds of `c(0, 0)` at
  the tables with no cell, where the entry beyond an empty table is `0`: so (K2) too is on typed
  unknowns only.

**Source contract.** As in `CaseTyped.CentralStrictMaps`: the review of #543 (review
6172297401), item 6, l. 15: "Please promote the reported scratch counterexample to a checked
calibration in the next relevant PR … Do not impose preservation of *all* ill-typed or
out-of-range unknowns: a valid noninjective map can turn previously noncomposable arguments into
composable ones. The existing CommutesOnTyped counterexample is valid: the wrong-target composite
makes an ill-typed c-read vanish, although its image is nonzero. It proves failure on unvalidated
tables, not failure of restriction along actual strict functors … That predicate currently does
not require modulus equality; the fixture has equal modulus." The review of #544 (review
6172458328), item 7. #543's calibration, `CaseTyped.SelectorCalibration`:
`CentralRestriction.unvalidatedTables` (ll. 829–851), `CentralRestriction.collapseMap` (l. 856)
and `CentralRestriction.fixtureUnvalidated_holds` (ll. 896–910); and, for the decision of
equality of field sources, #543's derived instance in `CaseTyped.Selectors` (l. 243).
`CentralRestriction.TableMap.CommutesOnTyped`, which that calibration stated, is defined in
`CaseTyped.CentralStrictMaps` since the consolidation. #543's restriction,
`CaseTyped.CentralRestriction`: `fixtureOneUnit` and `fixtureTwoTrivial`. #544's validation and
its decision, `CaseTyped.CentralTables` and `CaseTyped.CentralTableProofs`.

**What is not claimed.**
- That any of these tables is more than what #544's two tests say of it, or that any of these
  maps is more than `Strict` says: no comparison with a formal definition of a strict 2-groupoid
  or a strict 2-functor.
- That #543's regression shows a failure of restriction along a strict map between validated
  tables: it shows the opposite of what (B1) needs, at a source that is not well-formed.
- Any comparison with total pseudofunctors or with H8-13, a category of tables, or anything about
  dependent or higher types, identity types or univalence.

**Choices made here.**
- *The kernel computes*, by `decide +kernel` or by `rfl`: every test, every list and every
  equality of field sources is a computation on closed terms, with no `native_decide`; the
  families' equations of (C3)'s vacuous maps are decided family by family, as #543's are.
- *(C2) and the audit are stated here*: (C2) reads #543's calibration, which the specification
  cannot import; the audit read #543's `CommutesOnTyped`, which was in that calibration until the
  consolidation and is now in the specification, and it stays here with its proof. The corrected
  tables `CentralStrictMaps.unvalidatedCorrected` are this module's data.
- *(C1)'s, (C2)'s and (C4)'s `Respects` and strictness are read through the tests*, #544's
  (V1) and this branch's (S1), and the bridge gives `Respects`; only (C2)'s failure of `Respects`
  is #543's own, from its regression.

**Choice.** No declaration of this module uses `Classical.choice`: the fixtures are tests, lists
and the bridge, which uses none.

**Ledger** (plan §4). Scope: base. Calibration: the four fixtures' proofs (G1.rel, given
L.encoding), each with its statement's row, which is now proved; the two fixtures stated here,
with their proofs (G1.rel, given L.encoding; proved); and their data (L.encoding). Supplied here:
nothing. Generated here: nothing.

**Imports.** `CaseTyped.CentralStrictMapProofs`, for the bridge and (S1), and through it #544's
`CaseTyped.CentralTableProofs`, for (V1) and the decidability of the kinds of unknown, and the
specification, for `CommutesOnTyped`; `CaseTyped.SelectorCalibration`, #543's calibration, for its
regression's tables, map and proof, and through `CaseTyped.Selectors` the decision of equality of
field sources. No module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralStrictMaps

open CentralLaws CentralRestriction CentralTables

/-! ## 1. The audit -/

/-- **The audit, checked: `Commutes` is #543's `CommutesOnTyped`, and `Strict` adds equal moduli**
(calibration; ledger G1.rel, given L.encoding; the review of #543, review 6172297401, item 6: "do
not infer it just from the name CommutesOnTyped. That predicate currently does not require
modulus equality"), stated here, where #543's predicate was in its calibration: at every map and
every two tables, `Commutes` and #543's `TableMap.CommutesOnTyped` are one proposition, and
`Strict` is it with `Δ.modulus = Γ.modulus`. *Equivalences of propositions*, each by `Iff.rfl`:
the specification wrote `CommutesOnTyped` out clause by clause in the same order, and since the
consolidation after #549 `CommutesOnTyped` is defined as `Commutes`. The audit is then a
definitional check of compatibility, not an independent one: #549's head, where the two were
written apart, is its evidence. -/
def fixtureAudit : Prop :=
  ∀ (σ : TableMap) (Δ Γ : Tables),
    (Commutes σ Δ Γ ↔ TableMap.CommutesOnTyped σ Δ Γ) ∧
    (Strict σ Δ Γ ↔ Δ.modulus = Γ.modulus ∧ TableMap.CommutesOnTyped σ Δ Γ)

/-- **The audit, checked, proved** (calibration; ledger G1.rel, given L.encoding):
`fixtureAudit`, by `Iff.rfl` twice. No axiom. -/
theorem fixtureAudit_holds : fixtureAudit := fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩

/-! ## 2. #543's two inclusions (C1) -/

/-- **(C1) #543's two inclusions are strict maps of well-formed tables, proved** (calibration;
ledger G1.rel, given L.encoding; the review of #543, item 7): `fixtureInclusions`. The kernel
evaluates #544's validation at the four tables and the strict test at the two inclusions;
#544's (V1) and (S1) read them (`CentralTables.validate_iff`, `CentralStrictMaps.strict_iff`);
and (B1) gives `Respects` (`CentralStrictMaps.Strict.respects`). No axiom of choice. -/
theorem fixtureInclusions_holds : fixtureInclusions := by
  have h₁ : validate fixtureOneUnit = true ∧ validate fixtureOne = true ∧
      strict TableMap.identity fixtureOneUnit fixtureOne = true := by
    decide +kernel
  have h₂ : validate fixtureTwoTrivial = true ∧ validate fixtureTwo = true ∧
      strict TableMap.identity fixtureTwoTrivial fixtureTwo = true := by
    decide +kernel
  have w₁ := (validate_iff _).mp h₁.1
  have s₁ := (strict_iff _ _ _).mp h₁.2.2
  have w₂ := (validate_iff _).mp h₂.1
  have s₂ := (strict_iff _ _ _).mp h₂.2.2
  exact ⟨⟨w₁, (validate_iff _).mp h₁.2.1, s₁, s₁.respects w₁⟩,
    ⟨w₂, (validate_iff _).mp h₂.2.1, s₂, s₂.respects w₂⟩⟩

/-! ## 3. #543's regression, read through the interface (C2) -/

/-- **#543's tables with their composite table corrected** (calibration; ledger L.encoding): the
tables `CentralRestriction.unvalidatedTables` with two entries of the composite of arrows
changed, the loop `2` after itself being the identity `0`, and the arrow `3` after the loop
being `3`; every other list is the regression's. -/
def unvalidatedCorrected : Tables :=
  { unvalidatedTables with composites := [[0, 0, 2, 0], [0, 1, 0, 3], [2, 0, 0, 0], [3, 0, 3, 0]] }

/-- **(C2) #543's regression, read through the validated interface** (calibration; ledger G1.rel,
given L.encoding; the review of #543, item 6: "The existing CommutesOnTyped counterexample is
valid … It proves failure on unvalidated tables, not failure of restriction along actual strict
functors"), stated here, since its tables and map are #543's calibration's: with
`CentralRestriction.unvalidatedTables`, `CentralRestriction.fixtureTwoTrivial` and
`CentralRestriction.collapseMap`,
- the source's lists have their lengths and ranges, its incidence test fails, and *`validate`
  rejects it*, so it is not well-formed;
- *the clause that rejects it is the ninth of `CentralTables.Incident`*, the composite of two
  composable arrows: the loop `2` after itself is composable and its composite has another
  target, and so does the arrow `3` after the loop; with those two entries of the composite
  table corrected, and nothing else, the tables are well-formed;
- the target is well-formed;
- the map is strict, and its `Commutes` is #543's `CommutesOnTyped`;
- and it does not satisfy `Respects`, by #543's regression;
- at the corrected tables the map is not strict.

So the bridge does not apply to #543's regression, whose source is not well-formed, and the
source's well-formedness cannot be dropped from (B1). *Equalities of booleans, of numbers and of
tables*, to be computed by the kernel. -/
def fixtureUnvalidatedRejected : Prop :=
  sized unvalidatedTables = true ∧ incident unvalidatedTables = false ∧
  validate unvalidatedTables = false ∧ ¬ WellFormed unvalidatedTables ∧
  unvalidatedTables.composable 2 2 = true ∧
  unvalidatedTables.tgt (unvalidatedTables.comp 2 2) ≠ unvalidatedTables.tgt 2 ∧
  unvalidatedTables.composable 3 2 = true ∧
  unvalidatedTables.tgt (unvalidatedTables.comp 3 2) ≠ unvalidatedTables.tgt 3 ∧
  { unvalidatedCorrected with composites := unvalidatedTables.composites } = unvalidatedTables ∧
  validate unvalidatedCorrected = true ∧
  WellFormed fixtureTwoTrivial ∧
  Strict collapseMap unvalidatedTables fixtureTwoTrivial ∧
  (Commutes collapseMap unvalidatedTables fixtureTwoTrivial ↔
    TableMap.CommutesOnTyped collapseMap unvalidatedTables fixtureTwoTrivial) ∧
  ¬ collapseMap.Respects unvalidatedTables fixtureTwoTrivial ∧
  ¬ Strict collapseMap unvalidatedCorrected fixtureTwoTrivial

/-- **(C2) #543's regression, read through the validated interface, proved** (calibration; ledger
G1.rel, given L.encoding): `fixtureUnvalidatedRejected`. The tests, the entries and the equality
of tables are computed by the kernel and read by (V1) and (S1); the iff is `fixtureAudit_holds`;
the failure of `Respects` is #543's `CentralRestriction.fixtureUnvalidated_holds`, at the cocycle
family. No axiom of choice. -/
theorem fixtureUnvalidatedRejected_holds : fixtureUnvalidatedRejected := by
  have hv : validate unvalidatedTables = false := by decide +kernel
  have hs : strict collapseMap unvalidatedCorrected fixtureTwoTrivial = false := by
    decide +kernel
  have hcocycle := CentralRestriction.fixtureUnvalidated_holds.2.2.2.2.1
  exact ⟨by decide +kernel, by decide +kernel, hv,
    fun h => Bool.noConfusion (((validate_iff _).mpr h).symm.trans hv),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (validate_iff _).mp (by decide +kernel),
    (strict_iff _ _ _).mp (by decide +kernel), (fixtureAudit_holds _ _ _).1,
    fun h => hcocycle h.2.1,
    fun h => Bool.noConfusion (((strict_iff _ _ _).mpr h).symm.trans hs)⟩

/-! ## 4. The composite's counterexample (C3) -/

/-- **(C3) The composite's counterexample, proved** (calibration; ledger G1.rel, given
L.encoding; the review of #543, item 6): `fixtureComposite`. The coordinates, the reindexings at
the coordinate `0`, the premise `hzero` and the tests are computed by the kernel; the families'
equations of the two vacuous maps are decided family by family, as #543's are; the inequality of
the two reindexings is their difference at `0`; and (V1) and (S1) read the tests. No axiom of
choice. -/
theorem fixtureComposite_holds : fixtureComposite := by
  have hτ : TableMap.identity.Respects pathTables parallelTables := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold TableMap.RespectsCocycle TableMap.RespectsFamily
      decide +kernel
    · unfold TableMap.RespectsFunctor TableMap.RespectsFamily
      decide +kernel
    · unfold TableMap.RespectsNaturality TableMap.RespectsFamily
      decide +kernel
    · unfold TableMap.RespectsVertical TableMap.RespectsFamily
      decide +kernel
    · unfold TableMap.RespectsCompositor TableMap.RespectsFamily
      decide +kernel
    · unfold TableMap.RespectsAssociativity TableMap.RespectsFamily
      decide +kernel
    · unfold TableMap.RespectsHorizontal TableMap.RespectsFamily
      decide +kernel
  have hσ : TableMap.identity.Respects parallelTables pathTables := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold TableMap.RespectsCocycle TableMap.RespectsFamily
      decide +kernel
    · unfold TableMap.RespectsFunctor TableMap.RespectsFamily
      decide +kernel
    · unfold TableMap.RespectsNaturality TableMap.RespectsFamily
      decide +kernel
    · unfold TableMap.RespectsVertical TableMap.RespectsFamily
      decide +kernel
    · unfold TableMap.RespectsCompositor TableMap.RespectsFamily
      decide +kernel
    · unfold TableMap.RespectsAssociativity TableMap.RespectsFamily
      decide +kernel
    · unfold TableMap.RespectsHorizontal TableMap.RespectsFamily
      decide +kernel
  have hc : (TableMap.identity.comp TableMap.identity).reindex pathTables pathTables 0 =
      .coord 0 := by
    decide +kernel
  have hz : composeSources (TableMap.identity.reindex pathTables parallelTables)
      (TableMap.identity.reindex parallelTables pathTables) 0 = .const 0 := by
    decide +kernel
  have hv : validate pathTables = false ∧ validate parallelTables = false := by decide +kernel
  have hm : commutes TableMap.identity pathTables parallelTables = false ∧
      commutes TableMap.identity parallelTables pathTables = false := by
    decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, hτ, hσ, hc, hz,
    fun h => absurd (hc.symm.trans ((congrFun h 0).trans hz)) (by decide),
    by decide +kernel, by decide +kernel, by decide +kernel, hv.1, hv.2,
    fun h => Bool.noConfusion (((validate_iff _).mpr h).symm.trans hv.1),
    fun h => Bool.noConfusion (((validate_iff _).mpr h).symm.trans hv.2),
    fun h => Bool.noConfusion (((commutes_iff _ _ _).mpr h).symm.trans hm.1),
    fun h => Bool.noConfusion (((commutes_iff _ _ _).mpr h).symm.trans hm.2)⟩

/-! ## 5. Strict maps that make an ill-typed unknown a coordinate (C4) -/

/-- **(C4) A strict map that is not injective makes an ill-typed unknown a coordinate, proved**
(calibration; ledger G1.rel, given L.encoding; the review of #543, item 6): `fixtureFold`. The
tests, the coordinates, the places read and the kinds of the two unknowns are computed by the
kernel, and (V1) and (S1) read the tests; `Respects` follows from the bridge
(`CentralStrictMaps.Strict.respects`). No axiom of choice. -/
theorem fixtureFold_holds : fixtureFold := by
  have hv : validate twoLoops = true ∧ validateStrict twoLoops = true ∧
      validate oneLoop = true ∧ validateStrict oneLoop = true ∧
      strict foldMap twoLoops oneLoop = true := by
    decide +kernel
  have hw : WellFormed twoLoops := (validate_iff _).mp hv.1
  have hs : Strict foldMap twoLoops oneLoop := (strict_iff _ _ _).mp hv.2.2.2.2
  exact ⟨hw, (validateStrict_iff _).mp hv.2.1, (validate_iff _).mp hv.2.2.1,
    (validateStrict_iff _).mp hv.2.2.2.1, hs, rfl, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, hs.respects hw⟩

/-- **(C4) A strict map sends an ill-typed unknown that reads as normalised to a coordinate,
proved** (calibration; ledger G1.rel, given L.encoding; the review of #543, item 6):
`fixtureEmptySource`. The tests, the coordinates and the kinds of the two unknowns are computed
by the kernel, and (V1) and (S1) read the tests. No axiom of choice. -/
theorem fixtureEmptySource_holds : fixtureEmptySource := by
  have hv : validate noCells = true ∧ validateStrict noCells = true ∧
      strict toLoop noCells twoLoops = true := by
    decide +kernel
  exact ⟨(validate_iff _).mp hv.1, (validateStrict_iff _).mp hv.2.1,
    (strict_iff _ _ _).mp hv.2.2, by decide +kernel, by decide +kernel, by decide +kernel, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end CentralStrictMaps

end TranscendentalSyntax.MLL.CaseTyped
