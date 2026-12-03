import Experiments.CaseTyped.CentralBundleProofs

/-!
# R_c⁺: the bundled checked interface of the central tables, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the four fixtures of the statement-first
specification `CaseTyped.CentralBundles`, each by its `_holds` theorem. No module imports it.
Every test, list and number below is computed by the kernel's evaluation (`decide +kernel`), with
no `native_decide`; the rest reads the statements of `CaseTyped.CentralBundleProofs`.

**What it proves.**
- `CentralBundles.fixtureIndependent_holds` (item 1): `idempotentLoop` is well-formed and fails the
  strict laws, `extraEntry` satisfies the strict laws and is not well-formed, and
  `oneLoopModulusZero` is well-formed and satisfies the strict laws at the modulus `0`; the checked
  constructor accepts the first and rejects the second. So the three conditions are independent.
- `CentralBundles.fixtureLookups_holds` (item 2): at the review's example `indiscrete 3`, the
  lookups of `c(ab, ba)`, `c(aa, aa)` and `c(ab, ab)` are the coordinate `0`, a legitimate zero and
  invalid, by (2) at the slots and typings that the kernel computes; and the checked constructor
  rejects #544's defective tables.
- `CentralBundles.fixtureOutOfRange_holds` (item 3): at `outOfRange`, whose lists do not have their
  ranges, #543's identity map of tables is strict and the identity carrier is not, though they agree
  on the declared ranges.
- `CentralBundles.fixtureCodes_holds` (item 4): the composite of the identity carriers between
  #549's `pathTables` and `parallelTables` is the identity carrier, which restricts the code `1` to
  itself, while the two restrictions in turn give the code `0`, the one coordinate `c(1, 0)` of
  `pathTables` being no coordinate of `parallelTables`; neither carrier commutes and neither table
  is checked. And #543's identity's reindexing reads the total assignment `1` at the place `10` of
  `indiscrete 3`, beyond its ten coordinates, as `0`.

**Source contract.** As in `CaseTyped.CentralBundles`: the reviews of #549 (review 6174340533,
item 6), #553 (review 6175901374, item 5) and #544 (review 6172458328, items 1 and 7). The tables
`CentralStrictMaps.oneLoop`, `CentralStrictMaps.noCells`, `CentralStrictMaps.pathTables`,
`CentralStrictMaps.parallelTables`, `CentralTables.indiscrete` and `CentralTables.defective`, as
their modules define them; #544's `validate_iff`, `validateStrict_iff` and `sized_iff`; #549's
`commutes_iff`, `strict_iff` and `strict_identity`; #543's `TableMap.reindex_const` and
`TableMap.reindex_of_none`; #540's `Tables.read_of_slot_some`; and the statements (1) to (4) of
`CaseTyped.CentralBundleProofs`, with its lemmas on the constructor, codes and the identity.

**The numbers, and their standing.** All [Lean], by the kernel's evaluation: the slot `0` of
`c(ab, ba)` at `indiscrete 3`, its 10 coordinates, the one coordinate of `pathTables`, and the codes
`1` and `0`. They are this module's author's, new, with no reference.

**What is not claimed.** Nothing beyond the four fixtures: no count, no comparison with
pseudofunctors or with H8-13, and nothing about dependent or higher types, identity types or
univalence. `StrictLaws` is checked at the fixtures of item 1 and used by no statement.

**Choices made here.**
- *Tests, not predicates, are evaluated*: the kernel computes #544's and #549's `Bool` tests, and
  their decisions (`validate_iff`, `validateStrict_iff`, `sized_iff`, `commutes_iff`,
  `strict_iff`) turn each into its proposition.
- *Field sources are not compared*: `pathToParallel`'s reindexing is read through #543's
  `TableMap.reindex_const` and `TableMap.reindex_of_none`, from a slot and a list entry that the
  kernel computes, since the decidable equality of field sources is `CaseTyped.Selectors`', which
  this module does not import.
- *The lookups read statement (2)*, at a bundle of `indiscrete 3` given as a hypothesis, so that
  no bundle's proof is evaluated.

**Choice.** No declaration of this module uses `Classical.choice`: every theorem is a kernel
evaluation or reads statements (1) to (4), which use none.

**Ledger** (plan §4). Scope: base. Calibration, proved: the four fixtures' `_holds` theorems, each
with its fixture's row, which is now proved (G1.rel, given L.encoding).

**Imports.** `CaseTyped.CentralBundleProofs`, for the statements and their lemmas, and through it
the specification and #540's, #543's, #544's and #549's modules. No other calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralBundles

open CentralLaws CentralRestriction CentralTables CentralStrictMaps

/-- **(1) The three conditions are independent, proved** (calibration; ledger G1.rel, given
L.encoding; the review of #549, review 6174340533, item 6; the review of #553, review 6175901374,
item 5): `CentralBundles.fixtureIndependent`. Each test is computed by the kernel, and #544's
`validate_iff` and `validateStrict_iff` turn it into its predicate; the checked constructor reads
the validation (`CentralBundles.check_of_validate`, `CentralBundles.check_of_not_validate`). No
axiom of choice. -/
theorem fixtureIndependent_holds : fixtureIndependent := by
  have h₁ : validate idempotentLoop = true ∧ validateStrict idempotentLoop = false := by
    decide +kernel
  have h₂ : validate extraEntry = false ∧ validateStrict extraEntry = true := by decide +kernel
  have h₃ : validate oneLoopModulusZero = true ∧ validateStrict oneLoopModulusZero = true := by
    decide +kernel
  refine ⟨⟨h₁.1, h₁.2, (validate_iff _).mp h₁.1,
      (fun hs => nomatch ((validateStrict_iff _).mpr hs).symm.trans h₁.2), by decide +kernel,
      ?_⟩,
    ⟨h₂.1, h₂.2, (fun hw => nomatch ((validate_iff _).mpr hw).symm.trans h₂.1),
      (validateStrict_iff _).mp h₂.2, by decide +kernel,
      check_of_not_validate (fun h => nomatch h.symm.trans h₂.1)⟩,
    ⟨(validate_iff _).mp h₃.1, (validateStrict_iff _).mp h₃.2, rfl⟩⟩
  simp only [check_of_validate h₁.1, Option.isSome_some]

/-- **(2) Three lookups, and the defective tables rejected, proved** (calibration; ledger G1.rel,
given L.encoding; the review of #544, review 6172458328, item 7): `CentralBundles.fixtureLookups`.
At a bundle of `indiscrete 3`, the kernel computes the slot of `c(ab, ba)`, the typing and the
normalisation of `c(aa, aa)` and the typing of `c(ab, ab)`; statement (2),
`centralBundles_lookup_holds`, turns each into its lookup result and its raw reading. #544's
validation rejects the defective tables. No axiom of choice. -/
theorem fixtureLookups_holds : fixtureLookups := by
  have hv : validate (indiscrete 3) = true := by decide +kernel
  have hd : validate defective = false := by decide +kernel
  refine ⟨by simp only [check_of_validate hv, Option.isSome_some], fun C hC => ?_,
    check_of_not_validate (fun h => nomatch h.symm.trans hd)⟩
  obtain ⟨-, hcoord, -, -, -, -, -, -, -, -⟩ := centralBundles_lookup_holds C (.c 1 2)
  obtain ⟨-, -, -, -, hzero, -, -, hread₀, -, -⟩ := centralBundles_lookup_holds C (.c 0 0)
  obtain ⟨-, -, -, -, -, hinvalid, -, hread₁, -, -⟩ := centralBundles_lookup_holds C (.c 1 1)
  have hs : C.tables.slot (.c 1 2) = some 0 := by
    rw [hC]
    decide +kernel
  have hz : WellTyped C.tables (.c 0 0) ∧ Normalised C.tables (.c 0 0) := by
    rw [hC]
    decide +kernel
  have hi : ¬ WellTyped C.tables (.c 1 1) := by
    rw [hC]
    decide +kernel
  exact ⟨(hcoord 0).mpr hs, C.tables.read_of_slot_some hs, hzero.mpr hz,
    hread₀.mpr (.inl (hzero.mpr hz)), hinvalid.mpr hi, hread₁.mpr (.inr (hinvalid.mpr hi))⟩

/-- **(3) Agreement needs the ranges, proved** (calibration; ledger G1.rel, given L.encoding):
`CentralBundles.fixtureOutOfRange`. The kernel computes #544's ranges test and #549's strictness
test of the identity carrier, `false` both, which #544's `sized_iff` and #549's `strict_iff` read;
#549's identity map is strict at any tables (`CentralStrictMaps.strict_identity`), and agrees with
the identity carrier (`CentralBundles.Carrier.agree_identity`). No axiom of choice. -/
theorem fixtureOutOfRange_holds : fixtureOutOfRange := by
  have hs : sized outOfRange = false := by decide +kernel
  have ht : strict (Carrier.identity outOfRange).total outOfRange outOfRange = false := by
    decide +kernel
  exact ⟨hs, (fun h => nomatch ((sized_iff _).mpr h).symm.trans hs),
    CentralStrictMaps.strict_identity outOfRange, Carrier.agree_identity outOfRange, ht,
    (fun h => nomatch ((strict_iff _ _ _).mpr h).symm.trans ht)⟩

/-- **(4) Codes, calibrated, proved** (calibration; ledger G1.rel, given L.encoding; the review of
#549, item 6): `CentralBundles.fixtureCodes`. The composite of the two identity carriers is the
identity carrier by definition, which restricts every code to itself
(`CentralBundles.Carrier.restrict_identity`). `pathToParallel`'s reindexing is the constant `0`
everywhere: at the coordinate `c(1, 0)`, whose image is no coordinate of `parallelTables`, by
#543's `TableMap.reindex_const`, and beyond, by `TableMap.reindex_of_none`. The tests of `Commutes`,
the validations and the lengths are the kernel's; the identity's reindexing on the total assignment
`1` is `CentralBundles.readThrough_identity`. No axiom of choice. -/
theorem fixtureCodes_holds : fixtureCodes := by
  have hlen : pathTables.coordinates.length = 1 := by decide +kernel
  have hcomp : parallelToPath.comp pathToParallel = Carrier.identity pathTables := rfl
  have hid : (parallelToPath.comp pathToParallel).restrict (fun _ => 1) = (fun _ => 1) := by
    rw [hcomp]
    exact Carrier.restrict_identity pathTables _
  have hρ : ∀ k, pathToParallel.total.reindex pathTables parallelTables k = .const 0 := by
    intro k
    cases k with
    | zero => exact TableMap.reindex_const _ (x := .c 1 0) (by decide +kernel) (by decide +kernel)
    | succ k =>
        exact TableMap.reindex_of_none _ (List.getElem?_eq_none_iff.mpr (by omega))
  have hzero : pathToParallel.restrict (parallelToPath.restrict (fun _ => 1)) = (fun _ => 0) :=
    funext fun j => readThrough_const _ (hρ j.val)
  have hm : commutes pathToParallel.total pathTables parallelTables = false ∧
      commutes parallelToPath.total parallelTables pathTables = false := by decide +kernel
  have hv : validate pathTables = false ∧ validate parallelTables = false := by decide +kernel
  have hlen₃ : (indiscrete 3).coordinates.length = 10 := by decide +kernel
  refine ⟨hcomp, hid, hzero, ?_, (fun h => nomatch ((commutes_iff _ _ _).mpr h).symm.trans hm.1),
    (fun h => nomatch ((commutes_iff _ _ _).mpr h).symm.trans hm.2),
    check_of_not_validate (fun h => nomatch h.symm.trans hv.1),
    check_of_not_validate (fun h => nomatch h.symm.trans hv.2), hlen₃, ?_, ?_⟩
  · rw [hid, hzero]
    exact fun h => Nat.one_ne_zero (congrFun h ⟨0, by omega⟩)
  · rw [readThrough_identity]
    exact Code.toRecord_of_le _ (Nat.le_of_eq hlen₃)
  · rw [readThrough_identity]
    exact toRecord_codeOf_of_lt _ (by omega)

end CentralBundles

end TranscendentalSyntax.MLL.CaseTyped
