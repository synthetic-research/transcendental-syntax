import Experiments.CaseTyped.ConstraintCompilerProofs
import Experiments.CaseTyped.ConstraintCompilerCheckedProofs

/-!
# R_c⁺: the finite local constraint compiler, calibrated (H8-15a, H8-14b)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the nine fixtures that the specification
`CaseTyped.ConstraintCompiler` states, and the three that `CaseTyped.ConstraintCompilerChecked`
states, two for the checked entry point (the review of #530, item 3) and one for the checked
constructor and the validated pullback (the review of #535, items 1 and 5), each by its `_holds`
theorem. It also states and proves the six regressions that the review of #530 lists (items 7 and
9), and the regression for the order of the diagnostics that the review of #535 asks for (review
6166690965, item 1). No module imports it, and no Gate 0 definition, base target, existing
statement or checker changes.

**Since the review of #535** (item 8), two things are elsewhere, each with its name, its statement
and its row of the ledger.
- *The corollary on the classes of members*, which the last of the six regressions uses, is
  `CaseTyped.ConstraintCompilerProofs`'s, with its two lemmas, and its definition
  `RecordShape.ClassesCorrespond` the specification's: they are general, and no fixture.
- *The restricted category's fixture*, with its two systems, is
  `CaseTyped.ConstraintCompilerCategoryCalibration`'s. So this module no longer imports
  `CaseTyped.ConstraintCompilerCategoryProofs`, and nothing of the arrow category.

**What it proves.**
- *#513's C2 family, recovered* (`Fixtures.fixtureCompiledC2_holds`): the compiled family of the
  one constraint `e·a = 0` on `c2Shape` is `c2Cylinders`, *equal as lists*, by computation; so its
  guards are `c2Guards`, and exact admission with #520's `guardAdmitted_c2_iff` gives the six
  satisfying values.
- *#513's fibres, recovered as restrictions* (`Fixtures.fixtureCompiledC2Fibres_holds`): fixing
  `e` and `a` leaves a constraint on the empty scope, true at three pairs and false at `(1, 1)`,
  whose compiled families are `[(j)]` and `[(j), (x)]`, as lists, by computation; and the fibre's
  admitted values are those of the C2 family, by `constraintCompiler_fix` twice, through the
  two-field shape `D × D`.
- *Aliasing* (`Fixtures.fixtureAliasing_holds`): `x = x` on two slots of one coordinate compiles,
  after aliasing, to the reserve cylinder alone, and admits `0` and `1`; enumerated as written it
  gives `[(j), (0), (1)]`, which covers the three values of `D`.
- *The edge cases*: an empty allowed relation (`Fixtures.fixtureEmptyRelation_holds`), a field
  with no allowed value (`Fixtures.fixtureEmptyField_holds`), the zero-coordinate product as the
  fibres of a one-field system, with a true and a false constraint
  (`Fixtures.fixtureZeroCoordinates_holds`), and a constraint on the empty scope, true and false,
  at #513's overlapping shape (`Fixtures.fixtureEmptyScope_holds`).
- *A substitution that identifies two coordinates* (`Fixtures.fixtureDiagonal_holds`): the C2
  constraint along the diagonal `e = a`; aliasing discards the two tuples that disagree and
  merges `(0, 0)`, and the compiled family is the two reserve cylinders and `(1, y)`.
- *The well-scopedness hypothesis* (`Fixtures.fixtureIllScoped_holds`): a constraint that reads a
  coordinate outside the shape, with an empty relation, compiles to no cylinder; the compiled
  family admits `0` and `1` while no value satisfies the system, so exact admission needs
  well-scoped constraints.
- *The checked entry point* (`Fixtures.fixtureCheckedAccepts_holds`,
  `Fixtures.fixtureCheckedRejects_holds`): the checked compiler accepts an empty relation, a
  duplicated row, a row too short, a row too long and an out-of-range entry, each with the
  family it compiles to, *as lists*, by computation, the family `[(j), (1)]` admitting exactly `0`
  by exact admission; and it rejects `fixtureIllScoped`'s input, with its error.
- *The checked constructor, and the identity pullback of a system with a row too long*
  (`Fixtures.fixtureCheckedSystem_holds`; the review of #535, items 1 and 5): the checked
  constructor returns a system, with its input's shape and constraints, on each of the six
  relations above, and the two errors on the two rejected inputs. The system that it returns on a
  relation with a row too long is changed by the pullback along the identity map of records,
  which has the one constraint `x = 0`, an equality of lists of constraints, while the compiled
  family is the same, as lists. So the identity's pullback is not the system, in general.
- *Six regressions* (the review of #530, items 7 and 9), each stated here, as a `Prop` of
  `Fixtures`, and proved here, and each saying which equality it proves.
  - *A duplicated allowed row* (`Fixtures.fixtureDuplicateRows_holds`): the same compiled family,
    as lists, the same records and the same admitted values; and the listed size formula fails, so
    `constraintCompiler_size_listed` needs `Nodup`.
  - *Rows too short and too long* (`Fixtures.fixtureRowLengths_holds`): aliasing drops them, an
    equality of constraints; the same compiled family, as lists, and the same records; and the
    identity map of records drops them too, so pulling back along it changes such a constraint.
  - *Out-of-range entries* (`Fixtures.fixtureOutOfRange_holds`): aliasing keeps them; the same
    compiled family, as lists, and the same admitted values; the same records among those with an
    allowed value only; and the listed size formula fails, so
    `constraintCompiler_size_listed` needs the relation within the assignments.
  - *A composition of maps that mixes coordinates and constants*
    (`Fixtures.fixtureMixedComposition_holds`): `(e, a, z) = (1, x, z)` after `(x, z) = (w, 0)` is
    `(1, w, 0)`; two constraints pulled back in two steps and at once are equal constraints; the
    compiled family, as lists; and the same admitted values along the composite.
  - *A pullback with a strictly smaller source range* (`Fixtures.fixtureSmallerRange_holds`): from
    a field with two allowed values to one with three; the constraint is pulled back to itself,
    the two families as lists, and the source admits the preimage among its allowed values, a
    record admitted on the target having the reserved leaf as its value on the source.
  - *A value permutation that is not the identity* (`Fixtures.fixturePermuteValues_holds`): the
    swap of `e`'s two values in the C2 system; the permuted constraint and its family, as lists;
    the same admitted values along the swap; and a bijection on the `≃_c`-classes of members, by
    the corollary `constraintCompiler_permuteValues_classes` of
    `CaseTyped.ConstraintCompilerProofs`.
- *The order of the diagnostics* (`Fixtures.fixtureDiagnosticOrder_holds`; the review of #535,
  item 1), stated here and proved here too: on two fields, two well-scoped constraints, then one
  that reads three coordinates the shape lacks, then another ill-scoped one. The checked
  compiler's error names the place `2`, the first constraint with a missing coordinate, and with
  the last two exchanged it names the place `2` again, with the other constraint's coordinate.
  What is promised is the first ill-scoped constraint; which of its missing coordinates is
  reported is not.

**Source contract.** The #58 records, by comment id, with the lines of the comment body, as in
`CaseTyped.ConstraintCompiler`.
- H8-14 (7341973333), §b: the C2 encoding and its four guards (ll. 23–25), and the fibres over a
  fixed `(e, a)` (l. 26).
- H8-15 (7342327667): §a, the compiler, its empty cases and the all-wildcard guard (l. 7),
  aliasing (l. 13); §c, the pullback along a coordinate map with aliased coordinates (l. 31).
- The review of #513, point 5, and the review of #520, item 5, for the edge cases.
- The review of #530 (review 6164795280), item 3, for the checked entry point: "do not silently
  accept a missing field and do not conflate an empty allowed relation with malformed scope … A
  checked wrapper should not impose Nodup or reject harmless duplicate/out-of-range allowed rows".
- The review of #530, item 9, for the regressions: "Additional nonblocking regressions: duplicate
  allowed rows, too-short/too-long rows and out-of-range entries, mixed coordinate/constant
  composition, pullback with strictly smaller source range and a nontrivial value permutation";
  item 7, for the corollary: "A finite allowed-range permutation gives a bijection on admitted
  classes; bundle that as a corollary if needed"; and item 5, for the two hypotheses of the listed
  size: "the Nodup/subset hypotheses are essential".
- The review of #535 (review 6166690965), item 1, for the order of the diagnostics: "Accept Except
  ScopeError with zero-based constraint index and offending coordinate; no need to prove the
  coordinate is the first in its scope unless that becomes a promised diagnostic API. The
  first-constraint guarantee is already proved. … Add a multi-constraint regression with a valid
  prefix, several bad coordinates and another invalid constraint afterwards to exercise diagnostic
  order"; and item 8, for what left this module: "separate the restricted category fixture from
  the compiler calibration … Move general ClassesCorrespond and its three supporting
  lemmas/theorem to compiler spec/proofs rather than leave general results inside calibration".

**What is not claimed.** Anything beyond the fixtures: no count of H8-15d, no law family of H8-15b,
no minimality, and nothing about dependent or higher types. The lists are compared as lists only
where the fixture says so. Of encoding independence there is what #530 has and its corollary on
classes, at one fixture: it concerns the order of a field's allowed values and nothing else, the
reserved leaf stays last, and no raw member of one behaviour is compared with one of another. Of
the diagnostics, nothing beyond `constraintCompiler_checked_failure` is promised: that the
fixture's error names the first missing coordinate of its scope is what the computation gives, and
no statement says so. Nothing here concerns the arrow category, the restricted category or the
table category.

**Choices made here.**
- *List equalities are computations*: each `rfl` unfolds the compiler on the fixture's data.
- *Admitted values are read through the general theorems*, not recomputed: #520's lemmas for the
  C2 family, the reserve guards and the overlapping shape, whose guards the compiled guards are;
  and exact admission, the fibre and the edge cases of `CaseTyped.ConstraintCompilerProofs`
  elsewhere.
- *The regressions are stated in this module*, not in a specification, as the table category's
  calibration states its fixtures: they are checks of existing statements, and nothing is to be
  proved about them elsewhere.
- *Well-scopedness is read off the validation* in the new proofs, by
  `constraintCompiler_validate_iff` and a computation.
- *The diagnostics' regression names its two ill-scoped constraints*, `Fixtures.threeMissing` and
  `Fixtures.oneMissing`, and states the two errors as they compute, by `rfl`; its docstring says
  which part of each error is promised.

**Choice.** `Classical.choice` is used by the theorems that prove something of a guarded
behaviour, through #520's theorems: the four fixtures `Fixtures.fixtureEmptyRelation_holds`,
`Fixtures.fixtureEmptyField_holds`, `Fixtures.fixtureZeroCoordinates_holds` and
`Fixtures.fixtureEmptyScope_holds`, and, of the regressions, `Fixtures.fixturePermuteValues_holds`,
through `constraintCompiler_permuteValues_classes`. Every other declaration uses at most `propext`
and `Quot.sound`: the seven fixtures `Fixtures.fixtureCompiledC2_holds`,
`Fixtures.fixtureCompiledC2Fibres_holds`, `Fixtures.fixtureAliasing_holds`,
`Fixtures.fixtureDiagonal_holds`, `Fixtures.fixtureIllScoped_holds`,
`Fixtures.fixtureCheckedAccepts_holds` and `Fixtures.fixtureCheckedRejects_holds`, and with them
`Fixtures.fixtureCheckedSystem_holds`; the six regressions `Fixtures.fixtureDuplicateRows_holds`,
`Fixtures.fixtureRowLengths_holds`, `Fixtures.fixtureOutOfRange_holds`,
`Fixtures.fixtureMixedComposition_holds`, `Fixtures.fixtureSmallerRange_holds` and
`Fixtures.fixtureDiagnosticOrder_holds`; and the definitions and statements,
`Fixtures.fixturePermuteValues` among them.

**Ledger** (plan §4). Scope: base. Calibration: the twelve fixtures' proofs (G1.rel, given S0.* and
L.encoding), each with its statement's row, which is now proved, and two lemmas (L.encoding,
G1.rel); the six regressions of the review of #530 and the one of the review of #535, each stated
and proved here (G1.rel, given S0.* and L.encoding; proved), with their data (S0.sorts, L.encoding;
lean target, as the other fixtures' data) and one lemma (L.encoding). Supplied here: nothing.
Generated here: nothing. The corollary on classes, with its definition and its two lemmas, and the
restricted category's fixture, with its two systems, changed module with their rows (the review of
#535, item 8).

**Imports.** `CaseTyped.ConstraintCompilerProofs`, for the general theorems
(`constraintCompiler_admitted_iff_holds`, `constraintCompiler_classification_holds`,
`constraintCompiler_fix_holds`, `constraintCompiler_substitution_holds`,
`constraintCompiler_permuteValues_holds`, `constraintCompiler_permuteValues_classes`, the edge
cases), `LocalConstraint.pull_wellScoped`,
`LocalConstraint.alias_holds_iff`, `RecordShape.readsFrom_fixSource` and
`RecordShape.ReadsFrom.comp`; through it
`CaseTyped.ConstraintCompiler`, for the fixtures' statements and data, and
`CaseTyped.NegativeGuardProofs`, for #520's lemmas (`Fixtures.guardAdmitted_c2_iff`,
`guardAdmitted_reserveCylinders_iff`, `Fixtures.isValue_c2Field_iff`,
`Fixtures.fixtureOverlappingGuards_holds`, `familyCovers_guards_iff`).
`CaseTyped.ConstraintCompilerCheckedProofs`, for `constraintCompiler_validate_iff_holds`,
`constraintCompiler_checkedSystem_holds` and `WellScopedSystem.pullback_identity_compile`; through
it `CaseTyped.ConstraintCompilerChecked`, for the three checked fixtures' statements, the checked
compiler, the checked constructor and the validated pullback. Nothing of the arrow category:
`CaseTyped.ConstraintCompilerCategoryProofs` is no longer imported, the restricted category's
fixture being `CaseTyped.ConstraintCompilerCategoryCalibration`'s (the review of #535, item 8). No
calibration module is imported, and no module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace Fixtures

/-- **The C2 constraint is well-scoped** (calibration; ledger L.encoding; H8-14b, l. 23): it reads
the coordinates `e` and `a` of the three. -/
theorem wellScoped_c2Constraint : ∀ c ∈ [c2Constraint], c.WellScoped c2Record := by
  intro c hc i hi
  rw [List.mem_singleton.mp hc] at hi
  have hi' : i ∈ [0, 1] := hi
  rcases List.mem_cons.mp hi' with rfl | hi'
  · decide
  · rw [List.mem_singleton.mp hi']
    decide

/-- **#513's C2 family, compiled, proved** (calibration; ledger G1.rel, given S0.* and L.encoding;
#58 record 7341973333, H8-14b, ll. 23–25): `fixtureCompiledC2`. The two equalities of lists are
computations; the satisfying values are the admitted ones (`constraintCompiler_admitted_iff`),
which are #520's six triples (`guardAdmitted_c2_iff`), the compiled guards being `c2Guards`. -/
theorem fixtureCompiledC2_holds : fixtureCompiledC2 :=
  ⟨wellScoped_c2Constraint c2Constraint (List.mem_singleton.mpr rfl), rfl, rfl, fun v =>
    ((constraintCompiler_admitted_iff_holds c2Record [c2Constraint]
      wellScoped_c2Constraint).1 v).symm.trans guardAdmitted_c2_iff⟩

/-- **#513's fibres, as restrictions, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding; #58 record 7341973333, H8-14b, l. 26): `fixtureCompiledC2Fibres`. The restricted
constraints and their compiled families are computations. The admitted values are
`constraintCompiler_fix` twice: `e` is fixed from `c2Shape` onto `D × D`, then `a` from `D × D`
onto `D`; the record `(z)` with `a` and then `e` inserted is `(e, a, z)`, by computation, and it
has allowed values on `D × D` when `a` and `z` are allowed. -/
theorem fixtureCompiledC2Fibres_holds : fixtureCompiledC2Fibres := by
  refine ⟨fun p hp => ?_, rfl, rfl, fun e a z he ha => ?_⟩
  · have hp' : p ∈ [(0, 0), (0, 1), (1, 0)] := hp
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact ⟨rfl, rfl⟩
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact ⟨rfl, rfl⟩
    rw [List.mem_singleton.mp hp']
    exact ⟨rfl, rfl⟩
  · have h₁ := constraintCompiler_fix_holds c2Record c2PairRecord [c2Constraint] 0 e (by decide)
      he rfl wellScoped_c2Constraint
    have hws₁ : ∀ c ∈ [c2Constraint].map (LocalConstraint.pull (fixSource 0 e)),
        c.WellScoped c2PairRecord := fun c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact LocalConstraint.pull_wellScoped h₁.1 (wellScoped_c2Constraint d hd)
    have h₂ := (constraintCompiler_fix_holds c2PairRecord c2FibreRecord _ 0 a (by decide) ha rfl
      hws₁).2 (fun _ => z)
    have h₁' := h₁.2 (readThrough (fixSource 0 a) fun _ => z)
    refine h₂.trans ⟨fun ⟨hz, hpair⟩ => ⟨hz 0 (by decide), (h₁'.mp hpair).2⟩,
      fun ⟨hz, hC2⟩ => ⟨fun j hj => ?_, h₁'.mpr ⟨fun j hj => ?_, hC2⟩⟩⟩
    · rw [Nat.lt_one_iff.mp hj]
      exact hz
    · have hj' : j < 2 := hj
      match j, hj' with
      | 0, _ => exact ha
      | 1, _ => exact hz

/-- **The reserve guard of the one field `D` admits `0` and `1`** (calibration; ledger G1.rel; #58
record 7341973333, H8-14b, l. 26, "reserve test (j)"): #520's
`guardAdmitted_reserveCylinders_iff` at the comb `D`, whose values are `0`, `1` and `j`
(`isValue_c2Field_iff`). No axiom of choice. -/
theorem guardAdmitted_c2FibreReserve_iff (v : Term signature) :
    GuardAdmitted c2Field [c2FibreReserve.guard] v ↔ v = c2Zero ∨ v = c2One := by
  refine (guardAdmitted_reserveCylinders_iff (.comb 2) v).trans ⟨fun ⟨hv, hne⟩ => ?_, ?_⟩
  · rcases isValue_c2Field_iff.mp hv with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h hne
  · rintro (rfl | rfl)
    · exact ⟨isValue_c2Zero, c2Zero_ne_c2Reserve⟩
    · exact ⟨isValue_c2One, c2One_ne_c2Reserve⟩

/-- **Enumerating before aliasing gives a wrong family, proved** (calibration; ledger G1.rel,
given S0.* and L.encoding; #58 record 7342327667, H8-15a, l. 13): `fixtureAliasing`. The aliased
constraint and the two families are computations. The compiled guards are the reserve guard's,
which admits the two values other than `j`; the constraint holds of every record with an allowed
value, by cases; and the family enumerated as written holds `(j)`, `(0)` and `(1)`, which
cover the three values of `D` (`isValue_c2Field_iff`). No axiom of choice: the admitted values
are `guardAdmitted_c2FibreReserve_iff`, not read from #520's fibre fixture. -/
theorem fixtureAliasing_holds : fixtureAliasing := by
  refine ⟨rfl, rfl, guardAdmitted_c2FibreReserve_iff, fun a ha => ?_, rfl, ?_⟩
  · show [a 0, a 0] ∈ [[0, 0], [1, 1]]
    rcases Nat.lt_or_ge (a 0) 1 with h | h
    · rw [Nat.lt_one_iff.mp h]
      exact List.mem_cons_self
    · rw [Nat.le_antisymm (Nat.le_of_lt_succ ha) h]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  · rintro v ⟨hv, hno⟩
    have hwf : ∀ c ∈ [c2FibreReserve, Cylinder.fixed c2Field c2Zero,
        Cylinder.fixed c2Field c2One], c.WellFormed := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact isValue_c2Reserve
      rcases List.mem_cons.mp hc with rfl | hc
      · exact isValue_c2Zero
      rw [List.mem_singleton.mp hc]
      exact isValue_c2One
    refine hno ((familyCovers_guards_iff hwf v).mpr ?_)
    rcases isValue_c2Field_iff.mp hv with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
    · exact ⟨_, List.mem_cons_self, rfl⟩

/-- **An empty allowed relation on one field, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding; the review of #520, item 5): `fixtureEmptyRelation`. The family is a computation, and
the rest is `constraintCompiler_emptyRelation` at the one-field shape. -/
theorem fixtureEmptyRelation_holds : fixtureEmptyRelation := by
  have hcs : ∀ c ∈ [(⟨[0], []⟩ : LocalConstraint)], c.WellScoped c2FibreRecord := by
    intro c hc i hi
    rw [List.mem_singleton.mp hc] at hi
    rw [List.mem_singleton.mp hi]
    decide
  have h := constraintCompiler_emptyRelation_holds c2FibreRecord _ ⟨[0], []⟩ hcs
    (List.mem_singleton.mpr rfl) rfl
  exact ⟨rfl, h.2.1, h.2.2⟩

/-- **A field with no allowed value, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding; #58 record 7342327667, H8-15a, l. 7): `fixtureEmptyField`. The sizes and the family
are computations, the sort has the value of any record, and the rest is
`constraintCompiler_emptyField` at the first field. -/
theorem fixtureEmptyField_holds : fixtureEmptyField :=
  have h := constraintCompiler_emptyField_holds emptyFieldRecord [] 0 (by decide) rfl
  ⟨rfl, rfl, ⟨_, emptyFieldRecord.isValue_value fun _ => 0⟩, h.1, h.2⟩

/-- **The zero-coordinate product, as the fibres of a one-field system, proved** (calibration;
ledger G1.rel, given S0.* and L.encoding; #58 record 7342327667, H8-15a, l. 7; the review of #513,
point 5): `fixtureZeroCoordinates`. The two restricted constraints and their families are
computations. At `x = 0` the constraint on the empty scope is true: `⋆` satisfies the system, and
the one class is `constraintCompiler_classification` at the zero-coordinate product. At `x = 1` it
is false: `constraintCompiler_zeroCoordinates_false`. -/
theorem fixtureZeroCoordinates_holds : fixtureZeroCoordinates := by
  have hcs : ∀ c : LocalConstraint, c.scope = [] →
      ∀ d ∈ [c], d.WellScoped RecordShape.unit := by
    intro c hc d hd i hi
    rw [List.mem_singleton.mp hd, hc] at hi
    exact absurd hi List.not_mem_nil
  have htrue := constraintCompiler_classification_holds RecordShape.unit
    [zeroOnly.pull (fixSource 0 0)] (hcs _ rfl)
  have hadm := (constraintCompiler_admitted_iff_holds RecordShape.unit
    [zeroOnly.pull (fixSource 0 0)] (hcs _ rfl)).1
  have hsat : ∀ v, RecordShape.unit.Satisfies [zeroOnly.pull (fixSource 0 0)] v ↔
      v = unitTerm := fun v =>
    ⟨fun ⟨_, hv, _, _⟩ => hv, fun hv => ⟨fun _ => 0, hv,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun c hc => by
        rw [List.mem_singleton.mp hc]
        exact List.mem_singleton.mpr rfl⟩⟩
  have hfalse := constraintCompiler_zeroCoordinates_false_holds.2
    [zeroOnly.pull (fixSource 0 1)] (zeroOnly.pull (fixSource 0 1)) (hcs _ rfl)
    (List.mem_singleton.mpr rfl) (fun h => absurd h List.not_mem_nil)
  refine ⟨rfl, rfl, rfl, rfl, fun v => (hadm v).trans (hsat v), hfalse.1,
    fun o => ⟨(htrue o).1 unitTerm ((hsat _).mpr rfl), fun Φ hΦ => ?_, hfalse.2 o⟩⟩
  obtain ⟨v, hv, hE⟩ := (htrue o).2.1 Φ hΦ
  rw [(hsat v).mp hv] at hE
  exact hE

/-- **A constraint on the empty scope, true and false, proved** (calibration; ledger G1.rel, given
S0.* and L.encoding; #58 record 7342327667, H8-15a, l. 7; the review of #520, item 5):
`fixtureEmptyScope`. The two families are computations. With the true constraint the compiled
guards are #513's overlapping guards, whose one admitted value #520 gives
(`fixtureOverlappingGuards_holds`); the false one lists nothing, so
`constraintCompiler_emptyRelation` applies. -/
theorem fixtureEmptyScope_holds : fixtureEmptyScope := by
  have hcs : ∀ d ∈ [(⟨[], []⟩ : LocalConstraint)], d.WellScoped overlapRecord := by
    intro d hd i hi
    rw [List.mem_singleton.mp hd] at hi
    exact absurd hi List.not_mem_nil
  have hfalse := constraintCompiler_emptyRelation_holds overlapRecord _ ⟨[], []⟩ hcs
    (List.mem_singleton.mpr rfl) rfl
  exact ⟨rfl, rfl, fixtureOverlappingGuards_holds.2.2.2.1, hfalse.2.1, hfalse.2.2⟩

/-- **A substitution that identifies two coordinates, proved** (calibration; ledger G1.rel, given
S0.* and L.encoding; #58 record 7342327667, H8-15c, l. 31): `fixtureDiagonal`. The map reads
coordinates with as many allowed values, by cases; the pulled-back constraint, its aliased form
and the compiled family are computations; and by exact admission the value of `(x, z)` is admitted
iff `x` and `z` are allowed values and `(x, x)` is one of the three listed pairs, which is
`x = 0`. -/
theorem fixtureDiagonal_holds : fixtureDiagonal := by
  refine ⟨fun j hj => ?_, rfl, rfl, rfl, fun x z => ?_⟩
  · have hj' : j < 3 := hj
    match j, hj' with
    | 0, _ =>
        show 0 < c2PairRecord.arity ∧ c2PairRecord.size 0 ≤ c2Record.size 0
        exact ⟨by decide, Nat.le_refl _⟩
    | 1, _ =>
        show 0 < c2PairRecord.arity ∧ c2PairRecord.size 0 ≤ c2Record.size 1
        exact ⟨by decide, Nat.le_refl _⟩
    | 2, _ =>
        show 1 < c2PairRecord.arity ∧ c2PairRecord.size 1 ≤ c2Record.size 2
        exact ⟨by decide, Nat.le_refl _⟩
  · have hcs : ∀ c ∈ [c2Constraint.pull c2Diagonal], c.WellScoped c2PairRecord := by
      intro c hc i hi
      rw [List.mem_singleton.mp hc] at hi
      have hi' : i ∈ [0, 0] := hi
      rcases List.mem_cons.mp hi' with rfl | hi'
      · decide
      · rw [List.mem_singleton.mp hi']
        decide
    have h := constraintCompiler_admitted_iff_holds c2PairRecord _ hcs
    refine ((h.1 _).trans (h.2 _)).trans ⟨?_, ?_⟩
    · rintro ⟨ha, hholds⟩
      have hz : z < 2 := ha 1 (by decide)
      have hh : [x, x] ∈ [[0, 0], [0, 1], [1, 0]] := hholds _ (List.mem_singleton.mpr rfl)
      refine ⟨?_, hz⟩
      rcases List.mem_cons.mp hh with h0 | hh
      · exact (List.cons.inj h0).1
      rcases List.mem_cons.mp hh with h0 | hh
      · exact (List.cons.inj h0).1
      · have h0 := List.mem_singleton.mp hh
        exact (List.cons.inj (List.cons.inj h0).2).1
    · rintro ⟨rfl, hz⟩
      refine ⟨fun i hi => ?_, fun c hc => ?_⟩
      · have hi' : i < 2 := hi
        match i, hi' with
        | 0, _ => exact Nat.zero_lt_two
        | 1, _ => exact hz
      · rw [List.mem_singleton.mp hc]
        exact (List.mem_cons_self : [0, 0] ∈ [[0, 0], [0, 1], [1, 0]])

/-- **Without well-scoped constraints exact admission fails, proved** (calibration; ledger G1.rel,
given S0.* and L.encoding; #58 record 7342327667, H8-15a, l. 7, "scope J⊆I"): `fixtureIllScoped`.
The coordinate `1` is not below the one-field shape's arity; the family is a computation, the
coordinate having size `0`; its guards are the reserve guard's, which admits `0` and `1`
(`guardAdmitted_c2FibreReserve_iff`); and the constraint's relation is empty. No axiom of choice.
-/
theorem fixtureIllScoped_holds : fixtureIllScoped :=
  ⟨fun h => absurd (h 1 (List.mem_singleton.mpr rfl)) (by decide), rfl,
    guardAdmitted_c2FibreReserve_iff,
    fun _ ⟨_, _, _, h⟩ => List.not_mem_nil (h _ (List.mem_singleton.mpr rfl))⟩

/-! ## The checked entry point (the review of #530, item 3) -/

/-- **The checked compiler accepts every relation on a well-scoped scope, proved** (calibration;
ledger G1.rel, given S0.* and L.encoding; the review of #530, item 3):
`fixtureCheckedAccepts`. The six results of the checked compiler are computations: *equalities of
lists*, under `Except.ok`. That `[(j), (1)]` admits exactly `0` is exact admission
(`constraintCompiler_admitted_iff`) for the constraint `x = 0`, whose compiled guards they are and
whose well-scopedness is read off the validation (`constraintCompiler_validate_iff`): the same
admitted values. No axiom of choice. -/
theorem fixtureCheckedAccepts_holds : fixtureCheckedAccepts := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun v => ?_⟩
  have hcs : ∀ c ∈ [zeroOnly], c.WellScoped c2FibreRecord :=
    (constraintCompiler_validate_iff_holds c2FibreRecord [zeroOnly]).mp rfl
  refine ((constraintCompiler_admitted_iff_holds c2FibreRecord [zeroOnly] hcs).1 v).trans
    ⟨?_, ?_⟩
  · rintro ⟨a, rfl, -, hholds⟩
    have h0 : [a 0] ∈ [[0]] := hholds zeroOnly (List.mem_singleton.mpr rfl)
    have ha0 : a 0 = 0 := (List.cons.inj (List.mem_singleton.mp h0)).1
    show combLeaf 2 (a 0) = c2Zero
    rw [ha0]
    rfl
  · rintro rfl
    refine ⟨fun _ => 0, rfl, fun i hi => ?_, fun c hc => ?_⟩
    · rw [Nat.lt_one_iff.mp hi]
      exact Nat.zero_lt_two
    · rw [List.mem_singleton.mp hc]
      exact List.mem_singleton.mpr rfl

/-- **The checked compiler rejects `fixtureIllScoped`'s input, proved** (calibration; ledger
G1.rel, given S0.* and L.encoding; the review of #530, item 3): `fixtureCheckedRejects`. The
validation, the two errors and the unchecked family are computations: *equalities of lists*, and
of errors under `Except.error`. No axiom of choice. -/
theorem fixtureCheckedRejects_holds : fixtureCheckedRejects := ⟨rfl, rfl, rfl, rfl⟩

/-- **The checked constructor on one field, and the identity pullback of a system with a row too
long, proved** (calibration; ledger G1.rel, given S0.* and L.encoding; the review of #535, items 1
and 5): `fixtureCheckedSystem`. Each of the six relations passes the validation, by computation, so
the checked constructor returns a system with this shape and these constraints
(`constraintCompiler_checkedSystem`); the two errors are computations, *equalities of errors*. A
system that the constructor returns on the relation with a row too long has that relation
(`constraintCompiler_checkedSystem`), so its pullback along the identity map has the one constraint
`x = 0`, by computation, *an equality of lists of constraints*; the two systems' relations then
list one row and two, so they differ; and the compiled family is the same, as lists
(`WellScopedSystem.pullback_identity_compile`). No axiom of choice. -/
theorem fixtureCheckedSystem_holds : fixtureCheckedSystem := by
  refine ⟨fun cs hcs => ?_, rfl, rfl, fun A hA h => ?_⟩
  · have hvalid : c2FibreRecord.validate cs = true := by
      rcases List.mem_cons.mp hcs with rfl | hcs
      · rfl
      rcases List.mem_cons.mp hcs with rfl | hcs
      · rfl
      rcases List.mem_cons.mp hcs with rfl | hcs
      · rfl
      rcases List.mem_cons.mp hcs with rfl | hcs
      · rfl
      rcases List.mem_cons.mp hcs with rfl | hcs
      · rfl
      rw [List.mem_singleton.mp hcs]
      rfl
    obtain ⟨A, hA⟩ := (constraintCompiler_checkedSystem_holds.1 c2FibreRecord cs).1.mpr hvalid
    exact ⟨A, hA, (constraintCompiler_checkedSystem_holds.1 c2FibreRecord cs).2.1 A hA⟩
  · obtain ⟨-, hc⟩ := (constraintCompiler_checkedSystem_holds.1 c2FibreRecord _).2.1 A hA
    have hpulled : (A.pullback A.shape FieldSource.coord h).constraints = [zeroOnly] := by
      show A.constraints.map (LocalConstraint.pull FieldSource.coord) = [zeroOnly]
      rw [hc]
      rfl
    refine ⟨hpulled, fun heq => ?_, A.pullback_identity_compile h⟩
    have hlen : (A.pullback A.shape FieldSource.coord h).constraints.map
        (fun c => c.allowed.length) = A.constraints.map fun c => c.allowed.length :=
      congrArg (fun B : WellScopedSystem => B.constraints.map fun c => c.allowed.length) heq
    rw [hpulled, hc] at hlen
    exact absurd hlen (by decide)

/-! ## Regressions (the review of #530, items 7 and 9)

"Additional nonblocking regressions: duplicate allowed rows, too-short/too-long rows and
out-of-range entries, mixed coordinate/constant composition, pullback with strictly smaller source
range and a nontrivial value permutation" (item 9). Each fixture is stated here, as a `Prop`, and
proved here, and says which equality it proves. -/

/-- **`x = 0`, its row listed twice** (calibration; ledger L.encoding; the review of #530,
item 9, "duplicate allowed rows"). -/
def zeroTwice : LocalConstraint := ⟨[0], [[0], [0]]⟩

/-- **A duplicated allowed row** (calibration; ledger G1.rel, given S0.* and L.encoding; the
review of #530, item 9, "duplicate allowed rows"; item 5, "For the simpler
product-minus-listed-length formula the Nodup/subset hypotheses are essential"): on the one field
`D`, the constraint that lists the row `0` twice
- is its own aliased form: aliasing does not remove a repeated row, *an equality of
  constraints*;
- compiles to the family of the constraint that lists it once, *as lists*;
- holds of *the same records*, and admits *the same values*, the one value `0`;
- and lists its rows with a repetition, so the listed size formula fails: the forbidden
  assignments and the listed rows are `1 + 2`, not the `2` assignments. So
  `constraintCompiler_size_listed` needs its hypothesis that the relation has no repetition. -/
def fixtureDuplicateRows : Prop :=
  zeroTwice.alias = zeroTwice ∧
  c2FibreRecord.compile [zeroTwice] = c2FibreRecord.compile [zeroOnly] ∧
  (∀ a : Nat → Nat, zeroTwice.Holds a ↔ zeroOnly.Holds a) ∧
  (∀ v, GuardAdmitted c2Field (c2FibreRecord.guards [zeroTwice]) v ↔ v = c2Zero) ∧
  ¬ zeroTwice.allowed.Nodup ∧
  (c2FibreRecord.forbidden zeroTwice).length + zeroTwice.allowed.length ≠
    (zeroTwice.scope.map c2FibreRecord.size).foldr (· * ·) 1

/-- **A duplicated allowed row, proved** (calibration; ledger G1.rel, given S0.* and L.encoding):
`fixtureDuplicateRows`. The two equalities are computations; the records are compared row by
row; the admitted values are those of `fixtureCheckedAccepts`, the compiled guards being the
same; and the last two clauses are decided. No axiom of choice. -/
theorem fixtureDuplicateRows_holds : fixtureDuplicateRows := by
  refine ⟨rfl, rfl, fun a => ?_, fixtureCheckedAccepts_holds.2.2.2.2.2.2, by decide, by decide⟩
  show [a 0] ∈ [[0], [0]] ↔ [a 0] ∈ [[0]]
  constructor
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact List.mem_singleton.mpr h
    · exact h
  · intro h
    exact List.mem_cons_of_mem _ h

/-- **`(x, z) = (0, 1)` on two fields** (calibration; ledger L.encoding): the one allowed pair. -/
def pairZeroOne : LocalConstraint := ⟨[0, 1], [[0, 1]]⟩

/-- **The same, with rows of the wrong length** (calibration; ledger L.encoding; the review of
#530, item 9, "too-short/too-long rows"): beside the pair `(0, 1)`, a row with one value, a row
with three and the empty row. -/
def pairZeroOneRagged : LocalConstraint := ⟨[0, 1], [[0], [0, 1], [0, 1, 1], []]⟩

/-- **Rows too short and too long** (calibration; ledger G1.rel, given S0.* and L.encoding; the
review of #530, item 9, "too-short/too-long rows"; item 2, "simultaneously rejects wrong tuple
lengths"): on the two fields `D × D`, the constraint with three rows of the wrong length beside
the pair `(0, 1)`
- has the aliased form of the constraint with the one pair, which is its own: aliasing drops the
  rows of the wrong length, *an equality of constraints*;
- compiles to the same family, *as lists*: the two reserve cylinders and the three forbidden
  pairs;
- holds of *the same records*;
- is pulled back along the identity map of records to the constraint with the one pair, *an
  equality of constraints*, and so not to itself: `pull` along the identity does change a
  constraint with a row of the wrong length (`constraintCompiler_recordMaps_identity`). The
  smallest case is the row `(0, 0)` on one slot. -/
def fixtureRowLengths : Prop :=
  pairZeroOneRagged.alias = pairZeroOne ∧
  pairZeroOne.alias = pairZeroOne ∧
  c2PairRecord.compile [pairZeroOneRagged] = c2PairRecord.compile [pairZeroOne] ∧
  c2PairRecord.compile [pairZeroOne] =
    [.prod (.fixed c2Field c2Reserve) (.wild c2Field),
      .prod (.wild c2Field) (.fixed c2Field c2Reserve),
      .prod (.fixed c2Field c2Zero) (.fixed c2Field c2Zero),
      .prod (.fixed c2Field c2One) (.fixed c2Field c2Zero),
      .prod (.fixed c2Field c2One) (.fixed c2Field c2One)] ∧
  (∀ a : Nat → Nat, pairZeroOneRagged.Holds a ↔ pairZeroOne.Holds a) ∧
  pairZeroOneRagged.pull FieldSource.coord = pairZeroOne ∧
  pairZeroOneRagged.pull FieldSource.coord ≠ pairZeroOneRagged ∧
  (⟨[0], [[0, 0]]⟩ : LocalConstraint).pull FieldSource.coord = ⟨[0], []⟩

/-- **Rows too short and too long, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding): `fixtureRowLengths`. The equalities are computations; the records are those of the
aliased forms (`LocalConstraint.alias_holds_iff`), which are equal; and the pulled-back constraint
has one row where the constraint has four. No axiom of choice. -/
theorem fixtureRowLengths_holds : fixtureRowLengths :=
  ⟨rfl, rfl, rfl, rfl,
    fun a => (pairZeroOneRagged.alias_holds_iff a).symm.trans (pairZeroOne.alias_holds_iff a),
    rfl,
    fun h => absurd (congrArg (fun c : LocalConstraint => c.allowed.length) h) (by decide),
    rfl⟩

/-- **`x = 0`, with two entries that are no allowed value** (calibration; ledger L.encoding; the
review of #530, item 9, "out-of-range entries"): beside `0`, the index `2`, which is the reserved
leaf of a field with two allowed values, and `7`, beyond it. -/
def zeroOrBeyond : LocalConstraint := ⟨[0], [[0], [2], [7]]⟩

/-- **Out-of-range entries** (calibration; ledger G1.rel, given S0.* and L.encoding; the review of
#530, item 9, "out-of-range entries"; item 5, "the Nodup/subset hypotheses are essential"): on the
one field `D`, the constraint that lists `0`, `2` and `7`
- is its own aliased form: aliasing does not read the fields' sizes, *an equality of
  constraints*;
- compiles to the family of the constraint that lists `0` alone, *as lists*;
- holds of *the same records with an allowed value*, though not of the same records: it holds of
  the record `2`, whose value is the reserved leaf;
- admits *the same values*, the one value `0`;
- and lists rows that are no assignment of allowed values, without repetition, so the listed size
  formula fails: `1 + 3`, not `2`. So `constraintCompiler_size_listed` needs its hypothesis that
  the relation lies within the assignments. -/
def fixtureOutOfRange : Prop :=
  zeroOrBeyond.alias = zeroOrBeyond ∧
  c2FibreRecord.compile [zeroOrBeyond] = c2FibreRecord.compile [zeroOnly] ∧
  (∀ a : Nat → Nat, a 0 < 2 → (zeroOrBeyond.Holds a ↔ zeroOnly.Holds a)) ∧
  zeroOrBeyond.Holds (fun _ => 2) ∧ ¬ zeroOnly.Holds (fun _ => 2) ∧
  (∀ v, GuardAdmitted c2Field (c2FibreRecord.guards [zeroOrBeyond]) v ↔ v = c2Zero) ∧
  zeroOrBeyond.allowed.Nodup ∧
  ¬ (∀ t ∈ zeroOrBeyond.allowed, t ∈ c2FibreRecord.assignments zeroOrBeyond.scope) ∧
  (c2FibreRecord.forbidden zeroOrBeyond).length + zeroOrBeyond.allowed.length ≠
    (zeroOrBeyond.scope.map c2FibreRecord.size).foldr (· * ·) 1

/-- **Out-of-range entries, proved** (calibration; ledger G1.rel, given S0.* and L.encoding):
`fixtureOutOfRange`. The two equalities are computations; the records are compared row by row;
the admitted values are those of `fixtureCheckedAccepts`, the compiled guards being the same; and
the other clauses are decided. No axiom of choice. -/
theorem fixtureOutOfRange_holds : fixtureOutOfRange := by
  refine ⟨rfl, rfl, fun a ha => ?_, (by decide : [2] ∈ [[0], [2], [7]]),
    (by decide : [2] ∉ [[0]]), fixtureCheckedAccepts_holds.2.2.2.2.2.2, by decide,
    fun h => absurd (h [2] (by decide)) (by decide), by decide⟩
  show [a 0] ∈ [[0], [2], [7]] ↔ [a 0] ∈ [[0]]
  constructor
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact List.mem_singleton.mpr h
    rcases List.mem_cons.mp h with h | h
    · exact absurd ((List.cons.inj h).1 ▸ ha) (by decide)
    · exact absurd ((List.cons.inj (List.mem_singleton.mp h)).1 ▸ ha) (by decide)
  · intro h
    exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))

/-- **`(x, z) = (w, 0)`** (calibration; ledger L.encoding; the review of #530, item 9, "mixed
coordinate/constant composition"): the map of records from `(w)` to `(x, z)` whose `x` reads `w`
and whose `z` is the constant `0`. -/
def pairWithZero : Nat → FieldSource := fun j => if j = 0 then .coord 0 else .const 0

/-- **`a = z`** (calibration; ledger L.encoding): on the coordinates `a` and `z` of the C2 shape,
the two equal pairs. -/
def aEqualsZ : LocalConstraint := ⟨[1, 2], [[0, 0], [1, 1]]⟩

/-- **A composition of maps that mixes coordinates and constants** (calibration; ledger G1.rel,
given S0.* and L.encoding; the review of #530, item 9, "mixed coordinate/constant composition";
#58 record 7342327667, H8-15c, l. 31, "strict composition of restrictions on record values"): the
map `(e, a, z) = (1, x, z)` from `(x, z)`, which is `fixSource 0 1`, composed with
`(x, z) = (w, 0)` from `(w)`.
- Both are maps of records, and so is their composite, from `(w)` to `(e, a, z)`
  (`RecordShape.ReadsFrom.comp`).
- The composite is `(e, a, z) = (1, w, 0)`: a constant kept, a coordinate read through a
  coordinate, and a coordinate read through a constant.
- Along the first map `e·a = 0` is pulled back to `x = 0`, and `a = z` to `x = z`.
- Each of the two constraints, pulled back along the first map and then the second, is the
  constraint pulled back along the composite, `w = 0`: *equalities of constraints*.
- The pulled-back system compiles to `[(j), (1), (1)]`, *as lists*: one cylinder for each
  constraint, the same one, nothing being deduplicated.
- *The same admitted values*: the value of `(w)` is admitted by the pulled-back system iff `w` is
  an allowed value and the value of `(1, w, 0)` is admitted by the system, which is `w = 0`. -/
def fixtureMixedComposition : Prop :=
  c2Record.ReadsFrom c2PairRecord (fixSource 0 1) ∧
  c2PairRecord.ReadsFrom c2FibreRecord pairWithZero ∧
  c2Record.ReadsFrom c2FibreRecord (composeSources (fixSource 0 1) pairWithZero) ∧
  composeSources (fixSource 0 1) pairWithZero 0 = .const 1 ∧
  composeSources (fixSource 0 1) pairWithZero 1 = .coord 0 ∧
  composeSources (fixSource 0 1) pairWithZero 2 = .const 0 ∧
  c2Constraint.pull (fixSource 0 1) = ⟨[0], [[0]]⟩ ∧
  aEqualsZ.pull (fixSource 0 1) = ⟨[0, 1], [[0, 0], [1, 1]]⟩ ∧
  (∀ c ∈ [c2Constraint, aEqualsZ],
    (c.pull (fixSource 0 1)).pull pairWithZero =
        c.pull (composeSources (fixSource 0 1) pairWithZero) ∧
      c.pull (composeSources (fixSource 0 1) pairWithZero) = ⟨[0], [[0]]⟩) ∧
  c2FibreRecord.compile ([c2Constraint, aEqualsZ].map
      (LocalConstraint.pull (composeSources (fixSource 0 1) pairWithZero))) =
    [c2FibreReserve, .fixed c2Field c2One, .fixed c2Field c2One] ∧
  ∀ w : Nat,
    (GuardAdmitted c2Field (c2FibreRecord.guards ([c2Constraint, aEqualsZ].map
        (LocalConstraint.pull (composeSources (fixSource 0 1) pairWithZero))))
        (c2FibreRecord.value fun _ => w) ↔
      w < 2 ∧ GuardAdmitted c2Ambient (c2Record.guards [c2Constraint, aEqualsZ])
        (c2Record.value fun i => [1, w, 0].getD i 0)) ∧
    (GuardAdmitted c2Ambient (c2Record.guards [c2Constraint, aEqualsZ])
        (c2Record.value fun i => [1, w, 0].getD i 0) ↔ w = 0)

/-- **A composition of maps that mixes coordinates and constants, proved** (calibration; ledger
G1.rel, given S0.* and L.encoding): `fixtureMixedComposition`. The first map is a map of records
by `RecordShape.readsFrom_fixSource`, the second by cases, and the composite by
`RecordShape.ReadsFrom.comp`. What the composite reads, the pulled-back constraints and the
compiled family are computations. The admitted values are `constraintCompiler_substitution` along
the composite, the record `(w)` read through it being `(1, w, 0)` by computation; and exact
admission on the C2 shape, where `(1, w)` is one of the three listed pairs iff `w = 0`. The
well-scopedness is read off the validation. No axiom of choice. -/
theorem fixtureMixedComposition_holds : fixtureMixedComposition := by
  have hρ : c2Record.ReadsFrom c2PairRecord (fixSource 0 1) :=
    RecordShape.readsFrom_fixSource (by decide) (by decide) rfl
  have hρ' : c2PairRecord.ReadsFrom c2FibreRecord pairWithZero := fun j hj => by
    have hj' : j < 2 := hj
    match j, hj' with
    | 0, _ =>
        show 0 < c2FibreRecord.arity ∧ c2FibreRecord.size 0 ≤ c2PairRecord.size 0
        exact ⟨by decide, Nat.le_refl _⟩
    | 1, _ =>
        show 0 < c2PairRecord.size 1
        decide
  have hcomp := hρ.comp hρ'
  have hds : ∀ d ∈ [c2Constraint, aEqualsZ], d.WellScoped c2Record :=
    (constraintCompiler_validate_iff_holds c2Record [c2Constraint, aEqualsZ]).mp rfl
  have hsub := (constraintCompiler_substitution_holds c2FibreRecord c2Record _
    [c2Constraint, aEqualsZ] hcomp hds).2
  have hT := constraintCompiler_admitted_iff_holds c2Record [c2Constraint, aEqualsZ] hds
  refine ⟨hρ, hρ', hcomp, rfl, rfl, rfl, rfl, rfl, fun c hc => ?_, rfl, fun w => ⟨?_, ?_⟩⟩
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨rfl, rfl⟩
    · rw [List.mem_singleton.mp hc]
      exact ⟨rfl, rfl⟩
  · refine (hsub fun _ => w).trans (and_congr ⟨fun h => h 0 (by decide), fun h j hj => ?_⟩ Iff.rfl)
    rw [Nat.lt_one_iff.mp hj]
    exact h
  · refine ((hT.1 _).trans (hT.2 _)).trans ⟨?_, ?_⟩
    · rintro ⟨-, hholds⟩
      have h : [1, w] ∈ [[0, 0], [0, 1], [1, 0]] := hholds c2Constraint List.mem_cons_self
      rcases List.mem_cons.mp h with h | h
      · exact absurd (List.cons.inj h).1 (by decide)
      rcases List.mem_cons.mp h with h | h
      · exact absurd (List.cons.inj h).1 (by decide)
      · exact (List.cons.inj (List.cons.inj (List.mem_singleton.mp h)).2).1
    · rintro rfl
      refine ⟨fun j hj => ?_, fun c hc => ?_⟩
      · have hj' : j < 3 := hj
        match j, hj' with
        | 0, _ => exact (by decide : 1 < 2)
        | 1, _ => exact (by decide : 0 < 2)
        | 2, _ => exact (by decide : 0 < 2)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact (by decide : [1, 0] ∈ [[0, 0], [0, 1], [1, 0]])
        · rw [List.mem_singleton.mp hc]
          exact (by decide : [0, 0] ∈ [[0, 0], [1, 1]])

/-- **One field with three allowed values** (calibration; ledger S0.sorts; the review of #530,
item 9, "pullback with strictly smaller source range"): the comb `1 + (1 + (1 + 1))`, whose
leaves are `0`, `1`, `2` and the reserved one. -/
def threeValueRecord : RecordShape := .fields (.comb 3)

/-- **`x ≠ 0` on a field with three allowed values** (calibration; ledger L.encoding): the rows
`1` and `2`. -/
def notZero : LocalConstraint := ⟨[0], [[1], [2]]⟩

/-- **A pullback whose source has a strictly smaller range than its target's field** (calibration;
ledger G1.rel, given S0.* and L.encoding; the review of #530, item 9, "pullback with strictly
smaller source range"; item 6, "ReadsFrom supplies precisely the index/range compatibility
required for allowed records in the preimage theorem"): from the field `D`, with two allowed
values, to the field with three, along the identity map of the coordinates.
- It is a map of records, the source's field having strictly fewer allowed values; the identity
  is no map of records the other way.
- The constraint `x ≠ 0` is pulled back to itself, *an equality of constraints*: its rows have
  the scope's length.
- On the target it compiles to `[(reserved), (0)]`, and on the source to `[(j), (0)]`, *as
  lists*: the row `2` forbids nothing on the source, where `2` is no allowed value.
- The target admits the records `1` and `2`, and the source the record `1` alone: *the admitted
  values* of the source are the preimage, among the records with an allowed value. The record `2`
  is admitted on the target; on the source its value is the reserved leaf. -/
def fixtureSmallerRange : Prop :=
  threeValueRecord.ReadsFrom c2FibreRecord FieldSource.coord ∧
  c2FibreRecord.size 0 < threeValueRecord.size 0 ∧
  ¬ c2FibreRecord.ReadsFrom threeValueRecord FieldSource.coord ∧
  notZero.pull FieldSource.coord = notZero ∧
  threeValueRecord.compile [notZero] =
    [.fixed (combSort 3) (combReserved 3), .fixed (combSort 3) (combLeaf 3 0)] ∧
  c2FibreRecord.compile [notZero.pull FieldSource.coord] =
    [c2FibreReserve, .fixed c2Field c2Zero] ∧
  (∀ w : Nat, GuardAdmitted (combSort 3) (threeValueRecord.guards [notZero])
    (threeValueRecord.value fun _ => w) ↔ w = 1 ∨ w = 2) ∧
  ∀ w : Nat, GuardAdmitted c2Field (c2FibreRecord.guards [notZero.pull FieldSource.coord])
    (c2FibreRecord.value fun _ => w) ↔ w = 1

/-- **A pullback whose source has a strictly smaller range, proved** (calibration; ledger G1.rel,
given S0.* and L.encoding): `fixtureSmallerRange`. The sizes and the equalities are computations.
The admitted values are exact admission at each shape (`constraintCompiler_admitted_iff`), the
well-scopedness being read off the validation: a record `(w)` is admitted iff `w` is an allowed
value of the shape and `w` is listed. No axiom of choice. -/
theorem fixtureSmallerRange_holds : fixtureSmallerRange := by
  have hT := constraintCompiler_admitted_iff_holds threeValueRecord [notZero]
    ((constraintCompiler_validate_iff_holds threeValueRecord [notZero]).mp rfl)
  have hS := constraintCompiler_admitted_iff_holds c2FibreRecord [notZero.pull FieldSource.coord]
    ((constraintCompiler_validate_iff_holds c2FibreRecord _).mp rfl)
  refine ⟨fun j hj => ?_, by decide, fun h => absurd (h 0 (by decide)).2 (by decide), rfl, rfl,
    rfl, fun w => ?_, fun w => ?_⟩
  · rw [Nat.lt_one_iff.mp hj]
    show 0 < c2FibreRecord.arity ∧ c2FibreRecord.size 0 ≤ threeValueRecord.size 0
    exact ⟨by decide, by decide⟩
  · refine ((hT.1 _).trans (hT.2 _)).trans ⟨?_, ?_⟩
    · rintro ⟨-, hholds⟩
      have h : [w] ∈ [[1], [2]] := hholds notZero (List.mem_singleton.mpr rfl)
      rcases List.mem_cons.mp h with h | h
      · exact .inl (List.cons.inj h).1
      · exact .inr (List.cons.inj (List.mem_singleton.mp h)).1
    · intro hw
      refine ⟨fun j hj => ?_, fun c hc => ?_⟩
      · rw [Nat.lt_one_iff.mp hj]
        rcases hw with rfl | rfl
        · exact (by decide : 1 < 3)
        · exact (by decide : 2 < 3)
      · rw [List.mem_singleton.mp hc]
        rcases hw with rfl | rfl
        · exact (by decide : [1] ∈ [[1], [2]])
        · exact (by decide : [2] ∈ [[1], [2]])
  · refine ((hS.1 _).trans (hS.2 _)).trans ⟨?_, ?_⟩
    · rintro ⟨hallowed, hholds⟩
      have hw : w < 2 := hallowed 0 (by decide)
      have h : [w] ∈ [[1], [2]] := hholds _ (List.mem_singleton.mpr rfl)
      rcases List.mem_cons.mp h with h | h
      · exact (List.cons.inj h).1
      · exact absurd ((List.cons.inj (List.mem_singleton.mp h)).1 ▸ hw) (by decide)
    · rintro rfl
      refine ⟨fun j hj => ?_, fun c hc => ?_⟩
      · rw [Nat.lt_one_iff.mp hj]
        exact (by decide : 1 < 2)
      · rw [List.mem_singleton.mp hc]
        exact (by decide : [1] ∈ [[1], [2]])

/-- **The swap of `0` and `1`** (calibration; ledger L.encoding; the review of #530, item 9, "a
nontrivial value permutation"): the permutation of a field's two allowed values that is not the
identity, extended by the identity beyond them. -/
def swapBits : Nat → Nat := fun x => if x = 0 then 1 else if x = 1 then 0 else x

/-- **The swap is its own inverse** (calibration; ledger L.encoding). -/
theorem swapBits_swapBits (x : Nat) : swapBits (swapBits x) = x := by
  show (if (if x = 0 then 1 else if x = 1 then 0 else x) = 0 then 1
    else if (if x = 0 then 1 else if x = 1 then 0 else x) = 1 then 0
    else if x = 0 then 1 else if x = 1 then 0 else x) = x
  by_cases h0 : x = 0
  · rw [h0]
    rfl
  · by_cases h1 : x = 1
    · rw [h1]
      rfl
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1]

/-- **A value permutation that is not the identity, with its bijection on classes** (calibration;
ledger G1.rel, given S0.* and L.encoding; the review of #530, item 9, "a nontrivial value
permutation"; item 7, "A finite allowed-range permutation gives a bijection on admitted classes"):
the swap of the two allowed values of `e`, in the C2 system `e·a = 0`.
- The swap is injective, keeps the allowed values and reaches both, and it is not the identity.
- The permuted constraint lists `(1, 0)`, `(1, 1)` and `(0, 0)`, *an equality of constraints*:
  it is `(1 − e)·a = 0`.
- Its compiled family is the three reserve cylinders and `(0, 1, x)`, *as lists*, where the C2
  family has `(1, 1, x)`.
- *The same admitted values, along the swap*: the value of `(swap e, a, z)` is admitted by the
  permuted family iff the value of `(e, a, z)` is admitted by the C2 family.
- *A bijection on `≃_c`-classes*: at any two sites, the classes of the members of the two guarded
  behaviours correspond one to one, by the swap at the coordinate `e`
  (`RecordShape.ClassesCorrespond`).

The two families are different lists, and no raw member of one behaviour is compared with one of
the other. -/
def fixturePermuteValues : Prop :=
  (∀ x y, swapBits x = swapBits y → x = y) ∧
  (∀ x, swapBits x < 2 ↔ x < 2) ∧
  (∀ y, y < 2 → ∃ x, swapBits x = y) ∧
  swapBits 0 = 1 ∧ swapBits 1 = 0 ∧
  c2Constraint.permuteValues 0 swapBits = ⟨[0, 1], [[1, 0], [1, 1], [0, 0]]⟩ ∧
  c2Record.compile [c2Constraint.permuteValues 0 swapBits] =
    [c2ReserveFirst, c2ReserveSecond, c2ReserveThird,
      .prod (.fixed c2Field c2Zero) (.prod (.fixed c2Field c2One) (.wild c2Field))] ∧
  (∀ e a z : Nat,
    (GuardAdmitted c2Ambient (c2Record.guards [c2Constraint.permuteValues 0 swapBits])
        (c2Record.value fun i => [swapBits e, a, z].getD i 0) ↔
      GuardAdmitted c2Ambient c2Guards (c2Record.value fun i => [e, a, z].getD i 0))) ∧
  ∀ o o' : StableSite,
    c2Record.ClassesCorrespond [c2Constraint] [c2Constraint.permuteValues 0 swapBits]
      (fun a j => if j = 0 then swapBits (a j) else a j) o o'

/-- **A value permutation that is not the identity, with its bijection on classes, proved**
(calibration; ledger G1.rel, given S0.* and L.encoding): `fixturePermuteValues`. The swap is its
own inverse (`swapBits_swapBits`), hence injective and onto, and it keeps the allowed values by
cases. The permuted constraint and its compiled family are computations. The admitted values are
`constraintCompiler_permuteValues` at the record `(e, a, z)`, and the classes
`constraintCompiler_permuteValues_classes`. It uses `Classical.choice`, through the latter. -/
theorem fixturePermuteValues_holds : fixturePermuteValues := by
  have hinj : ∀ x y, swapBits x = swapBits y → x = y := fun x y h => by
    rw [← swapBits_swapBits x, h, swapBits_swapBits]
  have hrange : ∀ x, swapBits x < 2 ↔ x < 2 := fun x => by
    show (if x = 0 then 1 else if x = 1 then 0 else x) < 2 ↔ x < 2
    by_cases h0 : x = 0
    · rw [h0]
      decide
    · by_cases h1 : x = 1
      · rw [h1]
        decide
      · rw [ite_eq_right h0, ite_eq_right h1]
  have hsurj : ∀ y, y < 2 → ∃ x, swapBits x = y := fun y _ => ⟨swapBits y, swapBits_swapBits y⟩
  refine ⟨hinj, hrange, hsurj, rfl, rfl, rfl, rfl, fun e a z => ?_, fun o o' => ?_⟩
  · exact constraintCompiler_permuteValues_holds c2Record [c2Constraint] 0 swapBits hinj hrange
      wellScoped_c2Constraint fun i => [e, a, z].getD i 0
  · exact constraintCompiler_permuteValues_classes c2Record [c2Constraint] 0 swapBits hinj hrange
      wellScoped_c2Constraint o o'

/-! ## A regression for the order of the diagnostics (the review of #535, item 1)

"Add a multi-constraint regression with a valid prefix, several bad coordinates and another
invalid constraint afterwards to exercise diagnostic order." Stated here, as a `Prop`, and proved
here, as the regressions above are. -/

/-- **A constraint that reads three coordinates outside two fields** (calibration; ledger
L.encoding; the review of #535, item 1, "several bad coordinates"): its scope reads the coordinates
`5`, `3` and `7`, which a shape with two fields lacks, among `0` and `1`, which it has. Its
relation lists one row; the scope alone makes it ill-scoped. -/
def threeMissing : LocalConstraint := ⟨[0, 5, 1, 3, 7], [[0, 0, 1, 0, 0]]⟩

/-- **A constraint that reads one coordinate outside two fields** (calibration; ledger L.encoding;
the review of #535, item 1, "another invalid constraint afterwards"): the coordinate `9`. -/
def oneMissing : LocalConstraint := ⟨[9], [[0]]⟩

/-- **Four constraints on two fields, the last two ill-scoped** (calibration; ledger L.encoding;
the review of #535, item 1: "a valid prefix, several bad coordinates and another invalid
constraint afterwards"): `x = 0` and `(x, z) = (0, 1)`, which read coordinates of `D × D`; then
`threeMissing`; then `oneMissing`. -/
def diagnosticOrder : List LocalConstraint := [zeroOnly, pairZeroOne, threeMissing, oneMissing]

/-- **The order of the diagnostics** (calibration; ledger G1.rel, given S0.* and L.encoding; the
review of #535, review 6166690965, item 1: "Add a multi-constraint regression with a valid prefix,
several bad coordinates and another invalid constraint afterwards to exercise diagnostic order"):
on the two fields `D × D`, for the four constraints of `diagnosticOrder`,
- the first two pass the validation, and the four do not;
- the checked compiler returns the error that names the place `2`, the first constraint with a
  coordinate that the shape lacks, and the coordinate `5`;
- that constraint reads three such coordinates, `5`, `3` and `7`;
- the constraint at the place `3` is ill-scoped too, and is not the one reported;
- and with the last two constraints exchanged the error names the place `2` again, now with the
  coordinate `9`: the constraint reported is the first ill-scoped one in the order of the list.

*What is promised* is `constraintCompiler_checked_failure`: the error names the first constraint
with a missing coordinate, by its place, and a coordinate of that constraint's scope that the shape
lacks. *Which of that constraint's missing coordinates is reported is not promised*: here it is
`5`, the first in the order of the scope, where `3` and `7` would meet the statement as well (the
review of #535, item 1: "no need to prove the coordinate is the first in its scope unless that
becomes a promised diagnostic API"). The equalities are of errors, under `Except.error`, and of
`Bool`s. -/
def fixtureDiagnosticOrder : Prop :=
  c2PairRecord.validate [zeroOnly, pairZeroOne] = true ∧
  c2PairRecord.validate diagnosticOrder = false ∧
  c2PairRecord.compileChecked diagnosticOrder = .error ⟨2, 5⟩ ∧
  (∀ i ∈ [5, 3, 7], i ∈ threeMissing.scope ∧ c2PairRecord.arity ≤ i) ∧
  ¬ oneMissing.WellScoped c2PairRecord ∧
  c2PairRecord.compileChecked [zeroOnly, pairZeroOne, oneMissing, threeMissing] = .error ⟨2, 9⟩

/-- **The order of the diagnostics, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding): `fixtureDiagnosticOrder`. The two validations and the two errors are computations;
the three coordinates are in the scope and at or beyond the shape's two coordinates, by decision;
and the coordinate `9` is not below `2`. No axiom of choice. -/
theorem fixtureDiagnosticOrder_holds : fixtureDiagnosticOrder :=
  ⟨rfl, rfl, rfl, by decide, fun h => absurd (h 9 (List.mem_singleton.mpr rfl)) (by decide), rfl⟩

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
