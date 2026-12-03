import Experiments.CaseTyped.SelectorProofs
import Experiments.CaseTyped.CentralRestriction
import Experiments.CaseTyped.CentralLawCalibration

/-!
# R_c⁺: selectors with variable endpoints, and restriction along a map of bases, calibrated (H8-15c)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the four fixtures that the specification
`CaseTyped.Selectors` states, each by its `_holds` theorem: (S6) H8-15b's lookup
`q = b_u(h : a → d)` at #540's `CentralLaws.fixtureOne` (#58 record 7342327667, l. 36), with its
counts of cylinders and of admitted values, and the regressions on three fields. It also proves
the two fixtures that `CaseTyped.CentralRestriction` states: (R5) fixture 1 restricted to its
unit 1-cell, and (R3) fixture 2 restricted to its identity 2-cell, where the converse of
restriction fails. No module imports it but two calibrations:
`CaseTyped.CentralStrictMapCalibration`, which reads its regression, and
`CaseTyped.CentralFixtureCalibration`, which reads its fixtures and the parametrisation theorem;
and no Gate 0 definition, base target, existing statement or checker changes.

**The numbers, and their standing.** Every number below is now [Lean]: a theorem of this module
proves it. [computed] is the blind reproduction's `reproduce.out` (ll. 18–20), on its form of
fixture 1 with ten coordinates; it was not run here. H8-15d's own numbers stay withdrawn
(7343109274).
- *The lookup* (`fixtureEndpoints_holds`): 8 rows, one for each selector triple, none ill-typed;
  24 forbidden assignments, 2, 2, 2, 2, 2, 6, 6 and 2 by row, as [computed] ("forbidden cylinders
  24"); 18 fields, of which the 4 new ones have a reserve cylinder each, as [computed] ("reserve
  guards 4 (u, a, d, q)"); so the lookup's constraints alone compile to 18 + 24 = 42 cylinders, a
  new number.
- *The admitted values* (`fixtureEndpointsAdmitted_holds`): 648 = 81 × 8, as [computed]
  ("admitted 648").
- *The candidates* (`fixtureEndpointsCandidates_holds`): 1,944 = 81 × 8 × 3, as [computed]
  ("candidates (admitted records × selectors × q): 1,944"). Here they are the admitted values of
  fixture 1's 196 constraints alone on the shape with 18 fields.
- *The restriction to the unit 1-cell* (`CentralRestriction.fixtureUnitCell_holds`): `Δ` has 6
  coordinates, the brief's hand count, where the reproduction's form has 4 [computed]; 9 values
  are admitted, as [computed] ("valid Δ-records 9"); and each record of `Δ` that satisfies the
  laws has exactly the 3 × 3 = 9 lifts among the records of `Γ` that do, as [computed] ("lifts
  per hit record [9]").
- *Not the converse* (`CentralRestriction.fixtureNotConverse_holds`): a fixture of this branch,
  with no reference; `Δ` has 4 coordinates. By hand, not stated: 9 records satisfy its laws, 3
  of them restrictions.

**What it proves.**
- *The lookup at fixture 1* (`fixtureEndpoints_holds`): the shape, the lookup as a list of rows,
  that each literal zero is that of a typed, normalised unknown, its validity and its counts are
  computed by the kernel; that it means `q = b_u(h)` is by the eight cases of the selector triple
  (`endpoint_case`), each through (S3)'s function form and the place of `b_u(h)` among fixture
  1's coordinates.
- *The admitted values* (`fixtureEndpointsAdmitted_holds`): (S5)'s count
  (`Lookup.admitted_values`) at the 81 records of #540's solved form
  (`CentralLaws.fixtureOneRecord`), which satisfy fixture 1's constraints on the extended shape
  (`fixtureOne_satisfies`), differ pairwise at a free coordinate (`fixtureOne_records_pairwise`)
  and hold every satisfying record up to the lookup's fields (`fixtureOne_records_cover`). No
  candidate is enumerated. That the output is determined is (S3)'s last clause.
- *The candidates* (`fixtureEndpointsCandidates_holds`): the admitted values of a well-scoped
  system by a parametrisation (`admitted_values_of_parametrisation`), at the records of the four
  free coordinates of fixture 1 and of the four new fields (`candidateRecord`).
- *The regressions* (`fixtureRegressions_holds`): each clause is computed by the kernel.
- *Fixture 1 restricted to its unit 1-cell* (`CentralRestriction.fixtureUnitCell_holds`): the
  tables, the coordinates, the equations of the inclusion, family by family
  (`CentralRestriction.fixtureOneUnit_respects`), and the places that the reindexing reads are
  computed by the kernel. `Δ`'s laws are solved as #540's fixtures are, by certificates in both
  directions (`CentralRestriction.fixtureOneUnit_laws_iff`,
  `CentralRestriction.fixtureOneUnit_records_iff`), which gives the 9 admitted values
  (`CentralRestriction.fixtureOneUnit_admitted_values`, by #540's `Tables.admitted_values`). A
  lift of a record of `Δ` is #540's record of fixture 1's solved form at the record's two free
  coordinates and any two values of `b_s(ab)` and `t_(s,s)(a)`; and a lift is determined by its
  restriction and those two values, by #540's `fixtureOne_record_cover`.
- *Not the converse* (`CentralRestriction.fixtureNotConverse_holds`): the record `(1, 1, 1, 0)`
  satisfies the laws of fixture 2 restricted to its identity 2-cell, its 45 forms being zero at
  it by the kernel; a record of fixture 2 that satisfies the laws has `c(1, 1) = c(2, 2)`, by
  #540's `fixtureTwo_records_iff`, and the restriction reads those two coordinates.
- *A regression of this module's own* (`CentralRestriction.fixtureUnvalidated_holds`), stated
  here: at tables that are not validated, where a composite has the wrong target, a map that is
  strict at every well-typed argument (`CentralRestriction.TableMap.CommutesOnTyped`) sends a
  record that satisfies the target's laws to one that does not satisfy the source's cocycle law.

**Finding.** *The hand form of (R1), with a map's equations taken at every well-typed argument,
is false for tables that are not validated* [Lean, `fixtureUnvalidated_holds`]: a law of the
source may read an ill-typed unknown, which #540's device reads as the literal zero, while its
image is a coordinate of the target. The specification's form holds: the equations are taken at
the arguments that the laws read, and an unknown read as the literal zero must go to one read as
the literal zero. For validated tables the two forms should agree [hand; not proved].

**Source contract.** As in `CaseTyped.Selectors` and `CaseTyped.CentralRestriction`: H8-15 (#58
record 7342327667), §c, ll. 29 and 31, and §d, l. 36, for the fixtures' descriptions; the review
of #540 (review 6170157907), items 3, 7 and 8 (b); the correction (7343109274): "none of the
following is evidence"; the blind reproduction (7343331874; `evidence/h8-15` on
`research/h8-evidence`), its `reproduce.py`, ll. 345–403, and `reproduce.out`, ll. 18–23, for
the reference numbers. And
#540's calibration, used as stated: `CentralLaws.fixtureOneCounts_holds`,
`CentralLaws.fixtureOne_record_laws`, `CentralLaws.fixtureOne_record_cover` and
`CentralLaws.fixtureOneRecord`.

**What is not claimed.**
- That fixture 1 is a strict 2-groupoid with a strict action: its tables are #540's, supplied and
  not validated. What is checked here is that no row of this lookup reads an absent or ill-typed
  unknown, for these tables.
- That either restricted table is a strict 2-groupoid with a strict action, or the inclusion a
  strict 2-functor: what is checked is the equations of `CaseTyped.CentralRestriction`, at these
  tables.
- Anything beyond the six fixtures and the regression; a comparison with the reproduction's
  form with ten
  coordinates, whose 24 cylinders are distinct cylinders and whose candidates are enumerated.
- That a map which is strict at every well-typed argument respects the families when the tables
  are validated: it is stated nowhere, the validated table interface being a later task.
- Minimality or deduplication: the 24 are forbidden assignments.
- That a stellar variable indexes a field, or anything about dependent or higher types.

**Choices made here.**
- *The kernel computes*, by `decide +kernel`: every count and every equality of lists is a
  computation on closed terms, checked by the kernel, with no `native_decide` and no axiom beyond
  `propext` and `Quot.sound`.
- *No value is enumerated to count the admitted ones*: the 648 are (S5)'s pairs of the 81 records
  and the 8 rows, and the 1,944 the choices of eight coordinates.
- *`admitted_values_of_parametrisation` is stated here*, for any well-scoped system: it is
  `CentralLaws.Tables.admitted_values` without the tables, which the review of #540 (item 7)
  asks to move to the checked layer. It is a candidate to merge with that move.
- *This module imports #540's calibration*, for the 81 records of fixture 1's solved form.
- *The restriction's fixtures are proved here*, the brief naming one calibration module; they
  need #540's calibration as the selectors' do. A calibration of their own is a move to
  consider.
- *The equations of a map of tables are decided family by family*: the seven at once are beyond
  the instance search's size.

**Choice.** No declaration of this module uses `Classical.choice`: the fixtures state admission
and counts, and the classes of members are (S4)'s, in `CaseTyped.SelectorProofs`.

**Ledger** (plan §4). Scope: base. Calibration: the six fixtures' proofs (G1.rel, given S0.* and
L.encoding), each with its statement's row, which is now proved; their lemmas (G1.rel,
L.encoding; proved); their data (L.encoding); and the regression on tables that are not
validated, stated and proved here (G1.rel, given S0.* and L.encoding; proved), with its data.
Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.SelectorProofs`, for (S3) and (S5); `CaseTyped.CentralRestriction`, for
the restriction's two fixtures, whose proofs read the reindexing by the kernel and use nothing
of `CaseTyped.CentralRestrictionProofs`; `CaseTyped.CentralLawCalibration`, for the two
fixtures' solved forms and fixture 1's 81 records. No module imports this one but the calibrations
`CaseTyped.CentralStrictMapCalibration` and `CaseTyped.CentralFixtureCalibration`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace Selectors

open CentralLaws

/-! ## 1. The regressions on three fields -/

/-- **Regressions: an ill-typed selector, aliasing, rows out of range and an ill-scoped lookup,
proved** (calibration; ledger G1.rel, given S0.* and L.encoding; the review of #530, item 10; the
review of #535, item 9): `fixtureRegressions`, each clause computed by the kernel; the last, the
checked compiler's error, by definition. No axiom of choice. -/
theorem fixtureRegressions_holds : fixtureRegressions := by
  unfold fixtureRegressions
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-! ## 2. The lookup `q = b_u(h : a → d)` at fixture 1 (S6) -/

/-- **Fixture 1's lookup, as a list of rows** (calibration; ledger L.encoding; H8-15d, l. 36):
computed by the kernel. -/
theorem fixtureOneLookup_eq : fixtureOneLookup = ⟨[14, 15, 16], 17,
    [⟨[0, 0, 0], .const 0⟩, ⟨[0, 0, 1], .const 0⟩, ⟨[0, 1, 0], .const 0⟩, ⟨[0, 1, 1], .const 0⟩,
      ⟨[1, 0, 0], .const 0⟩, ⟨[1, 0, 1], .coord 2⟩, ⟨[1, 1, 0], .coord 3⟩,
      ⟨[1, 1, 1], .const 0⟩]⟩ := by
  decide +kernel

/-- **The sizes of fixture 1's shape with the lookup's fields** (calibration; ledger S0.sorts):
computed by the kernel. -/
theorem fixtureOneShape_sizes :
    fixtureOneShape.sizes = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 3] := by
  decide +kernel

/-- **Fixture 1's shape with the lookup's fields has 18 coordinates** (calibration; ledger
S0.sorts). -/
theorem fixtureOneShape_arity : fixtureOneShape.arity = 18 := by
  decide +kernel

/-- **The size of a field of fixture 1's shape with the lookup's fields** (calibration; ledger
S0.sorts). -/
theorem fixtureOneShape_size (i : Nat) :
    fixtureOneShape.size i = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 3].getD i 0 := by
  show fixtureOneShape.sizes.getD i 0 = _
  rw [fixtureOneShape_sizes]

/-- **Fixture 1's lookup is valid** (calibration; ledger L.encoding): the validation, computed by
the kernel, read by `Lookup.validate_iff`. -/
theorem fixtureOneLookup_valid : fixtureOneLookup.Valid fixtureOneShape :=
  (fixtureOneLookup.validate_iff fixtureOneShape).mp (by decide +kernel)

/-- **One case of the selector triple** (calibration; ledger L.encoding): when the record's
selectors are `(u, x, d)`, whose row selects `v`, and `v`'s value in the record is the accessor
`b_u(h)` at the arrow `2x + d`, the record is in the lookup's graph iff its output is that
accessor. By (S3)'s function form. -/
theorem endpoint_case (a : Nat → Nat) {u x d : Nat} {v : FieldSource}
    (hrow : fixtureOneLookup.rowAt [u, x, d] = some ⟨[u, x, d], v⟩) (h14 : a 14 = u)
    (h15 : a 15 = x) (h16 : a 16 = d)
    (hval : (select v a : Int) = fixtureOne.b a u (2 * x + d)) :
    fixtureOneLookup.InGraph a ↔ (a 17 : Int) = fixtureOne.b a u (2 * x + d) := by
  have hsel : fixtureOneLookup.selectors.map a = [u, x, d] := by
    rw [fixtureOneLookup_eq]
    show [a 14, a 15, a 16] = [u, x, d]
    rw [h14, h15, h16]
  have hout : fixtureOneLookup.output = 17 := by rw [fixtureOneLookup_eq]
  rw [Lookup.inGraph_iff_valueAt fixtureOneLookup_valid.2.2.2.2.2.1 a, ← hval, hout]
  show (fixtureOneLookup.rowAt (fixtureOneLookup.selectors.map a)).map
    (fun r => select r.value a) = some (a 17) ↔ _
  rw [hsel, hrow]
  show some (select v a) = some (a 17) ↔ _
  exact ⟨fun h => by rw [Option.some.inj h], fun h => by rw [Int.ofNat.inj h]⟩

/-- **A number below 2** (calibration; ledger L.encoding). -/
theorem lt_two : ∀ x : Nat, x < 2 → x = 0 ∨ x = 1 := by
  decide

/-- **(S6) H8-15b's lookup `q = b_u(h : a → d)` at fixture 1, compiled and counted, proved**
(calibration; ledger G1.rel, given S0.* and L.encoding; H8-15d, l. 36; `reproduce.out`,
ll. 18–19): `fixtureEndpoints`. The clauses on lists and counts are computed by the kernel. That
the lookup means `q = b_u(h)` is by the eight cases of the selector triple (`endpoint_case`): at
six of them `b_u(h)` is no coordinate and reads as zero, and the row selects the constant `0`;
at `(s, a, b)` and `(s, b, a)` it is the coordinate 2 or 3, which the row selects. So the 8 rows,
the 24 forbidden assignments, the 4 new reserve cylinders and the 42 cylinders are [Lean], the 24
and the 4 agreeing with the reproduction's [computed] numbers. No axiom of choice. -/
theorem fixtureEndpoints_holds : fixtureEndpoints := by
  unfold fixtureEndpoints
  refine ⟨fixtureOneShape_sizes, by decide +kernel, fixtureOneLookup_eq, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    by decide +kernel, fun a h14 h15 h16 => ?_⟩
  have zero : ∀ {u h : Nat}, fixtureOne.slot (.b u h) = none →
      (select (.const 0) a : Int) = fixtureOne.b a u h := fun hs =>
    (fixtureOne.value_of_slot_none a hs).symm
  have coord : ∀ {u h i : Nat}, fixtureOne.slot (.b u h) = some i →
      (select (.coord i) a : Int) = fixtureOne.b a u h := fun hs =>
    (fixtureOne.value_of_slot_some a hs).symm
  rcases lt_two _ h14 with e14 | e14 <;> rcases lt_two _ h15 with e15 | e15 <;>
    rcases lt_two _ h16 with e16 | e16 <;> rw [e14, e15, e16]
  · exact endpoint_case a (by decide +kernel) e14 e15 e16 (zero (by decide +kernel))
  · exact endpoint_case a (by decide +kernel) e14 e15 e16 (zero (by decide +kernel))
  · exact endpoint_case a (by decide +kernel) e14 e15 e16 (zero (by decide +kernel))
  · exact endpoint_case a (by decide +kernel) e14 e15 e16 (zero (by decide +kernel))
  · exact endpoint_case a (by decide +kernel) e14 e15 e16 (zero (by decide +kernel))
  · exact endpoint_case a (v := .coord 2) (by decide +kernel) e14 e15 e16
      (coord (i := 2) (by decide +kernel))
  · exact endpoint_case a (v := .coord 3) (by decide +kernel) e14 e15 e16
      (coord (i := 3) (by decide +kernel))
  · exact endpoint_case a (by decide +kernel) e14 e15 e16 (zero (by decide +kernel))

/-! ## 3. The admitted values, with the lookup (S6) -/

/-- **A coordinate of fixture 1 is a coordinate of the extended shape, with three allowed
values** (calibration; ledger S0.sorts). -/
theorem fixtureOneShape_size_of_lt : ∀ i : Nat, i < 14 → fixtureOneShape.size i = 3 := by
  intro i hi
  rw [fixtureOneShape_size]
  revert i
  decide

/-- **Every field of the extended shape has an allowed value** (calibration; ledger
S0.sorts). -/
theorem fixtureOneShape_size_pos : ∀ i : Nat, i < 18 → 0 < fixtureOneShape.size i := by
  intro i hi
  rw [fixtureOneShape_size]
  revert i
  decide

/-- **Fixture 1's constraints are well-scoped on the extended shape** (calibration; ledger
L.encoding): they read the record's fourteen coordinates. -/
theorem fixtureOne_wellScoped : ∀ c ∈ fixtureOne.constraints, c.WellScoped fixtureOneShape := by
  intro c hc i hi
  have h := fixtureOne.wellScoped c hc i hi
  rw [fixtureOne.arity_shape, fixtureOneCounts_holds.2.1] at h
  rw [fixtureOneShape_arity]
  exact Nat.lt_trans h (by decide)

/-- **Fixture 1's constraints read neither a selector nor the output** (calibration; ledger
L.encoding). -/
theorem fixtureOne_scopes : ∀ c ∈ fixtureOne.constraints, ∀ i ∈ c.scope,
    i ∉ fixtureOneLookup.selectors ∧ i ≠ fixtureOneLookup.output := by
  intro c hc i hi
  have h := fixtureOne.wellScoped c hc i hi
  rw [fixtureOne.arity_shape, fixtureOneCounts_holds.2.1] at h
  rw [fixtureOneLookup_eq]
  exact (by decide : ∀ i : Nat, i < 14 → i ∉ [14, 15, 16] ∧ i ≠ 17) i h

/-- **A record beyond fixture 1's coordinates** (calibration; ledger L.encoding): the record of
the solved form is `0` at the lookup's fields. -/
theorem fixtureOneRecord_high (u : List Nat) {i : Nat} (hi : 14 ≤ i) :
    fixtureOneRecord u i = 0 := by
  show ([u.getD 0 0, u.getD 0 0, u.getD 1 0, (2 * u.getD 1 0) % 3, u.getD 2 0, u.getD 2 0,
    u.getD 3 0, u.getD 3 0, (2 * u.getD 3 0) % 3, (2 * u.getD 3 0) % 3, u.getD 3 0, u.getD 3 0,
    (2 * u.getD 3 0) % 3, (2 * u.getD 3 0) % 3] : List Nat).getD i 0 = 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

/-- **An assignment that satisfies fixture 1's constraints on the extended shape** (calibration;
ledger L.encoding): it is in range at the 18 coordinates, a record of fixture 1, and the seven
laws hold of it. -/
theorem fixtureOne_satisfies_iff (a : Nat → Nat) :
    fixtureOneShape.Satisfies fixtureOne.constraints (fixtureOneShape.value a) ↔
      (∀ i, i < 18 → a i < fixtureOneShape.size i) ∧ fixtureOne.Laws a := by
  rw [fixtureOneShape.satisfies_value_iff fixtureOne_wellScoped a, fixtureOneShape_arity]
  refine and_congr_right fun ha => fixtureOne.constraints_hold_iff fun i hi => ?_
  rw [fixtureOneCounts_holds.2.1] at hi
  have h := ha i (Nat.lt_trans hi (by decide))
  rw [fixtureOneShape_size_of_lt i hi] at h
  exact h

/-- **The 81 records of fixture 1's solved form satisfy its constraints on the extended shape**
(calibration; ledger L.encoding): #540's `fixtureOne_record_laws`, the lookup's fields holding
`0`. -/
theorem fixtureOne_satisfies : ∀ u ∈ tuplesBelow [3, 3, 3, 3],
    fixtureOneShape.Satisfies fixtureOne.constraints
      (fixtureOneShape.value (fixtureOneRecord u)) := by
  intro u hu
  obtain ⟨-, hrec, hlaws⟩ := fixtureOne_record_laws u hu
  refine (fixtureOne_satisfies_iff _).mpr ⟨fun i hi => ?_, hlaws⟩
  rcases Nat.lt_or_ge i 14 with h | h
  · rw [fixtureOneShape_size_of_lt i h]
    exact hrec i (by rw [fixtureOneCounts_holds.2.1]; exact h)
  · rw [fixtureOneRecord_high u h]
    exact fixtureOneShape_size_pos i hi

/-- **Two of the 81 records differ at a free coordinate** (calibration; ledger L.encoding): a
coordinate of the shape that is neither a selector nor the output. -/
theorem fixtureOne_records_pairwise :
    ((tuplesBelow [3, 3, 3, 3]).map fixtureOneRecord).Pairwise fun a a' =>
      ∃ i, i < fixtureOneShape.arity ∧ i ∉ fixtureOneLookup.selectors ∧
        i ≠ fixtureOneLookup.output ∧ a i ≠ a' i := by
  refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {u u'} hu hu' hne => ?_)
    (nodup_tuplesBelow _))
  have key : ∀ i ∈ fixtureOneFree, i < fixtureOneShape.arity ∧
      i ∉ fixtureOneLookup.selectors ∧ i ≠ fixtureOneLookup.output := by
    rw [fixtureOneShape_arity, fixtureOneLookup_eq]
    decide
  have hfree : fixtureOneFree.map (fixtureOneRecord u) = u := (fixtureOne_record_laws u hu).1
  have hfree' : fixtureOneFree.map (fixtureOneRecord u') = u' := (fixtureOne_record_laws u' hu').1
  have wit : ∀ i ∈ fixtureOneFree, fixtureOneRecord u i ≠ fixtureOneRecord u' i →
      ∃ i, i < fixtureOneShape.arity ∧ i ∉ fixtureOneLookup.selectors ∧
        i ≠ fixtureOneLookup.output ∧ fixtureOneRecord u i ≠ fixtureOneRecord u' i :=
    fun i hi h => ⟨i, (key i hi).1, (key i hi).2.1, (key i hi).2.2, h⟩
  by_cases h0 : fixtureOneRecord u 0 = fixtureOneRecord u' 0
  · by_cases h2 : fixtureOneRecord u 2 = fixtureOneRecord u' 2
    · by_cases h4 : fixtureOneRecord u 4 = fixtureOneRecord u' 4
      · by_cases h6 : fixtureOneRecord u 6 = fixtureOneRecord u' 6
        · refine absurd ?_ hne
          rw [← hfree, ← hfree']
          show [fixtureOneRecord u 0, fixtureOneRecord u 2, fixtureOneRecord u 4,
            fixtureOneRecord u 6] = [fixtureOneRecord u' 0, fixtureOneRecord u' 2,
              fixtureOneRecord u' 4, fixtureOneRecord u' 6]
          rw [h0, h2, h4, h6]
        · exact wit 6 (by decide) h6
      · exact wit 4 (by decide) h4
    · exact wit 2 (by decide) h2
  · exact wit 0 (by decide) h0

/-- **Every assignment that satisfies fixture 1's constraints on the extended shape is, off the
lookup's fields, one of the 81 records** (calibration; ledger L.encoding): #540's
`fixtureOne_record_cover`. -/
theorem fixtureOne_records_cover : ∀ a : Nat → Nat,
    fixtureOneShape.Satisfies fixtureOne.constraints (fixtureOneShape.value a) →
      ∃ b ∈ (tuplesBelow [3, 3, 3, 3]).map fixtureOneRecord,
        ∀ i, i < fixtureOneShape.arity → i ∉ fixtureOneLookup.selectors →
          i ≠ fixtureOneLookup.output → a i = b i := by
  intro a hsat
  obtain ⟨ha, hlaws⟩ := (fixtureOne_satisfies_iff a).mp hsat
  have hrec : fixtureOne.IsRecord a := fun i hi => by
    rw [fixtureOneCounts_holds.2.1] at hi
    have h := ha i (Nat.lt_trans hi (by decide))
    rw [fixtureOneShape_size_of_lt i hi] at h
    exact h
  have hmem : fixtureOneFree.map a ∈ tuplesBelow [3, 3, 3, 3] :=
    map_mem_tuplesBelow (sz := fun _ => 3) fun i hi =>
      hrec i (by rw [fixtureOneCounts_holds.2.1]; revert i; decide)
  refine ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, fun i hi hs ho => ?_⟩
  have hlt : i < 14 := by
    rw [fixtureOneShape_arity] at hi
    rw [fixtureOneLookup_eq] at hs ho
    revert i
    decide
  exact fixtureOne_record_cover a hrec hlaws i (by rw [fixtureOneCounts_holds.2.1]; exact hlt)

/-- **(S6) Fixture 1 with the lookup: the admitted values, proved** (calibration; ledger G1.rel,
given S0.* and L.encoding; H8-15d, l. 36; `reproduce.out`, l. 20): `fixtureEndpointsAdmitted`.
The list is (S5)'s (`Lookup.admitted_values`): the 81 records of #540's solved form, each placed
at the 8 rows. So the 648 admitted values are [Lean], and agree with the reproduction's
[computed] 648; no candidate is enumerated. That there is one output for each record and
selector triple is (S3)'s last clause (`Lookup.output_determined`), the lookup being valid.
*Admission*; no pole, and no axiom of choice. -/
theorem fixtureEndpointsAdmitted_holds : fixtureEndpointsAdmitted := by
  have hv := fixtureOneLookup_valid
  obtain ⟨hnodup, hlength, hadm⟩ := Lookup.admitted_values fixtureOne_wellScoped hv
    fixtureOne_scopes ((tuplesBelow [3, 3, 3, 3]).map fixtureOneRecord)
    (fun a ha => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      exact fixtureOne_satisfies u hu)
    fixtureOne_records_pairwise fixtureOne_records_cover
  refine ⟨⟨_, hnodup, hlength.trans ?_, hadm⟩, by decide, fun a a' ha ha' hag => ?_⟩
  · rw [List.length_map, length_tuplesBelow, fixtureOneLookup_eq]
    decide
  · have hout : fixtureOneLookup.output = 17 := by rw [fixtureOneLookup_eq]
    have h := Lookup.output_determined hv.2.2.2.1
      (fun r hr => (hv.2.2.2.2.2.2 r hr).ne_output) ha.2.2 ha'.2.2
      (fun i hi => hag i (by rw [← hout]; exact hi))
    rw [hout] at h
    exact h

/-! ## 4. The candidates: the admitted values without the lookup (S6) -/

/-- **The admitted values of a well-scoped system, by a parametrisation** (calibration; ledger
L.encoding; the review of #540, item 7, "a general solved-parameterization theorem"): let `free`
be coordinates of the shape and `rec` send a choice of their allowed values to an assignment,
such that
- at every choice, the assignment has the chosen values at the free coordinates and its value
  satisfies the system;
- and every assignment whose value satisfies the system is, at every coordinate, the assignment
  of its own free coordinates.

Then the values of the assignments of the choices are listed without repetition, and they are
the admitted values. It is #540's `CentralLaws.Tables.admitted_values`, for any well-scoped
system. About the supplied family and its admitted values only: no pole, and no axiom of
choice. -/
theorem admitted_values_of_parametrisation (S : RecordShape) {cs : List LocalConstraint}
    (hcs : ∀ c ∈ cs, c.WellScoped S) (free : List Nat) (rec : List Nat → Nat → Nat)
    (hfree : ∀ i ∈ free, i < S.arity)
    (hrec : ∀ u ∈ S.assignments free,
      free.map (rec u) = u ∧ S.Satisfies cs (S.value (rec u)))
    (hcover : ∀ a : Nat → Nat, S.Satisfies cs (S.value a) →
      ∀ i, i < S.arity → a i = rec (free.map a) i) :
    ((S.assignments free).map fun u => S.value (rec u)).Nodup ∧
      ∀ v, GuardAdmitted S.sort (S.guards cs) v ↔
        v ∈ (S.assignments free).map fun u => S.value (rec u) := by
  have hrange : ∀ {a : Nat → Nat}, S.Satisfies cs (S.value a) →
      ∀ i, i < S.arity → a i < S.size i := fun h => ((S.satisfies_value_iff hcs _).mp h).1
  constructor
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {u u'} hu hu' hne e => hne ?_)
      (nodup_tuplesBelow _))
    have hagree := (value_eq_iff_of_range S (hrange (hrec u hu).2) (hrange (hrec u' hu').2)).mp e
    rw [← (hrec u hu).1, ← (hrec u' hu').1]
    exact List.map_congr_left fun i hi => hagree i (hfree i hi)
  · intro v
    rw [(constraintCompiler_admitted_iff_holds S cs hcs).1 v, List.mem_map]
    constructor
    · rintro ⟨a, rfl, ha, hholds⟩
      have hsat : S.Satisfies cs (S.value a) := ⟨a, rfl, ha, hholds⟩
      have hu : free.map a ∈ S.assignments free :=
        map_mem_tuplesBelow fun i hi => ha i (hfree i hi)
      exact ⟨free.map a, hu,
        ((value_eq_iff_of_range S ha (hrange (hrec _ hu).2)).mpr (hcover a hsat)).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact (hrec u hu).2

/-- **The free coordinates of the candidates** (calibration; ledger L.encoding): the four free
coordinates of fixture 1's solved form, and the four fields of the lookup. -/
def candidateFree : List Nat := [0, 2, 4, 6, 14, 15, 16, 17]

/-- **The record of a choice of the eight free coordinates** (calibration; ledger L.encoding):
the record of fixture 1's solved form at the first four, and the last four at the lookup's
fields. -/
def candidateRecord (u : List Nat) : Nat → Nat := fun i =>
  if i < 14 then fixtureOneRecord u i else u.getD (i - 10) 0

/-- **The bounds of the candidates' free coordinates** (calibration; ledger L.encoding):
computed by the kernel. -/
theorem candidateFree_sizes :
    candidateFree.map fixtureOneShape.size = [3, 3, 3, 3, 2, 2, 2, 3] := by
  decide +kernel

/-- **The candidates' records** (calibration; ledger L.encoding): at each choice of the eight
free coordinates, the record has the chosen values there and satisfies fixture 1's constraints
on the extended shape. -/
theorem candidateRecord_spec : ∀ u ∈ fixtureOneShape.assignments candidateFree,
    candidateFree.map (candidateRecord u) = u ∧
      fixtureOneShape.Satisfies fixtureOne.constraints
        (fixtureOneShape.value (candidateRecord u)) := by
  intro u hu
  have hu' : u ∈ tuplesBelow [3, 3, 3, 3, 2, 2, 2, 3] := by
    rw [← candidateFree_sizes]
    exact hu
  obtain ⟨k₀, u₁, h₀, hu₁, rfl⟩ := mem_tuplesBelow_cons.mp hu'
  obtain ⟨k₁, u₂, h₁, hu₂, rfl⟩ := mem_tuplesBelow_cons.mp hu₁
  obtain ⟨k₂, u₃, h₂, hu₃, rfl⟩ := mem_tuplesBelow_cons.mp hu₂
  obtain ⟨k₃, u₄, h₃, hu₄, rfl⟩ := mem_tuplesBelow_cons.mp hu₃
  obtain ⟨k₄, u₅, h₄, hu₅, rfl⟩ := mem_tuplesBelow_cons.mp hu₄
  obtain ⟨k₅, u₆, h₅, hu₆, rfl⟩ := mem_tuplesBelow_cons.mp hu₅
  obtain ⟨k₆, u₇, h₆, hu₇, rfl⟩ := mem_tuplesBelow_cons.mp hu₆
  obtain ⟨k₇, u₈, h₇, hu₈, rfl⟩ := mem_tuplesBelow_cons.mp hu₇
  obtain rfl : u₈ = [] := List.mem_singleton.mp hu₈
  have hfour : [k₀, k₁, k₂, k₃] ∈ tuplesBelow [3, 3, 3, 3] :=
    mem_tuplesBelow_cons.mpr ⟨k₀, _, h₀, mem_tuplesBelow_cons.mpr ⟨k₁, _, h₁,
      mem_tuplesBelow_cons.mpr ⟨k₂, _, h₂, mem_tuplesBelow_cons.mpr ⟨k₃, _, h₃,
        List.mem_singleton.mpr rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨-, hrec, hlaws⟩ := fixtureOne_record_laws [k₀, k₁, k₂, k₃] hfour
  have hlow : ∀ i, i < 14 → candidateRecord [k₀, k₁, k₂, k₃, k₄, k₅, k₆, k₇] i =
      fixtureOneRecord [k₀, k₁, k₂, k₃] i := fun i hi => ite_eq_left hi
  refine ⟨rfl, (fixtureOneShape.satisfies_value_iff fixtureOne_wellScoped _).mpr
    ⟨fun i hi => ?_, fun c hc => ?_⟩⟩
  · rw [fixtureOneShape_arity] at hi
    rcases Nat.lt_or_ge i 14 with h | h
    · rw [hlow i h, fixtureOneShape_size_of_lt i h]
      exact hrec i (by rw [fixtureOneCounts_holds.2.1]; exact h)
    · rw [fixtureOneShape_size]
      match i, hi, h with
      | 14, _, _ => exact h₄
      | 15, _, _ => exact h₅
      | 16, _, _ => exact h₆
      | 17, _, _ => exact h₇
      | i + 18, hi, _ => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 18 i))
  · have hmap : c.scope.map (candidateRecord [k₀, k₁, k₂, k₃, k₄, k₅, k₆, k₇]) =
        c.scope.map (fixtureOneRecord [k₀, k₁, k₂, k₃]) :=
      List.map_congr_left fun i hi => by
        have h := fixtureOne.wellScoped c hc i hi
        rw [fixtureOne.arity_shape, fixtureOneCounts_holds.2.1] at h
        exact hlow i h
    show c.scope.map _ ∈ c.allowed
    rw [hmap]
    exact (fixtureOne.constraints_hold_iff hrec).mpr hlaws c hc

/-- **Every assignment that satisfies fixture 1's constraints on the extended shape is the
candidate of its own free coordinates** (calibration; ledger L.encoding), at each of the 18
coordinates. -/
theorem candidateRecord_cover : ∀ a : Nat → Nat,
    fixtureOneShape.Satisfies fixtureOne.constraints (fixtureOneShape.value a) →
      ∀ i, i < fixtureOneShape.arity → a i = candidateRecord (candidateFree.map a) i := by
  intro a hsat i hi
  obtain ⟨ha, hlaws⟩ := (fixtureOne_satisfies_iff a).mp hsat
  have hrec : fixtureOne.IsRecord a := fun i hi => by
    rw [fixtureOneCounts_holds.2.1] at hi
    have h := ha i (Nat.lt_trans hi (by decide))
    rw [fixtureOneShape_size_of_lt i hi] at h
    exact h
  rw [fixtureOneShape_arity] at hi
  rcases Nat.lt_or_ge i 14 with h | h
  · have hlow : candidateRecord (candidateFree.map a) i =
        fixtureOneRecord (fixtureOneFree.map a) i := ite_eq_left h
    rw [hlow]
    exact fixtureOne_record_cover a hrec hlaws i (by rw [fixtureOneCounts_holds.2.1]; exact h)
  · match i, hi, h with
    | 14, _, _ => rfl
    | 15, _, _ => rfl
    | 16, _, _ => rfl
    | 17, _, _ => rfl
    | i + 18, hi, _ => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 18 i))

/-- **(S6) Fixture 1 without the lookup: the candidates, proved** (calibration; ledger G1.rel,
given S0.* and L.encoding; H8-15d, l. 36; `reproduce.out`, l. 20): `fixtureEndpointsCandidates`,
by `admitted_values_of_parametrisation` at the eight free coordinates (`candidateRecord_spec`,
`candidateRecord_cover`). So the 1,944 candidates are [Lean], as admitted values of fixture 1's
constraints alone on the extended shape, and agree with the reproduction's [computed] 1,944.
*Admission*; no pole, and no axiom of choice. -/
theorem fixtureEndpointsCandidates_holds : fixtureEndpointsCandidates := by
  obtain ⟨hnodup, hadm⟩ := admitted_values_of_parametrisation fixtureOneShape
    fixtureOne_wellScoped candidateFree candidateRecord
    (by rw [fixtureOneShape_arity]; decide) candidateRecord_spec candidateRecord_cover
  refine ⟨⟨_, hnodup, ?_, hadm⟩, by decide, by decide⟩
  show ((tuplesBelow (candidateFree.map fixtureOneShape.size)).map _).length = 1944
  rw [List.length_map, candidateFree_sizes, length_tuplesBelow]
  decide

end Selectors

namespace CentralRestriction

open CentralLaws

/-! ## 5. Fixture 1 restricted to its unit 1-cell (R5) -/

/-- **The inclusion of fixture 1's unit 1-cell satisfies the equations** (calibration; ledger
L.encoding; H8-15c, l. 31): each family's equations, computed by the kernel. -/
theorem fixtureOneUnit_respects : TableMap.identity.Respects fixtureOneUnit fixtureOne := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- **The restricted fixture has six coordinates** (calibration; ledger L.encoding). -/
theorem fixtureOneUnit_length : fixtureOneUnit.coordinates.length = 6 := by
  decide +kernel

/-- **Where the inclusion reads the six coordinates** (calibration; ledger L.encoding): at the
coordinates 0, 1, 6, 7, 8 and 9 of fixture 1. Computed by the kernel. -/
theorem fixtureOneUnit_reindex : ∀ j : Nat, j < 6 →
    TableMap.identity.reindex fixtureOneUnit fixtureOne j =
      .coord ([0, 1, 6, 7, 8, 9].getD j 0) := by
  decide +kernel

/-- **The free coordinates of the restricted fixture** (calibration; ledger L.encoding):
`c(ab, ba)` and `z_1(a)`. -/
def unitFree : List Nat := [0, 2]

/-- **The solved form of the restricted fixture** (calibration; ledger L.encoding):
`c(ba, ab) = c(ab, ba)`, `z_1(b) = z_1(a)` and `z_2(a) = z_2(b) = 2 z_1(a)`, in `Z/3`. -/
def unitSolution : List (Nat × Form) :=
  [(1, .coord 0), (3, .coord 2), (4, ⟨[(2, 2)], 0⟩), (5, ⟨[(2, 2)], 0⟩)]

/-- **The certificates of the restricted fixture** (calibration; ledger L.encoding): each solved
form as a combination of at most two of the 78 generated forms, by their places: a cocycle
instance, the naturality instance at `(1, ab)`, the vertical instance at `(1, 1, a)`, and for the
last the naturality instance at `(2, ab)` with that vertical instance. They were found by a
search, and are checked by `fixtureOneUnit_solved_of_forms`. -/
def unitCertificates : List (List (Int × Nat)) :=
  [[(1, 5)], [(2, 29)], [(1, 44)], [(2, 33), (1, 44)]]

/-- **At the restricted fixture, the solved forms are combinations of the generated forms**
(calibration; ledger L.encoding), computed by the kernel. -/
theorem fixtureOneUnit_solved_of_forms :
    Form.spanCheck 3 fixtureOneUnit.forms (solvedForms unitSolution) unitCertificates = true := by
  decide +kernel

/-- **At the restricted fixture, every generated form is a combination of the solved forms**
(calibration; ledger L.encoding), computed by the kernel. -/
theorem fixtureOneUnit_forms_of_solved :
    Form.spanCheck 3 (solvedForms unitSolution) fixtureOneUnit.forms
      (fixtureOneUnit.forms.map (Form.reduction (unitSolution.map fun p => p.1))) = true := by
  decide +kernel

/-- **At the restricted fixture, the seven laws are the solved form** (calibration; ledger
G1.rel, given S0.* and L.encoding), at every assignment, in `Z/3`: as #540's
`fixtureOne_laws_iff`. -/
theorem fixtureOneUnit_laws_iff (a : Nat → Nat) :
    fixtureOneUnit.Laws a ↔ ∀ p ∈ unitSolution, EqMod 3 (a p.1) (p.2.eval a) :=
  (fixtureOneUnit.forms_zeroAt_iff a).symm.trans
    (Iff.trans ⟨Form.zeroAt_of_spanCheck fixtureOneUnit_solved_of_forms,
        Form.zeroAt_of_spanCheck fixtureOneUnit_forms_of_solved⟩
      (solvedForms_zeroAt_iff 3 unitSolution a))

/-- **At the restricted fixture, the seven laws of a record are four equations between numbers
below 3** (calibration; ledger G1.rel, given S0.* and L.encoding). -/
theorem fixtureOneUnit_records_iff {a : Nat → Nat} (ha : fixtureOneUnit.IsRecord a) :
    fixtureOneUnit.Laws a ↔
      a 1 = a 0 ∧ a 3 = a 2 ∧ a 4 = (2 * a 2) % 3 ∧ a 5 = (2 * a 2) % 3 := by
  have r : ∀ i, i < 6 → a i < 3 := fun i hi => ha i (by rw [fixtureOneUnit_length]; exact hi)
  have c1 := eqMod_three_coord _ (r 1 (by decide)) _ (r 0 (by decide))
  have c3 := eqMod_three_coord _ (r 3 (by decide)) _ (r 2 (by decide))
  have c4 := eqMod_three_double _ (r 4 (by decide)) _ (r 2 (by decide))
  have c5 := eqMod_three_double _ (r 5 (by decide)) _ (r 2 (by decide))
  rw [fixtureOneUnit_laws_iff]
  show (∀ p ∈ [((1 : Nat), Form.coord 0), (3, Form.coord 2), (4, ⟨[(2, 2)], 0⟩),
    (5, ⟨[(2, 2)], 0⟩)], EqMod 3 (a p.1) (p.2.eval a)) ↔ _
  rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons]
  exact ⟨fun ⟨h1, h3, h4, h5, _⟩ => ⟨c1.mp h1, c3.mp h3, c4.mp h4, c5.mp h5⟩,
    fun ⟨h1, h3, h4, h5⟩ => ⟨c1.mpr h1, c3.mpr h3, c4.mpr h4, c5.mpr h5,
      fun _ h => absurd h List.not_mem_nil⟩⟩

/-- **The record of a choice of the two free coordinates at the restricted fixture**
(calibration; ledger L.encoding): the six coordinates that the solved form gives. -/
def unitRecord (u : List Nat) : Nat → Nat := fun i =>
  [u.getD 0 0, u.getD 0 0, u.getD 1 0, u.getD 1 0, (2 * u.getD 1 0) % 3,
    (2 * u.getD 1 0) % 3].getD i 0

/-- **The nine records of the restricted fixture's solved form** (calibration; ledger
L.encoding): by the nine cases, computed by the kernel. -/
theorem unitRecord_spec : ∀ u ∈ tuplesBelow [3, 3],
    unitFree.map (unitRecord u) = u ∧ (∀ i, i < 6 → unitRecord u i < 3) ∧
      unitRecord u 1 = unitRecord u 0 ∧ unitRecord u 3 = unitRecord u 2 ∧
      unitRecord u 4 = (2 * unitRecord u 2) % 3 ∧ unitRecord u 5 = (2 * unitRecord u 2) % 3 := by
  decide +kernel

/-- **The restricted fixture admits exactly 9 values** (calibration; ledger G1.rel, given S0.*
and L.encoding; `reproduce.out`, l. 23, "valid Δ-records 9"): by #540's
`Tables.admitted_values` at the solved form. *Admission* only: no pole, and no axiom of
choice. -/
theorem fixtureOneUnit_admitted_values :
    ∃ L : List (Term signature), L.Nodup ∧ L.length = 9 ∧
      ∀ v, GuardAdmitted fixtureOneUnit.shape.sort
        (fixtureOneUnit.shape.guards fixtureOneUnit.constraints) v ↔ v ∈ L :=
  have h := fixtureOneUnit.admitted_values unitFree unitRecord
    (by rw [fixtureOneUnit_length]; decide)
    (fun u hu => by
      obtain ⟨h₁, h₂, h₃⟩ := unitRecord_spec u hu
      have hr : fixtureOneUnit.IsRecord (unitRecord u) := fun i hi =>
        h₂ i (by rw [← fixtureOneUnit_length]; exact hi)
      exact ⟨h₁, hr, (fixtureOneUnit_records_iff hr).mpr h₃⟩)
    (fun a ha hl i hi => by
      obtain ⟨h1, h3, h4, h5⟩ := (fixtureOneUnit_records_iff ha).mp hl
      rw [fixtureOneUnit_length] at hi
      match i, hi with
      | 0, _ => rfl
      | 1, _ => exact h1
      | 2, _ => rfl
      | 3, _ => exact h3
      | 4, _ => exact h4
      | 5, _ => exact h5
      | i + 6, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 i)))
  ⟨_, h.1, (List.length_map _).trans (by decide +kernel), h.2⟩

/-- **(R5) Fixture 1 restricted to its unit 1-cell, proved** (calibration; ledger G1.rel, given
S0.* and L.encoding; H8-15d, l. 36; `reproduce.out`, ll. 22–23): `fixtureUnitCell`. The tables,
the coordinates, the equations (`fixtureOneUnit_respects`) and the places read are computed by
the kernel; `Δ`'s laws are solved (`fixtureOneUnit_records_iff`), and 9 values are admitted
(`fixtureOneUnit_admitted_values`). A lift of a record `b` of `Δ` at the values `x` and `y` is
#540's record of fixture 1's solved form at `(b 0, x, y, b 2)`, which the reindexing reads to
`b` at the six coordinates; and a record of `Γ` that satisfies the laws is #540's record at its
own four free coordinates (`fixtureOne_record_cover`), two of which the restriction reads. So
the 6 coordinates, the 9 admitted values and the 3 × 3 = 9 lifts of each are [Lean], the two 9
agreeing with the reproduction's [computed] numbers. No axiom of choice. -/
theorem fixtureUnitCell_holds : fixtureUnitCell := by
  have hread : ∀ (a : Nat → Nat) (j : Nat), j < 6 →
      readThrough (TableMap.identity.reindex fixtureOneUnit fixtureOne) a j =
        a ([0, 1, 6, 7, 8, 9].getD j 0) := fun a j hj =>
    readThrough_coord a (fixtureOneUnit_reindex j hj)
  have hlen := fixtureOneCounts_holds.2.1
  unfold fixtureUnitCell
  refine ⟨by decide, by decide +kernel, fixtureOneUnit_respects, by decide +kernel,
    fun b hb => fixtureOneUnit_records_iff hb, fixtureOneUnit_admitted_values,
    fun b hb hl x y hx hy => ?_, fun a a' ha hl ha' hl' hres h2 h4 i hi => ?_, by decide⟩
  · obtain ⟨h1, h3, h4, h5⟩ := (fixtureOneUnit_records_iff hb).mp hl
    have r : ∀ i, i < 6 → b i < 3 := fun i hi => hb i (by rw [fixtureOneUnit_length]; exact hi)
    have hmem : [b 0, x, y, b 2] ∈ tuplesBelow [3, 3, 3, 3] :=
      mem_tuplesBelow_cons.mpr ⟨_, _, r 0 (by decide), mem_tuplesBelow_cons.mpr ⟨_, _, hx,
        mem_tuplesBelow_cons.mpr ⟨_, _, hy, mem_tuplesBelow_cons.mpr ⟨_, _, r 2 (by decide),
          List.mem_singleton.mpr rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨-, hrec, hlaws⟩ := fixtureOne_record_laws [b 0, x, y, b 2] hmem
    refine ⟨fixtureOneRecord [b 0, x, y, b 2], hrec, hlaws, rfl, rfl, fun j hj => ?_⟩
    rw [hread _ j hj]
    match j, hj with
    | 0, _ => rfl
    | 1, _ => exact h1.symm
    | 2, _ => rfl
    | 3, _ => exact h3.symm
    | 4, _ => exact h4.symm
    | 5, _ => exact h5.symm
    | j + 6, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 j))
  · have h0 : a 0 = a' 0 := by
      have h := hres 0 (by decide)
      rw [hread a 0 (by decide), hread a' 0 (by decide)] at h
      exact h
    have h6 : a 6 = a' 6 := by
      have h := hres 2 (by decide)
      rw [hread a 2 (by decide), hread a' 2 (by decide)] at h
      exact h
    have hfree : fixtureOneFree.map a = fixtureOneFree.map a' := by
      show [a 0, a 2, a 4, a 6] = [a' 0, a' 2, a' 4, a' 6]
      rw [h0, h2, h4, h6]
    rw [fixtureOne_record_cover a ha hl i (by rw [hlen]; exact hi),
      fixtureOne_record_cover a' ha' hl' i (by rw [hlen]; exact hi), hfree]

/-! ## 6. Not the converse: fixture 2 restricted to its identity 2-cell (R3) -/

/-- **The inclusion of fixture 2's identity 2-cell satisfies the equations** (calibration;
ledger L.encoding; H8-15c, l. 31): each family's equations, computed by the kernel. -/
theorem fixtureTwoTrivial_respects : TableMap.identity.Respects fixtureTwoTrivial fixtureTwo := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- **(R3) Not the converse, proved** (calibration; ledger G1.rel, given S0.* and L.encoding;
H8-15c, l. 31: "Source validity implies restricted validity, NOT converse in general"):
`fixtureNotConverse`. The tables, the coordinates, the equations
(`fixtureTwoTrivial_respects`) and the places read are computed by the kernel. The record
`(1, 1, 1, 0)` satisfies `Δ`'s laws: its 45 generated forms are zero at it, by the kernel, which
is the laws by #540's `Tables.forms_zeroAt_iff`. A record of fixture 2 that satisfies the laws
has `c(1, 1) = c(2, 2)`, both being `z_1 + z_2` (#540's `fixtureTwo_records_iff`), and the
restriction reads these two coordinates at the places 0 and 3, where the record has `1` and
`0`. So the converse of (R1) fails at this fixture [Lean]. No axiom of choice. -/
theorem fixtureNotConverse_holds : fixtureNotConverse := by
  unfold fixtureNotConverse
  refine ⟨by decide, by decide +kernel, fixtureTwoTrivial_respects, by decide +kernel, ?_, ?_,
    fun a ha hl H => ?_⟩
  · unfold Tables.IsRecord
    decide +kernel
  · refine (fixtureTwoTrivial.forms_zeroAt_iff _).mp ?_
    have h : ∀ f ∈ fixtureTwoTrivial.forms,
        EqMod 3 (f.eval (fun i => [1, 1, 1, 0].getD i 0)) 0 := by
      decide +kernel
    exact h
  · obtain ⟨h0, -, -, h3⟩ := (fixtureTwo_records_iff ha).mp hl
    have e0 := H 0 (by decide)
    have e3 := H 3 (by decide)
    rw [readThrough_coord a (show TableMap.identity.reindex fixtureTwoTrivial fixtureTwo 0 =
      .coord 0 by decide +kernel)] at e0
    rw [readThrough_coord a (show TableMap.identity.reindex fixtureTwoTrivial fixtureTwo 3 =
      .coord 3 by decide +kernel)] at e3
    have h : (1 : Nat) = 0 := e0.symm.trans (h0.trans (h3.symm.trans e3))
    exact absurd h (by decide)

/-! ## 7. Why the equations are taken at the arguments that the laws read

`CaseTyped.CentralRestriction` takes a map's equations at the arguments that the laws read, with
the literal zeros kept. This regression, stated and proved here, is the reason: at tables that
are not validated, a map that commutes with every table at every well-typed argument, and keeps
the ranges, the typing tests and the identities, need not send a record that satisfies the
target's laws to one that satisfies the source's. -/

/-- **A map of tables that is strict at every well-typed argument** (calibration; ledger
L.encoding; #58 record 7342327667, H8-15c, l. 31: "Aσ strictly respects compositions, endpoints,
identities and 2-actions"; the review of #540, item 8 (b), "the actual strict base-map
conditions"): `σ` keeps the ranges; it keeps the typing tests and commutes with the composite of
arrows, of 1-cells and of 2-cells at every composable pair, with the horizontal composite, with
the source and the target of every arrow and of every 2-cell, and with the action on points, on
arrows and by components wherever the action is read; and it sends identities to identities. The
strict-map conditions at their natural domains, each a decidable statement about table entries.
*They do not give restriction at tables that are not validated* (`fixtureUnvalidated`); for
validated tables they should give `TableMap.Respects` [hand; not proved, the validated interface
being a later task]. The two moduli are not asked to be equal here, as `TableMap.Respects` asks;
the regression's are equal. -/
def TableMap.CommutesOnTyped (σ : TableMap) (Δ Γ : Tables) : Prop :=
  (∀ u, u < Δ.cells1 → σ.one u < Γ.cells1) ∧ (∀ θ, θ < Δ.cells2 → σ.two θ < Γ.cells2) ∧
  (∀ p, p < Δ.points → σ.point p < Γ.points) ∧ (∀ h, h < Δ.arrows → σ.arrow h < Γ.arrows) ∧
  (∀ k, k < Δ.arrows → ∀ h, h < Δ.arrows → Δ.composable k h = true →
    Γ.composable (σ.arrow k) (σ.arrow h) = true ∧
      σ.arrow (Δ.comp k h) = Γ.comp (σ.arrow k) (σ.arrow h)) ∧
  (∀ w, w < Δ.cells1 → ∀ u, u < Δ.cells1 → Δ.composable1 w u = true →
    Γ.composable1 (σ.one w) (σ.one u) = true ∧
      σ.one (Δ.comp1 w u) = Γ.comp1 (σ.one w) (σ.one u)) ∧
  (∀ η, η < Δ.cells2 → ∀ θ, θ < Δ.cells2 → Δ.composable2 η θ = true →
    Γ.composable2 (σ.two η) (σ.two θ) = true ∧
      σ.two (Δ.vcomp η θ) = Γ.vcomp (σ.two η) (σ.two θ)) ∧
  (∀ η, η < Δ.cells2 → ∀ θ, θ < Δ.cells2 → Δ.composable1 (Δ.src2 η) (Δ.src2 θ) = true →
    σ.two (Δ.hcomp η θ) = Γ.hcomp (σ.two η) (σ.two θ)) ∧
  (∀ h, h < Δ.arrows →
    σ.point (Δ.src h) = Γ.src (σ.arrow h) ∧ σ.point (Δ.tgt h) = Γ.tgt (σ.arrow h) ∧
      (Δ.isIdent h = true → Γ.isIdent (σ.arrow h) = true)) ∧
  (∀ u, u < Δ.cells1 → Δ.isIdent1 u = true → Γ.isIdent1 (σ.one u) = true) ∧
  (∀ θ, θ < Δ.cells2 →
    σ.one (Δ.src2 θ) = Γ.src2 (σ.two θ) ∧ σ.one (Δ.tgt2 θ) = Γ.tgt2 (σ.two θ) ∧
      (Δ.isIdent2 θ = true → Γ.isIdent2 (σ.two θ) = true)) ∧
  (∀ u, u < Δ.cells1 → ∀ p, p < Δ.points → Δ.pointOver u p = true →
    Γ.pointOver (σ.one u) (σ.point p) = true ∧
      σ.point (Δ.actObj u p) = Γ.actObj (σ.one u) (σ.point p)) ∧
  (∀ u, u < Δ.cells1 → ∀ h, h < Δ.arrows → Δ.arrowOver u h = true →
    σ.arrow (Δ.actArr u h) = Γ.actArr (σ.one u) (σ.arrow h)) ∧
  ∀ θ, θ < Δ.cells2 → ∀ p, p < Δ.points → Δ.pointOver (Δ.src2 θ) p = true →
    σ.arrow (Δ.actCell θ p) = Γ.actCell (σ.two θ) (σ.point p)

/-- **Tables that are not validated** (calibration; ledger L.encoding; the review of #540, item
3, "can silently erase a malformed composition/action lookup"): one 1-cell and its identity
2-cell; two points; the arrows `0` and `1`, the identities of the two points, `2 : 0 → 0` and
`3 : 0 → 1`; and the composite of `2` with itself is `3`, *whose target is not that of `2`*. So
the cocycle instance at `(2, 2, 2)` reads `c(2, 3)`, which is ill-typed, hence no coordinate, and
#540's device reads it as the literal zero. `m = 3`. -/
def unvalidatedTables : Tables where
  modulus := 3
  cells1 := 1
  cells2 := 1
  points := 2
  arrows := 4
  sources1 := [0]
  targets1 := [0]
  identities1 := [0]
  composites1 := [[0]]
  sources2 := [0]
  targets2 := [0]
  identities2 := [0]
  verticals := [[0]]
  horizontals := [[0]]
  bases := [0, 0]
  sources := [0, 1, 0, 0]
  targets := [0, 1, 0, 1]
  identities := [0, 1]
  composites := [[0, 0, 2, 0], [0, 1, 0, 3], [2, 0, 3, 0], [3, 0, 0, 0]]
  pointImages := [[0, 1]]
  arrowImages := [[0, 1, 2, 3]]
  components := [[0, 1]]

/-- **A map from the tables that are not validated to `C3`** (calibration; ledger L.encoding):
both points go to the one point of fixture 2 restricted to its identity 2-cell, the two
identities to the identity, and the arrows `2` and `3` to the arrows `1` and `2` of `C3`. -/
def collapseMap : TableMap := ⟨fun u => u, fun θ => θ, fun _ => 0, fun h => [0, 0, 1, 2].getD h 0⟩

/-- **The equations at every well-typed argument do not give restriction at tables that are not
validated** (calibration; ledger G1.rel, given S0.* and L.encoding; #58 record 7342327667,
H8-15c, l. 31; the review of #540, items 3 and 8 (b)): with `Δ` the tables that are not
validated, `Γ` fixture 2 restricted to its identity 2-cell, and the map `collapseMap`,
- `Δ` is not validated: the composite of the arrow `2` with itself has not the target of `2`;
- the map is strict at every well-typed argument (`TableMap.CommutesOnTyped`): it keeps the
  ranges, the typing tests and the identities, and commutes with the sources, the targets, the
  composites and the action;
- `Δ` has the two coordinates `c(2, 2)` and `c(3, 2)`, read at the coordinates 0 and 2 of `Γ`;
- the map does not respect the cocycle family in `CaseTyped.CentralRestriction`'s sense: at
  `(2, 2, 2)` the instance of `Δ` reads `c(2, 3)`, no coordinate of `Δ`, whose image `c(1, 2)`
  is a coordinate of `Γ`;
- and restriction fails: the record `(1, 1, 1, 0)` of `Γ` satisfies `Γ`'s seven laws, and the
  record read through the reindexing does not satisfy `Δ`'s cocycle law.

So the hand form of (R1), with a map's equations taken at every well-typed argument, is false
for tables that are not validated [Lean]; `centralRestriction_laws` is the form that holds, its
equations taken at the arguments that the laws read, with the literal zeros kept. A fixture of
this module's author, with no reference. -/
def fixtureUnvalidated : Prop :=
  unvalidatedTables.tgt (unvalidatedTables.comp 2 2) ≠ unvalidatedTables.tgt 2 ∧
  collapseMap.CommutesOnTyped unvalidatedTables fixtureTwoTrivial ∧
  unvalidatedTables.coordinates = [.c 2 2, .c 3 2] ∧
  collapseMap.images unvalidatedTables fixtureTwoTrivial = [some 0, some 2] ∧
  ¬ collapseMap.RespectsCocycle unvalidatedTables fixtureTwoTrivial ∧
  fixtureTwoTrivial.IsRecord (fun i => [1, 1, 1, 0].getD i 0) ∧
  fixtureTwoTrivial.Laws (fun i => [1, 1, 1, 0].getD i 0) ∧
  ¬ unvalidatedTables.CocycleLaw
    (readThrough (collapseMap.reindex unvalidatedTables fixtureTwoTrivial)
      fun i => [1, 1, 1, 0].getD i 0)

/-- **The equations at every well-typed argument do not give restriction at tables that are not
validated, proved** (calibration; ledger G1.rel, given S0.* and L.encoding): `fixtureUnvalidated`.
Each clause of `TableMap.CommutesOnTyped`, the coordinates, the places read and the failure of
`TableMap.RespectsCocycle` are computed by the kernel; the record's laws are
`fixtureNotConverse_holds`'s; and the cocycle law of the record read through fails at
`(2, 2, 2)`, where it asks `c(3, 2) = 0` and the record has `1`, by the kernel. No axiom of
choice. -/
theorem fixtureUnvalidated_holds : fixtureUnvalidated := by
  have hcommutes : collapseMap.CommutesOnTyped unvalidatedTables fixtureTwoTrivial := by
    unfold TableMap.CommutesOnTyped
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  have hnot : ¬ collapseMap.RespectsCocycle unvalidatedTables fixtureTwoTrivial := by
    unfold TableMap.RespectsCocycle TableMap.RespectsFamily
    decide +kernel
  unfold fixtureUnvalidated
  exact ⟨by decide +kernel, hcommutes, by decide +kernel, by decide +kernel, hnot,
    fixtureNotConverse_holds.2.2.2.2.1, fixtureNotConverse_holds.2.2.2.2.2.1,
    fun H => absurd (H 2 2 2 (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel)⟩

end CentralRestriction

end TranscendentalSyntax.MLL.CaseTyped
