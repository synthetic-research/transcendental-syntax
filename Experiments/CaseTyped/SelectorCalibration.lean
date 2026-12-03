import Experiments.CaseTyped.SelectorProofs
import Experiments.CaseTyped.CentralLawCalibration

/-!
# R_c⁺: selectors with variable endpoints, calibrated (H8-15c)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the four fixtures that the specification
`CaseTyped.Selectors` states, each by its `_holds` theorem: (S6) H8-15b's lookup
`q = b_u(h : a → d)` at #540's `CentralLaws.fixtureOne` (#58 record 7342327667, l. 36), with its
counts of cylinders and of admitted values, and the regressions on three fields. No module
imports it, and no Gate 0 definition, base target, existing statement or checker changes.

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

**Source contract.** As in `CaseTyped.Selectors`: H8-15 (#58 record 7342327667), §c, l. 29, and
§d, l. 36, for the fixture's description; the correction (7343109274): "none of the following is
evidence"; the blind reproduction (7343331874; `evidence/h8-15` on `research/h8-evidence`), its
`reproduce.py`, ll. 351–385, and `reproduce.out`, ll. 18–20, for the reference numbers. And
#540's calibration, used as stated: `CentralLaws.fixtureOneCounts_holds`,
`CentralLaws.fixtureOne_record_laws`, `CentralLaws.fixtureOne_record_cover` and
`CentralLaws.fixtureOneRecord`.

**What is not claimed.**
- That fixture 1 is a strict 2-groupoid with a strict action: its tables are #540's, supplied and
  not validated. What is checked here is that no row of this lookup reads an absent or ill-typed
  unknown, for these tables.
- Anything beyond the four fixtures; a comparison with the reproduction's form with ten
  coordinates, whose 24 cylinders are distinct cylinders and whose candidates are enumerated.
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

**Choice.** No declaration of this module uses `Classical.choice`: the fixtures state admission
and counts, and the classes of members are (S4)'s, in `CaseTyped.SelectorProofs`.

**Ledger** (plan §4). Scope: base. Calibration: the four fixtures' proofs (G1.rel, given S0.* and
L.encoding), each with its statement's row, which is now proved; their lemmas (G1.rel,
L.encoding; proved); and their data (L.encoding). Supplied here: nothing. Generated here:
nothing.

**Imports.** `CaseTyped.SelectorProofs`, for (S3) and (S5); `CaseTyped.CentralLawCalibration`,
for fixture 1's solved form and its 81 records. No module imports this one.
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

end TranscendentalSyntax.MLL.CaseTyped
