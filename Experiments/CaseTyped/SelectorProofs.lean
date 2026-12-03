import Experiments.CaseTyped.Selectors
import Experiments.CaseTyped.CentralLawProofs

/-!
# R_c⁺: selectors with variable endpoints, proved (H8-15c)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the seven statements of the
statement-first specification `CaseTyped.Selectors`, the first half of H8-15c (#58 record
7342327667, l. 29), each by its `_holds` theorem. The specification was committed before any of
these proofs, and its statements' code has not changed since. No Gate 0 definition, base target,
existing statement or checker changes, and no proof uses `HMGU`. The fixtures are proved in
`CaseTyped.SelectorCalibration`.

**Three things are kept apart,** as in the specification.
- *What is supplied*: the lookup, the shape, the lookup's constraints and #530's compiler. Nothing
  here adds to them but `Lookup.system`, a well-scoped system with a well-scoped lookup as a
  `WellScopedSystem`, which is the supplied shape and constraints with the proof of (S1).
- *What is derived here*: sections 1 to 6 and 8. They are about lists and records: no value is
  tested, no pole enters, and no axiom of choice is used.
- *What the pole gives*: `selectors_classification_holds` is #535's
  `constraintCompiler_checked_classification_holds` at a system with a lookup, which is #530's
  classification, which reads #520's theorems. Nothing about `P_sh` is proved again.

**What it proves,** in the order of dependence.
1. *Tuples as records* (`tupleRecord_map`, `eq_map_tupleRecord`, `tupleRecord_lt`,
   `select_congr`, `mem_sourceSlots`): a record's tuple on a scope reads back as the record; an
   assignment of allowed values to distinct coordinates is the tuple of its own record, which is
   in range. With two facts on lists, `eq_of_map_eq_of_nodup` and `filter_eq_nil_of_forall`.
2. *The constraints' shape* (`filtered_shape`, `Lookup.rowConstraint_shape`,
   `Lookup.validConstraint_shape`): a relation listed by filtering the assignments of distinct
   coordinates has no row twice, rows that are assignments, and is its own aliased form (#530's
   `LocalConstraint.alias_eq_self`).
3. *(S2)* `selectors_row_iff_holds`: `Lookup.mem_rowScope`, `Lookup.rowConstraint_holds_iff` and
   `Lookup.rowConstraint_holds_iff_of_range`.
4. *(S1)* `selectors_wellScoped_holds`: `Lookup.constraints_wellScoped_iff`, through
   `Lookup.rowConstraint_wellScoped_iff` and `Lookup.validConstraint_wellScoped_iff`;
   `Lookup.validate_iff`, through `sourceTyped_iff`; `Lookup.Valid.wellScoped`; and
   `Lookup.system`. #535's validation and checked compiler by `RecordShape.validate_iff` and
   `RecordShape.compileChecked_eq_ok_iff`.
5. *(S3)* `selectors_lookup_iff_holds`: `Lookup.validConstraint_holds_iff`,
   `Lookup.constraints_hold_iff`, `Lookup.inGraph_iff_valueAt` (through `Lookup.rowAt_eq_some`
   and `eq_of_map_eq_of_nodup`) and `Lookup.output_determined`.
6. *A row out of range* `selectors_outOfRange_holds`: `Lookup.forbidden_rowConstraint_eq_nil` and
   `Lookup.rowConstraint_holds_iff_of_const`.
7. *(S4)* `selectors_admitted_holds` and `selectors_classification_holds`: #535's two checked
   theorems at the system with the lookup, read through `Lookup.satisfies_value_iff`,
   `Lookup.satisfies_iff` and `value_eq_iff_of_range`.
8. *(S5)* `selectors_added_holds`: the placed record is in range (`Lookup.place_lt`), has the
   row's tuple (`Lookup.map_place_selectors`), satisfies the system's constraints
   (`Lookup.holds_place`) and is in the graph (`Lookup.inGraph_place`); a record of the system
   with the lookup is itself placed at its row (`Lookup.place_self`); two placed records have one
   value iff their rows are equal and the records agree off the lookup's fields
   (`Lookup.value_place_eq_iff`); and the count (`Lookup.admitted_values`, through
   `nodup_flatMap_of_pairwise` and `length_flatMap_of_length`).

**Source contract.** As in `CaseTyped.Selectors`: H8-15 (#58 record 7342327667), §c, l. 29, and
§a, l. 13; the review of #530 (review 6164795280), item 10; the review of #535 (review
6166690965), items 1 and 9; the review of #540 (review 6170157907), items 3 and 8 (b). And
#530's, #535's and #540's theorems, used as stated: `slotValue_map`,
`mem_of_slotValue_eq_some`, `mem_distinctCoordinates`, `nodup_distinctCoordinates`,
`map_mem_tuplesBelow`, `lt_of_slotValue_of_mem_tuplesBelow`,
`eq_map_of_mem_tuplesBelow`, `nodup_tuplesBelow`, `LocalConstraint.alias_eq_self`,
`RecordShape.satisfies_value_iff`, `RecordShape.value_eq_iff`, `RecordShape.eq_of_value_eq`,
`constraintCompiler_admitted_iff_holds`, `RecordShape.validate_iff`,
`RecordShape.compileChecked_eq_ok_iff`, `constraintCompiler_checked_admitted_holds`,
`constraintCompiler_checked_classification_holds` and `CentralLaws.lt_of_map_mem_tuplesBelow`.

**What is not claimed.**
- Anything about the pole beyond #535's theorems, which are used as stated.
- That a stellar variable indexes a field: a selector is a field of the record, and the branching
  is enumerated.
- Valid coherence of a mathematical structure: every theorem is about a supplied lookup on a
  supplied shape, and none reads a table of #540.
- Minimality, deduplication, or a bound that is polynomial in a scope's arity.
- Anything about dependent or higher types, identity types or univalence; any comparison with the
  table category, the restricted category or pseudofunctors.

**Choices made here.**
- *Every relation is read through `tupleRecord`*: a row of a relation on distinct coordinates is
  the tuple of its own record, so the test on a record's tuple is the test on the record.
- *That a selector tuple is a row's is decided* on lists of numbers, so no proof here uses an
  axiom of choice; `omega` is not used, and core's `List.filter_eq_nil_iff`, which uses
  `Classical.choice`, is replaced by `filter_eq_nil_of_forall`.
- *`Lookup.system` is defined here*, not in the specification, because its third field is the
  proof of (S1); the specification states that such a system exists.
- *The count is proved on lists*: the placed records of a list of records and of the rows, with
  no repetition by `nodup_flatMap_of_pairwise`.

**Choice.** One theorem uses `Classical.choice`: `selectors_classification_holds`, through #535's
classification, which uses it through #520's theorems on the pole. Every other declaration uses
at most `propext` and `Quot.sound`: `selectors_wellScoped_holds`, `selectors_row_iff_holds`,
`selectors_lookup_iff_holds`, `selectors_outOfRange_holds`, `selectors_admitted_holds` and
`selectors_added_holds` among them.

**Ledger** (plan §4). Scope: base. Generated here: the seven `_holds` theorems, each with its
statement's row, which is now proved (G1.rel, given S0.* and L.encoding). Support, proved: the
lemmas on tuples, on the constraints, on the validation and on the placed records (L.encoding),
`value_eq_iff_of_range` (S0.pres), and `Lookup.admitted_values` (L.encoding); and the definition
`Lookup.system` (L.encoding). Supplied here: nothing.

**Imports.** `CaseTyped.Selectors`, for the statements and the supplied definitions;
`CaseTyped.CentralLawProofs`, for `CentralLaws.lt_of_map_mem_tuplesBelow`, and through it the
checked layer, `CaseTyped.ConstraintCompilerCheckedProofs`, for #535's theorems, and
`CaseTyped.ConstraintCompilerProofs`, for #530's. No calibration module is imported, and nothing
of the restricted category or of the arrow category.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace Selectors

/-! ## 1. Tuples as records -/

/-- **A record's tuple reads back as the record** (support; ledger L.encoding): on a coordinate
of the scope. -/
theorem tupleRecord_map (a : Nat → Nat) {J : List Nat} {i : Nat} (hi : i ∈ J) :
    tupleRecord J (J.map a) i = a i := by
  show (slotValue J (J.map a) i).getD 0 = a i
  rw [slotValue_map a hi]
  rfl

/-- **A record's tuple reads back as the record, on a list of the scope's coordinates** (support;
ledger L.encoding). -/
theorem map_tupleRecord_map (a : Nat → Nat) {J K : List Nat} (h : ∀ i ∈ K, i ∈ J) :
    K.map (tupleRecord J (J.map a)) = K.map a :=
  List.map_congr_left fun i hi => tupleRecord_map a (h i hi)

/-- **An assignment to distinct coordinates is the tuple of its own record** (support; ledger
L.encoding): #530's `eq_map_of_mem_tuplesBelow`. -/
theorem eq_map_tupleRecord {sz : Nat → Nat} {J u : List Nat} (hJ : J.Nodup)
    (hu : u ∈ tuplesBelow (J.map sz)) : u = J.map (tupleRecord J u) :=
  eq_map_of_mem_tuplesBelow hJ hu fun i k hik => by
    show (slotValue J u i).getD 0 = k
    rw [hik]
    rfl

/-- **The record of an assignment of allowed values is in range on the scope** (support; ledger
L.encoding). -/
theorem tupleRecord_lt {sz : Nat → Nat} {J u : List Nat} (hJ : J.Nodup)
    (hu : u ∈ tuplesBelow (J.map sz)) : ∀ i ∈ J, tupleRecord J u i < sz i := by
  have hu' : J.map (tupleRecord J u) ∈ tuplesBelow (J.map sz) := by
    rw [← eq_map_tupleRecord hJ hu]
    exact hu
  exact CentralLaws.lt_of_map_mem_tuplesBelow hu'

/-- **The coordinate that a source reads** (support; ledger L.encoding). -/
theorem mem_sourceSlots {v : FieldSource} {i : Nat} : i ∈ sourceSlots v ↔ v = .coord i := by
  cases v with
  | coord j =>
      show i ∈ [j] ↔ _
      rw [List.mem_singleton]
      exact ⟨fun e => by rw [e], fun e => (FieldSource.coord.inj e).symm⟩
  | const k => exact ⟨fun h => absurd h List.not_mem_nil, fun e => nomatch e⟩

/-- **The selected value depends on the selected coordinate only** (support; ledger
L.encoding). -/
theorem select_congr {v : FieldSource} {a b : Nat → Nat} (h : ∀ i ∈ sourceSlots v, a i = b i) :
    select v a = select v b := by
  cases v with
  | coord i => exact h i List.mem_cons_self
  | const k => rfl

/-- **A map that is injective on a list** (support; ledger L.encoding): when the images have no
repetition, two members with one image are equal. -/
theorem eq_of_map_eq_of_nodup {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | z :: l, hnd, x, y, hx, hy, e => by
      obtain ⟨hz, hl⟩ := List.nodup_cons.mp (show (f z :: l.map f).Nodup from hnd)
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact absurd (e ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hz
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd (e ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hz
        · exact eq_of_map_eq_of_nodup hl hx' hy' e

/-- **A filter that no element passes lists nothing** (support; ledger L.encoding), with no axiom
of choice, which core's `List.filter_eq_nil_iff` uses. -/
theorem filter_eq_nil_of_forall {α : Type} {p : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, ¬ p x = true) → l.filter p = []
  | [], _ => rfl
  | x :: l, h => by
      rw [List.filter_cons_of_neg (h x List.mem_cons_self)]
      exact filter_eq_nil_of_forall fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **Two records in range have one value iff they agree at every coordinate** (support; ledger
S0.pres): #530's `RecordShape.value_eq_iff`, the two being in range. -/
theorem value_eq_iff_of_range (S : RecordShape) {a b : Nat → Nat}
    (ha : ∀ i, i < S.arity → a i < S.size i) (hb : ∀ i, i < S.arity → b i < S.size i) :
    S.value a = S.value b ↔ ∀ i, i < S.arity → a i = b i := by
  rw [RecordShape.value_eq_iff]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [Nat.min_eq_left (Nat.le_of_lt (ha i hi)), Nat.min_eq_left (Nat.le_of_lt (hb i hi))]

/-! ## 2. The constraints' shape -/

/-- **A relation listed by filtering the assignments of distinct coordinates** (support; ledger
L.encoding; H8-15a, l. 13): it has no row twice, its rows are assignments of allowed values to
the scope, and the constraint is its own aliased form, *an equality of constraints* (#530's
`LocalConstraint.alias_eq_self`). -/
theorem filtered_shape (S : RecordShape) {J : List Nat} (hJ : J.Nodup) (p : List Nat → Bool) :
    ((S.assignments J).filter p).Nodup ∧
      (∀ u ∈ (S.assignments J).filter p, u ∈ S.assignments J) ∧
      (⟨J, (S.assignments J).filter p⟩ : LocalConstraint).alias = ⟨J, (S.assignments J).filter p⟩ :=
  ⟨List.Pairwise.filter _ (nodup_tuplesBelow _), fun _ hu => (List.mem_filter.mp hu).1,
    LocalConstraint.alias_eq_self hJ fun s hs =>
      ⟨tupleRecord J s, eq_map_tupleRecord hJ (List.mem_filter.mp hs).1⟩⟩

namespace Lookup

/-- **The shape of a row's constraint** (support; ledger L.encoding; H8-15a, l. 13; the review of
#530, item 10, "aliasing before complement enumeration"): no coordinate twice, no row twice, rows
that are assignments of allowed values, and its own aliased form. -/
theorem rowConstraint_shape (S : RecordShape) (L : Lookup) (r : Row) :
    (L.rowConstraint S r).scope.Nodup ∧ (L.rowConstraint S r).allowed.Nodup ∧
      (∀ u ∈ (L.rowConstraint S r).allowed, u ∈ S.assignments (L.rowConstraint S r).scope) ∧
      (L.rowConstraint S r).alias = L.rowConstraint S r :=
  ⟨nodup_distinctCoordinates _, filtered_shape S (nodup_distinctCoordinates _) _⟩

/-- **The shape of the constraint on the selectors** (support; ledger L.encoding). -/
theorem validConstraint_shape (S : RecordShape) (L : Lookup) :
    (L.validConstraint S).scope.Nodup ∧ (L.validConstraint S).allowed.Nodup ∧
      (∀ u ∈ (L.validConstraint S).allowed, u ∈ S.assignments (L.validConstraint S).scope) ∧
      (L.validConstraint S).alias = L.validConstraint S :=
  ⟨nodup_distinctCoordinates _, filtered_shape S (nodup_distinctCoordinates _) _⟩

/-- **A property of the lookup's constraints** (support; ledger L.encoding): it holds of all of
them iff it holds of each row's and of the one on the selectors. -/
theorem forall_constraints_iff (S : RecordShape) (L : Lookup) (P : LocalConstraint → Prop) :
    (∀ c ∈ L.constraints S, P c) ↔
      (∀ r ∈ L.rows, P (L.rowConstraint S r)) ∧ P (L.validConstraint S) := by
  show (∀ c ∈ L.rows.map (L.rowConstraint S) ++ [L.validConstraint S], P c) ↔ _
  rw [List.forall_mem_append, List.forall_mem_map]
  exact and_congr Iff.rfl
    ⟨fun h => h _ (List.mem_singleton.mpr rfl), fun h c hc => by
      rw [List.mem_singleton.mp hc]
      exact h⟩

/-! ## 3. A row's constraint means its branch (S2) -/

/-- **The scope of a row's constraint** (support; ledger L.encoding; H8-15c, l. 29): the
selectors, the output and the selected coordinate. -/
theorem mem_rowScope (L : Lookup) (r : Row) (i : Nat) :
    i ∈ L.rowScope r ↔ i ∈ L.selectors ∨ i = L.output ∨ r.value = .coord i := by
  show i ∈ distinctCoordinates (L.selectors ++ L.output :: sourceSlots r.value) ↔ _
  rw [mem_distinctCoordinates, List.mem_append, List.mem_cons, mem_sourceSlots]

/-- **A row's constraint holds iff the assignment is in range on the scope and the branch holds**
(support; ledger L.encoding; #58 record 7342327667, H8-15c, l. 29: "forbidden cylinders fixing s,
q and that coordinate when q≠r_i(s)"): the assignment's tuple on the scope is an assignment of
allowed values iff it is in range there, and the relation's test on that tuple is the branch,
read on the assignment (`tupleRecord_map`). -/
theorem rowConstraint_holds_iff (S : RecordShape) (L : Lookup) (r : Row) (a : Nat → Nat) :
    (L.rowConstraint S r).Holds a ↔
      (∀ i ∈ (L.rowConstraint S r).scope, a i < S.size i) ∧
        (L.selectors.map a ≠ r.tuple ∨ a L.output = select r.value a) := by
  have hsel : L.selectors.map (tupleRecord (L.rowScope r) ((L.rowScope r).map a)) =
      L.selectors.map a :=
    map_tupleRecord_map a fun i hi => (L.mem_rowScope r i).mpr (.inl hi)
  have hout : tupleRecord (L.rowScope r) ((L.rowScope r).map a) L.output = a L.output :=
    tupleRecord_map a ((L.mem_rowScope r _).mpr (.inr (.inl rfl)))
  have hval : select r.value (tupleRecord (L.rowScope r) ((L.rowScope r).map a)) =
      select r.value a :=
    select_congr fun i hi =>
      tupleRecord_map a ((L.mem_rowScope r i).mpr (.inr (.inr (mem_sourceSlots.mp hi))))
  show (L.rowScope r).map a ∈ (S.assignments (L.rowScope r)).filter (fun u =>
      decide (L.selectors.map (tupleRecord (L.rowScope r) u) ≠ r.tuple ∨
        tupleRecord (L.rowScope r) u L.output =
          select r.value (tupleRecord (L.rowScope r) u))) ↔
    (∀ i ∈ L.rowScope r, a i < S.size i) ∧ _
  rw [List.mem_filter, decide_eq_true_iff, hsel, hout, hval]
  exact and_congr ⟨CentralLaws.lt_of_map_mem_tuplesBelow, map_mem_tuplesBelow⟩ Iff.rfl

/-- **The scope of a row of a well-scoped lookup is within the shape** (support; ledger
L.encoding). -/
theorem rowScope_lt {S : RecordShape} {L : Lookup} (hw : L.WellScoped S) {r : Row}
    (hr : r ∈ L.rows) : ∀ i ∈ L.rowScope r, i < S.arity := by
  intro i hi
  rcases (L.mem_rowScope r i).mp hi with h | h | h
  · exact hw.1 i h
  · rw [h]
    exact (hw.2 r hr).1
  · exact (hw.2 r hr).2 i (mem_sourceSlots.mpr h)

/-- **For a row of a well-scoped lookup and a record in range, the constraint holds iff the
branch does** (support; ledger L.encoding; H8-15c, l. 29): the selectors are not the row's tuple,
or the output is the selected value. -/
theorem rowConstraint_holds_iff_of_range {S : RecordShape} {L : Lookup} (hw : L.WellScoped S)
    {r : Row} (hr : r ∈ L.rows) {a : Nat → Nat} (ha : ∀ i, i < S.arity → a i < S.size i) :
    (L.rowConstraint S r).Holds a ↔
      (L.selectors.map a ≠ r.tuple ∨ a L.output = select r.value a) :=
  (L.rowConstraint_holds_iff S r a).trans
    ⟨fun h => h.2, fun h => ⟨fun i hi => ha i (rowScope_lt hw hr i hi), h⟩⟩

end Lookup

end Selectors

/-- **(S2) A row's constraint means its branch, proved** (generated; ledger G1.rel, given S0.*
and L.encoding; H8-15c, l. 29): `selectors_row_iff`, clause by clause:
`Selectors.Lookup.mem_rowScope`, `Selectors.Lookup.rowConstraint_holds_iff` and
`Selectors.Lookup.rowConstraint_holds_iff_of_range`. No axiom of choice. -/
theorem selectors_row_iff_holds : selectors_row_iff := fun S L r =>
  ⟨L.mem_rowScope r, L.rowConstraint_holds_iff S r,
    fun hw hr _ ha => Selectors.Lookup.rowConstraint_holds_iff_of_range hw hr ha⟩

namespace Selectors

/-! ## 4. The lookup's constraints are well-scoped exactly when the lookup is (S1) -/

/-- **The check that a value is typed decides it** (support; ledger L.encoding). -/
theorem sourceTyped_iff (S : RecordShape) (out : Nat) (v : FieldSource) :
    sourceTyped S out v = true ↔ SourceTyped S out v := by
  cases v with
  | coord i =>
      show (decide (i < S.arity) && decide (i ≠ out) && decide (S.size i ≤ S.size out)) = true ↔
        i < S.arity ∧ i ≠ out ∧ S.size i ≤ S.size out
      rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff,
        decide_eq_true_iff]
      exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩
  | const k => exact decide_eq_true_iff

/-- **A typed value is not the output itself** (support; ledger L.encoding). -/
theorem SourceTyped.ne_output {S : RecordShape} {out : Nat} {v : FieldSource}
    (h : SourceTyped S out v) : v ≠ .coord out := by
  cases v with
  | coord i => exact fun e => h.2.1 (FieldSource.coord.inj e)
  | const k => exact fun e => nomatch e

namespace Lookup

/-- **A row's constraint is well-scoped iff the selectors, the output and the selected coordinate
are coordinates of the shape** (support; ledger L.encoding; H8-15a, l. 7, "scope J⊆I"). -/
theorem rowConstraint_wellScoped_iff (S : RecordShape) (L : Lookup) (r : Row) :
    (L.rowConstraint S r).WellScoped S ↔
      (∀ i ∈ L.selectors, i < S.arity) ∧ L.output < S.arity ∧
        ∀ i ∈ sourceSlots r.value, i < S.arity := by
  constructor
  · intro h
    exact ⟨fun i hi => h i ((L.mem_rowScope r i).mpr (.inl hi)),
      h _ ((L.mem_rowScope r _).mpr (.inr (.inl rfl))),
      fun i hi => h i ((L.mem_rowScope r i).mpr (.inr (.inr (mem_sourceSlots.mp hi))))⟩
  · rintro ⟨h₁, h₂, h₃⟩ i hi
    rcases (L.mem_rowScope r i).mp hi with h | h | h
    · exact h₁ i h
    · rw [h]
      exact h₂
    · exact h₃ i (mem_sourceSlots.mpr h)

/-- **The constraint on the selectors is well-scoped iff the selectors are coordinates of the
shape** (support; ledger L.encoding). -/
theorem validConstraint_wellScoped_iff (S : RecordShape) (L : Lookup) :
    (L.validConstraint S).WellScoped S ↔ ∀ i ∈ L.selectors, i < S.arity :=
  ⟨fun h i hi => h i (mem_distinctCoordinates.mpr hi),
    fun h i hi => h i (mem_distinctCoordinates.mp hi)⟩

/-- **The lookup's constraints are well-scoped iff the lookup is** (support; ledger L.encoding;
the review of #535, item 9, "checked scope/range semantics"): the side conditions of (S1), and no
other. -/
theorem constraints_wellScoped_iff (S : RecordShape) (L : Lookup) :
    (∀ c ∈ L.constraints S, c.WellScoped S) ↔ L.WellScoped S := by
  rw [L.forall_constraints_iff S fun c => c.WellScoped S]
  constructor
  · rintro ⟨hrows, hvalid⟩
    exact ⟨(L.validConstraint_wellScoped_iff S).mp hvalid,
      fun r hr => ((L.rowConstraint_wellScoped_iff S r).mp (hrows r hr)).2⟩
  · rintro ⟨hsel, hrows⟩
    exact ⟨fun r hr => (L.rowConstraint_wellScoped_iff S r).mpr ⟨hsel, hrows r hr⟩,
      (L.validConstraint_wellScoped_iff S).mpr hsel⟩

/-- **A valid lookup is well-scoped** (support; ledger L.encoding). -/
theorem Valid.wellScoped {S : RecordShape} {L : Lookup} (hv : L.Valid S) : L.WellScoped S :=
  ⟨hv.1, fun r hr => ⟨hv.2.1, fun i hi => by
    have ht := hv.2.2.2.2.2.2 r hr
    rw [mem_sourceSlots.mp hi] at ht
    exact ht.1⟩⟩

/-- **The validation decides validity** (support; ledger L.encoding; the review of #530, item 3,
"decidable validation and an iff"). -/
theorem validate_iff (S : RecordShape) (L : Lookup) : L.validate S = true ↔ L.Valid S := by
  show (L.selectors.all (fun i => decide (i < S.arity)) && decide (L.output < S.arity) &&
      decide L.selectors.Nodup && decide (L.output ∉ L.selectors) &&
      L.rows.all (fun r => decide (r.tuple ∈ S.assignments L.selectors)) &&
      decide (L.rows.map Row.tuple).Nodup &&
      L.rows.all fun r => sourceTyped S L.output r.value) = true ↔ _
  constructor
  · intro h
    obtain ⟨h, h₇⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h, h₆⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h, h₅⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h, h₄⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨fun i hi => of_decide_eq_true (List.all_eq_true.mp h₁ i hi), of_decide_eq_true h₂,
      of_decide_eq_true h₃, of_decide_eq_true h₄,
      fun r hr => of_decide_eq_true (List.all_eq_true.mp h₅ r hr), of_decide_eq_true h₆,
      fun r hr => (sourceTyped_iff S L.output r.value).mp (List.all_eq_true.mp h₇ r hr)⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨List.all_eq_true.mpr fun i hi => decide_eq_true (h₁ i hi), decide_eq_true h₂⟩,
        decide_eq_true h₃⟩, decide_eq_true h₄⟩,
        List.all_eq_true.mpr fun r hr => decide_eq_true (h₅ r hr)⟩, decide_eq_true h₆⟩,
      List.all_eq_true.mpr fun r hr => (sourceTyped_iff S L.output r.value).mpr (h₇ r hr)⟩

/-- **A well-scoped system with a well-scoped lookup has well-scoped constraints** (support;
ledger L.encoding). -/
theorem wellScoped_append {S : RecordShape} {cs : List LocalConstraint} {L : Lookup}
    (hcs : ∀ c ∈ cs, c.WellScoped S) (hw : L.WellScoped S) :
    ∀ c ∈ cs ++ L.constraints S, c.WellScoped S :=
  List.forall_mem_append.mpr ⟨hcs, (L.constraints_wellScoped_iff S).mpr hw⟩

/-- **A well-scoped system with a well-scoped lookup, a `WellScopedSystem`** (support; ledger
L.encoding; the review of #530, item 3, "make the safe entry point take a well-scoped system";
the review of #535, item 1, "a checked constructor returning WellScopedSystem"): the system's
shape, its constraints followed by the lookup's, and the proof that each reads coordinates of the
shape only. It is supplied data with a proof about it, the input of #535's checked compiler. -/
def system (L : Lookup) (A : WellScopedSystem) (hw : L.WellScoped A.shape) : WellScopedSystem :=
  ⟨A.shape, A.constraints ++ L.constraints A.shape, wellScoped_append A.wellScoped hw⟩

end Lookup

end Selectors

/-- **(S1) The lookup's constraints are well-scoped exactly when the lookup is, proved**
(generated; ledger G1.rel, given S0.* and L.encoding; the review of #530, item 3; the review of
#535, item 9): `selectors_wellScoped`. The validation decides validity
(`Selectors.Lookup.validate_iff`), and a valid lookup is well-scoped
(`Selectors.Lookup.Valid.wellScoped`); the constraints are well-scoped iff the lookup is
(`Selectors.Lookup.constraints_wellScoped_iff`), so #535's validation and checked compiler
succeed iff it is (`RecordShape.validate_iff`, `RecordShape.compileChecked_eq_ok_iff`); each
constraint has the stated shape (`Selectors.Lookup.rowConstraint_shape`,
`Selectors.Lookup.validConstraint_shape`); and the system with the lookup is
`Selectors.Lookup.system`. No axiom of choice. -/
theorem selectors_wellScoped_holds : selectors_wellScoped := fun S L =>
  ⟨L.validate_iff S, Selectors.Lookup.Valid.wellScoped, L.constraints_wellScoped_iff S,
    (RecordShape.validate_iff S _).trans (L.constraints_wellScoped_iff S),
    ⟨fun ⟨F, hF⟩ =>
        (L.constraints_wellScoped_iff S).mp ((S.compileChecked_eq_ok_iff _ F).mp hF).1,
      fun hw => ⟨_, (S.compileChecked_eq_ok_iff _ _).mpr
        ⟨(L.constraints_wellScoped_iff S).mpr hw, rfl⟩⟩⟩,
    (L.forall_constraints_iff S _).mpr
      ⟨fun r _ => L.rowConstraint_shape S r, L.validConstraint_shape S⟩,
    fun cs hcs hw =>
      ⟨⟨L.system ⟨S, cs, hcs⟩ hw, rfl, rfl⟩,
        (S.compileChecked_eq_ok_iff _ _).mpr
          ⟨Selectors.Lookup.wellScoped_append hcs hw, rfl⟩⟩⟩

namespace Selectors

namespace Lookup

/-! ## 5. The lookup means the function it tabulates (S3) -/

/-- **The constraint on the selectors holds iff the selector tuple has a row** (support; ledger
L.encoding; #58 record 7342327667, H8-15c, l. 29: "reject ill-typed choices by separate guards"),
the assignment being in range on the selectors. -/
theorem validConstraint_holds_iff (S : RecordShape) (L : Lookup) (a : Nat → Nat) :
    (L.validConstraint S).Holds a ↔
      (∀ i ∈ L.selectors, a i < S.size i) ∧ L.selectors.map a ∈ L.rows.map Row.tuple := by
  have hsel : L.selectors.map (tupleRecord L.validScope (L.validScope.map a)) =
      L.selectors.map a :=
    map_tupleRecord_map a fun i hi => mem_distinctCoordinates.mpr hi
  show L.validScope.map a ∈ (S.assignments L.validScope).filter (fun u =>
      decide (L.selectors.map (tupleRecord L.validScope u) ∈ L.rows.map Row.tuple)) ↔ _
  rw [List.mem_filter, decide_eq_true_iff, hsel]
  exact and_congr
    ⟨fun h i hi => CentralLaws.lt_of_map_mem_tuplesBelow h i (mem_distinctCoordinates.mpr hi),
      fun h => map_mem_tuplesBelow fun i hi => h i (mem_distinctCoordinates.mp hi)⟩ Iff.rfl

/-- **On a record in range, the constraints of a well-scoped lookup hold iff the record is in
the lookup's graph** (support; ledger L.encoding; H8-15c, l. 29: "their complement is exactly the
required relation"). That a selector tuple is a row's is decided. -/
theorem constraints_hold_iff {S : RecordShape} {L : Lookup} (hw : L.WellScoped S)
    {a : Nat → Nat} (ha : ∀ i, i < S.arity → a i < S.size i) :
    (∀ c ∈ L.constraints S, c.Holds a) ↔ L.InGraph a := by
  rw [L.forall_constraints_iff S fun c => c.Holds a, L.validConstraint_holds_iff S a]
  constructor
  · rintro ⟨hrows, -, hvalid⟩
    obtain ⟨r, hr, e⟩ := List.mem_map.mp hvalid
    exact ⟨⟨r, hr, e⟩, fun r' hr' e' =>
      ((rowConstraint_holds_iff_of_range hw hr' ha).mp (hrows r' hr')).elim
        (fun hne => absurd e'.symm hne) id⟩
  · rintro ⟨⟨r, hr, e⟩, hall⟩
    refine ⟨fun r' hr' => (rowConstraint_holds_iff_of_range hw hr' ha).mpr ?_,
      fun i hi => ha i (hw.1 i hi), List.mem_map.mpr ⟨r, hr, e⟩⟩
    by_cases e' : L.selectors.map a = r'.tuple
    · exact .inr (hall r' hr' e'.symm)
    · exact .inl e'

/-- **The row of a selector tuple is a row of the table at that tuple** (support; ledger
L.encoding). -/
theorem rowAt_eq_some {L : Lookup} {s : List Nat} {r : Row} (h : L.rowAt s = some r) :
    r ∈ L.rows ∧ r.tuple = s :=
  ⟨List.mem_of_find?_eq_some h,
    of_decide_eq_true (List.find?_some (p := fun r : Row => decide (r.tuple = s)) h)⟩

/-- **When no tuple has two rows, a record is in the graph iff the tabulated function gives its
output** (support; ledger L.encoding; H8-15c, l. 29, "A lookup like q=b_u(h)"). -/
theorem inGraph_iff_valueAt {L : Lookup} (hnd : (L.rows.map Row.tuple).Nodup) (a : Nat → Nat) :
    L.InGraph a ↔ L.valueAt a = some (a L.output) := by
  constructor
  · rintro ⟨⟨r, hr, e⟩, hall⟩
    show (L.rowAt (L.selectors.map a)).map (fun r => select r.value a) = some (a L.output)
    cases h : L.rowAt (L.selectors.map a) with
    | none => exact absurd (decide_eq_true e) (List.find?_eq_none.mp h r hr)
    | some r₀ =>
        obtain ⟨hr₀, e₀⟩ := rowAt_eq_some h
        show some (select r₀.value a) = some (a L.output)
        rw [hall r₀ hr₀ e₀]
  · intro h
    obtain ⟨r₀, h₀, hval⟩ := Option.map_eq_some_iff.mp
      (show (L.rowAt (L.selectors.map a)).map (fun r => select r.value a) = some (a L.output)
        from h)
    obtain ⟨hr₀, e₀⟩ := rowAt_eq_some h₀
    refine ⟨⟨r₀, hr₀, e₀⟩, fun r hr e => ?_⟩
    rw [eq_of_map_eq_of_nodup hnd hr hr₀ (e.trans e₀.symm)]
    exact hval.symm

/-- **The output is determined by the rest of the record** (support; ledger L.encoding; H8-15d,
l. 36, "one q for each record/selector triple"): when the output is no selector and no row
selects the output itself, two records in the graph that agree at every other coordinate agree at
the output. -/
theorem output_determined {L : Lookup} (hout : L.output ∉ L.selectors)
    (hval : ∀ r ∈ L.rows, r.value ≠ .coord L.output) {a a' : Nat → Nat} (h : L.InGraph a)
    (h' : L.InGraph a') (hag : ∀ i, i ≠ L.output → a i = a' i) : a L.output = a' L.output := by
  obtain ⟨⟨r, hr, e⟩, hall⟩ := h
  have hsel : L.selectors.map a = L.selectors.map a' :=
    List.map_congr_left fun i hi => hag i fun e' => hout (e' ▸ hi)
  have h₃ : select r.value a = select r.value a' :=
    select_congr fun i hi => hag i fun e' => hval r hr (by rw [mem_sourceSlots.mp hi, e'])
  rw [hall r hr e, h'.2 r hr (e.trans hsel), h₃]

end Lookup

end Selectors

/-- **(S3) The lookup means the function it tabulates, proved** (generated; ledger G1.rel, given
S0.* and L.encoding; H8-15c, l. 29): `selectors_lookup_iff`, clause by clause:
`Selectors.Lookup.validConstraint_holds_iff`, `Selectors.Lookup.constraints_hold_iff`,
`Selectors.Lookup.inGraph_iff_valueAt` with `Selectors.eq_of_map_eq_of_nodup`, and
`Selectors.Lookup.output_determined`. No axiom of choice. -/
theorem selectors_lookup_iff_holds : selectors_lookup_iff := fun S L =>
  ⟨L.validConstraint_holds_iff S,
    fun hw _ ha => Selectors.Lookup.constraints_hold_iff hw ha,
    fun hnd a => ⟨Selectors.Lookup.inGraph_iff_valueAt hnd a, fun _ hr _ hr' e e' =>
      Selectors.eq_of_map_eq_of_nodup hnd hr hr' (e.trans e'.symm)⟩,
    fun hout hval _ _ h h' hag => Selectors.Lookup.output_determined hout hval h h' hag⟩

namespace Selectors

namespace Lookup

/-! ## 6. A row out of range -/

/-- **A row whose tuple is no assignment of allowed values to the selectors forbids nothing**
(support; ledger L.encoding; the review of #535, item 9, "checked scope/range semantics"): every
assignment of allowed values to the row's scope has another selector tuple, so it is listed, and
the row's constraint compiles to no cylinder. -/
theorem forbidden_rowConstraint_eq_nil (S : RecordShape) (L : Lookup) (r : Row)
    (ht : r.tuple ∉ S.assignments L.selectors) : S.forbidden (L.rowConstraint S r) = [] := by
  show ((S.assignments (L.rowScope r)).filter fun u =>
    decide (u ∉ (L.rowConstraint S r).allowed)) = []
  refine filter_eq_nil_of_forall fun u hu hdec => of_decide_eq_true hdec ?_
  refine List.mem_filter.mpr ⟨hu, decide_eq_true (.inl fun e => ht ?_)⟩
  rw [← e]
  exact map_mem_tuplesBelow fun i hi =>
    tupleRecord_lt (nodup_distinctCoordinates _) hu i ((L.mem_rowScope r i).mpr (.inl hi))

/-- **A row whose constant is no allowed value of the output closes its branch** (support; ledger
L.encoding; the review of #535, item 9): its constraint holds iff the assignment is in range on
the scope and its selectors are not the row's tuple. -/
theorem rowConstraint_holds_iff_of_const (S : RecordShape) (L : Lookup) (r : Row) {k : Nat}
    (hk : r.value = .const k) (hle : S.size L.output ≤ k) (a : Nat → Nat) :
    (L.rowConstraint S r).Holds a ↔
      (∀ i ∈ (L.rowConstraint S r).scope, a i < S.size i) ∧ L.selectors.map a ≠ r.tuple := by
  rw [L.rowConstraint_holds_iff S r a]
  refine and_congr_right fun hrange => ⟨fun h => h.elim id fun e => ?_, Or.inl⟩
  have hout := hrange _ ((L.mem_rowScope r _).mpr (.inr (.inl rfl)))
  rw [e, hk] at hout
  exact absurd (Nat.lt_of_lt_of_le hout hle) (Nat.lt_irrefl k)

end Lookup

end Selectors

/-- **What a row out of range compiles to, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; the review of #535, items 1 and 9): `selectors_outOfRange`, by
`Selectors.Lookup.forbidden_rowConstraint_eq_nil` and
`Selectors.Lookup.rowConstraint_holds_iff_of_const`; a valid lookup has no such row, by
definition. No axiom of choice. -/
theorem selectors_outOfRange_holds : selectors_outOfRange := fun S L r =>
  ⟨L.forbidden_rowConstraint_eq_nil S r,
    fun _ hk hle a => L.rowConstraint_holds_iff_of_const S r hk hle a,
    fun hv hr => ⟨hv.2.2.2.2.1 r hr, fun k hk => by
      have ht := hv.2.2.2.2.2.2 r hr
      rw [hk] at ht
      exact ht⟩⟩

namespace Selectors

namespace Lookup

/-! ## 7. Admission and the classification, through #535 (S4) -/

/-- **The value of an assignment satisfies a system with a lookup iff the system with the lookup
admits the assignment** (support; ledger L.encoding): #530's `RecordShape.satisfies_value_iff`,
read through `Lookup.constraints_hold_iff`. -/
theorem satisfies_value_iff {S : RecordShape} {cs : List LocalConstraint} {L : Lookup}
    (hcs : ∀ c ∈ cs, c.WellScoped S) (hw : L.WellScoped S) (a : Nat → Nat) :
    S.Satisfies (cs ++ L.constraints S) (S.value a) ↔ L.Admits S cs a := by
  rw [RecordShape.satisfies_value_iff S (wellScoped_append hcs hw) a]
  exact and_congr_right fun ha =>
    List.forall_mem_append.trans (and_congr_right fun _ => constraints_hold_iff hw ha)

/-- **A value satisfies a system with a lookup iff it is the value of an assignment that the
system with the lookup admits** (support; ledger L.encoding). -/
theorem satisfies_iff {S : RecordShape} {cs : List LocalConstraint} {L : Lookup}
    (hw : L.WellScoped S) (v : Term signature) :
    S.Satisfies (cs ++ L.constraints S) v ↔ ∃ a : Nat → Nat, v = S.value a ∧ L.Admits S cs a := by
  show (∃ a : Nat → Nat, v = S.value a ∧ (∀ i, i < S.arity → a i < S.size i) ∧
    ∀ c ∈ cs ++ L.constraints S, c.Holds a) ↔ _
  exact exists_congr fun a => and_congr_right fun _ => and_congr_right fun ha =>
    List.forall_mem_append.trans (and_congr_right fun _ => constraints_hold_iff hw ha)

end Lookup

end Selectors

/-- **(S4) Admission, through #535, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; H8-15a, l. 9; the review of #535, item 9): `selectors_admitted`. The checked compiler
succeeds (`RecordShape.compileChecked_eq_ok_iff`, the system with the lookup being well-scoped);
on that success #535's `constraintCompiler_checked_admitted_holds` reads admission as
satisfaction of the system, which `Selectors.Lookup.satisfies_iff` and
`Selectors.Lookup.satisfies_value_iff` read as the lookup's graph. Nothing about the pole, and no
axiom of choice. -/
theorem selectors_admitted_holds : selectors_admitted := fun S cs L hcs hw =>
  have hok : S.compileChecked (cs ++ L.constraints S) = .ok (S.compile (cs ++ L.constraints S)) :=
    (S.compileChecked_eq_ok_iff _ _).mpr ⟨Selectors.Lookup.wellScoped_append hcs hw, rfl⟩
  have hadm := (constraintCompiler_checked_admitted_holds.1 S _ _ hok).1
  ⟨_, hok, fun v => (hadm v).trans (Selectors.Lookup.satisfies_iff hw v),
    fun a => (hadm _).trans (Selectors.Lookup.satisfies_value_iff hcs hw a)⟩

/-- **(S4) The classification, through #535, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; H8-15a, ll. 9 and 11; the review of #535, item 9): `selectors_classification`. The
checked compiler succeeds; on that success #535's
`constraintCompiler_checked_classification_holds` gives the five clauses for the satisfying
values, which `Selectors.Lookup.satisfies_iff` reads as the values of the admitted records, and
`Selectors.value_eq_iff_of_range` reads equality of values as agreement at every coordinate.
*What the pole gives is #520's*, through #530 and #535; nothing about it is proved here. It uses
`Classical.choice`, as they do. -/
theorem selectors_classification_holds : selectors_classification := by
  intro S cs L hcs hw
  have hok : S.compileChecked (cs ++ L.constraints S) =
      .ok (S.compile (cs ++ L.constraints S)) :=
    (S.compileChecked_eq_ok_iff _ _).mpr ⟨Selectors.Lookup.wellScoped_append hcs hw, rfl⟩
  refine ⟨_, hok, fun o => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
    constraintCompiler_checked_classification_holds S _ _ hok o
  refine ⟨fun a ha => h₁ _ ((Selectors.Lookup.satisfies_value_iff hcs hw a).mpr ha),
    fun Φ hΦ => ?_, fun a a' ha ha' => ?_, fun Φ => ?_, ?_⟩
  · obtain ⟨v, hv, he⟩ := h₂ Φ hΦ
    obtain ⟨a, rfl, ha⟩ := (Selectors.Lookup.satisfies_iff hw v).mp hv
    exact ⟨a, ha, he⟩
  · exact (h₃ _ _ ((Selectors.Lookup.satisfies_value_iff hcs hw a).mpr ha)
      ((Selectors.Lookup.satisfies_value_iff hcs hw a').mpr ha')).trans
        (Selectors.value_eq_iff_of_range S ha.1 ha'.1)
  · have hpred : (fun (_ : SortCtx genSignature) v =>
          S.Satisfies (cs ++ L.constraints S) v) =
        fun _ v => ∃ a : Nat → Nat, v = S.value a ∧ L.Admits S cs a :=
      funext fun _ => funext fun v => propext (Selectors.Lookup.satisfies_iff hw v)
    rw [← hpred]
    exact h₄ Φ
  · exact h₅.trans ⟨fun ⟨v, hv⟩ =>
        let ⟨a, _, ha⟩ := (Selectors.Lookup.satisfies_iff hw v).mp hv
        ⟨a, ha⟩,
      fun ⟨a, ha⟩ => ⟨_, (Selectors.Lookup.satisfies_value_iff hcs hw a).mpr ha⟩⟩

namespace Selectors

/-! ## 8. A lookup added to a system (S5) -/

/-- **A list of lists without repetition, pairwise disjoint in order, has no element twice when
joined** (support; ledger L.encoding). -/
theorem nodup_flatMap_of_pairwise {α β : Type} {f : α → List β} : ∀ {l : List α},
    (∀ x ∈ l, (f x).Nodup) → l.Pairwise (fun x y => ∀ b ∈ f x, b ∉ f y) → (l.flatMap f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, hf, hp => by
      obtain ⟨hx, hl⟩ := List.pairwise_cons.mp hp
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hf x List.mem_cons_self,
        nodup_flatMap_of_pairwise (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hl, ?_⟩
      intro b hb c hc hbc
      obtain ⟨y, hy, hcy⟩ := List.mem_flatMap.mp hc
      exact hx y hy b hb (hbc ▸ hcy)

/-- **The length of a join of lists of one length** (support; ledger L.encoding). -/
theorem length_flatMap_of_length {α β : Type} {f : α → List β} {n : Nat} : ∀ {l : List α},
    (∀ x ∈ l, (f x).length = n) → (l.flatMap f).length = l.length * n
  | [], _ => (Nat.zero_mul n).symm
  | x :: l, hf => by
      rw [List.flatMap_cons, List.length_append, hf x List.mem_cons_self,
        length_flatMap_of_length fun y hy => hf y (List.mem_cons_of_mem _ hy)]
      show n + l.length * n = (l.length + 1) * n
      rw [Nat.succ_mul, Nat.add_comm]

namespace Lookup

/-- **A coordinate that is no selector keeps the record's value** (support; ledger
L.encoding). -/
theorem withTuple_of_not_mem {L : Lookup} (a : Nat → Nat) (s : List Nat) {i : Nat}
    (hi : i ∉ L.selectors) : L.withTuple a s i = a i := by
  show (slotValue L.selectors s i).getD (a i) = a i
  cases h : slotValue L.selectors s i with
  | none => rfl
  | some k => exact absurd (mem_of_slotValue_eq_some h) hi

/-- **The selectors hold the tuple** (support; ledger L.encoding): for distinct selectors and a
tuple that is an assignment to them. -/
theorem map_withTuple {sz : Nat → Nat} {L : Lookup} (a : Nat → Nat) (hnd : L.selectors.Nodup)
    {s : List Nat} (hs : s ∈ tuplesBelow (L.selectors.map sz)) :
    L.selectors.map (L.withTuple a s) = s :=
  (eq_map_of_mem_tuplesBelow hnd hs fun i k hik => by
    show (slotValue L.selectors s i).getD (a i) = k
    rw [hik]
    rfl).symm

/-- **A tuple that is an assignment gives every selector a value** (support; ledger
L.encoding). -/
theorem exists_slotValue {sz : Nat → Nat} {L : Lookup} (hnd : L.selectors.Nodup) {s : List Nat}
    (hs : s ∈ tuplesBelow (L.selectors.map sz)) {i : Nat} (hi : i ∈ L.selectors) :
    ∃ k, slotValue L.selectors s i = some k := by
  have h := slotValue_map (L.withTuple (fun _ => 0) s) hi
  rw [map_withTuple (fun _ => 0) hnd hs] at h
  exact ⟨_, h⟩

/-- **A record in range with the selectors set to an assignment of allowed values is in range**
(support; ledger L.encoding). -/
theorem withTuple_lt {S : RecordShape} {L : Lookup} {a : Nat → Nat} {s : List Nat}
    (hs : s ∈ S.assignments L.selectors) (ha : ∀ i, i < S.arity → a i < S.size i) :
    ∀ i, i < S.arity → L.withTuple a s i < S.size i := by
  intro i hi
  show (slotValue L.selectors s i).getD (a i) < S.size i
  cases h : slotValue L.selectors s i with
  | none => exact ha i hi
  | some k => exact lt_of_slotValue_of_mem_tuplesBelow hs h

/-- **Setting the selectors to the record's own tuple changes nothing** (support; ledger
L.encoding). -/
theorem withTuple_self (L : Lookup) (a : Nat → Nat) (i : Nat) :
    L.withTuple a (L.selectors.map a) i = a i := by
  show (slotValue L.selectors (L.selectors.map a) i).getD (a i) = a i
  by_cases hi : i ∈ L.selectors
  · rw [slotValue_map a hi]
    rfl
  · exact withTuple_of_not_mem a _ hi

/-- **The placed record at the output** (support; ledger L.encoding). -/
theorem place_output (L : Lookup) (a : Nat → Nat) (r : Row) :
    L.place a r L.output = select r.value (L.withTuple a r.tuple) :=
  ite_eq_left rfl

/-- **The placed record off the output** (support; ledger L.encoding). -/
theorem place_of_ne (L : Lookup) (a : Nat → Nat) (r : Row) {i : Nat} (hi : i ≠ L.output) :
    L.place a r i = L.withTuple a r.tuple i :=
  ite_eq_right hi

/-- **The value that a row selects in the placed record** (support; ledger L.encoding): when the
row does not select the output itself, it is read before the output is set. -/
theorem select_place (L : Lookup) (a : Nat → Nat) {r : Row} (hval : r.value ≠ .coord L.output) :
    select r.value (L.place a r) = select r.value (L.withTuple a r.tuple) :=
  select_congr fun i hi => L.place_of_ne a r fun e => hval (by rw [mem_sourceSlots.mp hi, e])

/-- **The placed record is in range** (support; ledger L.encoding; the review of #535, item 9,
"checked scope/range semantics"): for a valid lookup, a record in range and a row of the
table. The output's value is an allowed constant, or the value of a coordinate with at most as
many allowed values. -/
theorem place_lt {S : RecordShape} {L : Lookup} (hv : L.Valid S) {a : Nat → Nat}
    (ha : ∀ i, i < S.arity → a i < S.size i) {r : Row} (hr : r ∈ L.rows) :
    ∀ i, i < S.arity → L.place a r i < S.size i := by
  intro i hi
  have hs := hv.2.2.2.2.1 r hr
  by_cases ho : i = L.output
  · rw [ho, L.place_output a r]
    have ht := hv.2.2.2.2.2.2 r hr
    cases hval : r.value with
    | coord j =>
        rw [hval] at ht
        exact Nat.lt_of_lt_of_le (withTuple_lt hs ha j ht.1) ht.2.2
    | const k =>
        rw [hval] at ht
        exact ht
  · rw [L.place_of_ne a r ho]
    exact withTuple_lt hs ha i hi

/-- **The placed record has the row's tuple at the selectors** (support; ledger L.encoding). -/
theorem map_place_selectors {S : RecordShape} {L : Lookup} (hv : L.Valid S) (a : Nat → Nat)
    {r : Row} (hr : r ∈ L.rows) : L.selectors.map (L.place a r) = r.tuple :=
  (List.map_congr_left fun _ hi => L.place_of_ne a r fun e => hv.2.2.2.1 (e ▸ hi)).trans
    (map_withTuple a hv.2.2.1 (hv.2.2.2.2.1 r hr))

/-- **A constraint that reads neither a selector nor the output holds of the placed record iff it
holds of the record** (support; ledger L.encoding). -/
theorem holds_place (L : Lookup) (a : Nat → Nat) (r : Row) {c : LocalConstraint}
    (hc : ∀ i ∈ c.scope, i ∉ L.selectors ∧ i ≠ L.output) : c.Holds (L.place a r) ↔ c.Holds a := by
  have hmap : c.scope.map (L.place a r) = c.scope.map a :=
    List.map_congr_left fun i hi =>
      (L.place_of_ne a r (hc i hi).2).trans (withTuple_of_not_mem a _ (hc i hi).1)
  show c.scope.map (L.place a r) ∈ c.allowed ↔ c.scope.map a ∈ c.allowed
  rw [hmap]

/-- **The placed record is in the lookup's graph** (support; ledger L.encoding; H8-15c, l. 29,
"every closed candidate has one selector branch"). -/
theorem inGraph_place {S : RecordShape} {L : Lookup} (hv : L.Valid S) (a : Nat → Nat) {r : Row}
    (hr : r ∈ L.rows) : L.InGraph (L.place a r) := by
  have hsel := map_place_selectors hv a hr
  refine ⟨⟨r, hr, hsel.symm⟩, fun r' hr' e => ?_⟩
  rw [eq_of_map_eq_of_nodup hv.2.2.2.2.2.1 hr' hr (e.trans hsel), L.place_output a r,
    L.select_place a (hv.2.2.2.2.2.2 r hr).ne_output]

/-- **A record in the graph is itself placed at a row of its selector tuple** (support; ledger
L.encoding). -/
theorem place_self {L : Lookup} {a : Nat → Nat} {r : Row} (e : r.tuple = L.selectors.map a)
    (hout : a L.output = select r.value a) : ∀ i, L.place a r i = a i := by
  intro i
  by_cases ho : i = L.output
  · rw [ho, L.place_output a r, e, hout]
    exact select_congr fun j _ => L.withTuple_self a j
  · rw [L.place_of_ne a r ho, e]
    exact L.withTuple_self a i

/-- **Two records that agree off the lookup's fields agree, with the selectors set to a row's
tuple, off the output** (support; ledger L.encoding). -/
theorem withTuple_congr {S : RecordShape} {L : Lookup} (hv : L.Valid S) {a a' : Nat → Nat}
    {r : Row} (hr : r ∈ L.rows)
    (hag : ∀ i, i < S.arity → i ∉ L.selectors → i ≠ L.output → a i = a' i) {j : Nat}
    (hj : j < S.arity) (hjo : j ≠ L.output) :
    L.withTuple a r.tuple j = L.withTuple a' r.tuple j := by
  by_cases hjs : j ∈ L.selectors
  · obtain ⟨k, hk⟩ := exists_slotValue hv.2.2.1 (hv.2.2.2.2.1 r hr) hjs
    show (slotValue L.selectors r.tuple j).getD (a j) =
      (slotValue L.selectors r.tuple j).getD (a' j)
    rw [hk]
    rfl
  · rw [withTuple_of_not_mem a _ hjs, withTuple_of_not_mem a' _ hjs]
    exact hag j hj hjs hjo

/-- **Two placed records have one value iff their rows are equal and the records agree off the
lookup's fields** (support; ledger L.encoding; H8-15d, l. 36, "one q for each record/selector
triple"): for a valid lookup, two records in range and two rows of the table. -/
theorem value_place_eq_iff {S : RecordShape} {L : Lookup} (hv : L.Valid S) {a a' : Nat → Nat}
    (ha : ∀ i, i < S.arity → a i < S.size i) (ha' : ∀ i, i < S.arity → a' i < S.size i)
    {r r' : Row} (hr : r ∈ L.rows) (hr' : r' ∈ L.rows) :
    S.value (L.place a r) = S.value (L.place a' r') ↔
      r = r' ∧ ∀ i, i < S.arity → i ∉ L.selectors → i ≠ L.output → a i = a' i := by
  rw [value_eq_iff_of_range S (place_lt hv ha hr) (place_lt hv ha' hr')]
  constructor
  · intro H
    have htuple : r.tuple = r'.tuple := by
      rw [← map_place_selectors hv a hr, ← map_place_selectors hv a' hr']
      exact List.map_congr_left fun i hi => H i (hv.1 i hi)
    refine ⟨eq_of_map_eq_of_nodup hv.2.2.2.2.2.1 hr hr' htuple, fun i hi hs ho => ?_⟩
    have h := H i hi
    rw [L.place_of_ne a r ho, L.place_of_ne a' r' ho, withTuple_of_not_mem a _ hs,
      withTuple_of_not_mem a' _ hs] at h
    exact h
  · rintro ⟨rfl, hag⟩ i hi
    by_cases ho : i = L.output
    · rw [ho, L.place_output a r, L.place_output a' r]
      have ht := hv.2.2.2.2.2.2 r hr
      refine select_congr fun j hj => ?_
      rw [mem_sourceSlots.mp hj] at ht
      exact withTuple_congr hv hr hag ht.1 ht.2.1
    · rw [L.place_of_ne a r ho, L.place_of_ne a' r ho]
      exact withTuple_congr hv hr hag hi ho

/-- **The admitted values of a system with a lookup, counted** (support; ledger L.encoding;
H8-15d, l. 36): the last clause of `selectors_added`. For a well-scoped system that reads neither
a selector nor the output, a valid lookup, and a list of records that satisfy the system,
pairwise different off the lookup's fields and holding every satisfying record up to those
fields, the values of the records placed at the rows are listed without repetition, as many as
the list's length times the number of rows, and they are the admitted values of the system with
the lookup. About the supplied family and its admitted values only: no pole, and no axiom of
choice. -/
theorem admitted_values {S : RecordShape} {cs : List LocalConstraint} {L : Lookup}
    (hcs : ∀ c ∈ cs, c.WellScoped S) (hv : L.Valid S)
    (hsc : ∀ c ∈ cs, ∀ i ∈ c.scope, i ∉ L.selectors ∧ i ≠ L.output) (R : List (Nat → Nat))
    (hR : ∀ a ∈ R, S.Satisfies cs (S.value a))
    (hpair : R.Pairwise fun a a' =>
      ∃ i, i < S.arity ∧ i ∉ L.selectors ∧ i ≠ L.output ∧ a i ≠ a' i)
    (hcover : ∀ a : Nat → Nat, S.Satisfies cs (S.value a) →
      ∃ b ∈ R, ∀ i, i < S.arity → i ∉ L.selectors → i ≠ L.output → a i = b i) :
    (R.flatMap fun a => L.rows.map fun r => S.value (L.place a r)).Nodup ∧
      (R.flatMap fun a => L.rows.map fun r => S.value (L.place a r)).length =
        R.length * L.rows.length ∧
      ∀ v, GuardAdmitted S.sort (S.guards (cs ++ L.constraints S)) v ↔
        v ∈ R.flatMap fun a => L.rows.map fun r => S.value (L.place a r) := by
  have hw := hv.wellScoped
  have hrange : ∀ {a : Nat → Nat}, S.Satisfies cs (S.value a) →
      ∀ i, i < S.arity → a i < S.size i := fun h => ((S.satisfies_value_iff hcs _).mp h).1
  have hplaced : ∀ {a : Nat → Nat} {r : Row}, S.Satisfies cs (S.value a) → r ∈ L.rows →
      S.Satisfies (cs ++ L.constraints S) (S.value (L.place a r)) := fun {a r} h hr =>
    (satisfies_value_iff hcs hw _).mpr ⟨place_lt hv (hrange h) hr,
      fun c hc => (L.holds_place a r (hsc c hc)).mpr (((S.satisfies_value_iff hcs _).mp h).2 c hc),
      inGraph_place hv a hr⟩
  refine ⟨nodup_flatMap_of_pairwise (fun a ha => ?_) ?_,
    length_flatMap_of_length fun _ _ => List.length_map _, fun v => ?_⟩
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {r r'} hr hr' hne e => hne ?_)
      (List.pairwise_map.mp hv.2.2.2.2.2.1))
    exact congrArg Row.tuple
      ((value_place_eq_iff hv (hrange (hR a ha)) (hrange (hR a ha)) hr hr').mp e).1
  · refine List.Pairwise.imp_of_mem (fun {a a'} ha ha' ⟨i, hi, hs, ho, hne⟩ b hb hb' => ?_) hpair
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    obtain ⟨r', hr', e⟩ := List.mem_map.mp hb'
    exact hne (((value_place_eq_iff hv (hrange (hR a ha)) (hrange (hR a' ha')) hr hr').mp
      e.symm).2 i hi hs ho)
  · rw [(constraintCompiler_admitted_iff_holds S _ (wellScoped_append hcs hw)).1 v,
      List.mem_flatMap]
    constructor
    · rintro ⟨b, rfl, hb, hholds⟩
      have hsat' : S.Satisfies (cs ++ L.constraints S) (S.value b) := ⟨b, rfl, hb, hholds⟩
      obtain ⟨-, hbcs, ⟨r, hr, e⟩, hall⟩ := (satisfies_value_iff hcs hw b).mp hsat'
      have hbsat : S.Satisfies cs (S.value b) := (S.satisfies_value_iff hcs b).mpr ⟨hb, hbcs⟩
      obtain ⟨a, haR, hag⟩ := hcover b hbsat
      refine ⟨a, haR, List.mem_map.mpr ⟨r, hr, ?_⟩⟩
      rw [← (value_place_eq_iff hv hb (hrange (hR a haR)) hr hr).mpr ⟨rfl, hag⟩]
      exact congrArg S.value (funext (place_self e (hall r hr e)))
    · rintro ⟨a, haR, hmem⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
      exact hplaced (hR a haR) hr

end Lookup

end Selectors

/-- **(S5) A lookup added to a system, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; H8-15c, l. 29; H8-15d, l. 36): `selectors_added`, a bijection, clause by clause.
The system with the lookup admits the records that the system admits and that are in the graph
(`Selectors.Lookup.satisfies_value_iff`, #530's `RecordShape.satisfies_value_iff`); a record
placed at a row is one (`Selectors.Lookup.place_lt`, `Selectors.Lookup.holds_place`,
`Selectors.Lookup.inGraph_place`), with the row's tuple
(`Selectors.Lookup.map_place_selectors`); every such record is itself placed at its row
(`Selectors.Lookup.place_self`); two placed records have one value iff their rows are equal and
the records agree off the lookup's fields (`Selectors.Lookup.value_place_eq_iff`); and the count
is `Selectors.Lookup.admitted_values`. No pole, and no axiom of choice. -/
theorem selectors_added_holds : selectors_added := by
  intro S cs L hcs hv hsc
  have hw := hv.wellScoped
  have hrange : ∀ {a : Nat → Nat}, S.Satisfies cs (S.value a) →
      ∀ i, i < S.arity → a i < S.size i := fun h => ((S.satisfies_value_iff hcs _).mp h).1
  refine ⟨fun a => ?_, fun a r hsat hr => ⟨?_, Selectors.Lookup.map_place_selectors hv a hr,
    fun i hs ho => (L.place_of_ne a r ho).trans (Selectors.Lookup.withTuple_of_not_mem a _ hs)⟩,
    fun a hsat => ?_, fun a a' r r' hsat hsat' hr hr' =>
      Selectors.Lookup.value_place_eq_iff hv (hrange hsat) (hrange hsat') hr hr',
    fun R hR hpair hcover => Selectors.Lookup.admitted_values hcs hv hsc R hR hpair hcover⟩
  · rw [Selectors.Lookup.satisfies_value_iff hcs hw a, S.satisfies_value_iff hcs a]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩
  · exact (Selectors.Lookup.satisfies_value_iff hcs hw _).mpr
      ⟨Selectors.Lookup.place_lt hv (hrange hsat) hr,
        fun c hc => (L.holds_place a r (hsc c hc)).mpr
          (((S.satisfies_value_iff hcs _).mp hsat).2 c hc),
        Selectors.Lookup.inGraph_place hv a hr⟩
  · obtain ⟨-, -, ⟨r, hr, e⟩, hall⟩ := (Selectors.Lookup.satisfies_value_iff hcs hw a).mp hsat
    exact ⟨r, hr, e, Selectors.Lookup.place_self e (hall r hr e)⟩

end TranscendentalSyntax.MLL.CaseTyped
