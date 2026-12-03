import Experiments.CaseTyped.ConstraintCompilerProofs
import Experiments.CaseTyped.ConstraintCompilerCheckedProofs

/-!
# R_c⁺: the finite local constraint compiler, calibrated (H8-15a, H8-14b)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the nine fixtures that the specification
`CaseTyped.ConstraintCompiler` states, and the two that `CaseTyped.ConstraintCompilerChecked` states
for the checked entry point (the review of #530, item 3), each by its `_holds` theorem. No module
imports it, and no Gate 0 definition, base target, existing statement or checker changes.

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

**What is not claimed.** Anything beyond the specification's fixtures: no count of H8-15d, no law
family of H8-15b, no minimality, and nothing about dependent or higher types. The lists are
compared as lists only where the fixture says so.

**Choices made here.**
- *List equalities are computations*: each `rfl` unfolds the compiler on the fixture's data.
- *Admitted values are read through the general theorems*, not recomputed: #520's lemmas for the
  C2 family, the reserve guards and the overlapping shape, whose guards the compiled guards are;
  and exact admission, the fibre and the edge cases of `CaseTyped.ConstraintCompilerProofs`
  elsewhere.

**Choice.** `Classical.choice` is used by the four fixtures that state a guarded behaviour,
through #520's theorems: `Fixtures.fixtureEmptyRelation_holds`,
`Fixtures.fixtureEmptyField_holds`, `Fixtures.fixtureZeroCoordinates_holds` and
`Fixtures.fixtureEmptyScope_holds`. The seven that state admitted values and lists only use at
most `propext` and `Quot.sound`: `Fixtures.fixtureCompiledC2_holds`,
`Fixtures.fixtureCompiledC2Fibres_holds`, `Fixtures.fixtureAliasing_holds`,
`Fixtures.fixtureDiagonal_holds`, `Fixtures.fixtureIllScoped_holds`,
`Fixtures.fixtureCheckedAccepts_holds` and `Fixtures.fixtureCheckedRejects_holds`.

**Ledger** (plan §4). Scope: base. Calibration: the eleven fixtures' proofs (G1.rel, given S0.* and
L.encoding), each with its statement's row, which is now proved, and two lemmas (L.encoding,
G1.rel). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ConstraintCompilerProofs`, for the general theorems
(`constraintCompiler_admitted_iff_holds`, `constraintCompiler_classification_holds`,
`constraintCompiler_fix_holds`, the edge cases) and `LocalConstraint.pull_wellScoped`; through it
`CaseTyped.ConstraintCompiler`, for the fixtures' statements and data, and
`CaseTyped.NegativeGuardProofs`, for #520's lemmas (`Fixtures.guardAdmitted_c2_iff`,
`guardAdmitted_reserveCylinders_iff`, `Fixtures.isValue_c2Field_iff`,
`Fixtures.fixtureOverlappingGuards_holds`, `familyCovers_guards_iff`).
`CaseTyped.ConstraintCompilerCheckedProofs`, for `constraintCompiler_validate_iff_holds`; through it
`CaseTyped.ConstraintCompilerChecked`, for the two checked fixtures' statements and the checked
compiler. No calibration module is imported, and no module imports this one.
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

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
