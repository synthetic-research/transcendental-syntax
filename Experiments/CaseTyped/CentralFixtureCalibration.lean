import Experiments.CaseTyped.CentralFixtureProofs
import Experiments.CaseTyped.CentralTableCalibration
import Experiments.CaseTyped.SelectorCalibration

/-!
# R_c⁺: the central laws' fixtures that the reviews of #543 and #544 ask for, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the fixtures that the specification
`CaseTyped.CentralFixtures` states, each by its `_holds` theorem, and states and proves one of its
own, `CentralFixtures.fixtureTorsionCount`, on #544's calibration's tables `torsion m`, which the
specification cannot import; that statement was committed before its proof. None was found false.
No module imports this module, and no Gate 0 definition, base target, existing statement or
checker changes.

**The numbers, and their standing.** Every number below is [Lean]: a theorem of this module
proves it. Where a hand analysis had it first it is also [hand], and [computed] is a reference's.
None of items 1 and (h) has a reference.
- *(a)*, `translation 3`: 54 coordinates and 81, 81, 81, 81, 81, 81 and 243 instances, in all 729
  [hand]; 24, 24, 36, 36, 24, 24 and 180 whose form is not zero, in all 348; largest scope 7.
- *(b)*, `symmetric 3`: 49 coordinates and 64, 96, 24, 6, 144, 216 and 36 instances, in all 586
  [hand]; 24, 45, 0, 0, 75, 122 and 0 whose form is not zero, in all 266; largest scope 5.
  `semidirect 3`: 11 coordinates and 27, 18, 18, 18, 12, 8 and 36 instances, in all 137 [hand];
  8, 4, 4, 8, 2, 0 and 24 whose form is not zero, in all 50; largest scope 5.
- *(c)*, *(d)*: `m^3` and `gcd(2, m)` admitted values, at every positive modulus [hand, the
  review's].
- *(e)*: 3 admitted values at the defective tables and 27 at the example [computed, the
  review's].
- *(f)*: 9 satisfying records, of which 3 are restrictions [hand; computed, the review's];
  fibres of 3, 3 and 3 over those, and none over the six others [hand].
- *(g)*: 9 lifts of each record [hand; the blind reproduction's computed "lifts per hit record
  [9]" is on its form of fixture 1, with ten coordinates, and #543's (R5) proves existence and
  uniqueness at each value of two coordinates].
- *(h)*: 4 omitted tuples, 46 cylinders, 648 = 81 × 8 admitted values [hand].
- *(i)*: the forbidden assignments, 2, 6, 2 and none [hand].

**What it proves.**
- *(a) and (b), by the kernel's evaluation*: the tables' two checks, `WellFormed` and, apart,
  `StrictLaws`, at `m = 3`, read at every modulus through #544's (V1) and its lemmas that the
  tests do not read the modulus; the counts; and the rows: at the eighteen naturality rows of (a),
  the sixteen rows of (b)'s `S3` table and the sixteen horizontal rows of its 2-group, the
  generator reads the hand list of unknowns and the instance has the hand form.
- *(c)*: through #543's `Selectors.admitted_values_of_parametrisation` at the remainders of #544's
  solved form over the integers (`CentralTables.fixtureIndiscreteEveryModulus_holds`).
- *(d)*: through `centralFixtures_doubleZeros_holds` and #544's `CentralTables.torsion_laws_iff`.
- *(e)*: the defective tables' solved form by certificates in both directions
  (`defective_solved_of_forms`, `defective_forms_of_solved`), and #540's `Tables.admitted_values`.
- *(f)*: an enumeration of the 81 tuples by the kernel (`twoTrivial_enumeration`), and #540's
  solved form of fixture 2 for the image and the fibres.
- *(g)*: #543's lemmas on (R5) and #540's solved form of fixture 1.
- *(h)*: the lists by the kernel, and #543's (S5) count (`Selectors.Lookup.admitted_values`) at
  #540's 81 records on this shape.
- *(i)*: the lists by the kernel, and #543's (S3) function form.

**Findings.**
- *No generated form disagrees with its hand form.* The 18 + 16 + 16 hand rows were derived
  before any evaluation of the generator at their tables, and agreed at the first comparison; no
  row was changed. So nothing is found against #540's reading of the note: of the sign of the
  naturality law's two `c` (a), of the order of the composite of 1-cells in the compositor
  naturality and associativity laws (b), or of the order of the horizontal composite in the
  horizontal law (b).
- *(a) closes the sign's blind spot at six rows*: at `e ⇒ s` and `s ⇒ e` the two `c` are two
  coordinates at the arrows `x → x + 2` and `x → x + 1` respectively, at `(e ⇒ s, 0 → 2)` the
  review's `c(2 → 0, 0 → 2)` and `c(1 → 0, 0 → 1)`, and the normal form keeps their difference
  with its sign; at the six other arrows that are no identity they are one unknown, as at #544's
  example.
- *(b)'s base table is not the pair groupoid on three points.* `S3` acting on it was the first
  table: its 24 hand rows agreed at the first comparison, but the kernel's evaluation of its
  counts (117 coordinates, 1395 instances) had not ended after four and a half minutes, at 14 GB
  of memory. `S3` acting faithfully on `B(V4)` replaced it, its hand rows derived anew before any
  evaluation at it; they agreed at the first comparison too.
- *(h) cannot be at fixture 1's own tables*: with one object, every arrow lies over the source of
  every 1-cell. A second object whose fibre is empty adds no coordinate and no constraint, and
  gives the omitted tuples.
- *The defective tables' 3 admitted values are among the example's 27* [hand, from the two solved
  forms: the defect forces `b_s(ab) = 0` and `z_(s⇒e)(a) = −z_(e⇒s)(a)`; not stated]. Here the
  defect strengthens the system; no inclusion is stated in general.

**Source contract.** As in `CaseTyped.CentralFixtures`: the review of #544 (review 6172458328),
items 3, 4, 5 and 6, ll. 9, 11, 13 and 15; the review of #543 (review 6172297401), items 4 and 7,
ll. 11 and 17; H8-15 (#58 record 7342327667), §b. And, used as stated: #540's
`Tables.admitted_iff`, `Tables.admitted_values` and `Tables.constraints_hold_iff`, and its
calibration (`CentralLaws.fixtureOneRecord`, `fixtureOne_record_laws`, `fixtureOne_record_cover`,
`fixtureOneCounts_holds`, `fixtureTwoRecord`, `fixtureTwo_record_laws`,
`fixtureTwo_record_cover`, `fixtureTwo_records_iff`, `fixtureTwoCounts_holds`,
`fixtureTwo_free_lt`, `solvedForms`, `solvedForms_zeroAt_iff`, `eqMod_three_coord`,
`eqMod_three_double`); #543's `CentralRestriction.fixtureOneUnit` and
`CentralRestriction.fixtureTwoTrivial`, and its calibration
(`Selectors.admitted_values_of_parametrisation`, `Selectors.fixtureOneRecord_high`,
`Selectors.fixtureOne_records_pairwise`, `Selectors.fixtureOneShape_arity`,
`Selectors.fixtureOneLookup_eq`, `CentralRestriction.fixtureOneUnit_records_iff`,
`CentralRestriction.fixtureOneUnit_reindex`, `CentralRestriction.fixtureOneUnit_length`); and
#544's calibration (`CentralTables.torsion`,
`CentralTables.torsion_laws_iff`, `CentralTables.fixtureIndiscreteEveryModulus_holds`,
`CentralTables.indiscreteIntegerSolution`, `CentralTables.indiscrete_admitted_values`,
`CentralTables.fixtureNonUnit_holds`, `CentralTables.fixtureIndiscreteCounts_holds`).

**What is not claimed.**
- That the new tables are more than `WellFormed` and `StrictLaws` say, or any comparison with
  total pseudofunctors, with the reproduction's total system or with H8-13.
- That the counts count anything but the admitted values, the records of which the supplied laws
  hold; no classification of members is used, and nothing about the pole is proved.
- Anything beyond the cyclic `Z/m`, which is called no field; no rank or nullity argument is used.
- That a lookup's rows are the tuples that an interpretation would type: a tuple with no row is
  rejected by supply.
- Minimality of anything; no bundled structure of validated tables, no category of tables;
  nothing about dependent or higher types, identity types or univalence.

**Choices made here.**
- *The declarations are elaborated one after the other* (`Elab.async false`): the kernel's
  evaluation of (a)'s counts holds about 4.8 GB, and two such evaluations at once would hold
  more, on machines that build several modules at once.
- *(c) is proved here, not in `CaseTyped.CentralFixtureProofs`*: it rests on #544's solved form at
  every modulus and on #543's parametrisation theorem, which are calibration theorems; a proofs
  module imports no calibration.
- *(d)'s fixture is stated here*, `torsion` being #544's calibration's; its arithmetic is the
  proofs module's statement.
- *(f) reads the restricted laws on the generated constraints*, whose scopes are the four
  coordinates (#540's `Tables.constraints_hold_iff`), so that the enumeration of 81 tuples gives
  them for every record, with no congruence lemma for forms.
- *The helpers on remainders* (`toNat_emod_lt`, `toNat_emod_of_lt`, `eqMod_toNat_emod`,
  `eq_toNat_emod`) and `coordinates_modulus` stay here, their one consumer.

**Choice.** No declaration of this module uses `Classical.choice`; each uses at most `propext` and
`Quot.sound`, checked by `#print axioms`. Every count is of admitted values, through #540's
`Tables.admitted_iff` and `Tables.admitted_values` and #543's (S5) and parametrisation theorem,
none of which uses the classification of members.

**Ledger** (plan §4). Scope: base. Calibration: the fixtures' proofs (G1.rel, given S0.* and
L.encoding, the tables' validity given L.encoding alone), each with its statement's row, now
proved; `CentralFixtures.fixtureTorsionCount` with its proof (G1.rel, given S0.* and L.encoding;
proved); the lemmas (L.encoding, S0.sorts for the shape's; proved); and the data, the records and
certificates (L.encoding; lean target, as the other fixtures' data). Supplied here: nothing.
Generated here: nothing.

**Imports.** `CaseTyped.CentralFixtureProofs`, for the statements and the count of `2x = 0` in
`Z/m`; `CaseTyped.CentralTableCalibration`, #544's calibration, for `torsion`, the example's
solved form at every modulus and its 27 admitted values; and `CaseTyped.SelectorCalibration`,
#543's calibration, for `Selectors.admitted_values_of_parametrisation` and the lemmas on fixture
1 with the lookup's fields. Through them, #540's calibration, for the two fixtures' solved forms.
No module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralFixtures

open CentralLaws CentralTables Selectors CentralRestriction

/-- **(d) `torsion m` admits exactly `gcd(2, m)` values, for every `m > 0`** (calibration; ledger
G1.rel, given S0.* and L.encoding; proved here: `CentralFixtures.fixtureTorsionCount_holds`; the
review of #544, review 6172458328, item 5: "The torsion fixture satisfies both validation
predicates and its laws reduce to 2z=0 over any modulus; the general positive-modulus count
gcd(2,m) is a useful short follow-up"), stated here, since `CentralTables.torsion` is #544's
calibration's: for every positive modulus `m`, the compiled family of `torsion m` admits exactly
`gcd(2, m)` closed values, listed without repetition. *An equality of counts of admitted values*;
no pole. #544 proved `2` at `m = 4` (`CentralTables.fixtureNonUnit`). [hand: they are the
elements of order dividing 2 in the group `Z/m`] -/
def fixtureTorsionCount : Prop :=
  ∀ m : Nat, 0 < m → ∃ L : List (Term signature), L.Nodup ∧ L.length = Nat.gcd 2 m ∧
    ∀ v, GuardAdmitted (torsion m).shape.sort
      ((torsion m).shape.guards (torsion m).constraints) v ↔ v ∈ L

/-! ## 1 (a). The sign of the naturality law's two `c` (the review of #544, item 6)

The kernel's evaluation of the counts at `translation 3` holds a few gigabytes; the declarations
of this module are elaborated one after the other, so that no two such evaluations run at once. -/

set_option Elab.async false

/-- **(a) The translation tables are well-formed and satisfy the strict laws, proved**
(calibration; ledger G1.rel, given L.encoding): `fixtureTranslationValid`. The kernel evaluates
#544's two tests at `m = 3`; #544's (V1) reads them (`validate_iff`, `validateStrict_iff`); and
the tests do not read the modulus (`validate_modulus`, `validateStrict_modulus`). No axiom of
choice. -/
theorem fixtureTranslationValid_holds : fixtureTranslationValid := fun m => by
  have h : validate (translation 3) = true ∧ validateStrict (translation 3) = true := by
    decide +kernel
  have hv : validate (translation m) = true := (validate_modulus (translation 3) m).trans h.1
  have hs : validateStrict (translation m) = true :=
    (validateStrict_modulus (translation 3) m).trans h.2
  exact ⟨(validate_iff _).mp hv, (validateStrict_iff _).mp hs⟩

/-- **(a) The translation tables, counted, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding): `fixtureTranslationCounts`, computed by the kernel. So the 54 coordinates, the 729
instances by family, the 348 whose form is not zero, 24, 24, 36, 36, 24, 24 and 180, and the
largest scope 7 are [Lean]: new numbers, with no reference. No axiom of choice. -/
theorem fixtureTranslationCounts_holds : fixtureTranslationCounts := by
  unfold fixtureTranslationCounts
  decide +kernel

/-- **(a) The sign of the naturality law's two `c`, proved** (calibration; ledger G1.rel, given
S0.* and L.encoding; the review of #544, item 6; H8-15b, l. 20): `fixtureTranslationSign`,
computed by the kernel. At the eighteen rows the generator reads the hand lists and the instances
have the hand forms, which were derived before any evaluation and agreed at the first comparison;
at the six rows whose two `c` are two coordinates, the normal form keeps their difference with
its sign. *Nothing is found against #540's reading of the note.* No axiom of choice. -/
theorem fixtureTranslationSign_holds : fixtureTranslationSign := by
  unfold fixtureTranslationSign
  decide +kernel

/-! ## 1 (b). The order of composition (the review of #544, item 6) -/

/-- **(b) The `S3` tables are well-formed and satisfy the strict laws, proved** (calibration;
ledger G1.rel, given L.encoding): `fixtureSymmetricValid`, as `fixtureTranslationValid_holds`.
No axiom of choice. -/
theorem fixtureSymmetricValid_holds : fixtureSymmetricValid := fun m => by
  have h : validate (symmetric 3) = true ∧ validateStrict (symmetric 3) = true := by
    decide +kernel
  have hv : validate (symmetric m) = true := (validate_modulus (symmetric 3) m).trans h.1
  have hs : validateStrict (symmetric m) = true :=
    (validateStrict_modulus (symmetric 3) m).trans h.2
  exact ⟨(validate_iff _).mp hv, (validateStrict_iff _).mp hs⟩

/-- **(b) The `S3` tables, counted, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding): `fixtureSymmetricCounts`, computed by the kernel. So the 49 coordinates, the 586
instances by family, the 266 whose form is not zero, 24, 45, 0, 0, 75, 122 and 0, and the largest
scope 5 are [Lean]: new numbers, with no reference. No axiom of choice. -/
theorem fixtureSymmetricCounts_holds : fixtureSymmetricCounts := by
  unfold fixtureSymmetricCounts
  decide +kernel

/-- **(b) The order of the composite of 1-cells, proved** (calibration; ledger G1.rel, given S0.*
and L.encoding; the review of #544, item 6; H8-15b, ll. 22 and 23): `fixtureSymmetricOrder`,
computed by the kernel, clause by clause. `1` after `3` is `4` and `3` after `1` is `5`; at the
eight compositor naturality rows and the eight associativity rows the generator reads the hand
lists and the instances have the hand forms, which were derived before any evaluation at these
tables and agreed at the first comparison. *Nothing is found against #540's reading of the
note.* No axiom of choice. -/
theorem fixtureSymmetricOrder_holds : fixtureSymmetricOrder := by
  unfold fixtureSymmetricOrder
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **(b) The 2-group's tables are well-formed and satisfy the strict laws, proved** (calibration;
ledger G1.rel, given L.encoding): `fixtureSemidirectValid`, as `fixtureTranslationValid_holds`.
No axiom of choice. -/
theorem fixtureSemidirectValid_holds : fixtureSemidirectValid := fun m => by
  have h : validate (semidirect 3) = true ∧ validateStrict (semidirect 3) = true := by
    decide +kernel
  have hv : validate (semidirect m) = true := (validate_modulus (semidirect 3) m).trans h.1
  have hs : validateStrict (semidirect m) = true :=
    (validateStrict_modulus (semidirect 3) m).trans h.2
  exact ⟨(validate_iff _).mp hv, (validateStrict_iff _).mp hs⟩

/-- **(b) The 2-group's tables, counted, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding): `fixtureSemidirectCounts`, computed by the kernel. So the 11 coordinates, the 137
instances by family, the 50 whose form is not zero, 8, 4, 4, 8, 2, 0 and 24, and the largest scope
5 are [Lean]: new numbers, with no reference. No axiom of choice. -/
theorem fixtureSemidirectCounts_holds : fixtureSemidirectCounts := by
  unfold fixtureSemidirectCounts
  decide +kernel

/-- **(b) The order of the horizontal composite, proved** (calibration; ledger G1.rel, given S0.*
and L.encoding; the review of #544, item 6; H8-15b, l. 24): `fixtureSemidirectOrder`, computed by
the kernel. `4 * 5` is `2` and `5 * 4` is `1`, both read at a coordinate `z`; at the sixteen
horizontal rows at pairs of 2-cells that are no identity the generator reads the hand lists and
the instances have the hand forms, which were derived before any evaluation at these tables and
agreed at the first comparison. *Nothing is found against #540's reading of the note.* No axiom
of choice. -/
theorem fixtureSemidirectOrder_holds : fixtureSemidirectOrder := by
  unfold fixtureSemidirectOrder
  decide +kernel

/-! ## 2. Counts that the review of #544 asks to be in Lean -/

/-! ### (c) `m^3` at every positive modulus -/

/-- **The coordinates do not read the modulus** (calibration; ledger L.encoding): as #544's
`CentralTables.forms_modulus`, by definition. -/
theorem coordinates_modulus (T : Tables) (m : Nat) :
    Tables.coordinates { T with modulus := m } = T.coordinates :=
  rfl

/-- **A remainder modulo a positive `m`, as a number, is below `m`** (calibration; ledger
L.encoding). -/
theorem toNat_emod_lt {m : Nat} (hm : 0 < m) (F : Int) : (F % (m : Int)).toNat < m := by
  have h0 : 0 ≤ F % (m : Int) := Int.emod_nonneg F (by omega)
  have h1 : F % (m : Int) < m := Int.emod_lt_of_pos F (by omega)
  omega

/-- **A number below `m` is its own remainder** (calibration; ledger L.encoding). -/
theorem toNat_emod_of_lt {m x : Nat} (hx : x < m) : ((x : Int) % (m : Int)).toNat = x := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- **A remainder equals its integer in `Z/m`** (calibration; ledger L.encoding): for a positive
`m`, the remainder of `F`, as a number, is `F` in `Z/m`, and so is anything equal to it. -/
theorem eqMod_toNat_emod {m : Nat} (hm : 0 < m) {r : Nat} {E F : Int}
    (hr : r = (F % (m : Int)).toNat) (h : E = F) : EqMod m (r : Int) E := by
  subst hr
  rw [h]
  show ((F % (m : Int)).toNat : Int) % (m : Int) = F % (m : Int)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg F (by omega)), Int.emod_emod]

/-- **A number below `m` that equals an integer in `Z/m` is its remainder** (calibration; ledger
L.encoding). -/
theorem eq_toNat_emod {m x : Nat} {E F : Int} (hx : x < m) (h : EqMod m (x : Int) E)
    (hEF : E = F) : x = (F % (m : Int)).toNat := by
  have hx' : (x : Int) % (m : Int) = x := Int.emod_eq_of_lt (by omega) (by omega)
  have h' : (x : Int) % (m : Int) = E % (m : Int) := h
  rw [hx', hEF] at h'
  rw [← h']
  omega

/-- **The record of a choice of the example's three free coordinates, at the modulus `m`**
(calibration; ledger L.encoding): the remainders modulo `m` of #544's solved form over the
integers, `CentralTables.indiscreteIntegerSolution`, at the choice `(x, y, z)` of `b_s(ab)`,
`z_(e⇒s)(a)` and `z_(s⇒e)(a)`. -/
def indiscreteRecordAt (m : Nat) (u : List Nat) (i : Nat) : Nat :=
  let x : Int := u.getD 0 0
  let y : Int := u.getD 1 0
  let z : Int := u.getD 2 0
  (([-y - z, -y - z, x, -x, x + y - z, x + y - z, y, x + y, z, -x + z] : List Int).getD i 0 %
    (m : Int)).toNat

/-- **The example has ten coordinates at every modulus** (calibration; ledger L.encoding). -/
theorem indiscrete_coordinates_length (m : Nat) : (indiscrete m).coordinates.length = 10 := by
  have h : (indiscrete m).coordinates = (indiscrete 3).coordinates :=
    coordinates_modulus (indiscrete 3) m
  rw [h]
  exact fixtureIndiscreteCounts_holds.2.1

/-- **(c) The example admits exactly `m^3` values, for every `m > 0`, proved** (calibration;
ledger G1.rel, given S0.* and L.encoding; the review of #544, item 4: "Export this count using the
generic admitted_values_of_parametrisation from #543"): `fixtureIndiscreteCount`, by #543's
`Selectors.admitted_values_of_parametrisation`, at the free coordinates `[2, 6, 8]` and the
records `indiscreteRecordAt m`:
- each choice below `m` is a record of which the seven laws hold, by #544's solved form at every
  modulus (`CentralTables.fixtureIndiscreteEveryModulus_holds`), each solved coordinate being the
  remainder of its integer form;
- and every record of which the laws hold is the record of its own free coordinates, a number
  below `m` that equals an integer in `Z/m` being its remainder.

So the admitted values are listed without repetition, one for each of the `m · m · m` choices.
*Admission*; no pole, no rank, and no axiom of choice. -/
theorem fixtureIndiscreteCount_holds : fixtureIndiscreteCount := by
  intro m hm
  have hlen := indiscrete_coordinates_length m
  have harity : (indiscrete m).shape.arity = 10 := (indiscrete m).arity_shape.trans hlen
  have hsize : ∀ i, i < 10 → (indiscrete m).shape.size i = m := fun i hi =>
    (indiscrete m).size_shape (by rw [hlen]; exact hi)
  have hassign : (indiscrete m).shape.assignments indiscreteFree = tuplesBelow [m, m, m] := by
    show tuplesBelow ([2, 6, 8].map (indiscrete m).shape.size) = _
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, hsize 2 (by decide),
      hsize 6 (by decide), hsize 8 (by decide)]
  have hrec : ∀ u ∈ (indiscrete m).shape.assignments indiscreteFree,
      indiscreteFree.map (indiscreteRecordAt m u) = u ∧
        (indiscrete m).shape.Satisfies (indiscrete m).constraints
          ((indiscrete m).shape.value (indiscreteRecordAt m u)) := by
    intro u hu
    rw [hassign] at hu
    obtain ⟨x, u₁, hx, hu₁, rfl⟩ := mem_tuplesBelow_cons.mp hu
    obtain ⟨y, u₂, hy, hu₂, rfl⟩ := mem_tuplesBelow_cons.mp hu₁
    obtain ⟨z, u₃, hz, hu₃, rfl⟩ := mem_tuplesBelow_cons.mp hu₂
    obtain rfl : u₃ = [] := List.mem_singleton.mp hu₃
    have r2 : indiscreteRecordAt m [x, y, z] 2 = x := toNat_emod_of_lt hx
    have r6 : indiscreteRecordAt m [x, y, z] 6 = y := toNat_emod_of_lt hy
    have r8 : indiscreteRecordAt m [x, y, z] 8 = z := toNat_emod_of_lt hz
    refine ⟨?_, ((indiscrete m).satisfies_value_iff _).mpr ⟨fun i _ => toNat_emod_lt hm _, ?_⟩⟩
    · show [indiscreteRecordAt m [x, y, z] 2, indiscreteRecordAt m [x, y, z] 6,
        indiscreteRecordAt m [x, y, z] 8] = [x, y, z]
      rw [r2, r6, r8]
    · refine (fixtureIndiscreteEveryModulus_holds m _).mpr ?_
      simp only [indiscreteIntegerSolution, List.forall_mem_cons, List.not_mem_nil,
        false_imp_iff, implies_true, and_true]
      simp only [Form.eval, Form.evalTerms, r2, r6, r8]
      exact ⟨eqMod_toNat_emod hm (F := -(y : Int) - z) rfl (by omega),
        eqMod_toNat_emod hm (F := -(y : Int) - z) rfl (by omega),
        eqMod_toNat_emod hm (F := -(x : Int)) rfl (by omega),
        eqMod_toNat_emod hm (F := (x : Int) + y - z) rfl (by omega),
        eqMod_toNat_emod hm (F := (x : Int) + y - z) rfl (by omega),
        eqMod_toNat_emod hm (F := (x : Int) + y) rfl (by omega),
        eqMod_toNat_emod hm (F := -(x : Int) + z) rfl (by omega)⟩
  have hcover : ∀ a : Nat → Nat, (indiscrete m).shape.Satisfies (indiscrete m).constraints
      ((indiscrete m).shape.value a) → ∀ i, i < (indiscrete m).shape.arity →
        a i = indiscreteRecordAt m (indiscreteFree.map a) i := by
    intro a hsat i hi
    obtain ⟨ha, hl⟩ := ((indiscrete m).satisfies_value_iff a).mp hsat
    have r : ∀ j, j < 10 → a j < m := fun j hj => ha j (by rw [hlen]; exact hj)
    have hs := (fixtureIndiscreteEveryModulus_holds m a).mp hl
    simp only [indiscreteIntegerSolution, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true] at hs
    obtain ⟨h0, h1, h3, h4, h5, h7, h9⟩ := hs
    simp only [Form.eval, Form.evalTerms] at h0 h1 h3 h4 h5 h7 h9
    rw [harity] at hi
    match i, hi with
    | 0, _ => exact eq_toNat_emod (F := -(a 6 : Int) - a 8) (r 0 (by decide)) h0 (by omega)
    | 1, _ => exact eq_toNat_emod (F := -(a 6 : Int) - a 8) (r 1 (by decide)) h1 (by omega)
    | 2, _ => exact (toNat_emod_of_lt (r 2 (by decide))).symm
    | 3, _ => exact eq_toNat_emod (F := -(a 2 : Int)) (r 3 (by decide)) h3 (by omega)
    | 4, _ => exact eq_toNat_emod (F := (a 2 : Int) + a 6 - a 8) (r 4 (by decide)) h4 (by omega)
    | 5, _ => exact eq_toNat_emod (F := (a 2 : Int) + a 6 - a 8) (r 5 (by decide)) h5 (by omega)
    | 6, _ => exact (toNat_emod_of_lt (r 6 (by decide))).symm
    | 7, _ => exact eq_toNat_emod (F := (a 2 : Int) + a 6) (r 7 (by decide)) h7 (by omega)
    | 8, _ => exact (toNat_emod_of_lt (r 8 (by decide))).symm
    | 9, _ => exact eq_toNat_emod (F := -(a 2 : Int) + a 8) (r 9 (by decide)) h9 (by omega)
    | i + 10, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 10 i))
  obtain ⟨hnodup, hadm⟩ := admitted_values_of_parametrisation (indiscrete m).shape
    (indiscrete m).wellScoped indiscreteFree (indiscreteRecordAt m) (by rw [harity]; decide)
    hrec hcover
  refine ⟨_, hnodup, ?_, hadm⟩
  rw [List.length_map, hassign, length_tuplesBelow]
  show m * (m * (m * 1)) = m ^ 3
  rw [Nat.mul_one, Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]

/-! ### (d) `gcd(2, m)` at the torsion tables -/

/-- **`torsion m` has one coordinate at every modulus** (calibration; ledger L.encoding): `z_1`,
#544's `CentralTables.fixtureNonUnit` at `m = 4`. -/
theorem torsion_coordinates_length (m : Nat) : (torsion m).coordinates.length = 1 := by
  have h : (torsion m).coordinates = (torsion 4).coordinates := coordinates_modulus (torsion 4) m
  rw [h, fixtureNonUnit_holds.2.2.2.2.2.2.2.1]
  rfl

/-- **(d) `torsion m` admits exactly `gcd(2, m)` values, for every `m > 0`, proved**
(calibration; ledger G1.rel, given S0.* and L.encoding; the review of #544, item 5):
`fixtureTorsionCount`. The laws are `2z = 0` in `Z/m` (#544's `CentralTables.torsion_laws_iff`);
the admitted values are the values of the records of which they hold (#540's
`Tables.admitted_iff`), one for each number below `m` that `2x = 0` holds of, the records of two
such numbers having different values (#540's `Tables.value_eq_iff`); and there are `gcd(2, m)` of
those numbers (`centralFixtures_doubleZeros_holds`). *Admission*; no pole, and no axiom of
choice. -/
theorem fixtureTorsionCount_holds : fixtureTorsionCount := by
  intro m hm
  obtain ⟨Z, hnd, hlen, hmem⟩ := centralFixtures_doubleZeros_holds m hm
  have hlen1 := torsion_coordinates_length m
  have hrec : ∀ x, x < m → (torsion m).IsRecord fun _ => x := fun _ hx _ _ => hx
  refine ⟨Z.map fun x => (torsion m).shape.value fun _ => x, ?_, by rw [List.length_map, hlen],
    fun v => ?_⟩
  · refine List.pairwise_map.mpr
      (List.Pairwise.imp_of_mem (fun {x x'} hx hx' hne e => hne ?_) hnd)
    exact ((torsion m).value_eq_iff (hrec x ((hmem x).mp hx).1)
      (hrec x' ((hmem x').mp hx').1)).mp e 0 (by rw [hlen1]; decide)
  · rw [(torsion m).admitted_iff]
    constructor
    · rintro ⟨a, rfl, ha, hl⟩
      have h0 : a 0 < m := ha 0 (by rw [hlen1]; decide)
      refine List.mem_map.mpr ⟨a 0, (hmem _).mpr ⟨h0, (torsion_laws_iff m a).mp hl⟩, ?_⟩
      refine ((torsion m).value_eq_iff (hrec _ h0) ha).mpr fun i hi => ?_
      rw [hlen1] at hi
      rw [Nat.lt_one_iff.mp hi]
    · intro hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      obtain ⟨hxm, hz⟩ := (hmem x).mp hx
      exact ⟨fun _ => x, rfl, hrec x hxm, (torsion_laws_iff m _).mpr hz⟩

/-! ### (e) The defective tables' count -/

/-- **The defective tables' certificates** (calibration; ledger L.encoding): each solved form of
`defectiveSolution` as a combination of the defective tables' generated forms, by their places
among the 128; the multiplier `2` is `−1` in `Z/3`. Found by hand from the evaluated forms, and
checked by `defective_solved_of_forms`. -/
def defectiveCertificates : List (List (Int × Nat)) :=
  [[(2, 5), (2, 78), (2, 26), (1, 94)], [(2, 78), (2, 26), (1, 94)], [(1, 77), (1, 94)],
    [(2, 78), (2, 77)], [(1, 118), (2, 114), (1, 77), (1, 94)], [(1, 118), (2, 114), (1, 77)],
    [(1, 109), (2, 114), (1, 78), (1, 26), (1, 77)],
    [(1, 108), (1, 5), (1, 78), (1, 26), (2, 94)], [(1, 114), (2, 77), (2, 94)]]

/-- **At the defective tables, the solved forms are combinations of the generated forms**
(calibration; ledger L.encoding), computed by the kernel. -/
theorem defective_solved_of_forms :
    Form.spanCheck 3 defective.forms (solvedForms defectiveSolution) defectiveCertificates =
      true := by
  decide +kernel

/-- **At the defective tables, every generated form is a combination of the solved forms**
(calibration; ledger L.encoding), computed by the kernel. -/
theorem defective_forms_of_solved :
    Form.spanCheck 3 (solvedForms defectiveSolution) defective.forms
      (defective.forms.map (Form.reduction (defectiveSolution.map fun p => p.1))) = true := by
  decide +kernel

/-- **At the defective tables, the seven laws are the solved form** (calibration; ledger G1.rel,
given S0.* and L.encoding), at every assignment, in `Z/3`: as #544's `indiscrete_laws_iff`. -/
theorem defective_laws_iff (a : Nat → Nat) :
    defective.Laws a ↔ ∀ p ∈ defectiveSolution, EqMod 3 (a p.1) (p.2.eval a) :=
  (defective.forms_zeroAt_iff a).symm.trans
    (Iff.trans ⟨Form.zeroAt_of_spanCheck defective_solved_of_forms,
        Form.zeroAt_of_spanCheck defective_forms_of_solved⟩
      (solvedForms_zeroAt_iff 3 defectiveSolution a))

/-- **A coordinate equal to the zero form, in `Z/3`** (calibration; ledger L.encoding): between
numbers below 3, by the three cases. -/
theorem eqMod_three_zero : ∀ x : Nat, x < 3 → (EqMod 3 (x : Int) (0 + 0) ↔ x = 0) := by
  decide

/-- **The defective tables have the example's ten coordinates** (calibration; ledger
L.encoding). -/
theorem defective_coordinates_length : defective.coordinates.length = 10 := by
  decide +kernel

/-- **At the defective tables, the seven laws of a record are nine equations between numbers
below 3** (calibration; ledger G1.rel, given S0.* and L.encoding). -/
theorem defective_records_iff {a : Nat → Nat} (ha : defective.IsRecord a) :
    defective.Laws a ↔
      a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = (2 * a 6) % 3 ∧ a 5 = (2 * a 6) % 3 ∧
        a 7 = a 6 ∧ a 8 = (2 * a 6) % 3 ∧ a 9 = (2 * a 6) % 3 := by
  have r : ∀ i, i < 10 → a i < 3 := fun i hi =>
    ha i (by rw [defective_coordinates_length]; exact hi)
  have c0 := eqMod_three_zero _ (r 0 (by decide))
  have c1 := eqMod_three_zero _ (r 1 (by decide))
  have c2 := eqMod_three_zero _ (r 2 (by decide))
  have c3 := eqMod_three_zero _ (r 3 (by decide))
  have c4 := eqMod_three_double _ (r 4 (by decide)) _ (r 6 (by decide))
  have c5 := eqMod_three_double _ (r 5 (by decide)) _ (r 6 (by decide))
  have c7 := eqMod_three_coord _ (r 7 (by decide)) _ (r 6 (by decide))
  have c8 := eqMod_three_double _ (r 8 (by decide)) _ (r 6 (by decide))
  have c9 := eqMod_three_double _ (r 9 (by decide)) _ (r 6 (by decide))
  rw [defective_laws_iff]
  show (∀ p ∈ [((0 : Nat), Form.zero), (1, Form.zero), (2, Form.zero), (3, Form.zero),
    (4, (⟨[(6, 2)], 0⟩ : Form)), (5, ⟨[(6, 2)], 0⟩), (7, Form.coord 6), (8, ⟨[(6, 2)], 0⟩),
    (9, ⟨[(6, 2)], 0⟩)], EqMod 3 (a p.1) (p.2.eval a)) ↔ _
  rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons,
    List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons,
    List.forall_mem_cons]
  exact ⟨fun ⟨h0, h1, h2, h3, h4, h5, h7, h8, h9, _⟩ =>
      ⟨c0.mp h0, c1.mp h1, c2.mp h2, c3.mp h3, c4.mp h4, c5.mp h5, c7.mp h7, c8.mp h8, c9.mp h9⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h7, h8, h9⟩ =>
      ⟨c0.mpr h0, c1.mpr h1, c2.mpr h2, c3.mpr h3, c4.mpr h4, c5.mpr h5, c7.mpr h7, c8.mpr h8,
        c9.mpr h9, fun _ h => absurd h List.not_mem_nil⟩⟩

/-- **The record of a choice of the defective tables' free coordinate** (calibration; ledger
L.encoding): the ten coordinates that the solved form gives. -/
def defectiveRecord (u : List Nat) : Nat → Nat := fun i =>
  [0, 0, 0, 0, (2 * u.getD 0 0) % 3, (2 * u.getD 0 0) % 3, u.getD 0 0, u.getD 0 0,
    (2 * u.getD 0 0) % 3, (2 * u.getD 0 0) % 3].getD i 0

/-- **The three records of the defective tables' solved form** (calibration; ledger
L.encoding): by the three cases, computed by the kernel. -/
theorem defectiveRecord_spec : ∀ u ∈ tuplesBelow [3],
    defectiveFree.map (defectiveRecord u) = u ∧ (∀ i, i < 10 → defectiveRecord u i < 3) ∧
      defectiveRecord u 0 = 0 ∧ defectiveRecord u 1 = 0 ∧ defectiveRecord u 2 = 0 ∧
      defectiveRecord u 3 = 0 ∧ defectiveRecord u 4 = (2 * defectiveRecord u 6) % 3 ∧
      defectiveRecord u 5 = (2 * defectiveRecord u 6) % 3 ∧
      defectiveRecord u 7 = defectiveRecord u 6 ∧
      defectiveRecord u 8 = (2 * defectiveRecord u 6) % 3 ∧
      defectiveRecord u 9 = (2 * defectiveRecord u 6) % 3 := by
  decide +kernel

/-- **The defective tables admit exactly 3 values** (calibration; ledger G1.rel, given S0.* and
L.encoding): by #540's `Tables.admitted_values` at the solved form. *Admission* only: no pole,
and no axiom of choice. -/
theorem defective_admitted_values :
    ∃ L : List (Term signature), L.Nodup ∧ L.length = 3 ∧
      ∀ v, GuardAdmitted defective.shape.sort (defective.shape.guards defective.constraints) v ↔
        v ∈ L :=
  have h := defective.admitted_values defectiveFree defectiveRecord
    (by rw [defective_coordinates_length]; decide)
    (fun u hu => by
      obtain ⟨h₁, h₂, h₃⟩ := defectiveRecord_spec u hu
      have hr : defective.IsRecord (defectiveRecord u) := fun i hi =>
        h₂ i (by rw [← defective_coordinates_length]; exact hi)
      exact ⟨h₁, hr, (defective_records_iff hr).mpr h₃⟩)
    (fun a ha hl i hi => by
      obtain ⟨h0, h1, h2, h3, h4, h5, h7, h8, h9⟩ := (defective_records_iff ha).mp hl
      rw [defective_coordinates_length] at hi
      match i, hi with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
      | 3, _ => exact h3
      | 4, _ => exact h4
      | 5, _ => exact h5
      | 6, _ => rfl
      | 7, _ => exact h7
      | 8, _ => exact h8
      | 9, _ => exact h9
      | i + 10, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 10 i)))
  ⟨_, h.1, (List.length_map _).trans (by decide +kernel), h.2⟩

/-- **(e) The defective tables have 3 satisfying records, where the example has 27, proved**
(calibration; ledger G1.rel, given S0.* and L.encoding; the review of #544, item 3):
`fixtureDefectiveCount`. The first three clauses are computed by the kernel; the solved form is
`defective_laws_iff`, by certificates in both directions; the 3 are `defective_admitted_values`
and the 27 #544's `CentralTables.indiscrete_admitted_values`. So the review's two numbers are
[Lean]. *Admission*; no pole, and no axiom of choice. -/
theorem fixtureDefectiveCount_holds : fixtureDefectiveCount := by
  unfold fixtureDefectiveCount
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, defective_laws_iff,
    defective_admitted_values, indiscrete_admitted_values⟩

/-! ## 3. The restriction's image and fibres (the review of #543, item 7) -/

/-! ### (f) At (R3)'s fixture -/

/-- **Fixture 2 restricted to its identity 2-cell has four coordinates** (calibration; ledger
L.encoding). -/
theorem twoTrivial_coordinates_length : fixtureTwoTrivial.coordinates.length = 4 := by
  decide +kernel

/-- **The 81 tuples, enumerated** (calibration; ledger L.encoding; the review of #543, item 7:
"Independent small enumeration of the normalized C3 cocycle equations over all 81 four-coordinate
assignments"): a tuple of four numbers below 3 satisfies every generated constraint of fixture 2
restricted to its identity 2-cell iff it is one of `notConverseSolutions`; computed by the
kernel. -/
theorem twoTrivial_enumeration : ∀ u ∈ tuplesBelow [3, 3, 3, 3],
    ((∀ c ∈ fixtureTwoTrivial.constraints, (c.scope.map fun i => u.getD i 0) ∈ c.allowed) ↔
      u ∈ notConverseSolutions) := by
  decide +kernel

/-- **A record read at its first four coordinates** (calibration; ledger L.encoding). -/
theorem getD_four : ∀ {b : Nat → Nat} {i : Nat}, i < 4 → [b 0, b 1, b 2, b 3].getD i 0 = b i
  | _, 0, _ => rfl
  | _, 1, _ => rfl
  | _, 2, _ => rfl
  | _, 3, _ => rfl
  | _, i + 4, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 i))

/-- **The restricted laws of a record are membership among the nine** (calibration; ledger
G1.rel, given S0.* and L.encoding): of a record, the seven laws are the generated constraints
(#540's `Tables.constraints_hold_iff`), which read the four coordinates only; so they hold iff
the record's four values are one of the 81 tuples that the enumeration keeps. -/
theorem twoTrivial_laws_iff {b : Nat → Nat} (hb : fixtureTwoTrivial.IsRecord b) :
    fixtureTwoTrivial.Laws b ↔ [b 0, b 1, b 2, b 3] ∈ notConverseSolutions := by
  have r : ∀ i, i < 4 → b i < 3 := fun i hi =>
    hb i (by rw [twoTrivial_coordinates_length]; exact hi)
  have hu : [b 0, b 1, b 2, b 3] ∈ tuplesBelow [3, 3, 3, 3] :=
    map_mem_tuplesBelow (J := [0, 1, 2, 3]) (sz := fun _ => 3) fun i hi =>
      r i ((by decide : ∀ i ∈ [0, 1, 2, 3], i < 4) i hi)
  rw [← fixtureTwoTrivial.constraints_hold_iff hb, ← twoTrivial_enumeration _ hu]
  refine forall_congr' fun c => imp_congr_right fun hc => ?_
  have hmap : c.scope.map b = c.scope.map fun i => [b 0, b 1, b 2, b 3].getD i 0 :=
    List.map_congr_left fun i hi => by
      have h := fixtureTwoTrivial.wellScoped c hc i hi
      rw [fixtureTwoTrivial.arity_shape, twoTrivial_coordinates_length] at h
      exact (getD_four h).symm
  show c.scope.map b ∈ c.allowed ↔ _
  rw [hmap]

/-- **The nine tuples are records, each its own four values** (calibration; ledger L.encoding):
computed by the kernel. -/
theorem notConverseSolutions_spec : ∀ t ∈ notConverseSolutions,
    (∀ i, i < 4 → t.getD i 0 < 3) ∧ [t.getD 0 0, t.getD 1 0, t.getD 2 0, t.getD 3 0] = t := by
  decide +kernel

/-- **Two of the nine tuples with the same four values are one** (calibration; ledger
L.encoding): computed by the kernel. -/
theorem notConverseSolutions_ext : ∀ t ∈ notConverseSolutions, ∀ t' ∈ notConverseSolutions,
    (∀ i, i < 4 → t.getD i 0 = t'.getD i 0) → t = t' := by
  decide +kernel

/-- **Fixture 2 restricted to its identity 2-cell admits exactly 9 values** (calibration; ledger
G1.rel, given S0.* and L.encoding): the values of the nine tuples, by #540's
`Tables.admitted_iff` and `Tables.value_eq_iff`. *Admission* only: no pole, and no axiom of
choice. -/
theorem twoTrivial_admitted_values :
    ∃ L : List (Term signature), L.Nodup ∧ L.length = 9 ∧
      ∀ v, GuardAdmitted fixtureTwoTrivial.shape.sort
        (fixtureTwoTrivial.shape.guards fixtureTwoTrivial.constraints) v ↔ v ∈ L := by
  have hrec : ∀ t ∈ notConverseSolutions, fixtureTwoTrivial.IsRecord fun i => t.getD i 0 :=
    fun t ht i hi =>
      (notConverseSolutions_spec t ht).1 i (by rw [← twoTrivial_coordinates_length]; exact hi)
  refine ⟨notConverseSolutions.map fun t => fixtureTwoTrivial.shape.value fun i => t.getD i 0,
    ?_, by rw [List.length_map]; decide, fun v => ?_⟩
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {t t'} ht ht' hne e => hne ?_)
      (by decide : notConverseSolutions.Nodup))
    refine notConverseSolutions_ext t ht t' ht' fun i hi => ?_
    exact (fixtureTwoTrivial.value_eq_iff (hrec t ht) (hrec t' ht')).mp e i
      (by rw [twoTrivial_coordinates_length]; exact hi)
  · rw [fixtureTwoTrivial.admitted_iff]
    constructor
    · rintro ⟨a, rfl, ha, hl⟩
      refine List.mem_map.mpr ⟨_, (twoTrivial_laws_iff ha).mp hl, ?_⟩
      refine (fixtureTwoTrivial.value_eq_iff (hrec _ ((twoTrivial_laws_iff ha).mp hl)) ha).mpr
        fun i hi => ?_
      rw [twoTrivial_coordinates_length] at hi
      exact getD_four hi
    · intro hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      refine ⟨_, rfl, hrec t ht, (twoTrivial_laws_iff (hrec t ht)).mpr ?_⟩
      rw [(notConverseSolutions_spec t ht).2]
      exact ht

/-- **The inclusion reads the four coordinates as themselves** (calibration; ledger
L.encoding): computed by the kernel. -/
theorem twoTrivial_reindex : ∀ j, j < 4 →
    TableMap.identity.reindex fixtureTwoTrivial fixtureTwo j = .coord j := by
  decide +kernel

/-- **The restriction of a record of fixture 2, at the four coordinates** (calibration; ledger
L.encoding): its own first four values. -/
theorem twoTrivial_restriction (a : Nat → Nat) {j : Nat} (hj : j < 4) :
    readThrough (TableMap.identity.reindex fixtureTwoTrivial fixtureTwo) a j = a j :=
  readThrough_coord a (twoTrivial_reindex j hj)

/-- **The four `c` of fixture 2's solved records** (calibration; ledger L.encoding): at a choice
`(z₁, z₂)`, with `s = z₁ + z₂` modulo 3, they are `[s, 2s, 2s, s]` modulo 3; computed by the
kernel. -/
theorem fixtureTwoRecord_restriction : ∀ u ∈ tuplesBelow [3, 3],
    [fixtureTwoRecord u 0, fixtureTwoRecord u 1, fixtureTwoRecord u 2, fixtureTwoRecord u 3] =
      [(u.getD 0 0 + u.getD 1 0) % 3, 2 * ((u.getD 0 0 + u.getD 1 0) % 3) % 3,
        2 * ((u.getD 0 0 + u.getD 1 0) % 3) % 3, (u.getD 0 0 + u.getD 1 0) % 3] := by
  decide +kernel

/-- **The records of the form `[s, 2s, 2s, s]` modulo 3 are the image list** (calibration;
ledger L.encoding). -/
theorem notConverseImage_mem : ∀ s, s < 3 → [s, 2 * s % 3, 2 * s % 3, s] ∈ notConverseImage := by
  decide

/-- **The fibres' sizes, over the nine** (calibration; ledger L.encoding): of the nine choices
`(z₁, z₂)`, those whose four `c` are a given solution are 3 when it is of the form
`[s, 2s, 2s, s]` and none otherwise; computed by the kernel. -/
theorem notConverse_fibre_lengths : ∀ t ∈ notConverseSolutions,
    ((tuplesBelow [3, 3]).filter fun u => decide ([fixtureTwoRecord u 0, fixtureTwoRecord u 1,
      fixtureTwoRecord u 2, fixtureTwoRecord u 3] = t)).length =
        if t ∈ notConverseImage then 3 else 0 := by
  decide +kernel

/-- **(f) The image and the fibres of the restriction at (R3)'s fixture, proved** (calibration;
ledger G1.rel, given S0.* and L.encoding; the review of #543, item 7): `fixtureNotConverseImage`.
- The nine solutions and the 9 admitted values: the enumeration of the 81 tuples
  (`twoTrivial_enumeration`), read on records (`twoTrivial_laws_iff`,
  `twoTrivial_admitted_values`).
- The image: a record of fixture 2 that satisfies its laws has `c(1, 1) = c(2, 2) = s` and
  `c(1, 2) = c(2, 1) = 2s` with `s = z₁ + z₂` (#540's `fixtureTwo_records_iff`), so its
  restriction is of the form `[s, 2s, 2s, s]`; and each such tuple is the restriction of #540's
  record at `(s, 0)`.
- The fibres: over a solution `t`, the admitted values of fixture 2 whose records restrict to `t`
  are the values of #540's records at the choices `(z₁, z₂)` whose four `c` are `t`, a sublist of
  the nine (#540's `Tables.admitted_values`), every satisfying record being the record of its
  own `z₁` and `z₂` (#540's `fixtureTwo_record_cover`); there are 3 or none
  (`notConverse_fibre_lengths`).

So the review's 9 and 3 are [Lean], with the fibres. *Admission* and lists of tuples; no pole,
and no axiom of choice. -/
theorem fixtureNotConverseImage_holds : fixtureNotConverseImage := by
  have hcov := fixtureTwo_record_cover
  have hlaws := fixtureTwo_record_laws
  have hlen2 := fixtureTwoCounts_holds.2.1
  have hrestr : ∀ a : Nat → Nat, fixtureTwo.IsRecord a → fixtureTwo.Laws a →
      [a 0, a 1, a 2, a 3] = [fixtureTwoRecord [a 4, a 5] 0, fixtureTwoRecord [a 4, a 5] 1,
        fixtureTwoRecord [a 4, a 5] 2, fixtureTwoRecord [a 4, a 5] 3] := fun a ha hl => by
    rw [hcov a ha hl 0 (by rw [hlen2]; decide), hcov a ha hl 1 (by rw [hlen2]; decide),
      hcov a ha hl 2 (by rw [hlen2]; decide), hcov a ha hl 3 (by rw [hlen2]; decide)]
    rfl
  refine ⟨by decide, by decide, fun b hb => twoTrivial_laws_iff hb, twoTrivial_admitted_values,
    by decide, by decide +kernel, fun t ht => ?_, fun t ht => ?_⟩
  · constructor
    · rintro ⟨a, ha, hl, hr⟩
      have h4 : a 4 < 3 := ha 4 (by rw [hlen2]; decide)
      have h5 : a 5 < 3 := ha 5 (by rw [hlen2]; decide)
      have hu : [a 4, a 5] ∈ tuplesBelow [3, 3] :=
        mem_tuplesBelow_cons.mpr ⟨_, _, h4, mem_tuplesBelow_cons.mpr ⟨_, _, h5,
          List.mem_singleton.mpr rfl, rfl⟩, rfl⟩
      have ht' : t = [a 0, a 1, a 2, a 3] := by
        rw [← (notConverseSolutions_spec t ht).2]
        rw [← hr 0 (by decide), ← hr 1 (by decide), ← hr 2 (by decide), ← hr 3 (by decide),
          twoTrivial_restriction a (by decide : 0 < 4),
          twoTrivial_restriction a (by decide : 1 < 4),
          twoTrivial_restriction a (by decide : 2 < 4),
          twoTrivial_restriction a (by decide : 3 < 4)]
      rw [ht', hrestr a ha hl, fixtureTwoRecord_restriction _ hu]
      exact notConverseImage_mem _ (Nat.mod_lt _ (by decide))
    · intro hi
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
      have hs3 : s < 3 := List.mem_range.mp hs
      have hu : [s, 0] ∈ tuplesBelow [3, 3] :=
        mem_tuplesBelow_cons.mpr ⟨s, [0], hs3, mem_tuplesBelow_cons.mpr ⟨0, [], by decide,
          List.mem_singleton.mpr rfl, rfl⟩, rfl⟩
      obtain ⟨-, hrec, hl⟩ := hlaws [s, 0] hu
      refine ⟨_, hrec, hl, fun j hj => ?_⟩
      rw [twoTrivial_restriction _ hj]
      exact (by decide : ∀ s, s < 3 → ∀ j, j < 4 →
        fixtureTwoRecord [s, 0] j = [s, 2 * s % 3, 2 * s % 3, s].getD j 0) s hs3 j hj
  · have hnd : ((tuplesBelow [3, 3]).map fun u =>
        fixtureTwo.shape.value (fixtureTwoRecord u)).Nodup :=
      (fixtureTwo.admitted_values fixtureTwoFree fixtureTwoRecord fixtureTwo_free_lt hlaws
        hcov).1
    refine ⟨((tuplesBelow [3, 3]).filter fun u => decide ([fixtureTwoRecord u 0,
      fixtureTwoRecord u 1, fixtureTwoRecord u 2, fixtureTwoRecord u 3] = t)).map fun u =>
        fixtureTwo.shape.value (fixtureTwoRecord u),
      hnd.sublist (List.filter_sublist.map _),
      by rw [List.length_map]; exact notConverse_fibre_lengths t ht, fun v => ?_⟩
    constructor
    · rintro ⟨hadm, a, rfl, ha, hr⟩
      obtain ⟨a', he, ha', hl'⟩ := (fixtureTwo.admitted_iff _).mp hadm
      have hagree := (fixtureTwo.value_eq_iff ha ha').mp he
      have hu : [a' 4, a' 5] ∈ tuplesBelow [3, 3] :=
        map_mem_tuplesBelow (J := [4, 5]) (sz := fun _ => 3) fun i hi =>
          ha' i (by rw [hlen2]; exact (by decide : ∀ i ∈ [4, 5], i < 6) i hi)
      have hta : ∀ j, j < 4 → t.getD j 0 = a' j := fun j hj => by
        rw [← hr j hj, twoTrivial_restriction a hj, hagree j (by rw [hlen2]; omega)]
      have ht4 : t = [a' 0, a' 1, a' 2, a' 3] := by
        rw [← (notConverseSolutions_spec t ht).2, hta 0 (by decide), hta 1 (by decide),
          hta 2 (by decide), hta 3 (by decide)]
      obtain ⟨-, hrecu, -⟩ := hlaws [a' 4, a' 5] hu
      refine List.mem_map.mpr ⟨[a' 4, a' 5], List.mem_filter.mpr ⟨hu, decide_eq_true ?_⟩, ?_⟩
      · rw [ht4, hrestr a' ha' hl']
      · rw [he]
        exact (fixtureTwo.value_eq_iff hrecu ha').mpr fun i hi => (hcov a' ha' hl' i hi).symm
    · intro hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      obtain ⟨hu', hdec⟩ := List.mem_filter.mp hu
      have heq := of_decide_eq_true hdec
      obtain ⟨-, hrec, hl⟩ := hlaws u hu'
      refine ⟨(fixtureTwo.admitted_iff _).mpr ⟨_, rfl, hrec, hl⟩, _, rfl, hrec, fun j hj => ?_⟩
      rw [twoTrivial_restriction _ hj, ← heq]
      exact (getD_four hj).symm

/-! ### (g) At (R5)'s fixture -/

/-- **The lift of a record of fixture 1's unit 1-cell at a choice of `b_s(ab)` and `t_(s,s)(a)`**
(calibration; ledger L.encoding): #540's record of fixture 1's solved form at the record's
`c(ab, ba)` and `z_1(a)` and the two chosen values, as in #543's
`CentralRestriction.fixtureUnitCell_holds`. -/
def unitLift (b : Nat → Nat) (u : List Nat) : Nat → Nat :=
  fixtureOneRecord [b 0, u.getD 0 0, u.getD 1 0, b 2]

/-- **(g) The nine lifts at (R5)'s fixture, as a list of admitted values, proved** (calibration;
ledger G1.rel, given S0.* and L.encoding; the review of #543, item 7): `fixtureUnitCellLifts`.
For a record `b` that satisfies the restricted laws, the list is the values of `unitLift b` at
the nine choices below 3. Each is admitted (#540's `fixtureOne_record_laws`) and restricts to
`b` (#543's `CentralRestriction.fixtureOneUnit_records_iff` and the places that the inclusion
reads); two of them have different values, their records differing at `b_s(ab)` or
`t_(s,s)(a)`; and every admitted value that restricts to `b` is one of them, its record being
#540's record of its own four free coordinates (`fixtureOne_record_cover`), two of which the
restriction reads. *Admission*; no pole, and no axiom of choice. -/
theorem fixtureUnitCellLifts_holds : fixtureUnitCellLifts := by
  intro b hb hl
  have hlen := fixtureOneCounts_holds.2.1
  have hread : ∀ (a : Nat → Nat) (j : Nat), j < 6 →
      readThrough (TableMap.identity.reindex fixtureOneUnit fixtureOne) a j =
        a ([0, 1, 6, 7, 8, 9].getD j 0) := fun a j hj =>
    readThrough_coord a (fixtureOneUnit_reindex j hj)
  obtain ⟨h1, h3, h4, h5⟩ := (fixtureOneUnit_records_iff hb).mp hl
  have r : ∀ i, i < 6 → b i < 3 := fun i hi => hb i (by rw [fixtureOneUnit_length]; exact hi)
  have hmem : ∀ u ∈ tuplesBelow [3, 3], [b 0, u.getD 0 0, u.getD 1 0, b 2] ∈
      tuplesBelow (fixtureOneFree.map fun _ => fixtureOne.modulus) := fun u hu => by
    obtain ⟨x, u₁, hx, hu₁, rfl⟩ := mem_tuplesBelow_cons.mp hu
    obtain ⟨y, u₂, hy, hu₂, rfl⟩ := mem_tuplesBelow_cons.mp hu₁
    obtain rfl : u₂ = [] := List.mem_singleton.mp hu₂
    exact mem_tuplesBelow_cons.mpr ⟨_, _, r 0 (by decide), mem_tuplesBelow_cons.mpr ⟨_, _, hx,
      mem_tuplesBelow_cons.mpr ⟨_, _, hy, mem_tuplesBelow_cons.mpr ⟨_, _, r 2 (by decide),
        List.mem_singleton.mpr rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have hlift : ∀ u ∈ tuplesBelow [3, 3], fixtureOne.IsRecord (unitLift b u) ∧
      fixtureOne.Laws (unitLift b u) := fun u hu =>
    (fixtureOne_record_laws _ (hmem u hu)).2
  have hres : ∀ u, ∀ j, j < 6 →
      readThrough (TableMap.identity.reindex fixtureOneUnit fixtureOne) (unitLift b u) j = b j :=
    fun u j hj => by
      rw [hread _ j hj]
      match j, hj with
      | 0, _ => rfl
      | 1, _ => exact h1.symm
      | 2, _ => rfl
      | 3, _ => exact h3.symm
      | 4, _ => exact h4.symm
      | 5, _ => exact h5.symm
      | j + 6, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 j))
  refine ⟨(tuplesBelow [3, 3]).map fun u => fixtureOne.shape.value (unitLift b u), ?_,
    by rw [List.length_map]; decide, fun v => ?_⟩
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {u u'} hu hu' hne e => hne ?_)
      (nodup_tuplesBelow _))
    have hagree := (fixtureOne.value_eq_iff (hlift u hu).1 (hlift u' hu').1).mp e
    have e2 := hagree 2 (by rw [hlen]; decide)
    have e4 := hagree 4 (by rw [hlen]; decide)
    obtain ⟨x, u₁, -, hu₁, rfl⟩ := mem_tuplesBelow_cons.mp hu
    obtain ⟨y, u₂, -, hu₂, rfl⟩ := mem_tuplesBelow_cons.mp hu₁
    obtain rfl : u₂ = [] := List.mem_singleton.mp hu₂
    obtain ⟨x', u₁', -, hu₁', rfl⟩ := mem_tuplesBelow_cons.mp hu'
    obtain ⟨y', u₂', -, hu₂', rfl⟩ := mem_tuplesBelow_cons.mp hu₁'
    obtain rfl : u₂' = [] := List.mem_singleton.mp hu₂'
    have ex : x = x' := e2
    have ey : y = y' := e4
    rw [ex, ey]
  · constructor
    · rintro ⟨hadm, a, rfl, ha, hr⟩
      obtain ⟨a', he, ha', hl'⟩ := (fixtureOne.admitted_iff _).mp hadm
      have hagree := (fixtureOne.value_eq_iff ha ha').mp he
      have hr' : ∀ j, j < 6 → a' ([0, 1, 6, 7, 8, 9].getD j 0) = b j := fun j hj => by
        rw [← hr j hj, hread a j hj]
        exact (hagree _ (by rw [hlen]; revert j; decide)).symm
      have hu : [a' 2, a' 4] ∈ tuplesBelow [3, 3] :=
        map_mem_tuplesBelow (J := [2, 4]) (sz := fun _ => 3) fun i hi =>
          ha' i (by rw [hlen]; exact (by decide : ∀ i ∈ [2, 4], i < 14) i hi)
      refine List.mem_map.mpr ⟨[a' 2, a' 4], hu, ?_⟩
      rw [he]
      refine (fixtureOne.value_eq_iff (hlift _ hu).1 ha').mpr fun i hi => ?_
      rw [fixtureOne_record_cover a' ha' hl' i hi]
      show fixtureOneRecord [b 0, a' 2, a' 4, b 2] i =
        fixtureOneRecord [a' 0, a' 2, a' 4, a' 6] i
      rw [← hr' 0 (by decide), ← hr' 2 (by decide)]
      rfl
    · intro hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact ⟨(fixtureOne.admitted_iff _).mpr ⟨_, rfl, (hlift u hu).1, (hlift u hu).2⟩, _, rfl,
        (hlift u hu).1, hres u⟩

/-! ## 4. Two lookup fixtures (the review of #543, item 4) -/

/-! ### (h) A lookup that omits in-range tuples because of a fibre mismatch -/

/-- **The second object adds no coordinate** (calibration; ledger L.encoding): `secondObject`'s
coordinates are fixture 1's, computed by the kernel. -/
theorem secondObject_coordinates : secondObject.coordinates = fixtureOne.coordinates := by
  decide +kernel

/-- **The second object adds no generated form** (calibration; ledger L.encoding): every
instance at the new cells would read a point over the second object, and there is none;
computed by the kernel. -/
theorem secondObject_forms : secondObject.forms = fixtureOne.forms := by
  decide +kernel

/-- **The second object's generated constraints are fixture 1's** (calibration; ledger
L.encoding): the constraints of the same forms at the same modulus. -/
theorem secondObject_constraints : secondObject.constraints = fixtureOne.constraints := by
  show secondObject.forms.map (Form.constraint secondObject.modulus) =
    fixtureOne.forms.map (Form.constraint fixtureOne.modulus)
  rw [secondObject_forms]
  rfl

/-- **The sizes of the endpoint shape of `secondObject`** (calibration; ledger S0.sorts):
computed by the kernel. -/
theorem partialShape_sizes :
    partialShape.sizes = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3] := by
  decide +kernel

/-- **The endpoint shape of `secondObject` has 18 coordinates** (calibration; ledger
S0.sorts). -/
theorem partialShape_arity : partialShape.arity = 18 := by
  decide +kernel

/-- **A coordinate of the record has three allowed values** (calibration; ledger S0.sorts). -/
theorem partialShape_size_of_lt : ∀ i : Nat, i < 14 → partialShape.size i = 3 := by
  intro i hi
  show partialShape.sizes.getD i 0 = 3
  rw [partialShape_sizes]
  revert i
  decide

/-- **Every field of the endpoint shape has an allowed value** (calibration; ledger
S0.sorts). -/
theorem partialShape_size_pos : ∀ i : Nat, i < 18 → 0 < partialShape.size i := by
  intro i hi
  show 0 < partialShape.sizes.getD i 0
  rw [partialShape_sizes]
  revert i
  decide

/-- **The partial lookup, as a list of rows** (calibration; ledger L.encoding): fixture 1's eight
rows, computed by the kernel. -/
theorem partialLookup_eq : partialLookup = ⟨[14, 15, 16], 17,
    [⟨[0, 0, 0], .const 0⟩, ⟨[0, 0, 1], .const 0⟩, ⟨[0, 1, 0], .const 0⟩, ⟨[0, 1, 1], .const 0⟩,
      ⟨[1, 0, 0], .const 0⟩, ⟨[1, 0, 1], .coord 2⟩, ⟨[1, 1, 0], .coord 3⟩,
      ⟨[1, 1, 1], .const 0⟩]⟩ := by
  decide +kernel

/-- **The central constraints are well-scoped on the endpoint shape** (calibration; ledger
L.encoding): they read the record's fourteen coordinates. -/
theorem secondObject_wellScoped :
    ∀ c ∈ secondObject.constraints, c.WellScoped partialShape := by
  intro c hc i hi
  have h := secondObject.wellScoped c hc i hi
  rw [secondObject.arity_shape, secondObject_coordinates, fixtureOneCounts_holds.2.1] at h
  rw [partialShape_arity]
  omega

/-- **The central constraints read neither a selector nor the output** (calibration; ledger
L.encoding). -/
theorem secondObject_scopes : ∀ c ∈ secondObject.constraints, ∀ i ∈ c.scope,
    i ∉ partialLookup.selectors ∧ i ≠ partialLookup.output := by
  intro c hc i hi
  have h := secondObject.wellScoped c hc i hi
  rw [secondObject.arity_shape, secondObject_coordinates, fixtureOneCounts_holds.2.1] at h
  rw [partialLookup_eq]
  exact (by decide : ∀ i : Nat, i < 14 → i ∉ [14, 15, 16] ∧ i ≠ 17) i h

/-- **An assignment that satisfies the central constraints on the endpoint shape** (calibration;
ledger L.encoding): it is in range at the 18 coordinates, and fixture 1's seven laws hold of
it; as #543's `Selectors.fixtureOne_satisfies_iff`, on this shape. -/
theorem partial_satisfies_iff (a : Nat → Nat) :
    partialShape.Satisfies secondObject.constraints (partialShape.value a) ↔
      (∀ i, i < 18 → a i < partialShape.size i) ∧ fixtureOne.Laws a := by
  rw [partialShape.satisfies_value_iff secondObject_wellScoped a, partialShape_arity]
  refine and_congr_right fun ha => ?_
  rw [secondObject_constraints]
  refine fixtureOne.constraints_hold_iff fun i hi => ?_
  rw [fixtureOneCounts_holds.2.1] at hi
  have h := ha i (Nat.lt_trans hi (by decide))
  rw [partialShape_size_of_lt i hi] at h
  exact h

/-- **The 81 records of fixture 1's solved form satisfy the central constraints on the endpoint
shape** (calibration; ledger L.encoding): #540's `fixtureOne_record_laws`, the lookup's fields
holding `0` (#543's `Selectors.fixtureOneRecord_high`). -/
theorem partial_records_satisfy : ∀ a ∈ (tuplesBelow [3, 3, 3, 3]).map fixtureOneRecord,
    partialShape.Satisfies secondObject.constraints (partialShape.value a) := by
  intro a ha
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨-, hrec, hlaws⟩ := fixtureOne_record_laws u hu
  refine (partial_satisfies_iff _).mpr ⟨fun i hi => ?_, hlaws⟩
  rcases Nat.lt_or_ge i 14 with h | h
  · rw [partialShape_size_of_lt i h]
    exact hrec i (by rw [fixtureOneCounts_holds.2.1]; exact h)
  · rw [fixtureOneRecord_high u h]
    exact partialShape_size_pos i hi

/-- **Two of the 81 records differ off the lookup's fields** (calibration; ledger L.encoding):
#543's `Selectors.fixtureOne_records_pairwise`, the two shapes having 18 coordinates and the two
lookups one selector triple and output. -/
theorem partial_records_pairwise :
    ((tuplesBelow [3, 3, 3, 3]).map fixtureOneRecord).Pairwise fun a a' =>
      ∃ i, i < partialShape.arity ∧ i ∉ partialLookup.selectors ∧
        i ≠ partialLookup.output ∧ a i ≠ a' i := by
  have h := fixtureOne_records_pairwise
  rw [fixtureOneShape_arity, fixtureOneLookup_eq] at h
  rw [partialShape_arity, partialLookup_eq]
  exact h

/-- **Every assignment that satisfies the central constraints on the endpoint shape is, off the
lookup's fields, one of the 81 records** (calibration; ledger L.encoding): #540's
`fixtureOne_record_cover`. -/
theorem partial_records_cover : ∀ a : Nat → Nat,
    partialShape.Satisfies secondObject.constraints (partialShape.value a) →
      ∃ b ∈ (tuplesBelow [3, 3, 3, 3]).map fixtureOneRecord,
        ∀ i, i < partialShape.arity → i ∉ partialLookup.selectors →
          i ≠ partialLookup.output → a i = b i := by
  intro a hsat
  obtain ⟨ha, hlaws⟩ := (partial_satisfies_iff a).mp hsat
  have hrec : fixtureOne.IsRecord a := fun i hi => by
    rw [fixtureOneCounts_holds.2.1] at hi
    have h := ha i (Nat.lt_trans hi (by decide))
    rw [partialShape_size_of_lt i hi] at h
    exact h
  have hmem : fixtureOneFree.map a ∈ tuplesBelow [3, 3, 3, 3] :=
    map_mem_tuplesBelow (sz := fun _ => 3) fun i hi =>
      hrec i (by rw [fixtureOneCounts_holds.2.1]; revert i; decide)
  refine ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, fun i hi hs ho => ?_⟩
  have hlt : i < 14 := by
    rw [partialShape_arity] at hi
    rw [partialLookup_eq] at hs ho
    revert i
    decide
  exact fixtureOne_record_cover a hrec hlaws i (by rw [fixtureOneCounts_holds.2.1]; exact hlt)

/-- **(h) A lookup that omits in-range tuples because of a fibre mismatch, proved** (calibration;
ledger G1.rel, given S0.* and L.encoding; the review of #543, item 4): `fixturePartialBranch`.
The lists, the counts of forbidden assignments, the tables' tests and the lookup's validation are
computed by the kernel; that the arrow `2a + d` does not lie over the source of the 1-cell `2`
is computed at the four tuples; and the 648 admitted values are #543's (S5) count
(`Selectors.Lookup.admitted_values`) at #540's 81 records and the eight rows, as #543's fixture
at fixture 1 has them, on this shape. That no admitted record has `u = 2` is the lookup's
graph: its selector tuple has a row, and no row has `u = 2`. *Admission*; no pole, and no axiom
of choice. -/
theorem fixturePartialBranch_holds : fixturePartialBranch := by
  have hv : partialLookup.Valid partialShape :=
    (partialLookup.validate_iff partialShape).mp (by decide +kernel)
  obtain ⟨hnodup, hlength, hadm⟩ := Lookup.admitted_values secondObject_wellScoped hv
    secondObject_scopes _ partial_records_satisfy partial_records_pairwise partial_records_cover
  have hvalid : validate secondObject = true ∧ validateStrict secondObject = true := by
    decide +kernel
  unfold fixturePartialBranch
  refine ⟨secondObject_coordinates, secondObject_constraints, by decide +kernel,
    by decide +kernel, by decide +kernel, fun p hp => ?_,
    ⟨(validate_iff _).mp hvalid.1, (validateStrict_iff _).mp hvalid.2⟩, partialShape_sizes,
    partialLookup_eq, by decide +kernel, by decide +kernel, fun a d ha hd => ?_,
    by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨_, hnodup, hlength.trans ?_, hadm⟩, by decide, fun a hadm' => ?_⟩
  · have hp' : p < 2 := hp
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> rfl
  · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> decide +kernel
  · rw [List.length_map, length_tuplesBelow, partialLookup_eq]
    decide
  · obtain ⟨-, -, ⟨r, hr, he⟩, -⟩ := hadm'
    have h0 : ∀ r ∈ partialLookup.rows, r.tuple.getD 0 0 < 2 := by
      rw [partialLookup_eq]
      decide
    have h := h0 r hr
    rw [he] at h
    have hsel : partialLookup.selectors.map a = [a 14, a 15, a 16] := by
      rw [partialLookup_eq]
      rfl
    rw [hsel] at h
    have h' : a 14 < 2 := h
    omega

/-! ### (i) A valid lookup whose selected coordinate is a selector -/

/-- **(i) A valid lookup whose selected coordinate is a selector, proved** (calibration; ledger
G1.rel, given S0.* and L.encoding; the review of #543, item 4): `fixtureSelectorAlias`. The
validation, the rows, the slots, the scopes and the forbidden assignments are computed by the
kernel. Its meaning is #543's (S3) function form (`Selectors.Lookup.inGraph_iff_valueAt`), the
row tuples being distinct, at each of the three values of the selector. No axiom of choice. -/
theorem fixtureSelectorAlias_holds : fixtureSelectorAlias := by
  unfold fixtureSelectorAlias
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl, by decide +kernel, by decide +kernel,
    fun a ha => ?_⟩
  have hv : selectorLookup.Valid aliasShape :=
    (selectorLookup.validate_iff aliasShape).mp (by decide +kernel)
  rw [Lookup.inGraph_iff_valueAt hv.2.2.2.2.2.1 a]
  show (selectorLookup.rowAt [a 0]).map (fun r => select r.value a) = some (a 1) ↔ _
  rcases (by omega : a 0 = 0 ∨ a 0 = 1 ∨ a 0 = 2) with h | h | h
  · have hr : selectorLookup.rowAt [a 0] = some ⟨[0], .coord 0⟩ := by
      rw [h]
      decide
    rw [hr]
    show some (a 0) = some (a 1) ↔ _
    rw [Option.some.injEq]
    constructor
    · exact fun e => .inl ⟨h, e.symm⟩
    · rintro (⟨-, e⟩ | ⟨h', -⟩ | ⟨h', -⟩)
      · exact e.symm
      · exact absurd (h.symm.trans h') (by decide)
      · exact absurd (h.symm.trans h') (by decide)
  · have hr : selectorLookup.rowAt [a 0] = some ⟨[1], .coord 2⟩ := by
      rw [h]
      decide
    rw [hr]
    show some (a 2) = some (a 1) ↔ _
    rw [Option.some.injEq]
    constructor
    · exact fun e => .inr (.inl ⟨h, e.symm⟩)
    · rintro (⟨h', -⟩ | ⟨-, e⟩ | ⟨h', -⟩)
      · exact absurd (h.symm.trans h') (by decide)
      · exact e.symm
      · exact absurd (h.symm.trans h') (by decide)
  · have hr : selectorLookup.rowAt [a 0] = some ⟨[2], .const 1⟩ := by
      rw [h]
      decide
    rw [hr]
    show some 1 = some (a 1) ↔ _
    rw [Option.some.injEq]
    constructor
    · exact fun e => .inr (.inr ⟨h, e.symm⟩)
    · rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨-, e⟩)
      · exact absurd (h.symm.trans h') (by decide)
      · exact absurd (h.symm.trans h') (by decide)
      · exact e.symm

end CentralFixtures

end TranscendentalSyntax.MLL.CaseTyped
