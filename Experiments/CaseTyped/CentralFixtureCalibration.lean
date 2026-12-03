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
specification cannot import. No module imports it, and no Gate 0 definition, base target, existing
statement or checker changes.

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

end CentralFixtures

end TranscendentalSyntax.MLL.CaseTyped
