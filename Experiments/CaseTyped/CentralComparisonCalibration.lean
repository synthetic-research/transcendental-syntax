import Experiments.CaseTyped.CentralComparisonProofs

/-!
# R_c⁺: the comparison of the central tables with independent categorical data, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves one fixture of the statement-first
specification `CaseTyped.CentralComparison`, H8-13d's splitting obstruction at `C2`, by its `_holds`
theorem, through the comparison that `CaseTyped.CentralComparisonProofs` proves. No module imports
it. The tests and lists below are computed by the kernel's evaluation (`decide +kernel`), with no
`native_decide`; the rest reads the statements of `CaseTyped.CentralComparisonProofs`.

**What it proves.**
- `CentralComparison.fixtureSplittingTwo_holds`: at H8-13d's splitting tables with `n = 2`, checked
  and with `StrictLaws`, the normal-unit, factorisation-normal pseudofunctors on the decoded total
  category over each fibre class `c_a` are counted, as pseudofunctor data: `[2, 2]` at `ε = 0` and
  `[2, 0]` at `ε = 1`.

**How.** The tables have two coordinates, `c(1, 1)` and `z_1(0)` (computed); a record `(x, y)` of
them satisfies the seven laws for every `x` at `ε = 0`, and iff `x = 0` at `ε = 1` (computed on
#540's generated forms, read through #540's `Tables.forms_zeroAt_iff`). By
`centralComparison_equivalence`, the normal-unit, factorisation-normal pseudofunctors are the
decodings of the admitted codes, without repetition; the fibre class of a decoding is its `c(1, 1)`
(`CentralComparison.splittingTwo_fibreClass`, by `CentralComparison.decode_vertical_vertical`). So
the pseudofunctors over the class `a` are the decodings of `(a, 0)` and `(a, 1)` when `(a, ·)` is
admitted, and none otherwise (`CentralComparison.splittingTwo_counts`).

**Source contract.** As in `CaseTyped.CentralComparison`: H8-13 (#58 record 7341828593), §d, ll. 43
and 53, and the review of #556 (review 6177271465, item 6). The tables `CentralComparison.splitting`
as the specification defines them; #544's `validate_iff` and `validateStrict_iff`; #556's
`check_of_validate`, `codeOf` and `Code.toRecord_of_lt`; #540's `Tables.forms_zeroAt_iff` and
`centralLaws_normalisation`; and the statements (1) to (3) of `CaseTyped.CentralComparisonProofs`
with its value lemmas.

**The numbers, and their standing.** All [Lean]: the coordinates `c(1, 1)` and `z_1(0)`, the
admitted records, and the counts `[2, 2]` and `[2, 0]`, which are H8-13d's (l. 53) at `C2`.

**What is not claimed.** Nothing beyond the fixture: the fixtures at `C3`
(`CentralComparison.fixtureSplittingThree`) and #552's tables (`CentralComparison.fixtureSlices`)
are proved in `CaseTyped.CentralComparisonGateCalibration`, and H8-12e's mixed cocycle
(`CentralComparison.fixtureMixed`) in `CaseTyped.CentralComparisonMixedCalibration`. The counts are
of pseudofunctor data, objects, not of classes up to icons or cohomology;
no mapping bicategory is compared; nothing is claimed for an arbitrary `W`, about stellar execution,
or about dependent or higher types, identity types or univalence; and no item of C3, B1.5 or H8 is
closed.

**Choices made here.**
- *The records are named by their two values* (`CentralComparison.splittingRecord`), `x` at the
  coordinate `c(1, 1)` and `y` at `z_1(0)`; the codes are their `codeOf`.
- *The seven laws are decided on #540's generated forms*, a `Bool` computation per record, rather
  than by solving them: the records in range are four.
- *Admission is read through #556's `CentralBundles.admitted_value_iff`*, the clause of
  `centralBundles_classes` that uses no choice.

**Choice.** No declaration of this module uses `Classical.choice`: every theorem is a kernel
evaluation or reads statements (1) to (3), which use none.

**Ledger** (plan §4). Scope: base. Calibration, proved: `fixtureSplittingTwo_holds`, with its
fixture's row, which is now proved (G1.rel, given S0.* and L.encoding); its lemmas, calibration
rows, proved (L.encoding); the records, a calibration row (L.encoding).

**Imports.** `CaseTyped.CentralComparisonProofs`, for the statements and their lemmas, and through
it the specification, the independent data and #540's to #556's modules. No other calibration
module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

namespace CentralComparison

open CentralLaws CentralTables CentralBundles CentralTwoCategories

/-- **A record of the splitting tables at `n = 2`** (calibration; ledger L.encoding; H8-13d,
l. 43): `x` at the coordinate `0`, which is `c(1, 1)`, `y` at the coordinate `1`, which is
`z_1(0)`, and `0` beyond. -/
def splittingRecord (x y : Nat) : Nat → Nat := fun i => if i = 0 then x else if i = 1 then y else 0

/-- **The fibre class of a decoding at the splitting tables at `n = 2`** (calibration; ledger
L.encoding; H8-13d, l. 43): a decoding has the fibre class `c_a` iff its code's `c(1, 1)` is `a`.
Its compositor at `V_k` and `V_h` is the code's `c(k, h)` (`decode_vertical_vertical`), which is
`c(1, 1)` at `k = h = 1`, where `k + h = 2`, and `0` at the other arrows, no coordinates. -/
theorem splittingTwo_fibreClass {ε : Nat}
    (hcoord : (splitting 2 ε).coordinates = [Unknown.c 1 1, Unknown.z 1 0]) (C : Checked)
    (hC : C.tables = splitting 2 ε) (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrictTwoGroupoid) (hA : (decodeAction C).IsStrict) (c : Code C.tables)
    (hc : C.tables.IsRecord c.toRecord) {a : Nat} (ha : a < 2) :
    FibreClass (decode C hG hA hm c) 2 a ↔ c.toRecord 0 = a := by
  have harr : C.tables.arrows = 2 := by rw [hC]; rfl
  have hcoordC : C.tables.coordinates = [Unknown.c 1 1, Unknown.z 1 0] := by rw [hC]; exact hcoord
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨hslot, hnone, -, -, -, -⟩ := hval c.toRecord
  have h0 : c.toRecord 0 < C.tables.modulus := hc 0 (by rw [hcoordC]; decide)
  have key : ∀ (k h : (decodeAction C).Arrow)
      (hkh : (decodeAction C).src k = (decodeAction C).tgt h),
      (curryC (decode C hG hA hm c) k h hkh).val =
        if Fin.val k + Fin.val h = 2 then c.toRecord 0 else 0 := by
    intro k h hkh
    have hk : Fin.val k < 2 := by have := k.isLt; omega
    have hh : Fin.val h < 2 := by have := h.isLt; omega
    have v := decode_vertical_vertical C hm hG hA c k h hkh
    by_cases h11 : Fin.val k + Fin.val h = 2
    · rw [ite_eq_left h11]
      have e : C.tables.c c.toRecord (Fin.val k) (Fin.val h) = (c.toRecord 0 : Int) := by
        rw [show Fin.val k = 1 by omega, show Fin.val h = 1 by omega]
        exact hslot 0 _ (by rw [hcoordC]; rfl)
      rw [e] at v
      exact nat_eq_of_eqMod (Fin.isLt _) h0 v
    · rw [ite_eq_right h11]
      have e : C.tables.c c.toRecord (Fin.val k) (Fin.val h) = 0 := by
        apply hnone
        rw [hcoordC]
        rcases (by omega : Fin.val k = 0 ∨ Fin.val k = 1) with e1 | e1 <;>
          rcases (by omega : Fin.val h = 0 ∨ Fin.val h = 1) with e2 | e2 <;>
          rw [e1, e2]
        · decide
        · decide
        · decide
        · exact absurd (by omega) h11
      rw [e] at v
      exact nat_eq_of_eqMod (Fin.isLt _) hm v
  have one : 1 < C.tables.arrows := by rw [harr]; decide
  constructor
  · intro hF
    have hsrc : (decodeAction C).src ⟨1, one⟩ = (decodeAction C).tgt ⟨1, one⟩ := Fin.ext (by
      show C.tables.src 1 = C.tables.tgt 1
      rw [hC]
      rfl)
    have e₁ := key ⟨1, one⟩ ⟨1, one⟩ hsrc
    have e₂ : (if (1 : Nat) + 1 = 2 then c.toRecord 0 else 0) = c.toRecord 0 :=
      ite_eq_left rfl
    have e₃ : c.toRecord 0 = a * ((1 + 1) / 2) % 2 :=
      (e₁.trans e₂).symm.trans (hF ⟨1, one⟩ ⟨1, one⟩ hsrc)
    rw [show (1 + 1) / 2 = 1 from rfl, Nat.mul_one, Nat.mod_eq_of_lt ha] at e₃
    exact e₃
  · intro h0a k h hkh
    rw [key]
    have hk : Fin.val k < 2 := by have := k.isLt; omega
    have hh : Fin.val h < 2 := by have := h.isLt; omega
    by_cases h11 : Fin.val k + Fin.val h = 2
    · rw [ite_eq_left h11, h11, show 2 / 2 = 1 from rfl, Nat.mul_one, Nat.mod_eq_of_lt ha]
      exact h0a
    · rw [ite_eq_right h11, show (Fin.val k + Fin.val h) / 2 = 0 by omega, Nat.mul_zero,
        Nat.zero_mod]

/-- **The splitting counts at `n = 2`, from computed data** (calibration; ledger L.encoding):
`SplittingCounts 2 ε counts` follows from the validations, the two coordinates, the admitted
records `(x, y)`, those whose `x` passes a test, and the counts that the test gives. The
pseudofunctors over the class `a` are the decodings of `(a, 0)` and `(a, 1)` when `a` passes, and
none otherwise, by `centralComparison_equivalence` and `splittingTwo_fibreClass`. -/
theorem splittingTwo_counts {ε : Nat} (X : Nat → Bool) {counts : List Nat}
    (hv : validate (splitting 2 ε) = true) (hs : validateStrict (splitting 2 ε) = true)
    (hcoord : (splitting 2 ε).coordinates = [Unknown.c 1 1, Unknown.z 1 0])
    (hforms : ∀ x, x < 2 → ∀ y, y < 2 →
      ((∀ f ∈ (splitting 2 ε).forms, EqMod 2 (f.eval (splittingRecord x y)) 0) ↔ X x = true))
    (hcounts : ∀ a, a < 2 → counts.getD a 0 = if X a = true then 2 else 0) :
    SplittingCounts 2 ε counts := by
  refine ⟨by simp only [check_of_validate hv, Option.isSome_some], (validateStrict_iff _).mp hs, ?_⟩
  intro C hC hG hA a ha
  have hmod : C.tables.modulus = 2 := by rw [hC]; rfl
  have hm : 0 < C.tables.modulus := by rw [hmod]; decide
  have hcoordC : C.tables.coordinates = [Unknown.c 1 1, Unknown.z 1 0] := by rw [hC]; exact hcoord
  have hlen : C.tables.coordinates.length = 2 := by rw [hcoordC]; rfl
  have hlaws : ∀ x, x < 2 → ∀ y, y < 2 → (C.tables.Laws (splittingRecord x y) ↔ X x = true) := by
    intro x hx y hy
    rw [hC]
    exact ((splitting 2 ε).forms_zeroAt_iff _).symm.trans (hforms x hx y hy)
  obtain ⟨hNU, hFN, -, hED, hDE⟩ := centralComparison_equivalence_holds C hm hG hA
  have hadm : ∀ c : Code C.tables,
      c.Admitted ↔ C.tables.IsRecord c.toRecord ∧ C.tables.Laws c.toRecord :=
    fun c => CentralBundles.admitted_value_iff C.tables c.toRecord
  -- the codes of the records `(x, y)`
  have hcode : ∀ x y, (codeOf C.tables (splittingRecord x y)).toRecord = splittingRecord x y := by
    intro x y
    funext i
    show (if h : i < C.tables.coordinates.length then splittingRecord x y i else 0) = _
    by_cases hi : i < C.tables.coordinates.length
    · exact dite_eq_left hi
    · rw [dite_eq_right hi]
      rw [hlen] at hi
      show 0 = if i = 0 then x else if i = 1 then y else 0
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hrange : ∀ x y, x < 2 → y < 2 →
      C.tables.IsRecord (codeOf C.tables (splittingRecord x y)).toRecord := by
    intro x y hx hy i _
    rw [hcode, hmod]
    show (if i = 0 then x else if i = 1 then y else 0) < 2
    by_cases h0 : i = 0
    · rw [ite_eq_left h0]
      exact hx
    · rw [ite_eq_right h0]
      by_cases h1 : i = 1
      · rw [ite_eq_left h1]
        exact hy
      · rw [ite_eq_right h1]
        decide
  -- a code in range is the code of its two values
  have hof : ∀ c : Code C.tables, C.tables.IsRecord c.toRecord →
      c = codeOf C.tables (splittingRecord (c.toRecord 0) (c.toRecord 1)) := by
    intro c _
    funext j
    have hj : Fin.val j < 2 := by have := j.isLt; omega
    show c j = if Fin.val j = 0 then c.toRecord 0 else if Fin.val j = 1 then c.toRecord 1 else 0
    by_cases h0 : Fin.val j = 0
    · rw [ite_eq_left h0, Code.toRecord_of_lt c (by omega)]
      exact congrArg c (Fin.ext h0)
    · rw [ite_eq_right h0, ite_eq_left (by omega), Code.toRecord_of_lt c (by omega)]
      exact congrArg c (Fin.ext (by show Fin.val j = 1; omega))
  -- the decodings of the records `(a, y)`, when `a` passes
  have hgood : ∀ y, y < 2 → X a = true →
      (decode C hG hA hm (codeOf C.tables (splittingRecord a y))).NormalUnit ∧
        (decode C hG hA hm (codeOf C.tables (splittingRecord a y))).FactorisationNormal ∧
        FibreClass (decode C hG hA hm (codeOf C.tables (splittingRecord a y))) 2 a := by
    intro y hy hXa
    refine ⟨(hNU _).mp ?_, hFN _, (splittingTwo_fibreClass hcoord C hC hm hG hA _
      (hrange a y ha hy) ha).mpr ?_⟩
    · rw [hcode]
      exact (hlaws a ha y hy).mpr hXa
    · rw [hcode]
      exact ite_eq_left rfl
  refine ⟨if X a = true then [decode C hG hA hm (codeOf C.tables (splittingRecord a 0)),
      decode C hG hA hm (codeOf C.tables (splittingRecord a 1))] else [], ?_, ?_, ?_⟩
  · by_cases hXa : X a = true
    · rw [ite_eq_left hXa]
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, List.Pairwise.cons (fun _ h => nomatch h)
        List.Pairwise.nil⟩
      have he := congrArg (encode C hG hA) (List.mem_singleton.mp hmem)
      rw [hED _ (hrange a 0 ha (by decide)), hED _ (hrange a 1 ha (by decide))] at he
      have h1 := congrFun he ⟨1, by rw [hlen]; decide⟩
      have h2 : (0 : Nat) = 1 := h1
      exact absurd h2 (by decide)
    · rw [ite_eq_right hXa]
      exact List.Pairwise.nil
  · rw [hcounts a ha]
    by_cases hXa : X a = true
    · rw [ite_eq_left hXa, ite_eq_left hXa]
      rfl
    · rw [ite_eq_right hXa, ite_eq_right hXa]
      rfl
  · intro β
    constructor
    · rintro ⟨hN, hF, hcl⟩
      obtain ⟨hadmβ, hdec⟩ := hDE β hN hF
      obtain ⟨hrec, hlw⟩ := (hadm _).mp hadmβ
      obtain ⟨c, hcβ⟩ : ∃ c, c = encode C hG hA β := ⟨_, rfl⟩
      rw [← hcβ] at hdec hrec hlw
      rw [← hdec] at hcl
      have h0 : c.toRecord 0 = a :=
        (splittingTwo_fibreClass hcoord C hC hm hG hA c hrec ha).mp hcl
      have hc1 : c.toRecord 1 < 2 := hmod ▸ hrec 1 (by rw [hlen]; decide)
      have hceq := hof c hrec
      rw [h0] at hceq
      have hXa : X a = true := by
        refine (hlaws a ha _ hc1).mp ?_
        rw [← hcode, ← hceq]
        exact hlw
      rw [ite_eq_left hXa, ← hdec, hceq]
      rcases (by omega : c.toRecord 1 = 0 ∨ c.toRecord 1 = 1) with e | e
      · rw [e]
        exact List.mem_cons_self
      · rw [e]
        exact List.mem_cons_of_mem _ List.mem_cons_self
    · intro hmem
      by_cases hXa : X a = true
      · rw [ite_eq_left hXa] at hmem
        rcases List.mem_cons.mp hmem with e | hmem'
        · rw [e]
          exact hgood 0 (by decide) hXa
        · rw [List.mem_singleton.mp hmem']
          exact hgood 1 (by decide) hXa
      · rw [ite_eq_right hXa] at hmem
        exact nomatch hmem

/-- **H8-13d's obstruction at `C2`, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding; H8-13d, l. 53: "counts [2,2], [2,0]"): `CentralComparison.fixtureSplittingTwo`. The
kernel computes the validations, the coordinates and the seven laws of the four records, on #540's
generated forms; `splittingTwo_counts` turns them into the counts. No axiom of choice. -/
theorem fixtureSplittingTwo_holds : fixtureSplittingTwo :=
  ⟨splittingTwo_counts (fun _ => true) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide),
    splittingTwo_counts (fun x => x == 0) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)⟩

end CentralComparison

end TranscendentalSyntax.MLL.CaseTyped
