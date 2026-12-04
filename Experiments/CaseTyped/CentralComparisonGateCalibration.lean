import Experiments.CaseTyped.CentralComparisonProofs

/-!
# R_c⁺: the decisive H8 comparison's remaining fixtures, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves fixtures of the statement-first
specification `CaseTyped.CentralComparison` (the review of #556, review 6177271465, item 6), each
by its `_holds` theorem, as stated there, through the comparison that
`CaseTyped.CentralComparisonProofs` proves. No module imports it. The tests and lists below are
computed by the kernel's evaluation (`decide +kernel`), with no `native_decide`; the rest reads the
statements of `CaseTyped.CentralComparisonProofs`. It needs nothing of
`CaseTyped.CentralComparisonGate`, and does not import it.

**What it proves.**
- *Counting through the equivalence* (`CentralComparisonGate.counts_of_codes`): at checked tables,
  a list of admitted codes, without repetition, that is exactly those whose decoding has a property
  gives a list of the normal-unit, factorisation-normal pseudofunctors with it, of the same length:
  their decodings, by `centralComparison_equivalence`.
- *H8-13d's splitting counts at any `n`* (`CentralComparisonGate.splittingCounts_of`): the
  generalisation of #563's `CentralComparison.splittingTwo_counts` from `n = 2`. At `splitting n ε`
  whose coordinates are some `c(k, h)` and then some `z_θ(0)`, a code in range of the fibre class
  `c_a` is the code of the class record (`CentralComparisonGate.classRecord`): the class's values
  at the `c(k, h)` and the code's own values at the `z_θ(0)`. So the pseudofunctors over `c_a` are
  the decodings of the class records whose laws hold, among all assignments of the `z_θ(0)` below
  `n` (`CentralComparisonGate.vectors`); the kernel counts those.
- *`CentralComparison.fixtureSplittingThree_holds`*: at `n = 3`, the counts `[3, 3, 3]` at `ε = 0`
  and `[3, 0, 0]` at `ε = 1`, and `splitting 3 1` is #540's `fixtureTwo`.
- *`CentralComparison.fixtureSlices_holds`*: at #552's `translation 3`, `symmetric 3` and
  `semidirect 3`, the coboundary's code is admitted and not zero, and its decoding is normal-unit
  and factorisation-normal with the code as its encoding (`CentralComparisonGate.sliceAt_of`, from
  computed data, and `CentralComparisonGate.sliceTranslation`, `sliceSymmetric` and
  `sliceSemidirect`, one table each).

**Source contract.** As in `CaseTyped.CentralComparison`: H8-13 (#58 record 7341828593), §d, ll. 43
and 53: "Fibre cocycles c_a(k,h)=a floor((k+h)/n) … For ε=0 there are n such homomorphisms for
every a. For ε=1 a splitting exists iff a=0 … counts [2,2], [2,0], [3,3,3], [3,0,0]"; the review of
#556 (review 6177271465), item 6: "Use H8-13's C2 and C3 splitting obstruction and mixed cocycle,
plus nontrivial base 2-action/noncommuting order fixtures from #552". The tables
`CentralComparison.splitting`, `FibreClass`, `coboundaryCode` and `SliceAt` as the specification
defines them, and #552's `CentralFixtures.translation`, `symmetric` and `semidirect`; #544's
`validateStrict_iff`; #556's `check_of_validate`, `codeOf`, `Code.toRecord_of_le`,
`toRecord_codeOf_of_lt`, `codeOf_toRecord` and `admitted_value_iff`; #540's
`Tables.forms_zeroAt_iff` and `centralLaws_normalisation`; and #563's
`centralComparison_equivalence_holds`, `decode_vertical_vertical` and `nat_eq_of_eqMod`.

**The numbers, and their standing.** [Lean]: the six coordinates of `splitting 3 ε`, `c(1, 1)`,
`c(1, 2)`, `c(2, 1)`, `c(2, 2)`, `z_1(0)` and `z_2(0)`; and the counts `[3, 3, 3]` and `[3, 0, 0]`,
which are H8-13d's (l. 53) at `C3`. They count pseudofunctor data, objects, not classes up to icons
or cohomology (H8-13d: "counts are normalized functor OBJECTS, not homotopy classes"). The
admitted `z`-values at each class are `[0, 0]`, `[1, 2]` and `[2, 1]`, the homomorphisms
`C3 → Z/3`. At #552's tables, the coboundary codes are admitted, their first values `1`, `2` and
`2`.

**What is not claimed.** H8-12e's mixed cocycle, `CentralComparison.fixtureMixed`, is not proved
here: `CaseTyped.CentralComparisonMixedCalibration` proves it. Nothing beyond the fixtures proved
here. No mapping bicategory is
compared; nothing is claimed for an arbitrary `W`, about stellar execution, or about dependent or
higher types, identity types or univalence; and no item of C3, B1.5 or H8 is closed.

**Choices made here.**
- *The generalisation takes computed data*, as #563's `splittingTwo_counts` does: the validations,
  the coordinates, the class values off the coordinates, the assignments without repetition and
  the counts, each a hypothesis that the kernel checks at the instance. Only the assignments of the
  class's `z_θ(0)` are enumerated, `n ^ (n − 1)` of them for each class, not all `n ^ (n² − n)`
  records.
- *The laws are decided on #540's generated forms* (`CentralComparisonGate.lawsHold`), a `Bool`
  computation per record, read through `Tables.forms_zeroAt_iff`.
- *Admission is read through #556's `CentralBundles.admitted_value_iff`*, the clause of
  `centralBundles_classes` that uses no choice.
- *The slices are computed one table at a time*, each in its own theorem, and the declarations from
  there on are elaborated one after the other (`Elab.async false`), as #552's calibration does: the
  module builds in about 40 seconds, with a peak of about 4.7 GB.

**Duplication.** `CentralComparisonGate.splittingCounts_of` generalises #563's
`CentralComparison.splittingTwo_counts`, and its proof does the work of
`CentralComparison.splittingTwo_fibreClass` at every `n`: #563's calibration module may not be
imported, so its lemmas are redone here. An `example` checks that it gives the `C2` counts again.

**Choice.** No declaration of this module uses `Classical.choice`.

**Ledger** (plan §4). Scope: base. Calibration, proved: `fixtureSplittingThree_holds` and
`fixtureSlices_holds`, each with its fixture's row, which is now proved (G1.rel, given S0.* and
L.encoding); the counting lemmas, `sliceAt_of` and the three slices (L.encoding). Calibration,
target: the enumerations and records (`vectors`, `lawsHold`, `classRecord`, `classVectors`,
`zPart`), as fixture data (L.encoding).

**Imports.** `CaseTyped.CentralComparisonProofs`, for the statements and #563's lemmas, and through
it the specification, the independent data and #540's to #556's modules. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

namespace CentralComparisonGate

open CentralLaws CentralTables CentralBundles CentralTwoCategories CentralComparison

/-! ## 1. Counting pseudofunctors through the equivalence -/

/-- **Pseudofunctors counted by codes** (calibration; ledger L.encoding; the review of #556,
item 6): at checked tables with the decoded laws and `m > 0`, if the admitted codes whose decoding
has `P` are the members of a list without repetition, then the normal-unit, factorisation-normal
pseudofunctors with `P` are the members of a list without repetition of the same length, the
decodings, by `centralComparison_equivalence`. -/
theorem counts_of_codes (C : Checked) (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrictTwoGroupoid) (hA : (decodeAction C).IsStrict)
    (P : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus → Prop)
    (Lc : List (Code C.tables)) (hnd : Lc.Nodup)
    (hsound : ∀ c ∈ Lc, c.Admitted ∧ P (decode C hG hA hm c))
    (hcomplete : ∀ c : Code C.tables, c.Admitted → P (decode C hG hA hm c) → c ∈ Lc) :
    ∃ L : List (PseudofunctorData (decodedTotal C hG hA) C.tables.modulus),
      L.Nodup ∧ L.length = Lc.length ∧
        ∀ β, (β.NormalUnit ∧ β.FactorisationNormal ∧ P β) ↔ β ∈ L := by
  obtain ⟨-, -, hadm, hED, hDE⟩ := centralComparison_equivalence_holds C hm hG hA
  refine ⟨Lc.map (decode C hG hA hm), ?_, List.length_map _, fun β => ⟨?_, ?_⟩⟩
  · refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
      ((List.nodup_iff_pairwise_ne.mp hnd).imp_of_mem fun hc hc' hne he => hne ?_))
    rw [← hED _ ((hadm _).mp (hsound _ hc).1).1, ← hED _ ((hadm _).mp (hsound _ hc').1).1, he]
  · rintro ⟨hN, hF, hP⟩
    obtain ⟨hadmβ, hdec⟩ := hDE β hN hF
    exact List.mem_map.mpr ⟨_, hcomplete _ hadmβ (by rw [hdec]; exact hP), hdec⟩
  · intro hβ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hβ
    obtain ⟨hadmc, hP⟩ := hsound c hc
    obtain ⟨-, hN, hF⟩ := (hadm c).mp hadmc
    exact ⟨hN, hF, hP⟩

/-! ## 2. H8-13d's splitting counts at any `n` -/

/-- **The assignments of `len` values below `n`** (calibration; ledger L.encoding): every list of
length `len` whose entries are below `n`. -/
def vectors (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | len + 1 => (List.range n).flatMap fun x => (vectors n len).map (x :: ·)

/-- **The members of `vectors`** (calibration; ledger L.encoding): the lists of length `len` with
entries below `n`. -/
theorem mem_vectors (n : Nat) : ∀ (len : Nat) (zv : List Nat),
    zv ∈ vectors n len ↔ zv.length = len ∧ ∀ x ∈ zv, x < n
  | 0, zv => by
    constructor
    · intro h
      rw [List.mem_singleton.mp h]
      exact ⟨rfl, fun _ hx => nomatch hx⟩
    · rintro ⟨hl, -⟩
      exact List.mem_singleton.mpr (List.eq_nil_of_length_eq_zero hl)
  | len + 1, zv => by
    show zv ∈ (List.range n).flatMap _ ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hzv⟩
      obtain ⟨zv', hzv', rfl⟩ := List.mem_map.mp hzv
      obtain ⟨hl, hb⟩ := (mem_vectors n len zv').mp hzv'
      refine ⟨by rw [List.length_cons, hl], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact List.mem_range.mp hx
      · exact hb y hy'
    · rintro ⟨hl, hb⟩
      cases zv with
      | nil => exact absurd hl (by rw [List.length_nil]; exact Nat.noConfusion)
      | cons x zv' =>
        exact ⟨x, List.mem_range.mpr (hb x List.mem_cons_self), List.mem_map.mpr
          ⟨zv', (mem_vectors n len zv').mpr ⟨Nat.succ.inj hl,
            fun y hy => hb y (List.mem_cons_of_mem _ hy)⟩, rfl⟩⟩

/-- **The seven laws, decided on the generated forms** (calibration; ledger L.encoding): every
generated form is `0` in `Z/m` at the record. -/
def lawsHold (T : Tables) (r : Nat → Nat) : Bool :=
  T.forms.all fun f => decide (EqMod T.modulus (f.eval r) 0)

/-- **The decision is the seven laws** (calibration; ledger L.encoding): by #540's
`Tables.forms_zeroAt_iff`. -/
theorem lawsHold_iff (T : Tables) (r : Nat → Nat) : lawsHold T r = true ↔ T.Laws r :=
  List.all_eq_true.trans ((forall_congr' fun _ => imp_congr_right fun _ => decide_eq_true_iff).trans
    (T.forms_zeroAt_iff r))

/-- **The class record** (calibration; ledger L.encoding; H8-13d, l. 43: "c_a(k,h)=a
floor((k+h)/n)"): at the `i`-th of the coordinates `c(k, h)` listed by `ps`, the class's value
`a ⌊(k + h)/n⌋ mod n`; after them, the values `zv` of the coordinates `z_θ(0)`. -/
def classRecord (n : Nat) (ps : List (Nat × Nat)) (a : Nat) (zv : List Nat) : Nat → Nat :=
  fun i => if h : i < ps.length then a * ((ps[i].1 + ps[i].2) / n) % n
    else zv.getD (i - ps.length) 0

/-- **The admitted assignments of a class** (calibration; ledger L.encoding): the assignments of
the `len` coordinates `z_θ(0)` whose class record satisfies the seven laws at `splitting n ε`. -/
def classVectors (n ε : Nat) (ps : List (Nat × Nat)) (len a : Nat) : List (List Nat) :=
  (vectors n len).filter fun zv => lawsHold (splitting n ε) (classRecord n ps a zv)

/-- **The values of a record at `len` coordinates from `start`** (calibration; ledger
L.encoding). -/
def zPart (r : Nat → Nat) (start len : Nat) : List Nat :=
  (List.range len).map fun j => r (start + j)

/-- **The `z`-values of a class record are its assignment** (calibration; ledger L.encoding). -/
theorem zPart_classRecord (n : Nat) (ps : List (Nat × Nat)) (a : Nat) (zv : List Nat) :
    zPart (classRecord n ps a zv) ps.length zv.length = zv := by
  apply List.ext_getElem?
  intro j
  show ((List.range zv.length).map fun j => classRecord n ps a zv (ps.length + j))[j]? = zv[j]?
  rw [List.getElem?_map]
  by_cases hj : j < zv.length
  · rw [List.getElem?_range hj]
    show some (if h : ps.length + j < ps.length then _ else
      zv.getD (ps.length + j - ps.length) 0) = _
    rw [dite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj]
    rfl
  · rw [List.getElem?_eq_none_iff.mpr (by rw [List.length_range]; omega),
      List.getElem?_eq_none_iff.mpr (by omega)]
    rfl

/-- **H8-13d's splitting counts, at any `n`, from computed data** (calibration; ledger
L.encoding): the generalisation of #563's `CentralComparison.splittingTwo_counts`.
`SplittingCounts n ε counts` follows from the validations; the coordinates, the `c(k, h)` listed by
`ps` and then the `z_θ(0)` for `θ` in `θs`; the class values `0` at the pairs that are no
coordinate; the assignments without repetition; and, for each class, the number of admitted
assignments. A code in range of the class `c_a` is the code of its class record, so the
pseudofunctors over `c_a` are the decodings of the admitted class records
(`CentralComparisonGate.counts_of_codes`). -/
theorem splittingCounts_of {n ε : Nat} {counts : List Nat} (ps : List (Nat × Nat))
    (θs : List Nat) (hv : validate (splitting n ε) = true)
    (hs : validateStrict (splitting n ε) = true)
    (hcoord : (splitting n ε).coordinates =
      ps.map (fun p => Unknown.c p.1 p.2) ++ θs.map (fun θ => Unknown.z θ 0))
    (hzero : ∀ k, k < n → ∀ h, h < n → (k, h) ∈ ps ∨ (k + h) / n = 0)
    (hnd : (vectors n θs.length).Nodup)
    (hcounts : ∀ a, a < n → (classVectors n ε ps θs.length a).length = counts.getD a 0) :
    SplittingCounts n ε counts := by
  refine ⟨by rw [check_of_validate hv]; rfl, (validateStrict_iff _).mp hs, ?_⟩
  intro C hC hG hA a ha
  have hmod : C.tables.modulus = n := by rw [hC]; rfl
  have hm : 0 < C.tables.modulus := by omega
  have harr : C.tables.arrows = n := by rw [hC]; rfl
  have hcoordC : C.tables.coordinates =
      ps.map (fun p => Unknown.c p.1 p.2) ++ θs.map (fun θ => Unknown.z θ 0) := by
    rw [hC]; exact hcoord
  have hlen : C.tables.coordinates.length = ps.length + θs.length := by
    rw [hcoordC, List.length_append, List.length_map, List.length_map]
  obtain ⟨-, hmc, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  have hcls : ∀ k h, a * ((k + h) / n) % n < n := fun _ _ => Nat.mod_lt _ (by omega)
  -- a coordinate `c(k, h)` sits among the first `ps.length`, where the class record reads `c_a`
  have hpos : ∀ i k h, C.tables.coordinates[i]? = some (Unknown.c k h) →
      i < ps.length ∧ ∀ zv, classRecord n ps a zv i = a * ((k + h) / n) % n := by
    intro i k h hi
    rw [hcoordC] at hi
    by_cases hlt : i < ps.length
    · rw [List.getElem?_append_left (by rw [List.length_map]; exact hlt), List.getElem?_map,
        List.getElem?_eq_getElem hlt] at hi
      obtain ⟨rfl, rfl⟩ := Unknown.c.inj (Option.some.inj hi)
      exact ⟨hlt, fun zv => dite_eq_left hlt⟩
    · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.getElem?_map] at hi
      cases hθ : θs[i - (List.map (fun p => Unknown.c p.1 p.2) ps).length]? with
      | none => rw [hθ] at hi; exact nomatch hi
      | some θ => rw [hθ] at hi; exact nomatch Option.some.inj hi
  -- the record of a code of a class record
  have hrec : ∀ zv : List Nat, zv.length = θs.length →
      (codeOf C.tables (classRecord n ps a zv)).toRecord = classRecord n ps a zv := by
    intro zv hzv
    funext i
    by_cases hi : i < C.tables.coordinates.length
    · exact toRecord_codeOf_of_lt _ hi
    · rw [Code.toRecord_of_le _ (Nat.le_of_not_lt hi)]
      show 0 = if h : i < ps.length then _ else zv.getD (i - ps.length) 0
      rw [dite_eq_right (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none_iff.mpr (by omega)]
      rfl
  -- the fibre class of the decoding of a class record's code
  have hfibre : ∀ zv : List Nat, zv.length = θs.length →
      FibreClass (decode C hG hA hm (codeOf C.tables (classRecord n ps a zv))) n a := by
    intro zv hzv k h hkh
    have v := decode_vertical_vertical C hm hG hA (codeOf C.tables (classRecord n ps a zv)) k h hkh
    rw [hrec zv hzv] at v
    by_cases hmem : Unknown.c (Fin.val k) (Fin.val h) ∈ C.tables.coordinates
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      have e : C.tables.c (classRecord n ps a zv) (Fin.val k) (Fin.val h) =
          ((a * ((Fin.val k + Fin.val h) / n) % n : Nat) : Int) := by
        rw [← (hpos i _ _ hi).2 zv]
        exact (hval _).1 i _ hi
      rw [e] at v
      exact nat_eq_of_eqMod (Fin.isLt _) (by rw [hmod]; exact hcls _ _) v
    · have e : C.tables.c (classRecord n ps a zv) (Fin.val k) (Fin.val h) = 0 :=
        (hval _).2.1 _ hmem
      have hz := (hzero (Fin.val k) (harr ▸ Fin.isLt k) (Fin.val h)
        (harr ▸ Fin.isLt h)).resolve_left fun hp => hmem (by
          rw [hcoordC]
          exact List.mem_append_left _ (List.mem_map_of_mem (f := fun p => Unknown.c p.1 p.2) hp))
      rw [e] at v
      rw [hz, Nat.mul_zero, Nat.zero_mod]
      exact val_eq_zero_of_eqMod v
  -- a code of the class, in range, is the code of its class record
  have hof : ∀ c : Code C.tables, C.tables.IsRecord c.toRecord →
      FibreClass (decode C hG hA hm c) n a →
        c.toRecord = classRecord n ps a (zPart c.toRecord ps.length θs.length) := by
    intro c hc hF
    funext i
    by_cases hi : i < ps.length
    · have hci : C.tables.coordinates[i]? =
          some (Unknown.c (ps[i]'hi).1 (ps[i]'hi).2) := by
        rw [hcoordC, List.getElem?_append_left (by rw [List.length_map]; exact hi),
          List.getElem?_map, List.getElem?_eq_getElem hi]
        rfl
      obtain ⟨hk, hh, hkh, -, -⟩ := (hmc _ _).mp (List.mem_of_getElem? hci)
      have hkh' : (decodeAction C).src ⟨_, hk⟩ = (decodeAction C).tgt ⟨_, hh⟩ :=
        Fin.ext (composable_iff.mp hkh)
      have v := decode_vertical_vertical C hm hG hA c ⟨_, hk⟩ ⟨_, hh⟩ hkh'
      have e₁ : ((decode C hG hA hm c).compositor (TotalArrow.vertical hG.toIsStrict hA ⟨_, hk⟩)
          (TotalArrow.vertical hG.toIsStrict hA ⟨_, hh⟩) hkh').val =
            a * (((ps[i]'hi).1 + (ps[i]'hi).2) / n) % n :=
        hF ⟨_, hk⟩ ⟨_, hh⟩ hkh'
      have e₂ : C.tables.c c.toRecord (ps[i]'hi).1 (ps[i]'hi).2 = (c.toRecord i : Int) :=
        (hval _).1 i _ hci
      rw [show classRecord n ps a (zPart c.toRecord ps.length θs.length) i =
          a * (((ps[i]'hi).1 + (ps[i]'hi).2) / n) % n from dite_eq_left hi]
      refine (nat_eq_of_eqMod (by rw [hmod]; exact hcls _ _) (hc i (by omega)) ?_).symm
      rw [← e₁, ← e₂]
      exact v
    · show c.toRecord i = if h : i < ps.length then _ else
        (zPart c.toRecord ps.length θs.length).getD (i - ps.length) 0
      rw [dite_eq_right hi, List.getD_eq_getElem?_getD]
      by_cases hj : i - ps.length < θs.length
      · show c.toRecord i =
          (((List.range θs.length).map fun j => c.toRecord (ps.length + j))[i - ps.length]?).getD 0
        rw [List.getElem?_map, List.getElem?_range hj]
        show c.toRecord i = c.toRecord (ps.length + (i - ps.length))
        rw [Nat.add_sub_cancel' (by omega)]
      · have hz : (zPart c.toRecord ps.length θs.length).length ≤ i - ps.length := by
          show ((List.range θs.length).map _).length ≤ _
          rw [List.length_map, List.length_range]
          omega
        rw [List.getElem?_eq_none_iff.mpr hz, Code.toRecord_of_le _ (by omega)]
        rfl
  have hnd' : (classVectors n ε ps θs.length a).Nodup := List.Nodup.sublist List.filter_sublist hnd
  obtain ⟨L, hL, hlenL, hmemL⟩ := counts_of_codes C hm hG hA (fun β => FibreClass β n a)
    ((classVectors n ε ps θs.length a).map fun zv => codeOf C.tables (classRecord n ps a zv))
    (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
      ((List.nodup_iff_pairwise_ne.mp hnd').imp_of_mem fun hzv hzv' hne he => hne (by
        have l := ((mem_vectors n _ _).mp (List.mem_filter.mp hzv).1).1
        have l' := ((mem_vectors n _ _).mp (List.mem_filter.mp hzv').1).1
        have e := congrArg (fun c : Code C.tables => zPart c.toRecord ps.length θs.length) he
        rw [hrec _ l, hrec _ l', ← l, zPart_classRecord, l, ← l', zPart_classRecord] at e
        exact e))))
    (fun c hc => by
      obtain ⟨zv, hzv, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hv', hl⟩ := List.mem_filter.mp hzv
      obtain ⟨hlz, hbz⟩ := (mem_vectors n _ _).mp hv'
      refine ⟨(admitted_value_iff C.tables _).mpr ⟨?_, ?_⟩, hfibre zv hlz⟩
      · intro i hi
        rw [hrec zv hlz, hmod]
        show (if h : i < ps.length then _ else zv.getD (i - ps.length) 0) < n
        by_cases hp : i < ps.length
        · rw [dite_eq_left hp]
          exact hcls _ _
        · rw [dite_eq_right hp, List.getD_eq_getElem?_getD]
          cases hz : zv[i - ps.length]? with
          | none => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega)
          | some x => exact hbz x (List.mem_of_getElem? hz)
      · rw [hrec zv hlz, hC]
        exact (lawsHold_iff _ _).mp hl)
    (fun c hc hF => by
      obtain ⟨hr, hlw⟩ := (admitted_value_iff C.tables _).mp hc
      have e := hof c hr hF
      have hzl : (zPart c.toRecord ps.length θs.length).length = θs.length := by
        show ((List.range θs.length).map _).length = _
        rw [List.length_map, List.length_range]
      refine List.mem_map.mpr ⟨zPart c.toRecord ps.length θs.length, List.mem_filter.mpr
        ⟨(mem_vectors n _ _).mpr ⟨hzl, ?_⟩, ?_⟩, by rw [← e]; exact codeOf_toRecord c⟩
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact hmod ▸ hr _ (by have := List.mem_range.mp hj; omega)
      · refine (lawsHold_iff _ _).mpr ?_
        rw [← hC, ← e]
        exact hlw)
  exact ⟨L, hL, by rw [hlenL, List.length_map, hcounts a ha], hmemL⟩

/-! ## 3. An admitted code, decoded and encoded back -/

/-- **A slice from computed data** (calibration; ledger L.encoding; the review of #556, item 6):
`SliceAt T onArrows onCells` follows from the validations, the coboundary's code being in range,
its laws, and one coordinate where it is not `0`: at checked tables its decoding is normal-unit
and factorisation-normal, and its encoding is the code, by `centralComparison_equivalence`. -/
theorem sliceAt_of {T : Tables} {onArrows onCells : List Int} (hv : validate T = true)
    (hs : validateStrict T = true)
    (hr : ∀ i, i < T.coordinates.length →
      (coboundaryCode T onArrows onCells).toRecord i < T.modulus)
    (hl : lawsHold T (coboundaryCode T onArrows onCells).toRecord = true)
    {j : Fin T.coordinates.length} (hj : coboundaryCode T onArrows onCells j ≠ 0) :
    SliceAt T onArrows onCells := by
  have hlaws := (lawsHold_iff T _).mp hl
  refine ⟨by rw [check_of_validate hv]; rfl, (validateStrict_iff _).mp hs,
    (admitted_value_iff T _).mpr ⟨hr, hlaws⟩, ⟨j, hj⟩, ?_⟩
  intro C hC hm hG hA
  obtain ⟨T', hwf⟩ := C
  subst hC
  obtain ⟨hNU, hFN, -, hED, -⟩ := centralComparison_equivalence_holds ⟨T', hwf⟩ hm hG hA
  exact ⟨(hNU _).mp hlaws, hFN _, hED _ hr⟩

set_option Elab.async false

section Slices

open CentralFixtures

/-- **The slice at `translation 3`** (calibration; ledger L.encoding; #552's base 2-action that
is not trivial): `β` the indicator of the arrow `0 → 1`, `λ` that of `s`. Computed by the
kernel. -/
theorem sliceTranslation : SliceAt (translation 3) [0, 1, 0, 0, 0, 0, 0, 0, 0] [0, 1, 0] :=
  sliceAt_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (j := ⟨0, by decide +kernel⟩) (by decide +kernel)

/-- **The slice at `symmetric 3`** (calibration; ledger L.encoding; #552's base composite whose
order matters): `β` and `λ` the indicators of the arrow and the 1-cell `1`. Computed by the
kernel. -/
theorem sliceSymmetric : SliceAt (symmetric 3) [0, 1, 0, 0] [0, 1, 0, 0, 0, 0] :=
  sliceAt_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (j := ⟨0, by decide +kernel⟩) (by decide +kernel)

/-- **The slice at `semidirect 3`** (calibration; ledger L.encoding; #552's horizontal composite
whose order matters): `β` and `λ` the indicators of `1`. Computed by the kernel. -/
theorem sliceSemidirect : SliceAt (semidirect 3) [0, 1, 0] [0, 1] :=
  sliceAt_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (j := ⟨0, by decide +kernel⟩) (by decide +kernel)

end Slices

end CentralComparisonGate

namespace CentralComparison

open CentralLaws CentralTables CentralFixtures CentralComparisonGate

/-- **H8-13d's obstruction at `C3`, proved** (calibration; ledger G1.rel, given S0.* and
L.encoding; H8-13d, l. 53: "[3,3,3], [3,0,0]"): `CentralComparison.fixtureSplittingThree`. The
kernel computes the validations, the six coordinates, the class values off them, and the laws of
the nine class records of each class, on #540's generated forms;
`CentralComparisonGate.splittingCounts_of` turns them into the counts. `splitting 3 1` is #540's
`fixtureTwo`, by evaluation. No axiom of choice. -/
theorem fixtureSplittingThree_holds : fixtureSplittingThree :=
  ⟨splittingCounts_of [(1, 1), (1, 2), (2, 1), (2, 2)] [1, 2] (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    splittingCounts_of [(1, 1), (1, 2), (2, 1), (2, 2)] [1, 2] (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    rfl⟩

/-- **#552's three tables, each with an admitted code decoded and encoded back, proved**
(calibration; ledger G1.rel, given S0.* and L.encoding; the review of #556, item 6: "nontrivial base
2-action/noncommuting order fixtures from #552"): `CentralComparison.fixtureSlices`. At
`translation 3`, `symmetric 3` and `semidirect 3`, the kernel computes the validations, that the
coboundary's code is in range and satisfies the seven laws on #540's generated forms, and its
first coordinate, which is not `0` (`CentralComparisonGate.sliceTranslation`, `sliceSymmetric`,
`sliceSemidirect`); `CentralComparisonGate.sliceAt_of` gives the rest. No axiom of choice. -/
theorem fixtureSlices_holds : fixtureSlices :=
  ⟨CentralComparisonGate.sliceTranslation, CentralComparisonGate.sliceSymmetric,
    CentralComparisonGate.sliceSemidirect⟩

-- The generalisation at `n = 2` gives #563's `C2` counts again, `fixtureSplittingTwo`: a check
-- that it generalises `CentralComparison.splittingTwo_counts`, with no declaration.
example : fixtureSplittingTwo :=
  ⟨splittingCounts_of [(1, 1)] [1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    splittingCounts_of [(1, 1)] [1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

end CentralComparison

end TranscendentalSyntax.MLL.CaseTyped
