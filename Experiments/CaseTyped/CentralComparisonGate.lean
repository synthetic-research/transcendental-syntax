import Experiments.CaseTyped.CentralComparisonProofs

/-!
# R_c⁺: normalisation by an invertible icon, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves `centralComparison_normalisation`, a target
of the statement-first specification `CaseTyped.CentralComparison` (the review of #556, review
6177271465, item 6), by its `_holds` theorem, as stated there. No statement, definition or existing
module changes.

**What it proves.**
- *`Z/m` as `Fin m`, linear identities* (`CentralComparisonGate.eqMod_val_add` and its
  companions): an identity of sums and differences of residues is read as an equation of integers,
  closed by `omega`, as `CaseTyped.CentralComparisonProofs` reads the laws.
- *The correcting cochain at canonical arrows*: `B` is `0` at identities, vertical arrows and lifts,
  for a normal-unit `β` (`CentralComparisonGate.correction_id1`, `correction_vertical`,
  `correction_lift`), by the unit laws.
- *`centralComparison_normalisation_holds`*: for a normal-unit `β`, `N β` is normal-unit
  (`CentralComparisonGate.normalise_normalUnit`, law by law, each a linear identity in `Z/m` with
  `β`'s law and the total category's laws) and factorisation-normal
  (`CentralComparisonGate.normalise_factorisationNormal`); `B` is an icon `N β ⇒ β` and `−B` one
  `β ⇒ N β` (`CentralComparisonGate.isIcon_correction`, `isIcon_neg_correction`); a
  factorisation-normal pseudofunctor is its own normalisation
  (`CentralComparisonGate.normalise_eq_self`), so `N (N β) = N β`; and at checked tables decoding
  after encoding `N β` is `N β`, by #563's `CentralComparison.decode_encode`.

**Source contract.** As in `CaseTyped.CentralComparison`: the review of #556 (review 6177271465),
item 6, "arbitrary normal-unit pseudofunctors require normalization with an invertible icon, not
literal equality or automatic quotient by icons"; H8-13 (#58 record 7341828593), §c, l. 29:
"Normalize by cochain B(f)=C(V_h,L_u(a)); C_N=C+δB, L_N(θ:f⇒g)=L(θ)+B(f)-B(g). B vanishes on pure
lift and pure vertical arrows, and C_N(V_h,L_u)=0. B is the invertible icon Nβ⇒β … N²=N".
`CaseTyped.CentralTwoCategories`: `normalise`, `correction`, `IsIcon` (Lack, arXiv:0711.4657,
Definition 3.1, read in `B²(Z/m)`) and the normal-unit and factorisation-normal predicates.
`CaseTyped.CentralComparisonProofs` (#563), used as stated: the total category's laws
(`total_isStrict`, `total_src2_vcomp` and its companions), `vertical_id`, `lift_id1`, `factor`,
`PseudofunctorData.compositor_congr`, `PseudofunctorData.eq_of_values`, the residues of `Z/m`
(`CentralComparison.val_add_eqMod` and its companions) and `CentralComparison.decode_encode`.

**What is not claimed.**
- `centralComparison_baseChange`, and the fixtures `fixtureSplittingThree`, `fixtureMixed` and
  `fixtureSlices`: not proved here.
- An equality of `β` and `N β`: the two are compared through the icon `B`, and the normal units and
  the factorisation stay two predicates; no quotient by icons is formed.
- A comparison of mapping bicategories, anything for an arbitrary target `W`, a classification up
  to icons or cohomology; stellar execution; anything about dependent or higher types, identity
  types or univalence. It closes none of C3, B1.5 or H8.

**Choices made here.**
- *Linear identities through congruences*: each identity of residues is proved by reading both
  sides as integers modulo `m` (`CentralComparisonGate.fin_eq_of_sum`), closed by `omega`, with a
  law of `β` entering as a multiple of `m` (`CentralComparisonGate.fin_eq_of_sum_dvd`).
- *No congruence lemma is generated*: terms are rewritten with `rw` and `show`, never `simp`, as in
  `CaseTyped.CentralComparisonProofs`.

**Choice.** No declaration of this module uses `Classical.choice`.

**Ledger** (plan §4). Scope: base. Generated here: `centralComparison_normalisation_holds`, with
its statement's row, which is now proved (G1.rel, given L.encoding). Support, proved: the linear
identities, the correcting cochain's zeros and the normalisation's laws (L.encoding). Supplied
here: nothing.

**Imports.** `CaseTyped.CentralComparisonProofs`, for the statements, the independent data and
#563's lemmas. No calibration module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

namespace CentralComparisonGate

open CentralLaws CentralTwoCategories CentralComparison

/-! ## 1. Linear identities in `Z/m` -/

section Residues

variable {m : Nat}

/-- **A sum of residues, read as integers** (support; ledger L.encoding): congruent to the sum of
what its summands are congruent to. -/
theorem eqMod_val_add {a b : Fin m} {x y : Int} (ha : EqMod m (a.val : Int) x)
    (hb : EqMod m (b.val : Int) y) : EqMod m ((a + b : Fin m).val : Int) (x + y) :=
  (val_add_eqMod a b).trans (ha.add hb)

/-- **A difference of residues, read as integers** (support; ledger L.encoding). -/
theorem eqMod_val_sub {a b : Fin m} {x y : Int} (ha : EqMod m (a.val : Int) x)
    (hb : EqMod m (b.val : Int) y) : EqMod m ((a - b : Fin m).val : Int) (x - y) :=
  (val_sub_eqMod a b).trans (eqMod_sub ha hb)

/-- **A negative residue, read as an integer** (support; ledger L.encoding). -/
theorem eqMod_val_neg {a : Fin m} {x : Int} (ha : EqMod m (a.val : Int) x) :
    EqMod m ((-a : Fin m).val : Int) (-x) :=
  (val_neg_eqMod a).trans ha.neg

/-- **A residue whose number is `0`, read as an integer** (support; ledger L.encoding). -/
theorem eqMod_val_zero {a : Fin m} (h : a.val = 0) : EqMod m (a.val : Int) 0 := by
  rw [h]
  exact EqMod.refl _ _

/-- **Two residues are equal when their readings are equal integers** (support; ledger
L.encoding). -/
theorem fin_eq_of_sum {a b : Fin m} {x y : Int} (ha : EqMod m (a.val : Int) x)
    (hb : EqMod m (b.val : Int) y) (h : x = y) : a = b :=
  fin_eq_of_eqMod (ha.trans (by rw [h]; exact hb.symm))

/-- **Two residues are equal when their readings differ by a multiple of `m`** (support; ledger
L.encoding). -/
theorem fin_eq_of_sum_dvd {a b : Fin m} {x y : Int} (ha : EqMod m (a.val : Int) x)
    (hb : EqMod m (b.val : Int) y) (h : (m : Int) ∣ x - y) : a = b :=
  fin_eq_of_eqMod (ha.trans ((eqMod_of_dvd h).trans hb.symm))

/-- **A residue is `0` when its reading is the integer `0`** (support; ledger L.encoding). -/
theorem val_zero_of_sum {a : Fin m} {x : Int} (ha : EqMod m (a.val : Int) x) (h : x = 0) :
    a.val = 0 :=
  val_eq_zero_of_eqMod (by rw [← h]; exact ha)

/-- **An equation of two sums of two residues, as a multiple of `m`** (support; ledger
L.encoding): the form in which a law of `β` enters an identity. -/
theorem dvd_of_add_eq_add {a b c d : Fin m} (h : a + b = c + d) :
    (m : Int) ∣ ((a.val : Int) + b.val) - ((c.val : Int) + d.val) :=
  dvd_of_eqMod ((eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _)).symm.trans
    ((eqMod_of_fin_eq h).trans (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _))))

/-- **An equation of a sum of two residues and a sum of three, as a multiple of `m`** (support;
ledger L.encoding). -/
theorem dvd_of_add_eq_add_add {a b c d e : Fin m} (h : a + b = c + d + e) :
    (m : Int) ∣ ((a.val : Int) + b.val) - ((c.val : Int) + d.val + e.val) :=
  dvd_of_eqMod ((eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _)).symm.trans
    ((eqMod_of_fin_eq h).trans
      (eqMod_val_add (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _))))

end Residues

/-! ## 2. The correcting cochain at canonical arrows -/

section Correction

variable {G : TwoCategoryData} {A : ActionData G} [DecidableEq A.Point] [DecidableEq G.Cell1]
  [DecidableEq A.Arrow] {hG : G.IsStrict} {hA : A.IsStrict} {m : Nat}

/-- **`B` vanishes at identities** (support; ledger L.encoding; H8-13c, l. 29): the canonical
factorisation of `1_a` is `1_a ∘ 1_a`, whose compositor is `0`. -/
theorem correction_id1 (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit)
    (a : A.Point) : (correction β ((total G A hG hA).id1 a)).val = 0 := by
  have hV : TotalArrow.vertical hG hA (A.id a) =
      (total G A hG hA).id1 ((total G A hG hA).tgt1 ((total G A hG hA).id1 a)) :=
    (vertical_id hG hA a).trans (congrArg (total G A hG hA).id1 (hA.tgt_id a).symm)
  have hL : TotalArrow.lift hA (G.id1 (A.over a)) a (hG.src1_id1 _).symm =
      (total G A hG hA).id1 a :=
    lift_id1 hG hA _ _ _ (by rw [hG.src1_id1])
  exact (congrArg Fin.val (β.compositor_congr hV hL _ rfl)).trans (hN.unit_left _ _)

/-- **`B` vanishes at vertical arrows** (support; ledger L.encoding; H8-13c, l. 29: "B vanishes on
… pure vertical arrows"): the lift of `V_h` is an identity. -/
theorem correction_vertical (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit)
    (h : A.Arrow) : (correction β (TotalArrow.vertical hG hA h)).val = 0 := by
  have hL : TotalArrow.lift hA (G.id1 (A.over (A.src h))) (A.src h) (hG.src1_id1 _).symm =
      (total G A hG hA).id1 ((total G A hG hA).src1 (TotalArrow.vertical hG hA h)) :=
    lift_id1 hG hA _ _ _ (by rw [hG.src1_id1])
  exact (congrArg Fin.val (β.compositor_congr rfl hL _ (hA.tgt_id _).symm)).trans
    (hN.unit_right _ _)

/-- **`B` vanishes at lifts** (support; ledger L.encoding; H8-13c, l. 29: "B vanishes on pure
lift … arrows"): the vertical arrow of `ℓ_u(a)` is an identity. -/
theorem correction_lift (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit)
    (u : G.Cell1) (a : A.Point) (ha : A.over a = G.src1 u) :
    (correction β (TotalArrow.lift hA u a ha)).val = 0 := by
  have hV : TotalArrow.vertical hG hA (A.id (A.actPoint u a)) = (total G A hG hA).id1
      ((total G A hG hA).tgt1 (TotalArrow.lift hA u a ha)) :=
    (vertical_id hG hA _).trans (congrArg (total G A hG hA).id1 (hA.tgt_id _).symm)
  exact (congrArg Fin.val (β.compositor_congr hV rfl _ rfl)).trans (hN.unit_left _ _)

end Correction

/-! ## 3. The normalisation's laws -/

section Normalisation

variable {G : TwoCategoryData} {A : ActionData G} [DecidableEq A.Point] [DecidableEq G.Cell1]
  [DecidableEq A.Arrow] {hG : G.IsStrict} {hA : A.IsStrict} {m : Nat}

/-- **`N β` is normal-unit** (support; ledger L.encoding; H8-13c, l. 29: "C_N=C+δB"): each law of
`N β` is the same law of `β`, the coboundary `δB` cancelling, with `B` zero at identities. -/
theorem normalise_normalUnit (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit) :
    (normalise β).NormalUnit where
  unit_left f h := by
    show (β.compositor _ f h + correction β _ + correction β f -
      correction β ((total G A hG hA).comp1 _ f)).val = 0
    rw [(total_isStrict hG hA).id1_comp1 f]
    exact val_zero_of_sum (eqMod_val_sub (eqMod_val_add (eqMod_val_add
      (eqMod_val_zero (hN.unit_left f h)) (eqMod_val_zero (correction_id1 β hN _)))
        (EqMod.refl _ _)) (EqMod.refl _ _)) (by omega)
  unit_right f h := by
    show (β.compositor f _ h + correction β f + correction β _ -
      correction β ((total G A hG hA).comp1 f _)).val = 0
    rw [(total_isStrict hG hA).comp1_id1 f]
    exact val_zero_of_sum (eqMod_val_sub (eqMod_val_add (eqMod_val_add
      (eqMod_val_zero (hN.unit_right f h)) (EqMod.refl _ _))
        (eqMod_val_zero (correction_id1 β hN _))) (EqMod.refl _ _)) (by omega)
  action_id2 f := by
    show (β.action _ + correction β f - correction β f).val = 0
    exact val_zero_of_sum (eqMod_val_sub (eqMod_val_add (eqMod_val_zero (hN.action_id2 f))
      (EqMod.refl _ _)) (EqMod.refl _ _)) (by omega)
  assoc e g f heg hgf h₁ h₂ := by
    show β.compositor g f hgf + correction β g + correction β f -
          correction β ((total G A hG hA).comp1 g f) +
        (β.compositor e _ h₁ + correction β e + correction β ((total G A hG hA).comp1 g f) -
          correction β ((total G A hG hA).comp1 e ((total G A hG hA).comp1 g f))) =
      β.compositor e g heg + correction β e + correction β g -
          correction β ((total G A hG hA).comp1 e g) +
        (β.compositor _ f h₂ + correction β ((total G A hG hA).comp1 e g) + correction β f -
          correction β ((total G A hG hA).comp1 ((total G A hG hA).comp1 e g) f))
    rw [(total_isStrict hG hA).comp1_assoc e g f heg hgf]
    obtain ⟨q, hq⟩ := dvd_of_add_eq_add (hN.assoc e g f heg hgf h₁ h₂)
    exact fin_eq_of_sum_dvd
      (eqMod_val_add (eqMod_val_sub (eqMod_val_add (eqMod_val_add (EqMod.refl _ _)
        (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)) (eqMod_val_sub (eqMod_val_add
          (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)))
      (eqMod_val_add (eqMod_val_sub (eqMod_val_add (eqMod_val_add (EqMod.refl _ _)
        (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)) (eqMod_val_sub (eqMod_val_add
          (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)))
      ⟨q, by omega⟩
  vertical η θ hc := by
    show β.action _ + correction β ((total G A hG hA).vcomp η θ).source -
        correction β ((total G A hG hA).vcomp η θ).target =
      β.action η + correction β η.source - correction β η.target +
        (β.action θ + correction β θ.source - correction β θ.target)
    rw [total_src2_vcomp hG hA η θ hc, total_tgt2_vcomp hG hA η θ hc, hN.vertical η θ hc,
      show η.source = θ.target from hc]
    exact fin_eq_of_sum
      (eqMod_val_sub (eqMod_val_add (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _))
        (EqMod.refl _ _)) (EqMod.refl _ _))
      (eqMod_val_add (eqMod_val_sub (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _))
        (EqMod.refl _ _)) (eqMod_val_sub (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _))
          (EqMod.refl _ _))) (by omega)
  horizontal φ θ hs ht := by
    show β.action _ + correction β ((total G A hG hA).hcomp φ θ).source -
          correction β ((total G A hG hA).hcomp φ θ).target +
        (β.compositor φ.source θ.source hs + correction β φ.source + correction β θ.source -
          correction β ((total G A hG hA).comp1 φ.source θ.source)) =
      β.compositor φ.target θ.target ht + correction β φ.target + correction β θ.target -
          correction β ((total G A hG hA).comp1 φ.target θ.target) +
        (β.action φ + correction β φ.source - correction β φ.target) +
        (β.action θ + correction β θ.source - correction β θ.target)
    rw [total_src2_hcomp hG hA φ θ hs, total_tgt2_hcomp hG hA φ θ hs]
    have e : β.action ((total G A hG hA).hcomp φ θ) + β.compositor φ.source θ.source hs =
        β.compositor φ.target θ.target ht + β.action φ + β.action θ :=
      hN.horizontal φ θ hs ht
    obtain ⟨q, hq⟩ := dvd_of_add_eq_add_add e
    exact fin_eq_of_sum_dvd
      (eqMod_val_add (eqMod_val_sub (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _))
        (EqMod.refl _ _)) (eqMod_val_sub (eqMod_val_add (eqMod_val_add (EqMod.refl _ _)
          (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)))
      (eqMod_val_add (eqMod_val_add (eqMod_val_sub (eqMod_val_add (eqMod_val_add
        (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _))
          (eqMod_val_sub (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)))
        (eqMod_val_sub (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)))
      ⟨q, by omega⟩

/-- **`N β` is factorisation-normal** (support; ledger L.encoding; H8-13c, l. 29: "C_N(V_h,L_u)=0"):
at `V_h ∘ ℓ_u(a)`, `C_N` is `C(V_h, ℓ_u(a)) + B(V_h) + B(ℓ_u(a)) − B(f) = B(f) − B(f)`. -/
theorem normalise_factorisationNormal (β : PseudofunctorData (total G A hG hA) m)
    (hN : β.NormalUnit) : (normalise β).FactorisationNormal := by
  intro f
  show (correction β f + correction β (TotalArrow.vertical hG hA f.arrow) +
    correction β (TotalArrow.lift hA f.cell f.point f.over_point) -
      correction β ((total G A hG hA).comp1 (TotalArrow.vertical hG hA f.arrow)
        (TotalArrow.lift hA f.cell f.point f.over_point))).val = 0
  rw [factor hG hA f]
  exact val_zero_of_sum (eqMod_val_sub (eqMod_val_add (eqMod_val_add (EqMod.refl _ _)
    (eqMod_val_zero (correction_vertical β hN _))) (eqMod_val_zero (correction_lift β hN _ _ _)))
      (EqMod.refl _ _)) (by omega)

/-- **A factorisation-normal pseudofunctor is its own normalisation** (support; ledger L.encoding;
H8-13c, l. 29: "N²=N"): its `B` is `0`, so `δB` is. *An equality of pseudofunctor data*; it needs
no normal unit. -/
theorem normalise_eq_self (β : PseudofunctorData (total G A hG hA) m)
    (hF : β.FactorisationNormal) : normalise β = β := by
  apply PseudofunctorData.eq_of_values
  · intro g f h
    exact fin_eq_of_sum (eqMod_val_sub (eqMod_val_add (eqMod_val_add (EqMod.refl _ _)
      (eqMod_val_zero (hF g))) (eqMod_val_zero (hF f))) (eqMod_val_zero (hF _))) (EqMod.refl _ _)
      (by omega)
  · intro Θ
    exact fin_eq_of_sum (eqMod_val_sub (eqMod_val_add (EqMod.refl _ _)
      (eqMod_val_zero (hF Θ.source))) (eqMod_val_zero (hF Θ.target))) (EqMod.refl _ _) (by omega)

/-- **`B` is an icon `N β ⇒ β`** (support; ledger L.encoding; H8-13c, l. 29: "B is the invertible
icon Nβ⇒β"; Lack, Definition 3.1): `0` at identities, and compatible with the compositors and
natural in the 2-cells, by the definition of `N β`. -/
theorem isIcon_correction (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit) :
    IsIcon (correction β) (normalise β) β where
  unit x := correction_id1 β hN x
  compositor g f h := fin_eq_of_sum
    (eqMod_val_add (EqMod.refl _ _) (eqMod_val_sub (eqMod_val_add (eqMod_val_add (EqMod.refl _ _)
      (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)))
    (eqMod_val_add (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)) (by omega)
  naturality Θ := by
    show β.action Θ + correction β Θ.source =
      correction β Θ.target + (β.action Θ + correction β Θ.source - correction β Θ.target)
    exact fin_eq_of_sum (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _))
      (eqMod_val_add (EqMod.refl _ _) (eqMod_val_sub (eqMod_val_add (EqMod.refl _ _)
        (EqMod.refl _ _)) (EqMod.refl _ _))) (by omega)

/-- **`−B` is an icon `β ⇒ N β`** (support; ledger L.encoding; Lack, Proposition 4.2: every icon
into `B²(Z/m)` is invertible): the inverse of `B`. -/
theorem isIcon_neg_correction (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit) :
    IsIcon (fun f => -correction β f) β (normalise β) where
  unit x := val_zero_of_sum (eqMod_val_neg (eqMod_val_zero (correction_id1 β hN x))) (by omega)
  compositor g f h := fin_eq_of_sum
    (eqMod_val_add (eqMod_val_neg (EqMod.refl _ _)) (EqMod.refl _ _))
    (eqMod_val_add (eqMod_val_add (eqMod_val_sub (eqMod_val_add (eqMod_val_add (EqMod.refl _ _)
      (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)) (eqMod_val_neg (EqMod.refl _ _)))
        (eqMod_val_neg (EqMod.refl _ _))) (by omega)
  naturality Θ := by
    show β.action Θ + correction β Θ.source - correction β Θ.target + -correction β Θ.source =
      -correction β Θ.target + β.action Θ
    exact fin_eq_of_sum
      (eqMod_val_add (eqMod_val_sub (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _))
        (EqMod.refl _ _)) (eqMod_val_neg (EqMod.refl _ _)))
      (eqMod_val_add (eqMod_val_neg (EqMod.refl _ _)) (EqMod.refl _ _)) (by omega)

end Normalisation

end CentralComparisonGate

/-! ## The statement, proved -/

section Holds

open CentralTwoCategories CentralComparison CentralComparisonGate

/-- **(4) Normalisation by an invertible icon, proved** (generated; ledger G1.rel, given
L.encoding; the review of #556, item 6; H8-13c, l. 29): `centralComparison_normalisation`. For a
normal-unit `β`, `N β` is normal-unit and factorisation-normal
(`CentralComparisonGate.normalise_normalUnit`, `normalise_factorisationNormal`), `B` and `−B` are
icons (`CentralComparisonGate.isIcon_correction`, `isIcon_neg_correction`), and `N` fixes the
factorisation-normal ones (`CentralComparisonGate.normalise_eq_self`), `N β` among them; at
checked tables, decoding after encoding `N β` is `N β` (#563's `CentralComparison.decode_encode`).
`β` and `N β` are compared through the icon, not by an equality. No axiom of choice. -/
theorem centralComparison_normalisation_holds : centralComparison_normalisation :=
  ⟨fun _ _ _ _ _ _ _ _ β hN =>
    ⟨normalise_normalUnit β hN, normalise_factorisationNormal β hN, isIcon_correction β hN,
      isIcon_neg_correction β hN, fun hF => normalise_eq_self β hF,
      normalise_eq_self (normalise β) (normalise_factorisationNormal β hN)⟩,
    fun C hm hG hA β hN => decode_encode C hm hG hA (normalise β) (normalise_normalUnit β hN)
      (normalise_factorisationNormal β hN)⟩

end Holds

end TranscendentalSyntax.MLL.CaseTyped
