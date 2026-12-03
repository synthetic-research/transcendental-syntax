import Experiments.CaseTyped.CentralComparisonProofs

/-!
# R_c⁺: normalisation by an invertible icon, and strict base change, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves `centralComparison_normalisation` and
`centralComparison_baseChange`, the two targets of 4 of the statement-first specification
`CaseTyped.CentralComparison` (the review of #556, review 6177271465, item 6), each by its `_holds`
theorem, as stated there. No statement, definition or existing module changes.

**What it proves.**
1. *`Z/m` as `Fin m`, linear identities* (`CentralComparisonGate.eqMod_val_add` and its
   companions): an identity of sums and differences of residues is read as an equation of
   integers, closed by `omega`, as `CaseTyped.CentralComparisonProofs` reads the laws.
2. *The correcting cochain at canonical arrows*: `B` is `0` at identities, vertical arrows and
   lifts, for a normal-unit `β` (`CentralComparisonGate.correction_id1`, `correction_vertical`,
   `correction_lift`), by the unit laws.
3. *`centralComparison_normalisation_holds`*: for a normal-unit `β`, `N β` is normal-unit
   (`CentralComparisonGate.normalise_normalUnit`, law by law, each a linear identity in `Z/m` with
   `β`'s law and the total category's laws) and factorisation-normal
   (`CentralComparisonGate.normalise_factorisationNormal`); `B` is an icon `N β ⇒ β` and `−B` one
   `β ⇒ N β` (`CentralComparisonGate.isIcon_correction`, `isIcon_neg_correction`); a
   factorisation-normal pseudofunctor is its own normalisation
   (`CentralComparisonGate.normalise_eq_self`), so `N (N β) = N β`; and at checked tables decoding
   after encoding `N β` is `N β`, by #563's `CentralComparison.decode_encode`.
4. *The induced functor `σ⁺`*: for a strict map `σ`, `σ⁺` keeps composites and identities of
   arrows and of 2-cells, and the canonical cells (`CentralComparisonGate.totalArrow_comp1`,
   `totalArrow_identity`, `totalCell_vcomp`, `totalCell_hcomp`, `totalCell_identity`,
   `totalArrow_vertical`, `totalArrow_lift`, `totalCell_canonical`), each from the clauses of
   `StrictMapData.IsStrict`.
5. *Naturality*: `β ∘ σ⁺` has the curried values of `β` at the images
   (`CentralComparisonGate.correction_precompose`, `curryC_precompose` and its three companions);
   it is normal-unit, factorisation-normal when `β` is, and `N (β ∘ σ⁺) = (N β) ∘ σ⁺`
   (`CentralComparisonGate.precompose_normalUnit`, `precompose_factorisationNormal`,
   `normalise_precompose`).
6. *At checked tables*: a carrier that commutes decodes to a strict map
   (`CentralComparisonGate.decodeMap_isStrict`, from #549's `Commutes` and map on objects); the
   value of a normal-unit `β` off the coordinates is `0`
   (`CentralComparisonGate.valueAt_of_not_mem`, the curried values at identities, `curryC_zero`
   and its three companions), and at a coordinate
   the value of `β ∘ σ⁺` is that of `β` at the image (`CentralComparisonGate.valueAt_precompose`);
   so encoding `β ∘ σ⁺` is restricting the encoding of `β` along the carrier
   (`CentralComparisonGate.encode_precompose`, through #543's reindexing):
   `centralComparison_baseChange_holds`.

**Source contract.** As in `CaseTyped.CentralComparison`: the review of #556 (review 6177271465),
item 6, "arbitrary normal-unit pseudofunctors require normalization with an invertible icon, not
literal equality or automatic quotient by icons" and "Show naturality under strict base change via
induced total functors, with explicit pullback/action hypotheses"; H8-13 (#58 record 7341828593),
§c, l. 29: "Normalize by cochain B(f)=C(V_h,L_u(a)); C_N=C+δB, L_N(θ:f⇒g)=L(θ)+B(f)-B(g). B
vanishes on pure lift and pure vertical arrows, and C_N(V_h,L_u)=0. B is the invertible icon
Nβ⇒β … N²=N"; l. 39: "All extraction uses canonical factorizations/cells preserved by strict σ:Δ→Γ;
normalization cochain, c,b,t,τ are identical after restriction. Consequently curry(βσ⁺)=curry(β)σ
and N(βσ⁺)=(Nβ)σ⁺"; H8-15 (#58 record 7342327667), §c, l. 31: "Strict σ:Δ→Γ pulls back c,b,z,t by
coordinate reindexing … Identity-normal fields may be literal zeros".
`CaseTyped.CentralTwoCategories`: `normalise`, `correction`, `IsIcon` (Lack, arXiv:0711.4657,
Definition 3.1, read in `B²(Z/m)`), the normal-unit and factorisation-normal predicates,
`StrictMapData` with `IsStrict`, `totalArrow`, `totalCell` and `precompose`. Used as stated:
#563's `CaseTyped.CentralComparisonProofs` (the total category's laws, `vertical_id`, `lift_id1`,
`canonical_id2`, `lift_congr`, `factor`, `PseudofunctorData.compositor_congr` and `eq_of_values`,
the residues of `Z/m`, the identity tests `CentralComparison.isIdentity_iff` and
`isIdent_iff_eq` with their companions, and `CentralComparison.decode_encode`); #540's
`centralLaws_normalisation_holds` and its lemmas on places; #543's `TableMap.reindex_coord` and
`reindex_const`; #544's `composable_iff` and its companions and the ranges of `WellFormed`; #549's
`centralStrictMaps_objects_holds` and the clauses of `Commutes`; #556's `Carrier.total_one` and its
companions; and the reading `readThrough_coord`, `readThrough_const`.

**What is not claimed.**
- The fixtures `fixtureSplittingThree`, `fixtureMixed` and `fixtureSlices`: not proved here.
- An equality of `β` and `N β`: the two are compared through the icon `B`, and the normal units and
  the factorisation stay two predicates; no quotient by icons is formed.
- That a carrier is a strict 2-functor in general, or anything of #556's `strictCategory`: a
  carrier that commutes decodes to a strict map at checked tables, and nothing more.
- A comparison of mapping bicategories, anything for an arbitrary target `W`, a classification up
  to icons or cohomology; stellar execution; anything about dependent or higher types, identity
  types or univalence. It closes none of C3, B1.5 or H8.

**Choices made here.**
- *Linear identities through congruences*: each identity of residues is proved by reading both
  sides as integers modulo `m` (`CentralComparisonGate.fin_eq_of_sum`), closed by `omega`, with a
  law of `β` entering as a multiple of `m` (`CentralComparisonGate.fin_eq_of_sum_dvd`).
- *The base change takes the statement's hypotheses and no other*: the clauses of
  `StrictMapData.IsStrict`, no pullback; at the tables, `Carrier.Commutes` for the decoded map, and
  a normal-unit `β` of any modulus for the encoding, whose values are read as numbers.
- *No congruence lemma is generated*: terms are rewritten with `rw` and `show`, never `simp`, as in
  `CaseTyped.CentralComparisonProofs`.

**Choice.** No declaration of this module uses `Classical.choice`.

**Ledger** (plan §4). Scope: base. Generated here: `centralComparison_normalisation_holds` and
`centralComparison_baseChange_holds`, each with its statement's row, which is now proved (G1.rel,
given L.encoding). Support, proved: the linear identities, the correcting cochain's zeros, the
normalisation's laws, the induced functor's laws, the naturality lemmas, the curried values at
identities and the lemmas at the tables (L.encoding). Supplied here: nothing.

**Imports.** `CaseTyped.CentralComparisonProofs`, for the statements, the independent data and
#563's lemmas, and through it #540's to #556's modules. No calibration module is imported.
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

/-! ## 4. Strict base change: the induced functor `σ⁺` -/

section Induced

variable {Δ Γ : TwoCategoryData} {AΔ : ActionData Δ} {AΓ : ActionData Γ} {hΔ : Δ.IsStrict}
  {hAΔ : AΔ.IsStrict} {hΓ : Γ.IsStrict} {hAΓ : AΓ.IsStrict} (σ : StrictMapData AΔ AΓ)
  (hσ : σ.IsStrict)

include hσ in
/-- **A point over the source of a 1-cell goes over the source of its image** (support; ledger
L.encoding): by the map's objects, the base hypotheses and the action hypotheses. -/
theorem over_map {a : AΔ.Point} {u : Δ.Cell1} (h : AΔ.over a = Δ.src1 u) :
    AΓ.over (σ.point a) = Γ.src1 (σ.cell1 u) :=
  (hσ.over a).symm.trans ((congrArg σ.obj h).trans (hσ.src1 u))

/-- **`σ⁺` keeps composites of total arrows** (support; ledger L.encoding; H8-13c, l. 39):
`σ (w, k) ∘ σ (u, h) = σ ((w, k) ∘ (u, h))`, by the base and the action hypotheses. -/
theorem totalArrow_comp (g f : TotalArrow Δ AΔ) (h : g.point = AΔ.tgt f.arrow)
    (h' : (σ.totalArrow hσ g).point = AΓ.tgt (σ.totalArrow hσ f).arrow) :
    σ.totalArrow hσ (TotalArrow.comp hΔ hAΔ g f h) =
      TotalArrow.comp hΓ hAΓ (σ.totalArrow hσ g) (σ.totalArrow hσ f) h' := by
  apply TotalArrow.ext
  · rfl
  · exact hσ.comp1 _ _ (TotalArrow.cells_composable hAΔ h)
  · show σ.arrow (AΔ.comp g.arrow (AΔ.actArrow g.cell f.arrow)) =
      AΓ.comp (σ.arrow g.arrow) (AΓ.actArrow (σ.cell1 g.cell) (σ.arrow f.arrow))
    rw [hσ.comp _ _ (TotalArrow.arrows_composable hAΔ h),
      hσ.actArrow _ _ (TotalArrow.over_src_of_composable hAΔ h)]

/-- **`σ⁺` keeps identity arrows** (support; ledger L.encoding). -/
theorem totalArrow_identity (a : AΔ.Point) :
    σ.totalArrow hσ (TotalArrow.identity hΔ hAΔ a) = TotalArrow.identity hΓ hAΓ (σ.point a) := by
  apply TotalArrow.ext
  · rfl
  · show σ.cell1 (Δ.id1 (AΔ.over a)) = Γ.id1 (AΓ.over (σ.point a))
    rw [hσ.id1, hσ.over]
  · exact hσ.id a

/-- **`σ⁺` keeps identity 2-cells** (support; ledger L.encoding). -/
theorem totalCell_identity (f : TotalArrow Δ AΔ) :
    σ.totalCell hσ hAΔ (TotalCell.identity hΔ hAΔ f) =
      TotalCell.identity hΓ hAΓ (σ.totalArrow hσ f) :=
  TotalCell.ext (hσ.id2 f.cell) rfl rfl

/-- **`σ⁺` keeps the vertical arrows `V_h`** (support; ledger L.encoding; H8-13c, l. 39: "All
extraction uses canonical factorizations/cells preserved by strict σ"). -/
theorem totalArrow_vertical (h : AΔ.Arrow) :
    σ.totalArrow hσ (TotalArrow.vertical hΔ hAΔ h) = TotalArrow.vertical hΓ hAΓ (σ.arrow h) := by
  apply TotalArrow.ext
  · exact hσ.src h
  · show σ.cell1 (Δ.id1 (AΔ.over (AΔ.src h))) = Γ.id1 (AΓ.over (AΓ.src (σ.arrow h)))
    rw [hσ.id1, hσ.over, hσ.src]
  · rfl

/-- **`σ⁺` keeps the lifts `ℓ_u(a)`** (support; ledger L.encoding; H8-13c, l. 39). -/
theorem totalArrow_lift (u : Δ.Cell1) (a : AΔ.Point) (ha : AΔ.over a = Δ.src1 u)
    (ha' : AΓ.over (σ.point a) = Γ.src1 (σ.cell1 u)) :
    σ.totalArrow hσ (TotalArrow.lift hAΔ u a ha) =
      TotalArrow.lift hAΓ (σ.cell1 u) (σ.point a) ha' := by
  apply TotalArrow.ext
  · rfl
  · rfl
  · show σ.arrow (AΔ.id (AΔ.actPoint u a)) = AΓ.id (AΓ.actPoint (σ.cell1 u) (σ.point a))
    rw [hσ.id, hσ.actPoint _ _ ha]

/-- **`σ⁺` keeps the canonical 2-cells `θ̂_a`** (support; ledger L.encoding; H8-13c, l. 39). -/
theorem totalCell_canonical (θ : Δ.Cell2) (a : AΔ.Point) (ha : AΔ.over a = Δ.src1 (Δ.src2 θ))
    (ha' : AΓ.over (σ.point a) = Γ.src1 (Γ.src2 (σ.cell2 θ))) :
    σ.totalCell hσ hAΔ (TotalCell.canonical hΔ hAΔ θ a ha) =
      TotalCell.canonical hΓ hAΓ (σ.cell2 θ) (σ.point a) ha' := by
  apply TotalCell.ext
  · rfl
  · apply TotalArrow.ext
    · rfl
    · exact hσ.src2 θ
    · exact hσ.component θ a ha
  · show σ.totalArrow hσ (TotalArrow.lift hAΔ (Δ.tgt2 θ) a (ha.trans (hΔ.src1_src2 θ))) =
      TotalArrow.lift hAΓ (Γ.tgt2 (σ.cell2 θ)) (σ.point a) (ha'.trans (hΓ.src1_src2 _))
    exact (totalArrow_lift (hAΔ := hAΔ) σ hσ _ _ _
      (over_map σ hσ (ha.trans (hΔ.src1_src2 θ)))).trans (lift_congr hAΓ (hσ.tgt2 θ) rfl _ _)

variable [DecidableEq AΔ.Point] [DecidableEq Δ.Cell1] [DecidableEq AΔ.Arrow]
  [DecidableEq AΓ.Point] [DecidableEq Γ.Cell1] [DecidableEq AΓ.Arrow]

/-- **`σ⁺` keeps composites, in the total categories** (support; ledger L.encoding). -/
theorem totalArrow_comp1 (g f : TotalArrow Δ AΔ) (h : g.point = AΔ.tgt f.arrow) :
    σ.totalArrow hσ ((total Δ AΔ hΔ hAΔ).comp1 g f) =
      (total Γ AΓ hΓ hAΓ).comp1 (σ.totalArrow hσ g) (σ.totalArrow hσ f) := by
  have h' : (σ.totalArrow hσ g).point = AΓ.tgt (σ.totalArrow hσ f).arrow :=
    (congrArg σ.point h).trans (hσ.tgt _)
  rw [total_comp1 hΔ hAΔ g f h, total_comp1 hΓ hAΓ _ _ h']
  exact totalArrow_comp σ hσ g f h h'

/-- **`σ⁺` keeps vertical composites of 2-cells** (support; ledger L.encoding). -/
theorem totalCell_vcomp (η θ : TotalCell Δ AΔ) (h : η.source = θ.target) :
    σ.totalCell hσ hAΔ ((total Δ AΔ hΔ hAΔ).vcomp η θ) =
      (total Γ AΓ hΓ hAΓ).vcomp (σ.totalCell hσ hAΔ η) (σ.totalCell hσ hAΔ θ) := by
  rw [total_vcomp hΔ hAΔ η θ h, total_vcomp hΓ hAΓ _ _ (congrArg (σ.totalArrow hσ) h)]
  exact TotalCell.ext (hσ.vcomp _ _
    (η.source_cell.symm.trans ((congrArg TotalArrow.cell h).trans θ.target_cell))) rfl rfl

/-- **`σ⁺` keeps horizontal composites of 2-cells** (support; ledger L.encoding). -/
theorem totalCell_hcomp (φ θ : TotalCell Δ AΔ) (h : φ.source.point = AΔ.tgt θ.source.arrow) :
    σ.totalCell hσ hAΔ ((total Δ AΔ hΔ hAΔ).hcomp φ θ) =
      (total Γ AΓ hΓ hAΓ).hcomp (σ.totalCell hσ hAΔ φ) (σ.totalCell hσ hAΔ θ) := by
  have h' : (σ.totalCell hσ hAΔ φ).source.point = AΓ.tgt (σ.totalCell hσ hAΔ θ).source.arrow :=
    (congrArg σ.point h).trans (hσ.tgt _)
  rw [total_hcomp hΔ hAΔ φ θ h, total_hcomp hΓ hAΓ _ _ h']
  have hcell : Δ.src1 (Δ.src2 φ.base) = Δ.tgt1 (Δ.src2 θ.base) := by
    rw [← φ.source_cell, ← θ.source_cell]
    exact TotalArrow.cells_composable hAΔ h
  have hc : φ.target.point = AΔ.tgt θ.target.arrow :=
    φ.point_eq.symm.trans (h.trans (θ.tgt_eq hAΔ))
  exact TotalCell.ext (hσ.hcomp _ _ hcell)
    (totalArrow_comp (hΔ := hΔ) (hAΔ := hAΔ) (hΓ := hΓ) (hAΓ := hAΓ) σ hσ _ _ h h')
    (totalArrow_comp (hΔ := hΔ) (hAΔ := hAΔ) (hΓ := hΓ) (hAΓ := hAΓ) σ hσ _ _ hc
      ((congrArg σ.point hc).trans (hσ.tgt _)))

end Induced

/-! ## 5. Strict base change: naturality of the normalisation -/

section Naturality

variable {Δ Γ : TwoCategoryData} {AΔ : ActionData Δ} {AΓ : ActionData Γ}
  [DecidableEq AΔ.Point] [DecidableEq Δ.Cell1] [DecidableEq AΔ.Arrow]
  [DecidableEq AΓ.Point] [DecidableEq Γ.Cell1] [DecidableEq AΓ.Arrow] {hΔ : Δ.IsStrict}
  {hAΔ : AΔ.IsStrict} {hΓ : Γ.IsStrict} {hAΓ : AΓ.IsStrict} (σ : StrictMapData AΔ AΓ)
  (hσ : σ.IsStrict) {m : Nat} (β : PseudofunctorData (total Γ AΓ hΓ hAΓ) m)

/-- **The correcting cochain of `β ∘ σ⁺` is `B ∘ σ⁺`** (support; ledger L.encoding; H8-13c,
l. 39: "normalization cochain, c,b,t,τ are identical after restriction"). -/
theorem correction_precompose (f : TotalArrow Δ AΔ) :
    correction (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ) f =
      correction β (σ.totalArrow hσ f) :=
  β.compositor_congr (totalArrow_vertical σ hσ f.arrow)
    (totalArrow_lift σ hσ f.cell f.point f.over_point (σ.totalArrow hσ f).over_point) _ _

/-- **`c(k, h)` of `β ∘ σ⁺` is `c(σ k, σ h)` of `β`** (support; ledger L.encoding; H8-13c,
l. 39: "c,b,t,τ are identical after restriction"). -/
theorem curryC_precompose (k h : AΔ.Arrow) (hkh : AΔ.src k = AΔ.tgt h)
    (hkh' : AΓ.src (σ.arrow k) = AΓ.tgt (σ.arrow h)) :
    curryC (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ) k h hkh =
      curryC β (σ.arrow k) (σ.arrow h) hkh' :=
  β.compositor_congr (totalArrow_vertical σ hσ k) (totalArrow_vertical σ hσ h) _ _

/-- **`b_u(h)` of `β ∘ σ⁺` is `b_(σ u)(σ h)` of `β`** (support; ledger L.encoding). -/
theorem curryB_precompose (u : Δ.Cell1) (h : AΔ.Arrow) (hh : AΔ.over (AΔ.src h) = Δ.src1 u)
    (hh' : AΓ.over (AΓ.src (σ.arrow h)) = Γ.src1 (σ.cell1 u)) :
    curryB (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ) u h hh =
      curryB β (σ.cell1 u) (σ.arrow h) hh' :=
  β.compositor_congr ((totalArrow_lift σ hσ _ _ _
    (over_map σ hσ ((hAΔ.over_src_tgt h).symm.trans hh))).trans
      (lift_congr hAΓ rfl (hσ.tgt h) _ _)) (totalArrow_vertical σ hσ h) _ _

/-- **`t_(w,u)(a)` of `β ∘ σ⁺` is `t_(σ w,σ u)(σ a)` of `β`** (support; ledger L.encoding). -/
theorem curryT_precompose (w u : Δ.Cell1) (a : AΔ.Point) (hwu : Δ.src1 w = Δ.tgt1 u)
    (ha : AΔ.over a = Δ.src1 u) (hwu' : Γ.src1 (σ.cell1 w) = Γ.tgt1 (σ.cell1 u))
    (ha' : AΓ.over (σ.point a) = Γ.src1 (σ.cell1 u)) :
    curryT (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ) w u a hwu ha =
      curryT β (σ.cell1 w) (σ.cell1 u) (σ.point a) hwu' ha' :=
  β.compositor_congr ((totalArrow_lift σ hσ _ _ _
    (over_map σ hσ ((hAΔ.over_actPoint u a ha).trans hwu.symm))).trans
      (lift_congr hAΓ rfl (hσ.actPoint u a ha) _ _)) (totalArrow_lift σ hσ u a ha ha') _ _

/-- **`z_θ(a)` of `β ∘ σ⁺` is `z_(σ θ)(σ a)` of `β`** (support; ledger L.encoding). -/
theorem curryZ_precompose (θ : Δ.Cell2) (a : AΔ.Point) (ha : AΔ.over a = Δ.src1 (Δ.src2 θ))
    (ha' : AΓ.over (σ.point a) = Γ.src1 (Γ.src2 (σ.cell2 θ))) :
    curryZ (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ) θ a ha =
      curryZ β (σ.cell2 θ) (σ.point a) ha' :=
  congrArg (fun Θ => -β.action Θ) (totalCell_canonical σ hσ θ a ha ha')

/-- **`β ∘ σ⁺` is normal-unit** (support; ledger L.encoding; H8-13c, l. 39): each law of
`β ∘ σ⁺` is the same law of `β` at the images, `σ⁺` keeping identities and composites. -/
theorem precompose_normalUnit (hN : β.NormalUnit) :
    (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ).NormalUnit where
  unit_left f _ := (congrArg Fin.val (β.compositor_congr
    ((totalArrow_identity (hΔ := hΔ) (hAΔ := hAΔ) (hΓ := hΓ) (hAΓ := hAΓ) σ hσ _).trans
      (congrArg (total Γ AΓ hΓ hAΓ).id1 (hσ.tgt f.arrow))) rfl _ rfl)).trans
    (hN.unit_left (σ.totalArrow hσ f) _)
  unit_right f _ := (congrArg Fin.val (β.compositor_congr rfl
    (totalArrow_identity (hΔ := hΔ) (hAΔ := hAΔ) (hΓ := hΓ) (hAΓ := hAΓ) σ hσ f.point) _
      (hAΓ.tgt_id _).symm)).trans (hN.unit_right (σ.totalArrow hσ f) _)
  action_id2 f := (congrArg (fun Θ => (β.action Θ).val)
    (totalCell_identity (hΔ := hΔ) (hAΔ := hAΔ) (hΓ := hΓ) (hAΓ := hAΓ) σ hσ f)).trans
    (hN.action_id2 _)
  assoc e g f heg hgf h₁ h₂ := by
    have c₁ := totalArrow_comp1 (hΔ := hΔ) (hAΔ := hAΔ) (hΓ := hΓ) (hAΓ := hAΓ) σ hσ g f hgf
    have c₂ := totalArrow_comp1 (hΔ := hΔ) (hAΔ := hAΔ) (hΓ := hΓ) (hAΓ := hAΓ) σ hσ e g heg
    have heg' : (σ.totalArrow hσ e).point = AΓ.tgt (σ.totalArrow hσ g).arrow :=
      (congrArg σ.point heg).trans (hσ.tgt _)
    have hgf' : (σ.totalArrow hσ g).point = AΓ.tgt (σ.totalArrow hσ f).arrow :=
      (congrArg σ.point hgf).trans (hσ.tgt _)
    have h₁' : (σ.totalArrow hσ e).point =
        AΓ.tgt ((total Γ AΓ hΓ hAΓ).comp1 (σ.totalArrow hσ g) (σ.totalArrow hσ f)).arrow := by
      rw [← c₁]
      exact (congrArg σ.point h₁).trans (hσ.tgt _)
    have h₂' : ((total Γ AΓ hΓ hAΓ).comp1 (σ.totalArrow hσ e) (σ.totalArrow hσ g)).point =
        AΓ.tgt (σ.totalArrow hσ f).arrow := by
      rw [← c₂]
      exact (congrArg σ.point h₂).trans (hσ.tgt _)
    exact (congrArg (β.compositor (σ.totalArrow hσ g) (σ.totalArrow hσ f) hgf' + ·)
      (β.compositor_congr rfl c₁ _ h₁')).trans ((hN.assoc (σ.totalArrow hσ e)
        (σ.totalArrow hσ g) (σ.totalArrow hσ f) heg' hgf' h₁' h₂').trans
        (congrArg (β.compositor (σ.totalArrow hσ e) (σ.totalArrow hσ g) heg' + ·)
          (β.compositor_congr c₂.symm rfl h₂' _)))
  vertical η θ hc := by
    show β.action (σ.totalCell hσ hAΔ ((total Δ AΔ hΔ hAΔ).vcomp η θ)) = _
    rw [totalCell_vcomp (hΔ := hΔ) (hAΔ := hAΔ) (hΓ := hΓ) (hAΓ := hAΓ) σ hσ η θ hc]
    exact hN.vertical _ _ (congrArg (σ.totalArrow hσ) hc)
  horizontal φ θ hs ht := by
    show β.action (σ.totalCell hσ hAΔ ((total Δ AΔ hΔ hAΔ).hcomp φ θ)) + _ = _
    rw [totalCell_hcomp (hΔ := hΔ) (hAΔ := hAΔ) (hΓ := hΓ) (hAΓ := hAΓ) σ hσ φ θ hs]
    exact hN.horizontal _ _ _ _

/-- **`β ∘ σ⁺` is factorisation-normal when `β` is** (support; ledger L.encoding; H8-13c,
l. 39): `σ⁺` keeps the canonical factorisation, so the correcting cochain of `β ∘ σ⁺` is
`B ∘ σ⁺`, which is `0`. -/
theorem precompose_factorisationNormal (hF : β.FactorisationNormal) :
    (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ).FactorisationNormal := fun f =>
  (congrArg Fin.val (correction_precompose σ hσ β f)).trans (hF _)

/-- **`N (β ∘ σ⁺) = (N β) ∘ σ⁺`** (support; ledger L.encoding; H8-13c, l. 39:
"N(βσ⁺)=(Nβ)σ⁺"): the correcting cochains agree (`correction_precompose`), and `σ⁺` keeps
composites. *An equality of pseudofunctor data*; it needs no normal unit. -/
theorem normalise_precompose :
    normalise (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ) =
      StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) (normalise β) σ hσ := by
  apply PseudofunctorData.eq_of_values
  · intro g f h
    show β.compositor _ _ _ +
        correction (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ) g +
        correction (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ) f -
        correction (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ)
          ((total Δ AΔ hΔ hAΔ).comp1 g f) =
      β.compositor _ _ _ + correction β (σ.totalArrow hσ g) + correction β (σ.totalArrow hσ f) -
        correction β ((total Γ AΓ hΓ hAΓ).comp1 (σ.totalArrow hσ g) (σ.totalArrow hσ f))
    rw [correction_precompose (hΔ := hΔ) (hAΔ := hAΔ) σ hσ β g,
      correction_precompose (hΔ := hΔ) (hAΔ := hAΔ) σ hσ β f,
      correction_precompose (hΔ := hΔ) (hAΔ := hAΔ) σ hσ β ((total Δ AΔ hΔ hAΔ).comp1 g f),
      totalArrow_comp1 (hΔ := hΔ) (hAΔ := hAΔ) (hΓ := hΓ) (hAΓ := hAΓ) σ hσ g f h]
  · intro Θ
    show β.action _ +
        correction (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ) Θ.source -
        correction (StrictMapData.precompose (hΔ := hΔ) (hAΔ := hAΔ) β σ hσ) Θ.target =
      β.action _ + correction β (σ.totalArrow hσ Θ.source) -
        correction β (σ.totalArrow hσ Θ.target)
    rw [correction_precompose (hΔ := hΔ) (hAΔ := hAΔ) σ hσ β Θ.source,
      correction_precompose (hΔ := hΔ) (hAΔ := hAΔ) σ hσ β Θ.target]

end Naturality

/-! ## 6. The curried values at identities -/

section Zeros

variable {G : TwoCategoryData} {A : ActionData G} [DecidableEq A.Point] [DecidableEq G.Cell1]
  [DecidableEq A.Arrow] {hG : G.IsStrict} {hA : A.IsStrict} {m : Nat}
  (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit)

include hN in
/-- **`c(k, h)` is `0` when `k` or `h` is an identity** (support; ledger L.encoding; H8-15b,
l. 17, "c(id,h)=c(k,id)=0"): for a normal-unit `β`, by the unit laws. -/
theorem curryC_zero (k h : A.Arrow) (hkh : A.src k = A.tgt h)
    (hi : A.IsIdentity k ∨ A.IsIdentity h) : (curryC β k h hkh).val = 0 := by
  rcases hi with hk | hh
  · have e : TotalArrow.vertical hG hA k =
        (total G A hG hA).id1 ((total G A hG hA).tgt1 (TotalArrow.vertical hG hA h)) :=
      (congrArg (TotalArrow.vertical hG hA) hk).trans
        ((vertical_id hG hA _).trans (congrArg (total G A hG hA).id1 hkh))
    exact (congrArg Fin.val (β.compositor_congr (f := TotalArrow.vertical hG hA h)
      (f' := TotalArrow.vertical hG hA h) e rfl hkh rfl)).trans
      (hN.unit_left (TotalArrow.vertical hG hA h) _)
  · have hs : A.src k = A.src h := hkh.trans ((congrArg A.tgt hh).trans (hA.tgt_id _))
    have e : TotalArrow.vertical hG hA h =
        (total G A hG hA).id1 ((total G A hG hA).src1 (TotalArrow.vertical hG hA k)) :=
      (congrArg (TotalArrow.vertical hG hA) hh).trans
        ((vertical_id hG hA _).trans (congrArg (total G A hG hA).id1 hs.symm))
    exact (congrArg Fin.val (β.compositor_congr (g := TotalArrow.vertical hG hA k)
      (g' := TotalArrow.vertical hG hA k) rfl e hkh (hA.tgt_id _).symm)).trans
      (hN.unit_right (TotalArrow.vertical hG hA k) _)

include hN in
/-- **`b_u(h)` is `0` when `u` or `h` is an identity** (support; ledger L.encoding; H8-15b,
l. 17, "b_id=0,b_u(id)=0"). -/
theorem curryB_zero (u : G.Cell1) (h : A.Arrow) (hh : A.over (A.src h) = G.src1 u)
    (hi : G.IsIdentity1 u ∨ A.IsIdentity h) : (curryB β u h hh).val = 0 := by
  have hb : A.over (A.tgt h) = G.src1 u := (hA.over_src_tgt h).symm.trans hh
  rcases hi with hu | hid
  · exact (congrArg Fin.val (β.compositor_congr (f := TotalArrow.vertical hG hA h)
      (f' := TotalArrow.vertical hG hA h) (lift_id1 hG hA u (A.tgt h) hb hu) rfl rfl rfl)).trans
      (hN.unit_left (TotalArrow.vertical hG hA h) _)
  · have hs : A.src h = A.tgt h := ((congrArg A.tgt hid).trans (hA.tgt_id _)).symm
    have e : TotalArrow.vertical hG hA h = (total G A hG hA).id1 (A.tgt h) :=
      (congrArg (TotalArrow.vertical hG hA) hid).trans
        ((vertical_id hG hA _).trans (congrArg (total G A hG hA).id1 hs))
    exact (congrArg Fin.val (β.compositor_congr (g := TotalArrow.lift hA u (A.tgt h) hb)
      (g' := TotalArrow.lift hA u (A.tgt h) hb) rfl e rfl (hA.tgt_id _).symm)).trans
      (hN.unit_right (TotalArrow.lift hA u (A.tgt h) hb) _)

include hN in
/-- **`t_(w,u)(a)` is `0` when `w` or `u` is an identity** (support; ledger L.encoding; H8-15b,
l. 17, "t(id,u)=t(w,id)=0"). -/
theorem curryT_zero (w u : G.Cell1) (a : A.Point) (hwu : G.src1 w = G.tgt1 u)
    (ha : A.over a = G.src1 u) (hi : G.IsIdentity1 w ∨ G.IsIdentity1 u) :
    (curryT β w u a hwu ha).val = 0 := by
  have hb : A.over (A.actPoint u a) = G.src1 w := (hA.over_actPoint u a ha).trans hwu.symm
  rcases hi with hw | hu
  · have e := (lift_id1 hG hA w (A.actPoint u a) hb hw).trans
      (congrArg (total G A hG hA).id1 (hA.tgt_id (A.actPoint u a)).symm)
    exact (congrArg Fin.val (β.compositor_congr (f := TotalArrow.lift hA u a ha)
      (f' := TotalArrow.lift hA u a ha) e rfl _ rfl)).trans
      (hN.unit_left (TotalArrow.lift hA u a ha) _)
  · have hact : A.actPoint u a = a := by rw [hu, ← ha, hA.actPoint_id1]
    have e := (lift_id1 hG hA u a ha hu).trans (congrArg (total G A hG hA).id1 hact.symm)
    exact (congrArg Fin.val (β.compositor_congr (g := TotalArrow.lift hA w (A.actPoint u a) hb)
      (g' := TotalArrow.lift hA w (A.actPoint u a) hb) rfl e _ (hA.tgt_id _).symm)).trans
      (hN.unit_right (TotalArrow.lift hA w (A.actPoint u a) hb) _)

include hN in
/-- **`z_θ(a)` is `0` when `θ` is an identity** (support; ledger L.encoding; H8-15b, l. 17,
"z_id=0"): the canonical 2-cell of an identity is an identity. -/
theorem curryZ_zero (θ : G.Cell2) (a : A.Point) (ha : A.over a = G.src1 (G.src2 θ))
    (hθ : G.IsIdentity2 θ) : (curryZ β θ a ha).val = 0 :=
  val_zero_of_sum (eqMod_val_neg (eqMod_val_zero (by
    rw [canonical_id2 hG hA θ a ha hθ]
    exact hN.action_id2 _))) (by omega)

end Zeros

/-! ## 7. Strict base change at checked tables -/

section Tables

open CentralTables CentralBundles CentralRestriction

/-- **A choice of `0` or numbers that are `0` is `0`** (support; ledger L.encoding). -/
theorem dite_eq_zero {p : Prop} [hp : Decidable p] {x : p → Nat} (h : ∀ hp, x hp = 0) :
    dite p x (fun _ => 0) = 0 := by
  cases hp with
  | isTrue hp => exact h hp
  | isFalse _ => rfl

/-- **A carrier that commutes decodes to a strict map** (support; ledger L.encoding; the review
of #556, item 6: "explicit pullback/action hypotheses"): each clause of
`StrictMapData.IsStrict` is a clause of #549's `Commutes` read on the declared cells, the map on
objects #549's (`centralStrictMaps_objects`), identities kept by the identity tests. -/
theorem decodeMap_isStrict (Δ Γ : Checked) (φ : Carrier Δ.tables Γ.tables) (hφ : φ.Commutes) :
    (decodeMap φ).IsStrict := by
  have hc : CentralStrictMaps.Commutes φ.total Δ.tables Γ.tables := hφ
  obtain ⟨o₁, o₂, o₃, -, -⟩ :=
    centralStrictMaps_objects_holds Δ.tables Γ.tables φ.total Δ.wellFormed hc
  obtain ⟨-, -, -, i4, -, -, -, i8, -⟩ := Δ.wellFormed.2
  refine ⟨fun u => Fin.ext ?_, fun u => Fin.ext ?_, fun x => Fin.ext ?_,
    fun w u h => Fin.ext ?_, fun θ => Fin.ext ?_, fun θ => Fin.ext ?_, fun u => Fin.ext ?_,
    fun η θ h => Fin.ext ?_, fun η θ h => Fin.ext ?_, fun a => Fin.ext ?_, fun h => Fin.ext ?_,
    fun h => Fin.ext ?_, fun a => Fin.ext ?_, fun k h hkh => Fin.ext ?_,
    fun u a ha => Fin.ext ?_, fun u h hh => Fin.ext ?_, fun θ a ha => Fin.ext ?_⟩
  · exact (o₁ _ u.isLt).1.trans (congrArg Γ.tables.src1 (Carrier.total_one φ u.isLt))
  · exact (o₁ _ u.isLt).2.trans (congrArg Γ.tables.tgt1 (Carrier.total_one φ u.isLt))
  · exact (Carrier.total_one φ _).symm.trans (o₃ _ x.isLt)
  · refine (Carrier.total_one φ _).symm.trans
      ((hc.comp1 w.isLt u.isLt (composable1_iff.mpr (congrArg Fin.val h))).trans ?_)
    rw [Carrier.total_one φ w.isLt, Carrier.total_one φ u.isLt]
    rfl
  · exact (Carrier.total_one φ _).symm.trans
      ((hc.src2 θ.isLt).trans (congrArg Γ.tables.src2 (Carrier.total_two φ θ.isLt)))
  · exact (Carrier.total_one φ _).symm.trans
      ((hc.tgt2 θ.isLt).trans (congrArg Γ.tables.tgt2 (Carrier.total_two φ θ.isLt)))
  · have hd := Δ.wellFormed.ident2_lt u.isLt
    have hi := hc.isIdent2 hd (isIdent2_ident2 Δ u.isLt)
    exact (Carrier.total_two φ _).symm.trans (((isIdent2_iff_eq Γ (hc.two_lt hd)).mp hi).trans
      (congrArg Γ.tables.ident2 ((hc.src2 hd).symm.trans
        ((congrArg φ.total.one (i4 _ u.isLt).1).trans (Carrier.total_one φ u.isLt)))))
  · refine (Carrier.total_two φ _).symm.trans
      ((hc.vcomp η.isLt θ.isLt (composable2_iff.mpr (congrArg Fin.val h))).trans ?_)
    rw [Carrier.total_two φ η.isLt, Carrier.total_two φ θ.isLt]
    rfl
  · refine (Carrier.total_two φ _).symm.trans
      ((hc.hcomp η.isLt θ.isLt (composable1_iff.mpr (congrArg Fin.val h))).trans ?_)
    rw [Carrier.total_two φ η.isLt, Carrier.total_two φ θ.isLt]
    rfl
  · exact (o₂ _ a.isLt).trans (congrArg Γ.tables.over (Carrier.total_point φ a.isLt))
  · exact (Carrier.total_point φ _).symm.trans
      ((hc.src h.isLt).trans (congrArg Γ.tables.src (Carrier.total_arrow φ h.isLt)))
  · exact (Carrier.total_point φ _).symm.trans
      ((hc.tgt h.isLt).trans (congrArg Γ.tables.tgt (Carrier.total_arrow φ h.isLt)))
  · have hd := Δ.wellFormed.ident_lt a.isLt
    have hi := hc.isIdent hd (isIdent_ident Δ a.isLt)
    exact (Carrier.total_arrow φ _).symm.trans (((isIdent_iff_eq Γ (hc.arrow_lt hd)).mp hi).trans
      (congrArg Γ.tables.ident ((hc.src hd).symm.trans
        ((congrArg φ.total.point (i8 _ a.isLt).1).trans (Carrier.total_point φ a.isLt)))))
  · refine (Carrier.total_arrow φ _).symm.trans
      ((hc.comp k.isLt h.isLt (composable_iff.mpr (congrArg Fin.val hkh))).trans ?_)
    rw [Carrier.total_arrow φ k.isLt, Carrier.total_arrow φ h.isLt]
    rfl
  · refine (Carrier.total_point φ _).symm.trans
      ((hc.actObj u.isLt a.isLt (pointOver_iff.mpr (congrArg Fin.val ha))).trans ?_)
    rw [Carrier.total_one φ u.isLt, Carrier.total_point φ a.isLt]
    rfl
  · refine (Carrier.total_arrow φ _).symm.trans
      ((hc.actArr u.isLt h.isLt (arrowOver_iff.mpr (congrArg Fin.val hh))).trans ?_)
    rw [Carrier.total_one φ u.isLt, Carrier.total_arrow φ h.isLt]
    rfl
  · refine (Carrier.total_arrow φ _).symm.trans
      ((hc.actCell θ.isLt a.isLt (pointOver_iff.mpr (congrArg Fin.val ha))).trans ?_)
    rw [Carrier.total_two φ θ.isLt, Carrier.total_point φ a.isLt]
    rfl

/-- **A value off the coordinates is `0`** (support; ledger L.encoding; H8-15c, l. 31,
"Identity-normal fields may be literal zeros"): for a normal-unit `β`, at an unknown that is no
coordinate, either it is not well-typed, and `valueAt` is `0`, or one of its indices is an
identity, and the curried value is `0`. -/
theorem valueAt_of_not_mem (C : Checked) (hG : (decodeBase C).IsStrictTwoGroupoid)
    (hA : (decodeAction C).IsStrict) {m : Nat} (β : PseudofunctorData (decodedTotal C hG hA) m)
    (hN : β.NormalUnit) (y : Unknown) (hy : y ∉ C.tables.coordinates) :
    valueAt C hG hA β y = 0 := by
  obtain ⟨-, hmc, hmb, hmt, hmz, -⟩ := centralLaws_normalisation_holds C.tables
  cases y with
  | c k h =>
    exact dite_eq_zero fun hk => dite_eq_zero fun hh => dite_eq_zero fun hkh =>
      curryC_zero β hN ⟨k, hk⟩ ⟨h, hh⟩ (Fin.ext hkh) (by
        cases hik : C.tables.isIdent k with
        | true => exact Or.inl ((isIdentity_iff C ⟨k, hk⟩).mpr hik)
        | false =>
          cases hih : C.tables.isIdent h with
          | true => exact Or.inr ((isIdentity_iff C ⟨h, hh⟩).mpr hih)
          | false => exact absurd ((hmc k h).mpr ⟨hk, hh, composable_iff.mpr hkh, hik, hih⟩) hy)
  | b u h =>
    exact dite_eq_zero fun hu => dite_eq_zero fun hh => dite_eq_zero fun ho =>
      curryB_zero β hN ⟨u, hu⟩ ⟨h, hh⟩ (Fin.ext ho) (by
        cases hiu : C.tables.isIdent1 u with
        | true => exact Or.inl ((isIdentity1_iff C ⟨u, hu⟩).mpr hiu)
        | false =>
          cases hih : C.tables.isIdent h with
          | true => exact Or.inr ((isIdentity_iff C ⟨h, hh⟩).mpr hih)
          | false => exact absurd ((hmb u h).mpr ⟨hu, hh, hiu, arrowOver_iff.mpr ho, hih⟩) hy)
  | t w u p =>
    exact dite_eq_zero fun hw => dite_eq_zero fun hu => dite_eq_zero fun hp =>
      dite_eq_zero fun hwu => dite_eq_zero fun ho =>
        curryT_zero β hN ⟨w, hw⟩ ⟨u, hu⟩ ⟨p, hp⟩ (Fin.ext hwu) (Fin.ext ho) (by
          cases hiw : C.tables.isIdent1 w with
          | true => exact Or.inl ((isIdentity1_iff C ⟨w, hw⟩).mpr hiw)
          | false =>
            cases hiu : C.tables.isIdent1 u with
            | true => exact Or.inr ((isIdentity1_iff C ⟨u, hu⟩).mpr hiu)
            | false => exact absurd ((hmt w u p).mpr ⟨hw, hu, hp, composable1_iff.mpr hwu, hiw,
                hiu, pointOver_iff.mpr ho⟩) hy)
  | z θ p =>
    exact dite_eq_zero fun hθ => dite_eq_zero fun hp => dite_eq_zero fun ho =>
      curryZ_zero β hN ⟨θ, hθ⟩ ⟨p, hp⟩ (Fin.ext ho) (by
        cases hiθ : C.tables.isIdent2 θ with
        | true => exact (isIdentity2_iff C ⟨θ, hθ⟩).mpr hiθ
        | false => exact absurd ((hmz θ p).mpr ⟨hθ, hp, hiθ, pointOver_iff.mpr ho⟩) hy)

/-- **The value of `β ∘ σ⁺` at a coordinate is the value of `β` at its image** (support; ledger
L.encoding; H8-13c, l. 39: "c,b,t,τ are identical after restriction"; H8-15c, l. 31): at a
coordinate of `Δ`, its indices are declared and well-typed, so are their images under the decoded
carrier, and the curried values agree (`CentralComparisonGate.curryC_precompose` and its three
companions). -/
theorem valueAt_precompose {Δ Γ : Checked} (φ : Carrier Δ.tables Γ.tables)
    (hΔ : (decodeBase Δ).IsStrictTwoGroupoid) (hAΔ : (decodeAction Δ).IsStrict)
    (hΓ : (decodeBase Γ).IsStrictTwoGroupoid) (hAΓ : (decodeAction Γ).IsStrict)
    (hσ : (decodeMap φ).IsStrict) {m : Nat} (β : PseudofunctorData (decodedTotal Γ hΓ hAΓ) m)
    (x : Unknown) (hx : x ∈ Δ.tables.coordinates) :
    valueAt Δ hΔ hAΔ (StrictMapData.precompose (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) β
      (decodeMap φ) hσ) x = valueAt Γ hΓ hAΓ β (φ.total.onUnknown x) := by
  obtain ⟨-, hmc, hmb, hmt, hmz, -⟩ := centralLaws_normalisation_holds Δ.tables
  cases x with
  | c k h =>
    obtain ⟨hk, hh, hkh, -, -⟩ := (hmc k h).mp hx
    have e₁ : (decodeAction Δ).src ⟨k, hk⟩ = (decodeAction Δ).tgt ⟨h, hh⟩ :=
      Fin.ext (composable_iff.mp hkh)
    have e₂ : (decodeAction Γ).src (φ.arrow ⟨k, hk⟩) = (decodeAction Γ).tgt (φ.arrow ⟨h, hh⟩) :=
      (hσ.src _).symm.trans ((congrArg φ.point e₁).trans (hσ.tgt _))
    have e₃ : Γ.tables.src (φ.arrow ⟨k, hk⟩).val = Γ.tables.tgt (φ.arrow ⟨h, hh⟩).val :=
      congrArg Fin.val e₂
    show _ = valueAt Γ hΓ hAΓ β (.c (φ.total.arrow k) (φ.total.arrow h))
    rw [Carrier.total_arrow φ hk, Carrier.total_arrow φ hh]
    dsimp only [valueAt]
    rw [dite_eq_left hk, dite_eq_left hh, dite_eq_left (composable_iff.mp hkh),
      dite_eq_left (φ.arrow ⟨k, hk⟩).isLt, dite_eq_left (φ.arrow ⟨h, hh⟩).isLt, dite_eq_left e₃]
    exact congrArg Fin.val (curryC_precompose (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) (decodeMap φ)
      hσ β _ _ e₁ e₂)
  | b u h =>
    obtain ⟨hu, hh, -, ho, -⟩ := (hmb u h).mp hx
    have e₁ : (decodeAction Δ).over ((decodeAction Δ).src ⟨h, hh⟩) = (decodeBase Δ).src1 ⟨u, hu⟩ :=
      Fin.ext (arrowOver_iff.mp ho)
    have e₂ : (decodeAction Γ).over ((decodeAction Γ).src (φ.arrow ⟨h, hh⟩)) =
        (decodeBase Γ).src1 (φ.one ⟨u, hu⟩) :=
      (congrArg (decodeAction Γ).over (hσ.src _)).symm.trans (over_map (decodeMap φ) hσ e₁)
    have e₃ : Γ.tables.over (Γ.tables.src (φ.arrow ⟨h, hh⟩).val) =
        Γ.tables.src1 (φ.one ⟨u, hu⟩).val := congrArg Fin.val e₂
    show _ = valueAt Γ hΓ hAΓ β (.b (φ.total.one u) (φ.total.arrow h))
    rw [Carrier.total_one φ hu, Carrier.total_arrow φ hh]
    dsimp only [valueAt]
    rw [dite_eq_left hu, dite_eq_left hh, dite_eq_left (arrowOver_iff.mp ho),
      dite_eq_left (φ.one ⟨u, hu⟩).isLt, dite_eq_left (φ.arrow ⟨h, hh⟩).isLt, dite_eq_left e₃]
    exact congrArg Fin.val (curryB_precompose (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) (decodeMap φ)
      hσ β _ _ e₁ e₂)
  | t w u p =>
    obtain ⟨hw, hu, hp, hwu, -, -, ho⟩ := (hmt w u p).mp hx
    have e₁ : (decodeBase Δ).src1 ⟨w, hw⟩ = (decodeBase Δ).tgt1 ⟨u, hu⟩ :=
      Fin.ext (composable1_iff.mp hwu)
    have e₂ : (decodeAction Δ).over ⟨p, hp⟩ = (decodeBase Δ).src1 ⟨u, hu⟩ :=
      Fin.ext (pointOver_iff.mp ho)
    have e₃ : (decodeBase Γ).src1 (φ.one ⟨w, hw⟩) = (decodeBase Γ).tgt1 (φ.one ⟨u, hu⟩) :=
      (hσ.src1 _).symm.trans ((congrArg (decodeMap φ).obj e₁).trans (hσ.tgt1 _))
    have e₄ : (decodeAction Γ).over (φ.point ⟨p, hp⟩) = (decodeBase Γ).src1 (φ.one ⟨u, hu⟩) :=
      over_map (decodeMap φ) hσ e₂
    have e₅ : Γ.tables.src1 (φ.one ⟨w, hw⟩).val = Γ.tables.tgt1 (φ.one ⟨u, hu⟩).val :=
      congrArg Fin.val e₃
    have e₆ : Γ.tables.over (φ.point ⟨p, hp⟩).val = Γ.tables.src1 (φ.one ⟨u, hu⟩).val :=
      congrArg Fin.val e₄
    show _ = valueAt Γ hΓ hAΓ β (.t (φ.total.one w) (φ.total.one u) (φ.total.point p))
    rw [Carrier.total_one φ hw, Carrier.total_one φ hu, Carrier.total_point φ hp]
    dsimp only [valueAt]
    rw [dite_eq_left hw, dite_eq_left hu, dite_eq_left hp, dite_eq_left (composable1_iff.mp hwu),
      dite_eq_left (pointOver_iff.mp ho), dite_eq_left (φ.one ⟨w, hw⟩).isLt,
      dite_eq_left (φ.one ⟨u, hu⟩).isLt, dite_eq_left (φ.point ⟨p, hp⟩).isLt, dite_eq_left e₅,
      dite_eq_left e₆]
    exact congrArg Fin.val (curryT_precompose (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) (decodeMap φ)
      hσ β _ _ _ e₁ e₂ e₃ e₄)
  | z θ p =>
    obtain ⟨hθ, hp, -, ho⟩ := (hmz θ p).mp hx
    have e₁ : (decodeAction Δ).over ⟨p, hp⟩ = (decodeBase Δ).src1 ((decodeBase Δ).src2 ⟨θ, hθ⟩) :=
      Fin.ext (pointOver_iff.mp ho)
    have e₂ : (decodeAction Γ).over (φ.point ⟨p, hp⟩) =
        (decodeBase Γ).src1 ((decodeBase Γ).src2 (φ.two ⟨θ, hθ⟩)) :=
      (over_map (decodeMap φ) hσ e₁).trans (congrArg (decodeBase Γ).src1 (hσ.src2 _))
    have e₃ : Γ.tables.over (φ.point ⟨p, hp⟩).val =
        Γ.tables.src1 (Γ.tables.src2 (φ.two ⟨θ, hθ⟩).val) := congrArg Fin.val e₂
    show _ = valueAt Γ hΓ hAΓ β (.z (φ.total.two θ) (φ.total.point p))
    rw [Carrier.total_two φ hθ, Carrier.total_point φ hp]
    dsimp only [valueAt]
    rw [dite_eq_left hθ, dite_eq_left hp, dite_eq_left (pointOver_iff.mp ho),
      dite_eq_left (φ.two ⟨θ, hθ⟩).isLt, dite_eq_left (φ.point ⟨p, hp⟩).isLt, dite_eq_left e₃]
    exact congrArg Fin.val (curryZ_precompose (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) (decodeMap φ)
      hσ β _ _ e₁ e₂)

/-- **Encoding `β ∘ σ⁺` is restricting the encoding of `β`** (support; ledger L.encoding; H8-13c,
l. 39: "curry(βσ⁺)=curry(β)σ"; H8-15c, l. 31: "pulls back c,b,z,t by coordinate reindexing"):
at each coordinate of `Δ`, #543's reindexing reads the coordinate of `Γ` at the image of its
unknown, where the encoding is the value of `β` at the image, or the constant `0` where the image
is no coordinate, where the value of the normal-unit `β` is `0`. *An equality of codes*. -/
theorem encode_precompose {Δ Γ : Checked} (φ : Carrier Δ.tables Γ.tables)
    (hΔ : (decodeBase Δ).IsStrictTwoGroupoid) (hAΔ : (decodeAction Δ).IsStrict)
    (hΓ : (decodeBase Γ).IsStrictTwoGroupoid) (hAΓ : (decodeAction Γ).IsStrict)
    (hσ : (decodeMap φ).IsStrict) {m : Nat} (β : PseudofunctorData (decodedTotal Γ hΓ hAΓ) m)
    (hN : β.NormalUnit) :
    encode Δ hΔ hAΔ (StrictMapData.precompose (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) β
      (decodeMap φ) hσ) = φ.restrict (encode Γ hΓ hAΓ β) := by
  funext j
  have hx : Δ.tables.coordinates[j.val]? = some (Δ.tables.coordinates.get j) := by
    rw [List.get_eq_getElem]
    exact List.getElem?_eq_getElem j.isLt
  show valueAt Δ hΔ hAΔ _ (Δ.tables.coordinates.get j) =
    readThrough (φ.total.reindex Δ.tables Γ.tables) (encode Γ hΓ hAΓ β).toRecord j.val
  rw [valueAt_precompose φ hΔ hAΔ hΓ hAΓ hσ β _ (List.get_mem _ _)]
  cases hs : Γ.tables.slot (φ.total.onUnknown (Δ.tables.coordinates.get j)) with
  | none =>
    rw [readThrough_const _ (φ.total.reindex_const hx hs)]
    exact valueAt_of_not_mem Γ hΓ hAΓ β hN _ (position_eq_none_iff.mp hs)
  | some i =>
    rw [readThrough_coord _ (φ.total.reindex_coord hx hs)]
    have hlt : i < Γ.tables.coordinates.length := position_lt hs
    have hget : Γ.tables.coordinates.get ⟨i, hlt⟩ =
        φ.total.onUnknown (Δ.tables.coordinates.get j) := by
      rw [List.get_eq_getElem]
      exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans (getElem?_of_position hs))
    show _ = (if h : i < Γ.tables.coordinates.length then
      valueAt Γ hΓ hAΓ β (Γ.tables.coordinates.get ⟨i, h⟩) else 0)
    rw [dite_eq_left hlt, hget]

end Tables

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

/-- **(4) Strict base change, proved** (generated; ledger G1.rel, given L.encoding; the review of
#556, item 6: "Show naturality under strict base change via induced total functors, with explicit
pullback/action hypotheses"; H8-13c, l. 39): `centralComparison_baseChange`. For a strict map
`σ`, `σ⁺` keeps identities, composites and the canonical cells
(`CentralComparisonGate.totalArrow_identity` and its companions); `β ∘ σ⁺` is normal-unit, keeps
factorisation-normality and `N (β ∘ σ⁺) = (N β) ∘ σ⁺`
(`CentralComparisonGate.precompose_normalUnit`, `precompose_factorisationNormal`,
`normalise_precompose`); at checked tables, a carrier that commutes decodes to a strict map
(`CentralComparisonGate.decodeMap_isStrict`), along which encoding `β ∘ σ⁺` is restricting the
encoding of `β` (`CentralComparisonGate.encode_precompose`). No pullback is assumed. No axiom of
choice. -/
theorem centralComparison_baseChange_holds : centralComparison_baseChange :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hΔ hAΔ hΓ hAΓ σ hσ =>
    ⟨fun a => totalArrow_identity (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) (hΓ := hΓ.toIsStrict)
        (hAΓ := hAΓ) σ hσ a,
      fun g f h => totalArrow_comp1 σ hσ g f h,
      fun f => totalCell_identity (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) (hΓ := hΓ.toIsStrict)
        (hAΓ := hAΓ) σ hσ f,
      fun η θ h => totalCell_vcomp σ hσ η θ h,
      fun φ θ h => totalCell_hcomp σ hσ φ θ h, fun h => totalArrow_vertical σ hσ h,
      fun u a ha => totalArrow_lift σ hσ u a ha _,
      fun θ a ha => totalCell_canonical σ hσ θ a ha _,
      fun _ β hN => ⟨precompose_normalUnit σ hσ β hN,
        fun hF => precompose_factorisationNormal σ hσ β hF, normalise_precompose σ hσ β⟩⟩,
    fun Δ Γ φ hφ => decodeMap_isStrict Δ Γ φ hφ,
    fun _ _ φ hΔ hAΔ hΓ hAΓ hσ _ β hN => encode_precompose φ hΔ hAΔ hΓ hAΓ hσ β hN⟩

end Holds

end TranscendentalSyntax.MLL.CaseTyped
