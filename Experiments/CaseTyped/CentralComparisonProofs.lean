import Experiments.CaseTyped.CentralComparison
import Experiments.CaseTyped.CentralBundleProofs

/-!
# R_c⁺: the central tables decoded and compared with independent categorical data, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves seven of the nine statements of the
statement-first specification `CaseTyped.CentralComparison`, the decisive H8 gate that the review
of #556 sets (review 6177271465, items 5 and 6), each by its `_holds` theorem: the decoding of
checked tables, the total category with its factorisation and liftings, H8-13c's reconstruction,
and the equivalence of admitted codes with factorisation-normal pseudofunctor records by explicit
encoding and decoding. The specification was committed before any of these proofs, and none of
its statements has changed since. `centralComparison_normalisation` and
`centralComparison_baseChange` are proved in `CaseTyped.CentralComparisonGate`. No Gate 0
definition, existing module or statement,
or checker changes. The fixture at `C2` is proved in `CaseTyped.CentralComparisonCalibration`.

**Three things are kept apart,** as in the specification.
- *The independent data*, `CaseTyped.CentralTwoCategories`': sections 2 to 4 are about it alone,
  for any strict 2-groupoid with a strict action on groupoids, and read no table.
- *The tables*: section 1 compares the decoded laws with #544's `StrictLaws`, both ways; section
  5 compares #540's seven laws with the independent pseudofunctor laws, both ways, and does not
  take them as their definition.
- *The comparison*, section 5: at checked tables, with the decoded laws and `m > 0`.

**What it proves,** in the order of dependence.
0. *`Z/m` as `Fin m`*: residues compared through congruences of integers
   (`CentralComparison.fin_eq_of_eqMod`, `CentralComparison.val_add_eqMod` and its companions,
   `CentralComparison.ofInt_eqMod`, `CentralComparison.ofInt_val`).
1. *(1) The decoding*: `centralComparison_decode_holds`, by definition;
   `centralComparison_laws_holds`, the decoded laws and #544's six groups, both ways
   (`CentralComparison.decodeBase_of_strict`, `CentralComparison.strict_of_decodeBase`,
   `CentralComparison.decodeAction_of_strict`, `CentralComparison.strict_of_decodeAction`); and
   `centralComparison_coordinates_holds`, #540's characterisation of the coordinates read at the
   decoded cells, #540's identity tests being the independent identities
   (`CentralComparison.isIdentity_iff` and its companions).
2. *(2) The total category*: its laws (`CentralTwoCategories.total_isStrict`, from
   `TotalArrow.comp_assoc`, `TotalCell.vcomp_identity` and their companions, the interchange law
   from the components' naturality) and its inverses (`total_inv1`, `total_inv2`, from those of
   `Γ` and of the fibres), so `total_isStrictTwoGroupoid`; `bTwo_isStrictTwoGroupoid`; the strict
   projection (`total_comp1_cell`, `total_vcomp_base`, `total_hcomp_base`) and the fibres as the
   vertical arrows (`vertical_comp`, `vertical_id`, `eq_vertical`): `centralComparison_total_holds`.
   The canonical factorisation `V_h ∘ ℓ_u(a)`, unique (`factor`, `factor_unique`), and the unique
   source and target liftings of 2-cells (`lift_source`, `lift_target`, through the fibres'
   inverses): `centralComparison_factorisation_holds`.
3. *(3) H8-13c's reconstruction*: for a normal-unit, factorisation-normal pseudofunctor, the
   compositor after a vertical arrow, before one and at two lifts (`compositor_vertical_after`,
   `compositor_vertical`, `compositor_lift`), so `reconstruction_compositor`; and the 2-action
   through the canonical 2-cell's whiskering (`whisker_canonical`, `reconstruction_action`):
   `centralComparison_reconstruction_holds`.
4. *(3) The equivalence*, `centralComparison_equivalence_holds`. The value lemmas
   (`CentralComparison.decode_compositor_eqMod` and its five companions) read a decoding through
   #540's accessors. The seven laws make it normal-unit (`CentralComparison.normalUnit_of_laws`):
   the unit laws from the normalisation's zeros, associativity from the functor, compositor
   naturality, associativity and cocycle laws, the vertical law from the vertical and cocycle
   laws, and horizontal naturality from the horizontal, naturality and functor laws and four
   cocycle laws. A normal-unit decoding satisfies the seven laws
   (`CentralComparison.laws_of_normalUnit`), each one pseudofunctor law at vertical arrows, lifts
   and canonical 2-cells (`CentralComparison.cocycle_of_normalUnit` and its six companions). Every
   decoding is factorisation-normal (`CentralComparison.factorisationNormal_decode`). Encoding
   after decoding is the identity on codes in range (`CentralComparison.encode_decode`, by the
   canonical values `CentralComparison.decode_vertical_vertical`, `decode_lift_vertical`,
   `decode_lift_lift` and `decode_canonical`), and decoding after encoding on normal-unit,
   factorisation-normal data (`CentralComparison.decode_encode`, by the encoded accessors
   `CentralComparison.encode_c` and its three companions, and the reconstruction); the encoding
   is in range (`CentralComparison.isRecord_encode`).

**Source contract.** As in `CaseTyped.CentralComparison`: the review of #556 (review 6177271465,
items 5 and 6); H8-13 (#58 record 7341828593), §§b and c, ll. 19–39; H8-15 (#58 record
7342327667), §b, ll. 17–24. And the theorems of #540, #544 and #556, used as stated:
`centralLaws_normalisation_holds`; `CentralTables.composable_iff`, `composable1_iff`,
`composable2_iff`, `pointOver_iff`, `arrowOver_iff`, `isIdent1_iff` and the ranges
`CentralTables.WellFormed.ident_lt` and their companions; and `CentralBundles.admitted_value_iff`.

**What is not claimed.**
- `centralComparison_normalisation` and `centralComparison_baseChange`: proved in
  `CaseTyped.CentralComparisonGate`, not here.
- A comparison of mapping bicategories; anything for an arbitrary target `W`; a classification up
  to icons or cohomology; a quotient by icons.
- That the decoded total category is #556's `strictCategory`, an ordinary category of checked
  tables and strict carriers, which is not a 2-category, whose objects need not be groupoids,
  whose maps have not been identified with strict 2-functors, and which includes modulus zero.
- Stellar execution: the comparison is of supplied tables, records and categorical data.
- Anything about dependent or higher types, identity types or univalence. It closes none of C3,
  B1.5 or H8.

**Choices made here.**
- *Congruences, not residues*: each law in `Z/m` is read through the value lemmas as integers
  modulo `m`, and closed by an explicit integer combination of the tables' laws, multiples of `m`
  (`CentralComparison.dvd_of_eqMod`, `omega`).
- *Canonical cells*: the converse reads each table law off one pseudofunctor law at canonical
  cells; the vertical law at `η̂_a` after the 2-cell over `θ` from `(u, β_a ∘ α_a)` to
  `(u′, β_a)`, whose composite is `(η ∘ θ)^_a`.
- *Admission is read through #556's `CentralBundles.admitted_value_iff`*, the clause of
  `centralBundles_classes` that uses no choice.
- *No congruence lemma is generated*: decoded terms are rewritten with `rw` and `dsimp only`,
  never `simp`, which would add `congr_simp` declarations to the environment.

**Choice.** No declaration of this module uses `Classical.choice`: each uses at most `propext` and
`Quot.sound`. `Decidable` instances decide every case split, and `omega` meets no negated
conjunction.

**Ledger** (plan §4). Scope: base. Generated here: the seven `_holds` theorems, each with its
statement's row, which is now proved (G1.rel, given L.encoding, or S0.* and L.encoding for the
equivalence). Support, proved: the residues, the decoding's laws, the identity tests, the total
category's laws, inverses, projection, fibres, factorisation and liftings, `B²(Z/m)`'s laws, the
reconstruction, the value lemmas, both directions of the seven laws, the canonical values and the
encoding (L.encoding). Supplied here: nothing.

**Imports.** `CaseTyped.CentralComparison`, for the statements and the decoding, and through it
the independent data; `CaseTyped.CentralBundleProofs`, for #540's, #544's and #556's theorems. No
calibration module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralComparison

open CentralLaws CentralTables CentralBundles CentralTwoCategories

/-! ## 0. `Z/m` as `Fin m`, read through congruences of integers -/

section Residues

variable {m : Nat}

/-- **A congruence is a multiple of the modulus** (support; ledger L.encoding). -/
theorem dvd_of_eqMod {x y : Int} (h : EqMod m x y) : (m : Int) ∣ x - y :=
  Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)

/-- **A multiple of the modulus is a congruence** (support; ledger L.encoding). -/
theorem eqMod_of_dvd {x y : Int} (h : (m : Int) ∣ x - y) : EqMod m x y :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)

/-- **Two residues are equal iff congruent** (support; ledger L.encoding). -/
theorem fin_eq_of_eqMod {a b : Fin m} (h : EqMod m (a.val : Int) (b.val : Int)) : a = b := by
  apply Fin.ext
  have ha : ((a.val : Int)) % (m : Int) = a.val :=
    Int.emod_eq_of_lt (by omega) (by have := a.isLt; omega)
  have hb : ((b.val : Int)) % (m : Int) = b.val :=
    Int.emod_eq_of_lt (by omega) (by have := b.isLt; omega)
  have h' : ((a.val : Int)) % (m : Int) = ((b.val : Int)) % (m : Int) := h
  rw [ha, hb] at h'
  omega

/-- **Equal residues are congruent** (support; ledger L.encoding). -/
theorem eqMod_of_fin_eq {a b : Fin m} (h : a = b) : EqMod m (a.val : Int) (b.val : Int) := by
  rw [h]
  exact EqMod.refl _ _

/-- **The sum of residues** (support; ledger L.encoding): congruent to the sum of the numbers. -/
theorem val_add_eqMod (a b : Fin m) :
    EqMod m ((a + b : Fin m).val : Int) ((a.val : Int) + b.val) := by
  show ((a + b : Fin m).val : Int) % (m : Int) = ((a.val : Int) + b.val) % (m : Int)
  rw [Fin.val_add, Int.natCast_emod, Int.natCast_add, Int.emod_emod]

/-- **The difference of residues** (support; ledger L.encoding). -/
theorem val_sub_eqMod (a b : Fin m) :
    EqMod m ((a - b : Fin m).val : Int) ((a.val : Int) - b.val) := by
  show ((a - b : Fin m).val : Int) % (m : Int) = ((a.val : Int) - b.val) % (m : Int)
  rw [Fin.val_sub, Int.natCast_emod, Int.emod_emod, Int.natCast_add,
    Int.natCast_sub (Nat.le_of_lt b.isLt)]
  have h : (m : Int) - b.val + a.val = (a.val - b.val) + m := by omega
  rw [h, Int.add_emod_right]

/-- **The negative of a residue** (support; ledger L.encoding). -/
theorem val_neg_eqMod (a : Fin m) : EqMod m ((-a : Fin m).val : Int) (-(a.val : Int)) := by
  show ((-a : Fin m).val : Int) % (m : Int) = (-(a.val : Int)) % (m : Int)
  rw [Fin.neg_def]
  show (((m - a.val) % m : Nat) : Int) % (m : Int) = _
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_sub (Nat.le_of_lt a.isLt)]
  have h : (m : Int) - a.val = -(a.val : Int) + m := by omega
  rw [h, Int.add_emod_right]

/-- **A residue read back** (support; ledger L.encoding): `ofInt` of an integer is its remainder. -/
theorem val_ofInt (hm : 0 < m) (x : Int) : ((ofInt hm x).val : Int) = x % (m : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

/-- **A residue read back, as a congruence** (support; ledger L.encoding). -/
theorem ofInt_eqMod (hm : 0 < m) (x : Int) : EqMod m ((ofInt hm x).val : Int) x := by
  show ((ofInt hm x).val : Int) % (m : Int) = x % (m : Int)
  rw [val_ofInt, Int.emod_emod]

/-- **`ofInt` of a residue is the residue** (support; ledger L.encoding). -/
theorem ofInt_val (hm : 0 < m) (a : Fin m) : ofInt hm (a.val : Int) = a :=
  fin_eq_of_eqMod (ofInt_eqMod hm _)

/-- **A residue whose number is `0` is a unit of the sum** (support; ledger L.encoding). -/
theorem add_of_val_zero (a z : Fin m) (hz : z.val = 0) : a + z = a :=
  fin_eq_of_eqMod ((val_add_eqMod a z).trans (by rw [hz]; exact EqMod.refl _ _))

end Residues

/-! ## 1. The decoding -/

section Laws

variable (C : Checked)

/-- **The decoded base has the independent laws, from the first three strict groups** (support;
ledger L.encoding): the typing laws from well-formedness, the rest from `CellsStrict`,
`VerticalStrict` and `HorizontalStrict`. -/
theorem decodeBase_of_strict (h1 : CellsStrict C.tables) (h2 : VerticalStrict C.tables)
    (h3 : HorizontalStrict C.tables) : (decodeBase C).IsStrictTwoGroupoid := by
  obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := C.wellFormed.2
  obtain ⟨c1, c2, c3⟩ := h1
  obtain ⟨v1, v2, v3⟩ := h2
  obtain ⟨z1, z2, z3, z4⟩ := h3
  exact
    { src1_id1 := fun x => Fin.ext (i1 _ (Fin.isLt x)).1
      tgt1_id1 := fun x => Fin.ext (i1 _ (Fin.isLt x)).2
      src1_comp1 := fun w u h =>
        Fin.ext (i2 _ (Fin.isLt w) _ (Fin.isLt u) (composable1_iff.mpr (congrArg Fin.val h))).1
      tgt1_comp1 := fun w u h =>
        Fin.ext (i2 _ (Fin.isLt w) _ (Fin.isLt u) (composable1_iff.mpr (congrArg Fin.val h))).2
      comp1_id1 := fun u => Fin.ext (c2 _ (Fin.isLt u)).1
      id1_comp1 := fun u => Fin.ext (c2 _ (Fin.isLt u)).2
      comp1_assoc := fun v w u hvw hwu =>
        Fin.ext (c1 _ (Fin.isLt v) _ (Fin.isLt w) _ (Fin.isLt u)
          (composable1_iff.mpr (congrArg Fin.val hvw)) (composable1_iff.mpr (congrArg Fin.val hwu)))
      src1_src2 := fun θ => Fin.ext (i3 _ (Fin.isLt θ)).1
      tgt1_src2 := fun θ => Fin.ext (i3 _ (Fin.isLt θ)).2
      src2_id2 := fun u => Fin.ext (i4 _ (Fin.isLt u)).1
      tgt2_id2 := fun u => Fin.ext (i4 _ (Fin.isLt u)).2
      src2_vcomp := fun η θ h =>
        Fin.ext (i5 _ (Fin.isLt η) _ (Fin.isLt θ) (composable2_iff.mpr (congrArg Fin.val h))).1
      tgt2_vcomp := fun η θ h =>
        Fin.ext (i5 _ (Fin.isLt η) _ (Fin.isLt θ) (composable2_iff.mpr (congrArg Fin.val h))).2
      vcomp_id2 := fun θ => Fin.ext (v2 _ (Fin.isLt θ)).1
      id2_vcomp := fun θ => Fin.ext (v2 _ (Fin.isLt θ)).2
      vcomp_assoc := fun ζ η θ hζη hηθ =>
        Fin.ext (v1 _ (Fin.isLt ζ) _ (Fin.isLt η) _ (Fin.isLt θ)
          (composable2_iff.mpr (congrArg Fin.val hζη)) (composable2_iff.mpr (congrArg Fin.val hηθ)))
      src2_hcomp := fun η θ h =>
        Fin.ext (i6 _ (Fin.isLt η) _ (Fin.isLt θ) (composable1_iff.mpr (congrArg Fin.val h))).1
      tgt2_hcomp := fun η θ h =>
        Fin.ext (i6 _ (Fin.isLt η) _ (Fin.isLt θ) (composable1_iff.mpr (congrArg Fin.val h))).2
      hcomp_id2 := fun θ => Fin.ext (z2 _ (Fin.isLt θ)).1
      id2_hcomp := fun θ => Fin.ext (z2 _ (Fin.isLt θ)).2
      hcomp_assoc := fun ζ η θ hζη hηθ =>
        Fin.ext (z1 _ (Fin.isLt ζ) _ (Fin.isLt η) _ (Fin.isLt θ)
          (composable1_iff.mpr (congrArg Fin.val hζη)) (composable1_iff.mpr (congrArg Fin.val hηθ)))
      hcomp_id2_id2 := fun w u h =>
        Fin.ext (z3 _ (Fin.isLt w) _ (Fin.isLt u) (composable1_iff.mpr (congrArg Fin.val h)))
      interchange := fun η' η θ' θ hη hθ h =>
        Fin.ext (z4 _ (Fin.isLt η') _ (Fin.isLt η) _ (Fin.isLt θ') _ (Fin.isLt θ)
          (composable2_iff.mpr (congrArg Fin.val hη)) (composable2_iff.mpr (congrArg Fin.val hθ))
          (composable1_iff.mpr (congrArg Fin.val h)))
      inv1 := fun u => by
        obtain ⟨v, hv, h₁, h₂, h₃, h₄⟩ := c3 _ (Fin.isLt u)
        exact ⟨⟨v, hv⟩, Fin.ext h₁, Fin.ext h₂, Fin.ext h₃, Fin.ext h₄⟩
      inv2 := fun θ => by
        obtain ⟨η, hη, h₁, h₂, h₃, h₄⟩ := v3 _ (Fin.isLt θ)
        exact ⟨⟨η, hη⟩, Fin.ext h₁, Fin.ext h₂, Fin.ext h₃, Fin.ext h₄⟩ }

/-- **The first three strict groups, from the decoded base's independent laws** (support; ledger
L.encoding). -/
theorem strict_of_decodeBase (hD : (decodeBase C).IsStrictTwoGroupoid) :
    CellsStrict C.tables ∧ VerticalStrict C.tables ∧ HorizontalStrict C.tables := by
  refine ⟨⟨fun v hv w hw u hu hvw hwu => ?_, fun u hu => ?_, fun u hu => ?_⟩,
    ⟨fun ζ hζ η hη θ hθ hζη hηθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩,
    ⟨fun ζ hζ η hη θ hθ hζη hηθ => ?_, fun θ hθ => ?_, fun w hw u hu h => ?_,
      fun η' hη' η hη θ' hθ' θ hθ h₁ h₂ h₃ => ?_⟩⟩
  · exact congrArg Fin.val (hD.comp1_assoc ⟨v, hv⟩ ⟨w, hw⟩ ⟨u, hu⟩
      (Fin.ext (composable1_iff.mp hvw)) (Fin.ext (composable1_iff.mp hwu)))
  · exact ⟨congrArg Fin.val (hD.comp1_id1 ⟨u, hu⟩), congrArg Fin.val (hD.id1_comp1 ⟨u, hu⟩)⟩
  · obtain ⟨v, h₁, h₂, h₃, h₄⟩ := hD.inv1 ⟨u, hu⟩
    exact ⟨v.val, v.isLt, congrArg Fin.val h₁, congrArg Fin.val h₂, congrArg Fin.val h₃,
      congrArg Fin.val h₄⟩
  · exact congrArg Fin.val (hD.vcomp_assoc ⟨ζ, hζ⟩ ⟨η, hη⟩ ⟨θ, hθ⟩
      (Fin.ext (composable2_iff.mp hζη)) (Fin.ext (composable2_iff.mp hηθ)))
  · exact ⟨congrArg Fin.val (hD.vcomp_id2 ⟨θ, hθ⟩), congrArg Fin.val (hD.id2_vcomp ⟨θ, hθ⟩)⟩
  · obtain ⟨η, h₁, h₂, h₃, h₄⟩ := hD.inv2 ⟨θ, hθ⟩
    exact ⟨η.val, η.isLt, congrArg Fin.val h₁, congrArg Fin.val h₂, congrArg Fin.val h₃,
      congrArg Fin.val h₄⟩
  · exact congrArg Fin.val (hD.hcomp_assoc ⟨ζ, hζ⟩ ⟨η, hη⟩ ⟨θ, hθ⟩
      (Fin.ext (composable1_iff.mp hζη)) (Fin.ext (composable1_iff.mp hηθ)))
  · exact ⟨congrArg Fin.val (hD.hcomp_id2 ⟨θ, hθ⟩), congrArg Fin.val (hD.id2_hcomp ⟨θ, hθ⟩)⟩
  · exact congrArg Fin.val (hD.hcomp_id2_id2 ⟨w, hw⟩ ⟨u, hu⟩ (Fin.ext (composable1_iff.mp h)))
  · exact congrArg Fin.val (hD.interchange ⟨η', hη'⟩ ⟨η, hη⟩ ⟨θ', hθ'⟩ ⟨θ, hθ⟩
      (Fin.ext (composable2_iff.mp h₁)) (Fin.ext (composable2_iff.mp h₂))
      (Fin.ext (composable1_iff.mp h₃)))

/-- **The decoded action has the independent laws, from the last three strict groups** (support;
ledger L.encoding): the typing laws from well-formedness, the rest from `FibresStrict`,
`ActionStrict` and `ComponentsStrict`. -/
theorem decodeAction_of_strict (h1 : FibresStrict C.tables) (h2 : ActionStrict C.tables)
    (h3 : ComponentsStrict C.tables) : (decodeAction C).IsStrict := by
  obtain ⟨-, -, -, -, -, -, i7, i8, i9, i10, i11, i12⟩ := C.wellFormed.2
  obtain ⟨f1, f2, f3⟩ := h1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2
  obtain ⟨k1, k2, k3, k4⟩ := h3
  exact
    { over_src_tgt := fun h => Fin.ext (i7 _ (Fin.isLt h))
      src_id := fun a => Fin.ext (i8 _ (Fin.isLt a)).1
      tgt_id := fun a => Fin.ext (i8 _ (Fin.isLt a)).2
      src_comp := fun k h hc =>
        Fin.ext (i9 _ (Fin.isLt k) _ (Fin.isLt h) (composable_iff.mpr (congrArg Fin.val hc))).1
      tgt_comp := fun k h hc =>
        Fin.ext (i9 _ (Fin.isLt k) _ (Fin.isLt h) (composable_iff.mpr (congrArg Fin.val hc))).2
      comp_id := fun h => Fin.ext (f2 _ (Fin.isLt h)).1
      id_comp := fun h => Fin.ext (f2 _ (Fin.isLt h)).2
      comp_assoc := fun l k h hlk hkh =>
        Fin.ext (f1 _ (Fin.isLt l) _ (Fin.isLt k) _ (Fin.isLt h)
          (composable_iff.mpr (congrArg Fin.val hlk)) (composable_iff.mpr (congrArg Fin.val hkh)))
      inv := fun h => by
        obtain ⟨k, hk, h₁, h₂, h₃, h₄⟩ := f3 _ (Fin.isLt h)
        exact ⟨⟨k, hk⟩, Fin.ext h₁, Fin.ext h₂, Fin.ext h₃, Fin.ext h₄⟩
      over_actPoint := fun u a ha =>
        Fin.ext (i10 _ (Fin.isLt u) _ (Fin.isLt a) (pointOver_iff.mpr (congrArg Fin.val ha)))
      src_actArrow := fun u h ho =>
        Fin.ext (i11 _ (Fin.isLt u) _ (Fin.isLt h) (arrowOver_iff.mpr (congrArg Fin.val ho))).1
      tgt_actArrow := fun u h ho =>
        Fin.ext (i11 _ (Fin.isLt u) _ (Fin.isLt h) (arrowOver_iff.mpr (congrArg Fin.val ho))).2
      actArrow_id := fun u a ha =>
        Fin.ext (a1 _ (Fin.isLt u) _ (Fin.isLt a) (pointOver_iff.mpr (congrArg Fin.val ha)))
      actArrow_comp := fun u k h ho hc =>
        Fin.ext (a2 _ (Fin.isLt u) _ (Fin.isLt k) _ (Fin.isLt h)
          (arrowOver_iff.mpr (congrArg Fin.val ho)) (composable_iff.mpr (congrArg Fin.val hc)))
      actPoint_id1 := fun a => Fin.ext (a3 _ (Fin.isLt a))
      actArrow_id1 := fun h => Fin.ext (a4 _ (Fin.isLt h))
      actPoint_comp1 := fun w u a hwu ha =>
        Fin.ext (a5 _ (Fin.isLt w) _ (Fin.isLt u) _ (Fin.isLt a)
          (composable1_iff.mpr (congrArg Fin.val hwu)) (pointOver_iff.mpr (congrArg Fin.val ha)))
      actArrow_comp1 := fun w u h hwu ho =>
        Fin.ext (a6 _ (Fin.isLt w) _ (Fin.isLt u) _ (Fin.isLt h)
          (composable1_iff.mpr (congrArg Fin.val hwu)) (arrowOver_iff.mpr (congrArg Fin.val ho)))
      src_component := fun θ a ha =>
        Fin.ext (i12 _ (Fin.isLt θ) _ (Fin.isLt a) (pointOver_iff.mpr (congrArg Fin.val ha))).1
      tgt_component := fun θ a ha =>
        Fin.ext (i12 _ (Fin.isLt θ) _ (Fin.isLt a) (pointOver_iff.mpr (congrArg Fin.val ha))).2
      naturality := fun θ h ho =>
        Fin.ext (k1 _ (Fin.isLt θ) _ (Fin.isLt h) (arrowOver_iff.mpr (congrArg Fin.val ho)))
      component_id2 := fun u a ha =>
        Fin.ext (k2 _ (Fin.isLt u) _ (Fin.isLt a) (pointOver_iff.mpr (congrArg Fin.val ha)))
      component_vcomp := fun η θ a hc ha =>
        Fin.ext (k3 _ (Fin.isLt η) _ (Fin.isLt θ) _ (Fin.isLt a)
          (composable2_iff.mpr (congrArg Fin.val hc)) (pointOver_iff.mpr (congrArg Fin.val ha)))
      component_hcomp := fun η θ a hc ha =>
        Fin.ext (k4 _ (Fin.isLt η) _ (Fin.isLt θ) _ (Fin.isLt a)
          (composable1_iff.mpr (congrArg Fin.val hc)) (pointOver_iff.mpr (congrArg Fin.val ha))) }

/-- **The last three strict groups, from the decoded action's independent laws** (support; ledger
L.encoding). -/
theorem strict_of_decodeAction (hE : (decodeAction C).IsStrict) :
    FibresStrict C.tables ∧ ActionStrict C.tables ∧ ComponentsStrict C.tables := by
  refine ⟨⟨fun l hl k hk h hh hlk hkh => ?_, fun h hh => ?_, fun h hh => ?_⟩,
    ⟨fun u hu a ha ho => ?_, fun u hu k hk h hh ho hc => ?_, fun a ha => ?_, fun h hh => ?_,
      fun w hw u hu a ha hwu ho => ?_, fun w hw u hu h hh hwu ho => ?_⟩,
    ⟨fun θ hθ h hh ho => ?_, fun u hu a ha ho => ?_, fun η hη θ hθ a ha hc ho => ?_,
      fun η hη θ hθ a ha hc ho => ?_⟩⟩
  · exact congrArg Fin.val (hE.comp_assoc ⟨l, hl⟩ ⟨k, hk⟩ ⟨h, hh⟩
      (Fin.ext (composable_iff.mp hlk)) (Fin.ext (composable_iff.mp hkh)))
  · exact ⟨congrArg Fin.val (hE.comp_id ⟨h, hh⟩), congrArg Fin.val (hE.id_comp ⟨h, hh⟩)⟩
  · obtain ⟨k, h₁, h₂, h₃, h₄⟩ := hE.inv ⟨h, hh⟩
    exact ⟨k.val, k.isLt, congrArg Fin.val h₁, congrArg Fin.val h₂, congrArg Fin.val h₃,
      congrArg Fin.val h₄⟩
  · exact congrArg Fin.val (hE.actArrow_id ⟨u, hu⟩ ⟨a, ha⟩ (Fin.ext (pointOver_iff.mp ho)))
  · exact congrArg Fin.val (hE.actArrow_comp ⟨u, hu⟩ ⟨k, hk⟩ ⟨h, hh⟩
      (Fin.ext (arrowOver_iff.mp ho)) (Fin.ext (composable_iff.mp hc)))
  · exact congrArg Fin.val (hE.actPoint_id1 ⟨a, ha⟩)
  · exact congrArg Fin.val (hE.actArrow_id1 ⟨h, hh⟩)
  · exact congrArg Fin.val (hE.actPoint_comp1 ⟨w, hw⟩ ⟨u, hu⟩ ⟨a, ha⟩
      (Fin.ext (composable1_iff.mp hwu)) (Fin.ext (pointOver_iff.mp ho)))
  · exact congrArg Fin.val (hE.actArrow_comp1 ⟨w, hw⟩ ⟨u, hu⟩ ⟨h, hh⟩
      (Fin.ext (composable1_iff.mp hwu)) (Fin.ext (arrowOver_iff.mp ho)))
  · exact congrArg Fin.val (hE.naturality ⟨θ, hθ⟩ ⟨h, hh⟩ (Fin.ext (arrowOver_iff.mp ho)))
  · exact congrArg Fin.val (hE.component_id2 ⟨u, hu⟩ ⟨a, ha⟩ (Fin.ext (pointOver_iff.mp ho)))
  · exact congrArg Fin.val (hE.component_vcomp ⟨η, hη⟩ ⟨θ, hθ⟩ ⟨a, ha⟩
      (Fin.ext (composable2_iff.mp hc)) (Fin.ext (pointOver_iff.mp ho)))
  · exact congrArg Fin.val (hE.component_hcomp ⟨η, hη⟩ ⟨θ, hθ⟩ ⟨a, ha⟩
      (Fin.ext (composable1_iff.mp hc)) (Fin.ext (pointOver_iff.mp ho)))

end Laws


section Coordinates

variable (C : Checked)

/-- **An arrow is an identity iff it is the identity of its source** (support; ledger
L.encoding): #540's test, at well-formed tables, whose identities are loops. -/
theorem isIdent_iff_eq {h : Nat} (hh : h < C.tables.arrows) :
    C.tables.isIdent h = true ↔ h = C.tables.ident (C.tables.src h) := by
  unfold Tables.isIdent
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun h' => h'.2, fun he => ⟨?_, he⟩⟩
  obtain ⟨-, -, -, -, -, -, -, i8, -⟩ := C.wellFormed.2
  exact ((congrArg C.tables.tgt he).trans (i8 _ (C.wellFormed.src_lt hh)).2).symm

/-- **A 1-cell is an identity iff it is the identity of its source** (support; ledger
L.encoding): at well-formed tables. -/
theorem isIdent1_iff_eq {u : Nat} (hu : u < C.tables.cells1) :
    C.tables.isIdent1 u = true ↔ u = C.tables.ident1 (C.tables.src1 u) := by
  rw [isIdent1_iff]
  refine ⟨fun h' => h'.2, fun he => ⟨?_, he⟩⟩
  obtain ⟨i1, -⟩ := C.wellFormed.2
  exact ((congrArg C.tables.tgt1 he).trans (i1 _ (C.wellFormed.src1_lt hu)).2).symm

/-- **A 2-cell is an identity iff it is the identity of its source** (support; ledger
L.encoding): at well-formed tables. -/
theorem isIdent2_iff_eq {θ : Nat} (hθ : θ < C.tables.cells2) :
    C.tables.isIdent2 θ = true ↔ θ = C.tables.ident2 (C.tables.src2 θ) := by
  unfold Tables.isIdent2
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun h' => h'.2, fun he => ⟨?_, he⟩⟩
  obtain ⟨-, -, -, i4, -⟩ := C.wellFormed.2
  exact ((congrArg C.tables.tgt2 he).trans (i4 _ (C.wellFormed.src2_lt hθ)).2).symm

/-- **A decoded arrow is an identity iff #540's test says so** (support; ledger L.encoding). -/
theorem isIdentity_iff (h : (decodeAction C).Arrow) :
    (decodeAction C).IsIdentity h ↔ C.tables.isIdent (Fin.val h) = true :=
  Fin.ext_iff.trans (isIdent_iff_eq C (Fin.isLt h)).symm

/-- **A decoded 1-cell is an identity iff #540's test says so** (support; ledger L.encoding). -/
theorem isIdentity1_iff (u : (decodeBase C).Cell1) :
    (decodeBase C).IsIdentity1 u ↔ C.tables.isIdent1 (Fin.val u) = true :=
  Fin.ext_iff.trans (isIdent1_iff_eq C (Fin.isLt u)).symm

/-- **A decoded 2-cell is an identity iff #540's test says so** (support; ledger L.encoding). -/
theorem isIdentity2_iff (θ : (decodeBase C).Cell2) :
    (decodeBase C).IsIdentity2 θ ↔ C.tables.isIdent2 (Fin.val θ) = true :=
  Fin.ext_iff.trans (isIdent2_iff_eq C (Fin.isLt θ)).symm

/-- **A decoded arrow is no identity iff #540's test says so** (support; ledger L.encoding). -/
theorem not_isIdentity_iff (h : (decodeAction C).Arrow) :
    ¬ (decodeAction C).IsIdentity h ↔ C.tables.isIdent (Fin.val h) = false := by
  rw [Bool.eq_false_iff]
  exact not_congr (isIdentity_iff C h)

/-- **A decoded 1-cell is no identity iff #540's test says so** (support; ledger L.encoding). -/
theorem not_isIdentity1_iff (u : (decodeBase C).Cell1) :
    ¬ (decodeBase C).IsIdentity1 u ↔ C.tables.isIdent1 (Fin.val u) = false := by
  rw [Bool.eq_false_iff]
  exact not_congr (isIdentity1_iff C u)

/-- **A decoded 2-cell is no identity iff #540's test says so** (support; ledger L.encoding). -/
theorem not_isIdentity2_iff (θ : (decodeBase C).Cell2) :
    ¬ (decodeBase C).IsIdentity2 θ ↔ C.tables.isIdent2 (Fin.val θ) = false := by
  rw [Bool.eq_false_iff]
  exact not_congr (isIdentity2_iff C θ)

end Coordinates

end CentralComparison

namespace CentralTwoCategories

/-! ## 2. The total category -/

section TotalLaws

variable {G : TwoCategoryData} {A : ActionData G} (hG : G.IsStrict) (hA : A.IsStrict)

/-- **An identity after a total arrow** (support; ledger L.encoding). -/
theorem TotalArrow.comp_identity (f : TotalArrow G A) (a : A.Point) (ha : a = f.point)
    (h : f.point = A.tgt (TotalArrow.identity hG hA a).arrow) :
    TotalArrow.comp hG hA f (TotalArrow.identity hG hA a) h = f := by
  subst ha
  apply TotalArrow.ext
  · rfl
  · show G.comp1 f.cell (G.id1 (A.over f.point)) = f.cell
    rw [f.over_point]
    exact hG.comp1_id1 _
  · show A.comp f.arrow (A.actArrow f.cell (A.id f.point)) = f.arrow
    rw [hA.actArrow_id _ _ f.over_point, ← f.src_arrow, hA.comp_id]

/-- **A total arrow after an identity** (support; ledger L.encoding). -/
theorem TotalArrow.identity_comp (f : TotalArrow G A) (a : A.Point) (ha : a = A.tgt f.arrow)
    (h : (TotalArrow.identity hG hA a).point = A.tgt f.arrow) :
    TotalArrow.comp hG hA (TotalArrow.identity hG hA a) f h = f := by
  subst ha
  apply TotalArrow.ext
  · rfl
  · show G.comp1 (G.id1 (A.over (A.tgt f.arrow))) f.cell = f.cell
    rw [f.over_tgt hA]
    exact hG.id1_comp1 _
  · show A.comp (A.id (A.tgt f.arrow)) (A.actArrow (G.id1 (A.over (A.tgt f.arrow))) f.arrow) =
      f.arrow
    rw [← hA.over_src_tgt, hA.actArrow_id1, hA.id_comp]

/-- **`A_w h` lies over the target of `w`** (support; ledger L.encoding): for `(w, k)` after
`(u, h)`. -/
theorem TotalArrow.over_src_actArrow (hA : A.IsStrict) {g f : TotalArrow G A}
    (hc : g.point = A.tgt f.arrow) :
    A.over (A.src (A.actArrow g.cell f.arrow)) = G.tgt1 g.cell := by
  rw [hA.over_src_tgt, ← TotalArrow.arrows_composable hA hc]
  exact g.over_src hA

/-- **Composites of equal total arrows are equal** (support; ledger L.encoding): the proof of
composability is irrelevant. -/
theorem TotalArrow.comp_congr {g g' f f' : TotalArrow G A} (hg : g = g') (hf : f = f')
    (h : g.point = A.tgt f.arrow) (h' : g'.point = A.tgt f'.arrow) :
    TotalArrow.comp hG hA g f h = TotalArrow.comp hG hA g' f' h' := by
  subst hg
  subst hf
  rfl

/-- **Composition of total arrows is associative** (support; ledger L.encoding). -/
theorem TotalArrow.comp_assoc (e g f : TotalArrow G A) (heg : e.point = A.tgt g.arrow)
    (hgf : g.point = A.tgt f.arrow) (h₁ : e.point = A.tgt (TotalArrow.comp hG hA g f hgf).arrow)
    (h₂ : (TotalArrow.comp hG hA e g heg).point = A.tgt f.arrow) :
    TotalArrow.comp hG hA e (TotalArrow.comp hG hA g f hgf) h₁ =
      TotalArrow.comp hG hA (TotalArrow.comp hG hA e g heg) f h₂ := by
  have hcg := TotalArrow.cells_composable hA heg
  have hcf := TotalArrow.cells_composable hA hgf
  have hof := TotalArrow.over_src_of_composable hA hgf
  have hog := TotalArrow.over_src_of_composable hA heg
  have hag := TotalArrow.arrows_composable hA heg
  have haf := TotalArrow.arrows_composable hA hgf
  have hoAf : A.over (A.src (A.actArrow g.cell f.arrow)) = G.src1 e.cell :=
    (TotalArrow.over_src_actArrow hA hgf).trans hcg.symm
  apply TotalArrow.ext
  · rfl
  · exact hG.comp1_assoc _ _ _ hcg hcf
  · show A.comp e.arrow (A.actArrow e.cell (A.comp g.arrow (A.actArrow g.cell f.arrow))) =
      A.comp (A.comp e.arrow (A.actArrow e.cell g.arrow))
        (A.actArrow (G.comp1 e.cell g.cell) f.arrow)
    have h3 : A.src (A.actArrow e.cell g.arrow) =
        A.tgt (A.actArrow e.cell (A.actArrow g.cell f.arrow)) := by
      rw [hA.src_actArrow _ _ hog, hA.tgt_actArrow _ _ hoAf, haf]
    rw [hA.actArrow_comp _ _ _ hoAf haf, hA.actArrow_comp1 _ _ _ hcg hof,
      hA.comp_assoc _ _ _ hag h3]

/-- **An identity 2-cell after a total 2-cell, vertically** (support; ledger L.encoding). -/
theorem TotalCell.vcomp_identity (θ : TotalCell G A)
    (h : θ.source = (TotalCell.identity hG hA θ.source).target) :
    TotalCell.vcomp hG hA θ (TotalCell.identity hG hA θ.source) h = θ := by
  apply TotalCell.ext
  · show G.vcomp θ.base (G.id2 θ.source.cell) = θ.base
    rw [θ.source_cell]
    exact hG.vcomp_id2 _
  · rfl
  · rfl

/-- **A total 2-cell after an identity 2-cell, vertically** (support; ledger L.encoding). -/
theorem TotalCell.identity_vcomp (θ : TotalCell G A)
    (h : (TotalCell.identity hG hA θ.target).source = θ.target) :
    TotalCell.vcomp hG hA (TotalCell.identity hG hA θ.target) θ h = θ := by
  apply TotalCell.ext
  · show G.vcomp (G.id2 θ.target.cell) θ.base = θ.base
    rw [θ.target_cell]
    exact hG.id2_vcomp _
  · rfl
  · rfl

variable [DecidableEq A.Point] [DecidableEq G.Cell1] [DecidableEq A.Arrow]

/-- **The total composite of composable arrows** (support; ledger L.encoding). -/
theorem total_comp1 (g f : TotalArrow G A) (h : g.point = A.tgt f.arrow) :
    (total G A hG hA).comp1 g f = TotalArrow.comp hG hA g f h :=
  dite_eq_left h

/-- **The total vertical composite of composable 2-cells** (support; ledger L.encoding). -/
theorem total_vcomp (η θ : TotalCell G A) (h : η.source = θ.target) :
    (total G A hG hA).vcomp η θ = TotalCell.vcomp hG hA η θ h :=
  dite_eq_left h

/-- **The total horizontal composite of composable 2-cells** (support; ledger L.encoding). -/
theorem total_hcomp (φ θ : TotalCell G A) (h : φ.source.point = A.tgt θ.source.arrow) :
    (total G A hG hA).hcomp φ θ = TotalCell.hcomp hG hA φ θ h :=
  dite_eq_left h

/-- **A total composite starts where its first arrow does** (support; ledger L.encoding). -/
theorem total_src1_comp1 (w u : TotalArrow G A) (h : w.point = A.tgt u.arrow) :
    ((total G A hG hA).comp1 w u).point = u.point := by
  rw [total_comp1 hG hA w u h]
  rfl

/-- **A total composite ends where its second arrow does** (support; ledger L.encoding). -/
theorem total_tgt1_comp1 (w u : TotalArrow G A) (h : w.point = A.tgt u.arrow) :
    A.tgt ((total G A hG hA).comp1 w u).arrow = A.tgt w.arrow := by
  rw [total_comp1 hG hA w u h]
  exact hA.tgt_comp _ _ (TotalArrow.arrows_composable hA h)

/-- **Total composition is associative** (support; ledger L.encoding). -/
theorem total_comp1_assoc (v w u : TotalArrow G A) (hvw : v.point = A.tgt w.arrow)
    (hwu : w.point = A.tgt u.arrow) :
    (total G A hG hA).comp1 v ((total G A hG hA).comp1 w u) =
      (total G A hG hA).comp1 ((total G A hG hA).comp1 v w) u := by
  have h₁ : v.point = A.tgt (TotalArrow.comp hG hA w u hwu).arrow := by
    show v.point = A.tgt (A.comp w.arrow (A.actArrow w.cell u.arrow))
    rw [hA.tgt_comp _ _ (TotalArrow.arrows_composable hA hwu)]
    exact hvw
  have h₂ : (TotalArrow.comp hG hA v w hvw).point = A.tgt u.arrow := hwu
  rw [total_comp1 hG hA w u hwu, total_comp1 hG hA v w hvw,
    total_comp1 hG hA v (TotalArrow.comp hG hA w u hwu) h₁,
    total_comp1 hG hA (TotalArrow.comp hG hA v w hvw) u h₂]
  exact TotalArrow.comp_assoc hG hA v w u hvw hwu h₁ h₂

/-- **A total vertical composite starts where its first 2-cell does** (support; ledger
L.encoding). -/
theorem total_src2_vcomp (η θ : TotalCell G A) (h : η.source = θ.target) :
    ((total G A hG hA).vcomp η θ).source = θ.source := by
  rw [total_vcomp hG hA η θ h]
  rfl

/-- **A total vertical composite ends where its second 2-cell does** (support; ledger
L.encoding). -/
theorem total_tgt2_vcomp (η θ : TotalCell G A) (h : η.source = θ.target) :
    ((total G A hG hA).vcomp η θ).target = η.target := by
  rw [total_vcomp hG hA η θ h]
  rfl

/-- **Total vertical composition is associative** (support; ledger L.encoding). -/
theorem total_vcomp_assoc (ζ η θ : TotalCell G A) (hζη : ζ.source = η.target)
    (hηθ : η.source = θ.target) :
    (total G A hG hA).vcomp ζ ((total G A hG hA).vcomp η θ) =
      (total G A hG hA).vcomp ((total G A hG hA).vcomp ζ η) θ := by
  rw [total_vcomp hG hA η θ hηθ, total_vcomp hG hA ζ η hζη,
    total_vcomp hG hA ζ (TotalCell.vcomp hG hA η θ hηθ) hζη,
    total_vcomp hG hA (TotalCell.vcomp hG hA ζ η hζη) θ hηθ]
  have hb₁ : G.src2 ζ.base = G.tgt2 η.base :=
    ζ.source_cell.symm.trans ((congrArg TotalArrow.cell hζη).trans η.target_cell)
  have hb₂ : G.src2 η.base = G.tgt2 θ.base :=
    η.source_cell.symm.trans ((congrArg TotalArrow.cell hηθ).trans θ.target_cell)
  exact TotalCell.ext (hG.vcomp_assoc _ _ _ hb₁ hb₂) rfl rfl

/-- **A total horizontal composite starts at the composite of the sources** (support; ledger
L.encoding). -/
theorem total_src2_hcomp (η θ : TotalCell G A) (h : η.source.point = A.tgt θ.source.arrow) :
    ((total G A hG hA).hcomp η θ).source = (total G A hG hA).comp1 η.source θ.source := by
  rw [total_hcomp hG hA η θ h, total_comp1 hG hA η.source θ.source h]
  rfl

/-- **A total horizontal composite ends at the composite of the targets** (support; ledger
L.encoding). -/
theorem total_tgt2_hcomp (η θ : TotalCell G A) (h : η.source.point = A.tgt θ.source.arrow) :
    ((total G A hG hA).hcomp η θ).target = (total G A hG hA).comp1 η.target θ.target := by
  rw [total_hcomp hG hA η θ h,
    total_comp1 hG hA η.target θ.target (η.point_eq.symm.trans (h.trans (θ.tgt_eq hA)))]
  rfl

/-- **The identity 2-cell of an identity is a right unit, horizontally** (support; ledger
L.encoding). -/
theorem total_hcomp_id2 (θ : TotalCell G A) :
    (total G A hG hA).hcomp θ
      (TotalCell.identity hG hA (TotalArrow.identity hG hA θ.source.point)) = θ := by
  rw [total_hcomp hG hA θ (TotalCell.identity hG hA (TotalArrow.identity hG hA θ.source.point))
    (hA.tgt_id _).symm]
  have hb : G.hcomp θ.base (G.id2 (G.id1 (A.over θ.source.point))) = θ.base := by
    rw [θ.over_point]
    exact hG.hcomp_id2 _
  exact TotalCell.ext hb (TotalArrow.comp_identity hG hA θ.source _ rfl (hA.tgt_id _).symm)
    (TotalArrow.comp_identity hG hA θ.target _ θ.point_eq
      (θ.point_eq.symm.trans (hA.tgt_id _).symm))

/-- **The identity 2-cell of an identity is a left unit, horizontally** (support; ledger
L.encoding). -/
theorem total_id2_hcomp (θ : TotalCell G A) :
    (total G A hG hA).hcomp
      (TotalCell.identity hG hA (TotalArrow.identity hG hA (A.tgt θ.source.arrow))) θ = θ := by
  rw [total_hcomp hG hA
    (TotalCell.identity hG hA (TotalArrow.identity hG hA (A.tgt θ.source.arrow))) θ rfl]
  have hb : G.hcomp (G.id2 (G.id1 (A.over (A.tgt θ.source.arrow)))) θ.base = θ.base := by
    rw [θ.source.over_tgt hA, θ.source_cell]
    exact hG.id2_hcomp _
  exact TotalCell.ext hb (TotalArrow.identity_comp hG hA θ.source _ rfl rfl)
    (TotalArrow.identity_comp hG hA θ.target _ (θ.tgt_eq hA) (θ.tgt_eq hA))

/-- **Total horizontal composition is associative** (support; ledger L.encoding). -/
theorem total_hcomp_assoc (ζ η θ : TotalCell G A) (h₁ : ζ.source.point = A.tgt η.source.arrow)
    (h₂ : η.source.point = A.tgt θ.source.arrow) :
    (total G A hG hA).hcomp ζ ((total G A hG hA).hcomp η θ) =
      (total G A hG hA).hcomp ((total G A hG hA).hcomp ζ η) θ := by
  have h₃ : ζ.source.point = A.tgt (TotalCell.hcomp hG hA η θ h₂).source.arrow := by
    show ζ.source.point = A.tgt (A.comp η.source.arrow (A.actArrow η.source.cell θ.source.arrow))
    rw [hA.tgt_comp _ _ (TotalArrow.arrows_composable hA h₂)]
    exact h₁
  have h₄ : (TotalCell.hcomp hG hA ζ η h₁).source.point = A.tgt θ.source.arrow := h₂
  rw [total_hcomp hG hA η θ h₂, total_hcomp hG hA ζ η h₁,
    total_hcomp hG hA ζ (TotalCell.hcomp hG hA η θ h₂) h₃,
    total_hcomp hG hA (TotalCell.hcomp hG hA ζ η h₁) θ h₄]
  have hb₁ : G.src1 (G.src2 ζ.base) = G.tgt1 (G.src2 η.base) := by
    rw [← ζ.source_cell, ← η.source_cell]
    exact TotalArrow.cells_composable hA h₁
  have hb₂ : G.src1 (G.src2 η.base) = G.tgt1 (G.src2 θ.base) := by
    rw [← η.source_cell, ← θ.source_cell]
    exact TotalArrow.cells_composable hA h₂
  have ht₁ : ζ.target.point = A.tgt η.target.arrow :=
    ζ.point_eq.symm.trans (h₁.trans (η.tgt_eq hA))
  have ht₂ : η.target.point = A.tgt θ.target.arrow :=
    η.point_eq.symm.trans (h₂.trans (θ.tgt_eq hA))
  have ht₃ : ζ.target.point = A.tgt (TotalArrow.comp hG hA η.target θ.target ht₂).arrow := by
    show ζ.target.point = A.tgt (A.comp η.target.arrow (A.actArrow η.target.cell θ.target.arrow))
    rw [hA.tgt_comp _ _ (TotalArrow.arrows_composable hA ht₂)]
    exact ht₁
  exact TotalCell.ext (hG.hcomp_assoc _ _ _ hb₁ hb₂)
    (TotalArrow.comp_assoc hG hA _ _ _ h₁ h₂ h₃ h₄)
    (TotalArrow.comp_assoc hG hA _ _ _ ht₁ ht₂ ht₃ ht₂)

/-- **Total horizontal composition keeps identity 2-cells** (support; ledger L.encoding). -/
theorem total_hcomp_id2_id2 (w u : TotalArrow G A) (h : w.point = A.tgt u.arrow) :
    (total G A hG hA).hcomp (TotalCell.identity hG hA w) (TotalCell.identity hG hA u) =
      TotalCell.identity hG hA ((total G A hG hA).comp1 w u) := by
  rw [total_hcomp hG hA (TotalCell.identity hG hA w) (TotalCell.identity hG hA u) h,
    total_comp1 hG hA w u h]
  exact TotalCell.ext (hG.hcomp_id2_id2 _ _ (TotalArrow.cells_composable hA h)) rfl rfl

/-- **The interchange law in the total category** (support; ledger L.encoding). -/
theorem total_interchange (η' η θ' θ : TotalCell G A) (hη : η'.source = η.target)
    (hθ : θ'.source = θ.target) (h : η.source.point = A.tgt θ.source.arrow) :
    (total G A hG hA).hcomp ((total G A hG hA).vcomp η' η) ((total G A hG hA).vcomp θ' θ) =
      (total G A hG hA).vcomp ((total G A hG hA).hcomp η' θ') ((total G A hG hA).hcomp η θ) := by
  have hv₁ : (TotalCell.vcomp hG hA η' η hη).source.point =
      A.tgt (TotalCell.vcomp hG hA θ' θ hθ).source.arrow := h
  have hη' : η'.source.point = A.tgt θ'.source.arrow :=
    (congrArg TotalArrow.point hη).trans (η.point_eq.symm.trans (h.trans ((θ.tgt_eq hA).trans
      (congrArg (fun f : TotalArrow G A => A.tgt f.arrow) hθ).symm)))
  have hv₂ : (TotalCell.hcomp hG hA η' θ' hη').source = (TotalCell.hcomp hG hA η θ h).target :=
    TotalArrow.comp_congr hG hA hη hθ hη' (η.point_eq.symm.trans (h.trans (θ.tgt_eq hA)))
  rw [total_vcomp hG hA η' η hη, total_vcomp hG hA θ' θ hθ,
    total_hcomp hG hA (TotalCell.vcomp hG hA η' η hη) (TotalCell.vcomp hG hA θ' θ hθ) hv₁,
    total_hcomp hG hA η' θ' hη', total_hcomp hG hA η θ h,
    total_vcomp hG hA (TotalCell.hcomp hG hA η' θ' hη') (TotalCell.hcomp hG hA η θ h) hv₂]
  have hb₁ : G.src2 η'.base = G.tgt2 η.base :=
    η'.source_cell.symm.trans ((congrArg TotalArrow.cell hη).trans η.target_cell)
  have hb₂ : G.src2 θ'.base = G.tgt2 θ.base :=
    θ'.source_cell.symm.trans ((congrArg TotalArrow.cell hθ).trans θ.target_cell)
  have hb₃ : G.src1 (G.src2 η.base) = G.tgt1 (G.src2 θ.base) := by
    rw [← η.source_cell, ← θ.source_cell]
    exact TotalArrow.cells_composable hA h
  exact TotalCell.ext (hG.interchange _ _ _ _ hb₁ hb₂ hb₃) rfl rfl

/-- **The total category is a strict 2-category** (support; ledger L.encoding; H8-13b, l. 19):
every law of `TwoCategoryData.IsStrict`, from those of `Γ` and `A`. -/
theorem total_isStrict : (total G A hG hA).IsStrict where
  src1_id1 _ := rfl
  tgt1_id1 a := hA.tgt_id a
  src1_comp1 w u h := total_src1_comp1 hG hA w u h
  tgt1_comp1 w u h := total_tgt1_comp1 hG hA w u h
  comp1_id1 u := (total_comp1 hG hA u (TotalArrow.identity hG hA u.point) (hA.tgt_id _).symm).trans
    (TotalArrow.comp_identity hG hA u _ rfl (hA.tgt_id _).symm)
  id1_comp1 u := (total_comp1 hG hA (TotalArrow.identity hG hA (A.tgt u.arrow)) u rfl).trans
    (TotalArrow.identity_comp hG hA u _ rfl rfl)
  comp1_assoc v w u hvw hwu := total_comp1_assoc hG hA v w u hvw hwu
  src1_src2 Θ := Θ.point_eq
  tgt1_src2 Θ := Θ.tgt_eq hA
  src2_id2 _ := rfl
  tgt2_id2 _ := rfl
  src2_vcomp η θ h := total_src2_vcomp hG hA η θ h
  tgt2_vcomp η θ h := total_tgt2_vcomp hG hA η θ h
  vcomp_id2 θ := (total_vcomp hG hA θ (TotalCell.identity hG hA θ.source) rfl).trans
    (TotalCell.vcomp_identity hG hA θ rfl)
  id2_vcomp θ := (total_vcomp hG hA (TotalCell.identity hG hA θ.target) θ rfl).trans
    (TotalCell.identity_vcomp hG hA θ rfl)
  vcomp_assoc ζ η θ hζη hηθ := total_vcomp_assoc hG hA ζ η θ hζη hηθ
  src2_hcomp η θ h := total_src2_hcomp hG hA η θ h
  tgt2_hcomp η θ h := total_tgt2_hcomp hG hA η θ h
  hcomp_id2 θ := total_hcomp_id2 hG hA θ
  id2_hcomp θ := total_id2_hcomp hG hA θ
  hcomp_assoc ζ η θ h₁ h₂ := total_hcomp_assoc hG hA ζ η θ h₁ h₂
  hcomp_id2_id2 w u h := total_hcomp_id2_id2 hG hA w u h
  interchange η' η θ' θ hη hθ h := total_interchange hG hA η' η θ' θ hη hθ h

end TotalLaws

section TotalGroupoid

variable {G : TwoCategoryData} {A : ActionData G} [DecidableEq A.Point] [DecidableEq G.Cell1]
  [DecidableEq A.Arrow]

/-- **Every total arrow has an inverse** (support; ledger L.encoding; H8-13b, l. 19): the inverse
of `(u, h) : (x, a) → (y, b)` is `(u⁻¹, A_(u⁻¹)(h⁻¹)) : (y, b) → (x, a)`. -/
theorem total_inv1 (hG : G.IsStrictTwoGroupoid) (hA : A.IsStrict) (f : TotalArrow G A) :
    ∃ g : TotalArrow G A, g.point = A.tgt f.arrow ∧ A.tgt g.arrow = f.point ∧
      (total G A hG.toIsStrict hA).comp1 g f = TotalArrow.identity hG.toIsStrict hA f.point ∧
      (total G A hG.toIsStrict hA).comp1 f g =
        TotalArrow.identity hG.toIsStrict hA (A.tgt f.arrow) := by
  obtain ⟨v, hv₁, hv₂, hv₃, hv₄⟩ := hG.inv1 f.cell
  obtain ⟨k, hk₁, hk₂, hk₃, hk₄⟩ := hA.inv f.arrow
  have hob : A.over (A.tgt f.arrow) = G.src1 v := (f.over_tgt hA).trans hv₁.symm
  have hok : A.over (A.src k) = G.src1 v := by
    rw [hk₁]
    exact hob
  have hoh : A.over (A.src f.arrow) = G.src1 v := (f.over_src hA).trans hv₁.symm
  let g : TotalArrow G A := ⟨A.tgt f.arrow, v, A.actArrow v k, hob, by
    rw [hA.src_actArrow _ _ hok, hk₁]⟩
  have hgf : g.point = A.tgt f.arrow := rfl
  have hfg : f.point = A.tgt g.arrow := by
    show f.point = A.tgt (A.actArrow v k)
    rw [hA.tgt_actArrow _ _ hok, hk₂, f.src_arrow,
      ← hA.actPoint_comp1 _ _ _ hv₁ f.over_point, hv₃, ← f.over_point, hA.actPoint_id1]
  refine ⟨g, rfl, hfg.symm, ?_, ?_⟩
  · rw [total_comp1 hG.toIsStrict hA g f hgf]
    apply TotalArrow.ext
    · rfl
    · show G.comp1 v f.cell = G.id1 (A.over f.point)
      rw [hv₃, f.over_point]
    · show A.comp (A.actArrow v k) (A.actArrow v f.arrow) = A.id f.point
      rw [← hA.actArrow_comp _ _ _ hoh hk₁, hk₃, hA.actArrow_id _ _ hoh, f.src_arrow,
        ← hA.actPoint_comp1 _ _ _ hv₁ f.over_point, hv₃, ← f.over_point, hA.actPoint_id1]
  · rw [total_comp1 hG.toIsStrict hA f g hfg]
    apply TotalArrow.ext
    · rfl
    · show G.comp1 f.cell v = G.id1 (A.over (A.tgt f.arrow))
      rw [hv₄, f.over_tgt hA]
    · show A.comp f.arrow (A.actArrow f.cell (A.actArrow v k)) = A.id (A.tgt f.arrow)
      have hko : A.over (A.src k) = G.tgt1 f.cell := by
        rw [hk₁]
        exact f.over_tgt hA
      rw [← hA.actArrow_comp1 _ _ _ hv₂.symm hok, hv₄, ← hko, hA.actArrow_id1, hk₄]

/-- **Every total 2-cell has a vertical inverse** (support; ledger L.encoding; H8-13b, l. 19):
over the inverse of its base, between the same arrows the other way. -/
theorem total_inv2 (hG : G.IsStrictTwoGroupoid) (hA : A.IsStrict) (Θ : TotalCell G A) :
    ∃ Θ' : TotalCell G A, Θ'.source = Θ.target ∧ Θ'.target = Θ.source ∧
      (total G A hG.toIsStrict hA).vcomp Θ' Θ = TotalCell.identity hG.toIsStrict hA Θ.source ∧
      (total G A hG.toIsStrict hA).vcomp Θ Θ' = TotalCell.identity hG.toIsStrict hA Θ.target := by
  obtain ⟨η, hη₁, hη₂, hη₃, hη₄⟩ := hG.inv2 Θ.base
  have hp := Θ.over_point
  have hpη : A.over Θ.source.point = G.src1 (G.src2 η) := by
    rw [hp, hη₁]
    exact hG.src1_src2 _
  have hαβ : A.src (A.component Θ.base Θ.source.point) =
      A.tgt (A.component η Θ.source.point) := by
    rw [hA.src_component _ _ hp, hA.tgt_component _ _ hpη, hη₂]
  let Θ' : TotalCell G A := ⟨η, Θ.target, Θ.source, Θ.target_cell.trans hη₁.symm,
    Θ.source_cell.trans hη₂.symm, Θ.point_eq.symm, by
      show Θ.target.arrow = A.comp Θ.source.arrow (A.component η Θ.target.point)
      rw [Θ.arrow_eq, ← Θ.point_eq, ← hA.comp_assoc _ _ _ (Θ.target_composable hA) hαβ,
        ← hA.component_vcomp _ _ _ hη₂.symm hpη, hη₄,
        hA.component_id2 _ _ (hp.trans (hG.src1_src2 _)), ← Θ.target_cell, Θ.point_eq,
        ← Θ.target.src_arrow, hA.comp_id]⟩
  have hb₃ : G.vcomp η Θ.base = G.id2 Θ.source.cell := by
    rw [hη₃, Θ.source_cell]
  have hb₄ : G.vcomp Θ.base η = G.id2 Θ.target.cell := by
    rw [hη₄, Θ.target_cell]
  refine ⟨Θ', rfl, rfl, ?_, ?_⟩
  · rw [total_vcomp hG.toIsStrict hA Θ' Θ rfl]
    exact TotalCell.ext hb₃ rfl rfl
  · rw [total_vcomp hG.toIsStrict hA Θ Θ' rfl]
    exact TotalCell.ext hb₄ rfl rfl

/-- **The total category is a strict 2-groupoid** (support; ledger L.encoding; H8-13b, l. 19,
"Identities and inverses inherited"). -/
theorem total_isStrictTwoGroupoid (hG : G.IsStrictTwoGroupoid) (hA : A.IsStrict) :
    (total G A hG.toIsStrict hA).IsStrictTwoGroupoid :=
  { total_isStrict hG.toIsStrict hA with
    inv1 := fun f => total_inv1 hG hA f
    inv2 := fun Θ => total_inv2 hG hA Θ }

end TotalGroupoid


/-! ## 3. `B²(Z/m)`, the projection, the fibres, the factorisation and the liftings -/

section Residues

open CentralComparison

variable {m : Nat}

/-- **Addition of residues commutes** (support; ledger L.encoding). -/
theorem fin_add_comm (a b : Fin m) : a + b = b + a :=
  Fin.ext (by rw [Fin.val_add, Fin.val_add, Nat.add_comm])

/-- **Addition of residues is associative** (support; ledger L.encoding). -/
theorem fin_add_assoc (a b c : Fin m) : a + b + c = a + (b + c) :=
  Fin.ext (by simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])

/-- **A residue and its negative sum to `0`** (support; ledger L.encoding). -/
theorem fin_neg_add (a : Fin m) : (-a + a).val = 0 := by
  rw [Fin.val_add, Fin.neg_def]
  show ((m - a.val) % m + a.val) % m = 0
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

/-- **A residue and its negative sum to `0`, the other way** (support; ledger L.encoding). -/
theorem fin_add_neg (a : Fin m) : (a + -a).val = 0 := by
  rw [fin_add_comm]
  exact fin_neg_add a

/-- **The middle two of four residues exchange** (support; ledger L.encoding). -/
theorem fin_add_add_comm (a b c d : Fin m) : a + b + (c + d) = a + c + (b + d) := by
  rw [fin_add_assoc, fin_add_assoc, ← fin_add_assoc b, ← fin_add_assoc c, fin_add_comm b c]

end Residues

/-- **`B²(Z/m)` is a strict 2-groupoid** (support; ledger L.encoding): one object and one 1-cell,
and the 2-cells `Z/m` under addition, a commutative group, so that the interchange law holds. -/
theorem bTwo_isStrictTwoGroupoid (m : Nat) (hm : 0 < m) : (bTwo m hm).IsStrictTwoGroupoid where
  src1_id1 _ := rfl
  tgt1_id1 _ := rfl
  src1_comp1 _ _ _ := rfl
  tgt1_comp1 _ _ _ := rfl
  comp1_id1 _ := rfl
  id1_comp1 _ := rfl
  comp1_assoc _ _ _ _ _ := rfl
  src1_src2 _ := rfl
  tgt1_src2 _ := rfl
  src2_id2 _ := rfl
  tgt2_id2 _ := rfl
  src2_vcomp _ _ _ := rfl
  tgt2_vcomp _ _ _ := rfl
  vcomp_id2 θ := CentralComparison.add_of_val_zero θ ⟨0, hm⟩ rfl
  id2_vcomp θ := (fin_add_comm _ θ).trans (CentralComparison.add_of_val_zero θ ⟨0, hm⟩ rfl)
  vcomp_assoc ζ η θ _ _ := (fin_add_assoc ζ η θ).symm
  src2_hcomp _ _ _ := rfl
  tgt2_hcomp _ _ _ := rfl
  hcomp_id2 θ := CentralComparison.add_of_val_zero θ ⟨0, hm⟩ rfl
  id2_hcomp θ := (fin_add_comm _ θ).trans (CentralComparison.add_of_val_zero θ ⟨0, hm⟩ rfl)
  hcomp_assoc ζ η θ _ _ := (fin_add_assoc ζ η θ).symm
  hcomp_id2_id2 _ _ _ := CentralComparison.add_of_val_zero _ ⟨0, hm⟩ rfl
  interchange η' η θ' θ _ _ _ := fin_add_add_comm η' η θ' θ
  inv1 _ := ⟨(), rfl, rfl, rfl, rfl⟩
  inv2 θ := ⟨@Neg.neg (Fin m) _ θ, rfl, rfl, Fin.ext (fin_neg_add θ), Fin.ext (fin_add_neg θ)⟩

section Plain

variable {G : TwoCategoryData} {A : ActionData G}

/-- **The identity 1-cell of an object composed with itself** (support; ledger L.encoding). -/
theorem id1_comp1_id1 (hG : G.IsStrict) (x : G.Obj) : G.comp1 (G.id1 x) (G.id1 x) = G.id1 x := by
  have h := hG.comp1_id1 (G.id1 x)
  rw [hG.src1_id1] at h
  exact h

/-- **An arrow over an identity 1-cell is vertical** (support; ledger L.encoding): the fibre over
`x` is all of the arrows over `1_x`. -/
theorem eq_vertical (hG : G.IsStrict) (hA : A.IsStrict) (f : TotalArrow G A)
    (hf : G.IsIdentity1 f.cell) :
    f = TotalArrow.vertical hG hA f.arrow := by
  have hpt : f.point = A.src f.arrow := by
    rw [f.src_arrow, hf, ← f.over_point, hA.actPoint_id1]
  apply TotalArrow.ext
  · exact hpt
  · show f.cell = G.id1 (A.over (A.src f.arrow))
    rw [← hpt, f.over_point]
    exact hf
  · rfl

end Plain

section Fibres

variable {G : TwoCategoryData} {A : ActionData G} [DecidableEq A.Point] [DecidableEq G.Cell1]
  [DecidableEq A.Arrow] (hG : G.IsStrict) (hA : A.IsStrict)

/-- **The 1-cell of a total composite** (support; ledger L.encoding): the projection keeps
composites. -/
theorem total_comp1_cell (g f : TotalArrow G A) (h : g.point = A.tgt f.arrow) :
    ((total G A hG hA).comp1 g f).cell = G.comp1 g.cell f.cell := by
  rw [total_comp1 hG hA g f h]
  rfl

/-- **The base of a total vertical composite** (support; ledger L.encoding). -/
theorem total_vcomp_base (η θ : TotalCell G A) (h : η.source = θ.target) :
    ((total G A hG hA).vcomp η θ).base = G.vcomp η.base θ.base := by
  rw [total_vcomp hG hA η θ h]
  rfl

/-- **The base of a total horizontal composite** (support; ledger L.encoding). -/
theorem total_hcomp_base (φ θ : TotalCell G A) (h : φ.source.point = A.tgt θ.source.arrow) :
    ((total G A hG hA).hcomp φ θ).base = G.hcomp φ.base θ.base := by
  rw [total_hcomp hG hA φ θ h]
  rfl

/-- **Vertical arrows compose as their arrows do** (support; ledger L.encoding): the fibre is a
subcategory of vertical arrows. -/
theorem vertical_comp (k h : A.Arrow) (hkh : A.src k = A.tgt h) :
    (total G A hG hA).comp1 (TotalArrow.vertical hG hA k) (TotalArrow.vertical hG hA h) =
      TotalArrow.vertical hG hA (A.comp k h) := by
  rw [total_comp1 hG hA _ _ hkh]
  have hx : A.over (A.src k) = A.over (A.src h) := by
    rw [hkh]
    exact (hA.over_src_tgt h).symm
  apply TotalArrow.ext
  · show A.src h = A.src (A.comp k h)
    rw [hA.src_comp _ _ hkh]
  · show G.comp1 (G.id1 (A.over (A.src k))) (G.id1 (A.over (A.src h))) =
      G.id1 (A.over (A.src (A.comp k h)))
    rw [hA.src_comp _ _ hkh, hx]
    exact id1_comp1_id1 hG _
  · show A.comp k (A.actArrow (G.id1 (A.over (A.src k))) h) = A.comp k h
    rw [hx, hA.actArrow_id1]

/-- **The vertical arrow of an identity is the identity** (support; ledger L.encoding). -/
theorem vertical_id (a : A.Point) :
    TotalArrow.vertical hG hA (A.id a) = (total G A hG hA).id1 a := by
  apply TotalArrow.ext
  · exact hA.src_id a
  · show G.id1 (A.over (A.src (A.id a))) = G.id1 (A.over a)
    rw [hA.src_id]
  · rfl

/-- **Every total arrow is `V_h ∘ ℓ_u(a)`** (support; ledger L.encoding; H8-13c, l. 29). -/
theorem factor (f : TotalArrow G A) :
    (total G A hG hA).comp1 (TotalArrow.vertical hG hA f.arrow)
      (TotalArrow.lift hA f.cell f.point f.over_point) = f := by
  rw [total_comp1 hG hA _ _ (TotalArrow.factor_composable hG hA f)]
  apply TotalArrow.ext
  · rfl
  · show G.comp1 (G.id1 (A.over (A.src f.arrow))) f.cell = f.cell
    rw [f.over_src hA]
    exact hG.id1_comp1 _
  · show A.comp f.arrow (A.actArrow (G.id1 (A.over (A.src f.arrow)))
      (A.id (A.actPoint f.cell f.point))) = f.arrow
    rw [← f.src_arrow, hA.actArrow_id _ _ (hG.src1_id1 _).symm, hA.actPoint_id1, hA.comp_id]

/-- **The factorisation is unique** (support; ledger L.encoding): a vertical arrow after a lift
determines the arrow, the 1-cell and the point. -/
theorem factor_unique (f : TotalArrow G A) (h : A.Arrow) (u : G.Cell1) (a : A.Point)
    (ha : A.over a = G.src1 u) (hc : A.src h = A.tgt (TotalArrow.lift hA u a ha).arrow)
    (he : (total G A hG hA).comp1 (TotalArrow.vertical hG hA h) (TotalArrow.lift hA u a ha) = f) :
    h = f.arrow ∧ u = f.cell ∧ a = f.point := by
  rw [total_comp1 hG hA _ _ hc] at he
  subst he
  have hsrc : A.src h = A.actPoint u a := hc.trans (hA.tgt_id _)
  have hx : A.over (A.src h) = G.tgt1 u := by
    rw [hsrc]
    exact hA.over_actPoint _ _ ha
  refine ⟨?_, ?_, rfl⟩
  · show h = A.comp h (A.actArrow (G.id1 (A.over (A.src h))) (A.id (A.actPoint u a)))
    rw [hsrc, hA.actArrow_id _ _ (hG.src1_id1 _).symm, hA.actPoint_id1, ← hsrc, hA.comp_id]
  · show u = G.comp1 (G.id1 (A.over (A.src h))) u
    rw [hx]
    exact (hG.id1_comp1 u).symm

end Fibres

section Lifting

variable {G : TwoCategoryData} {A : ActionData G}

/-- **A 2-cell with a source lift has one target lift** (support; ledger L.encoding; H8-13b,
l. 19: "for every base 2-cell and source lift there is UNIQUE target lift and cell"): the target
arrow is `h ∘ (A_θ)_a⁻¹`, by the inverses of the fibres. -/
theorem lift_source (hG : G.IsStrict) (hA : A.IsStrict) (θ : G.Cell2) (f : TotalArrow G A)
    (hf : f.cell = G.src2 θ) :
    ∃ Θ : TotalCell G A, Θ.base = θ ∧ Θ.source = f ∧
      ∀ Θ' : TotalCell G A, Θ'.base = θ → Θ'.source = f → Θ' = Θ := by
  have ha : A.over f.point = G.src1 (G.src2 θ) := f.over_point.trans (congrArg G.src1 hf)
  obtain ⟨k, hk₁, hk₂, hk₃, hk₄⟩ := hA.inv (A.component θ f.point)
  have hfk : A.src f.arrow = A.tgt k := by
    rw [hk₂, hA.src_component _ _ ha, f.src_arrow, hf]
  let g : TotalArrow G A := ⟨f.point, G.tgt2 θ, A.comp f.arrow k,
    ha.trans (hG.src1_src2 θ), by
      rw [hA.src_comp _ _ hfk, hk₁, hA.tgt_component _ _ ha]⟩
  have hgα : A.src g.arrow = A.tgt (A.component θ f.point) := by
    show A.src (A.comp f.arrow k) = _
    rw [hA.src_comp _ _ hfk, hk₁]
  have hkα : A.src k = A.tgt (A.component θ f.point) := hk₁
  let Θ : TotalCell G A := ⟨θ, f, g, hf, rfl, rfl, by
    show f.arrow = A.comp (A.comp f.arrow k) (A.component θ f.point)
    rw [← hA.comp_assoc _ _ _ hfk hkα, hk₃, hA.src_component _ _ ha, ← hf, ← f.src_arrow,
      hA.comp_id]⟩
  refine ⟨Θ, rfl, rfl, fun Θ' hb hs => ?_⟩
  subst hb
  subst hs
  refine TotalCell.ext (x := Θ') (y := Θ) rfl rfl ?_
  have ht := Θ'.target_composable hA
  apply TotalArrow.ext
  · exact Θ'.point_eq.symm
  · exact Θ'.target_cell
  · show Θ'.target.arrow = A.comp Θ'.source.arrow k
    have hαk : A.src (A.component Θ'.base Θ'.source.point) = A.tgt k := hk₂.symm
    rw [Θ'.arrow_eq, ← hA.comp_assoc _ _ _ ht hαk, hk₄, ← ht, hA.comp_id]

/-- **A 2-cell with a target lift has one source lift** (support; ledger L.encoding): the source
arrow is `k ∘ (A_θ)_a`. -/
theorem lift_target (hG : G.IsStrict) (hA : A.IsStrict) (θ : G.Cell2) (g : TotalArrow G A)
    (hg : g.cell = G.tgt2 θ) :
    ∃ Θ : TotalCell G A, Θ.base = θ ∧ Θ.target = g ∧
      ∀ Θ' : TotalCell G A, Θ'.base = θ → Θ'.target = g → Θ' = Θ := by
  have ha : A.over g.point = G.src1 (G.src2 θ) :=
    g.over_point.trans ((congrArg G.src1 hg).trans (hG.src1_src2 θ).symm)
  have hgα : A.src g.arrow = A.tgt (A.component θ g.point) := by
    rw [g.src_arrow, hA.tgt_component _ _ ha, hg]
  let f : TotalArrow G A := ⟨g.point, G.src2 θ, A.comp g.arrow (A.component θ g.point), ha, by
    rw [hA.src_comp _ _ hgα, hA.src_component _ _ ha]⟩
  let Θ : TotalCell G A := ⟨θ, f, g, rfl, hg, rfl, rfl⟩
  refine ⟨Θ, rfl, rfl, fun Θ' hb ht => ?_⟩
  subst hb
  subst ht
  refine TotalCell.ext (x := Θ') (y := Θ) rfl ?_ rfl
  apply TotalArrow.ext
  · exact Θ'.point_eq
  · exact Θ'.source_cell
  · show Θ'.source.arrow = A.comp Θ'.target.arrow (A.component Θ'.base Θ'.target.point)
    rw [Θ'.arrow_eq, Θ'.point_eq]

end Lifting


/-! ## 4. The reconstruction (H8-13c) -/

section ResiduesMore

open CentralLaws CentralComparison

variable {m : Nat}

/-- **`0` is a left unit of the sum** (support; ledger L.encoding). -/
theorem fin_zero_add {z c : Fin m} (hz : z.val = 0) : z + c = c :=
  (fin_add_comm z c).trans (add_of_val_zero c z hz)

/-- **A sum solved for a summand** (support; ledger L.encoding). -/
theorem fin_eq_sub_of_add_eq {a b c : Fin m} (h : a + b = c) : a = c - b := by
  apply fin_eq_of_eqMod
  have h₁ := (val_add_eqMod a b).symm.trans (eqMod_of_fin_eq h)
  refine EqMod.trans ?_ (val_sub_eqMod c b).symm
  apply eqMod_of_dvd
  have e : (a.val : Int) - (c.val - b.val) = ((a.val : Int) + b.val) - c.val := by omega
  rw [e]
  exact dvd_of_eqMod h₁

/-- **The negative of a negative** (support; ledger L.encoding). -/
theorem fin_neg_neg (a : Fin m) : -(-a) = a := by
  apply fin_eq_of_eqMod
  refine (val_neg_eqMod (-a)).trans ?_
  have h := EqMod.neg (val_neg_eqMod a)
  rw [Int.neg_neg] at h
  exact h

end ResiduesMore

section Congruences

variable {G : TwoCategoryData} {A : ActionData G}

/-- **Lifts of equal 1-cells at equal points are equal** (support; ledger L.encoding). -/
theorem lift_congr (hA : A.IsStrict) {u u' : G.Cell1} {a a' : A.Point} (hu : u = u') (ha : a = a')
    (h : A.over a = G.src1 u) (h' : A.over a' = G.src1 u') :
    TotalArrow.lift hA u a h = TotalArrow.lift hA u' a' h' := by
  subst hu
  subst ha
  rfl

variable [DecidableEq A.Point] [DecidableEq G.Cell1] [DecidableEq A.Arrow] {hG : G.IsStrict}
  {hA : A.IsStrict} {m : Nat}

/-- **The compositor at equal arrows** (support; ledger L.encoding): its proof of composability
is irrelevant. -/
theorem PseudofunctorData.compositor_congr (β : PseudofunctorData (total G A hG hA) m)
    {g g' f f' : TotalArrow G A} (hg : g = g') (hf : f = f') (h : g.point = A.tgt f.arrow)
    (h' : g'.point = A.tgt f'.arrow) : β.compositor g f h = β.compositor g' f' h' := by
  subst hg
  subst hf
  rfl

end Congruences

section Reconstruction

open CentralComparison

variable {G : TwoCategoryData} {A : ActionData G} [DecidableEq A.Point] [DecidableEq G.Cell1]
  [DecidableEq A.Arrow] {hG : G.IsStrict} {hA : A.IsStrict} {m : Nat}

/-- **A vertical arrow after any arrow** (support; ledger L.encoding; H8-13c, l. 31): for a
normal-unit, factorisation-normal `β`, `C(V_k, s) = c(k, h)` for `s = (u, h)`, since
`s = V_h ∘ ℓ_u(a)` and the compositor vanishes on both canonical factorisations. -/
theorem compositor_vertical_after (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit)
    (hF : β.FactorisationNormal) (k : A.Arrow) (s : TotalArrow G A)
    (hk : A.src k = A.tgt s.arrow) :
    β.compositor (TotalArrow.vertical hG hA k) s hk = curryC β k s.arrow hk := by
  have hVL := TotalArrow.factor_composable hG hA s
  have hfac := factor hG hA s
  have hkV : (TotalArrow.vertical hG hA k).point =
      A.tgt (TotalArrow.vertical hG hA s.arrow).arrow :=
    hk
  have hcomp := vertical_comp hG hA k s.arrow hk
  let r : TotalArrow G A := ⟨s.point, s.cell, A.comp k s.arrow, s.over_point, by
    rw [hA.src_comp _ _ hk, s.src_arrow]⟩
  have h₁ : (TotalArrow.vertical hG hA k).point =
      A.tgt ((total G A hG hA).comp1 (TotalArrow.vertical hG hA s.arrow)
        (TotalArrow.lift hA s.cell s.point s.over_point)).arrow := by
    rw [hfac]
    exact hk
  have h₂ : ((total G A hG hA).comp1 (TotalArrow.vertical hG hA k)
      (TotalArrow.vertical hG hA s.arrow)).point =
        A.tgt (TotalArrow.lift hA s.cell s.point s.over_point).arrow := by
    rw [hcomp]
    show A.src (A.comp k s.arrow) = A.tgt (A.id (A.actPoint s.cell s.point))
    rw [hA.src_comp _ _ hk, hA.tgt_id, s.src_arrow]
  have e := hN.assoc (TotalArrow.vertical hG hA k) (TotalArrow.vertical hG hA s.arrow)
    (TotalArrow.lift hA s.cell s.point s.over_point) hkV hVL h₁ h₂
  have z₁ : (β.compositor (TotalArrow.vertical hG hA s.arrow)
      (TotalArrow.lift hA s.cell s.point s.over_point) hVL).val = 0 := hF s
  have z₂ : (β.compositor ((total G A hG hA).comp1 (TotalArrow.vertical hG hA k)
      (TotalArrow.vertical hG hA s.arrow)) (TotalArrow.lift hA s.cell s.point s.over_point)
      h₂).val = 0 := by
    rw [β.compositor_congr hcomp rfl h₂ (TotalArrow.factor_composable hG hA r)]
    exact hF r
  rw [fin_zero_add z₁, add_of_val_zero _ _ z₂, β.compositor_congr rfl hfac h₁ hk] at e
  exact e

/-- **The compositor after a vertical arrow** (support; ledger L.encoding; H8-13c, l. 39:
"conjugating vertical h by ℓ_w"): for a normal-unit, factorisation-normal `β`, an arrow
`p = (w, k)` and an arrow `x` of the fibre ending at its source,
`C(p, V_x) = b_w(x) + c(k, A_w x)`. -/
theorem compositor_vertical (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit)
    (hF : β.FactorisationNormal) (p : TotalArrow G A) (x : A.Arrow) (hp : p.point = A.tgt x)
    (hb : A.over (A.src x) = G.src1 p.cell)
    (hc : A.src p.arrow = A.tgt (A.actArrow p.cell x)) :
    β.compositor p (TotalArrow.vertical hG hA x) hp =
      curryB β p.cell x hb + curryC β p.arrow (A.actArrow p.cell x) hc := by
  have hVL := TotalArrow.factor_composable hG hA p
  have hfac := factor hG hA p
  have hLx : (TotalArrow.lift hA p.cell p.point p.over_point).point =
      A.tgt (TotalArrow.vertical hG hA x).arrow := hp
  let q : TotalArrow G A := ⟨A.src x, p.cell, A.actArrow p.cell x, hb, hA.src_actArrow _ _ hb⟩
  have hq : (total G A hG hA).comp1 (TotalArrow.lift hA p.cell p.point p.over_point)
      (TotalArrow.vertical hG hA x) = q := by
    rw [total_comp1 hG hA _ _ hLx]
    apply TotalArrow.ext
    · rfl
    · show G.comp1 p.cell (G.id1 (A.over (A.src x))) = p.cell
      rw [hb]
      exact hG.comp1_id1 _
    · show A.comp (A.id (A.actPoint p.cell p.point)) (A.actArrow p.cell x) = A.actArrow p.cell x
      rw [hp, ← hA.tgt_actArrow _ _ hb, hA.id_comp]
  have h₁ : (TotalArrow.vertical hG hA p.arrow).point =
      A.tgt ((total G A hG hA).comp1 (TotalArrow.lift hA p.cell p.point p.over_point)
        (TotalArrow.vertical hG hA x)).arrow := by
    rw [hq]
    exact hc
  have h₂ : ((total G A hG hA).comp1 (TotalArrow.vertical hG hA p.arrow)
      (TotalArrow.lift hA p.cell p.point p.over_point)).point =
        A.tgt (TotalArrow.vertical hG hA x).arrow := by
    rw [hfac]
    exact hp
  have e := hN.assoc (TotalArrow.vertical hG hA p.arrow)
    (TotalArrow.lift hA p.cell p.point p.over_point) (TotalArrow.vertical hG hA x) hVL hLx h₁ h₂
  have z : (β.compositor (TotalArrow.vertical hG hA p.arrow)
      (TotalArrow.lift hA p.cell p.point p.over_point) hVL).val = 0 := hF p
  have hb' : A.over (A.tgt x) = G.src1 p.cell := (hA.over_src_tgt x).symm.trans hb
  rw [fin_zero_add z, β.compositor_congr hfac rfl h₂ hp,
    β.compositor_congr rfl hq h₁ hc,
    compositor_vertical_after β hN hF p.arrow q hc,
    β.compositor_congr (lift_congr hA rfl hp p.over_point hb') rfl hLx rfl] at e
  exact e.symm

/-- **The compositor after a lift** (support; ledger L.encoding; H8-13c, l. 39: "replacing the
pair of lifts by the composite lift with label t"): for a normal-unit, factorisation-normal `β`,
an arrow `p = (w, k)` from `A_v c`, `C(p, ℓ_v(c)) = t_(w,v)(c)`. -/
theorem compositor_lift (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit)
    (hF : β.FactorisationNormal) (p : TotalArrow G A) (v : G.Cell1) (c : A.Point)
    (hc : A.over c = G.src1 v) (hp : p.point = A.tgt (TotalArrow.lift hA v c hc).arrow)
    (hpv : G.src1 p.cell = G.tgt1 v) :
    β.compositor p (TotalArrow.lift hA v c hc) hp = curryT β p.cell v c hpv hc := by
  have hpt : p.point = A.actPoint v c := hp.trans (hA.tgt_id _)
  have hVL := TotalArrow.factor_composable hG hA p
  have hfac := factor hG hA p
  have hLl : (TotalArrow.lift hA p.cell p.point p.over_point).point =
      A.tgt (TotalArrow.lift hA v c hc).arrow := hp
  have hcwv : A.over c = G.src1 (G.comp1 p.cell v) := hc.trans (hG.src1_comp1 _ _ hpv).symm
  let r : TotalArrow G A := ⟨c, G.comp1 p.cell v, p.arrow, hcwv, by
    rw [p.src_arrow, hpt, hA.actPoint_comp1 _ _ _ hpv hc]⟩
  have hl : (total G A hG hA).comp1 (TotalArrow.lift hA p.cell p.point p.over_point)
      (TotalArrow.lift hA v c hc) = TotalArrow.lift hA r.cell r.point r.over_point := by
    rw [total_comp1 hG hA _ _ hLl]
    apply TotalArrow.ext
    · rfl
    · rfl
    · show A.comp (A.id (A.actPoint p.cell p.point))
          (A.actArrow p.cell (A.id (A.actPoint v c))) =
        A.id (A.actPoint (G.comp1 p.cell v) c)
      have hpv' : A.over (A.actPoint v c) = G.src1 p.cell :=
        (hA.over_actPoint _ _ hc).trans hpv.symm
      have hii := hA.id_comp (A.id (A.actPoint p.cell (A.actPoint v c)))
      rw [hA.tgt_id] at hii
      rw [hA.actArrow_id _ _ hpv', hpt, hii, hA.actPoint_comp1 _ _ _ hpv hc]
  have h₁ : (TotalArrow.vertical hG hA p.arrow).point =
      A.tgt ((total G A hG hA).comp1 (TotalArrow.lift hA p.cell p.point p.over_point)
        (TotalArrow.lift hA v c hc)).arrow := by
    rw [hl]
    exact TotalArrow.factor_composable hG hA r
  have h₂ : ((total G A hG hA).comp1 (TotalArrow.vertical hG hA p.arrow)
      (TotalArrow.lift hA p.cell p.point p.over_point)).point =
        A.tgt (TotalArrow.lift hA v c hc).arrow := by
    rw [hfac]
    exact hp
  have e := hN.assoc (TotalArrow.vertical hG hA p.arrow)
    (TotalArrow.lift hA p.cell p.point p.over_point) (TotalArrow.lift hA v c hc) hVL hLl h₁ h₂
  have z₁ : (β.compositor (TotalArrow.vertical hG hA p.arrow)
      (TotalArrow.lift hA p.cell p.point p.over_point) hVL).val = 0 := hF p
  have z₂ : (β.compositor (TotalArrow.vertical hG hA p.arrow)
      ((total G A hG hA).comp1 (TotalArrow.lift hA p.cell p.point p.over_point)
        (TotalArrow.lift hA v c hc)) h₁).val = 0 := by
    rw [β.compositor_congr rfl hl h₁ (TotalArrow.factor_composable hG hA r)]
    exact hF r
  have hlift : TotalArrow.lift hA p.cell p.point p.over_point =
      TotalArrow.lift hA p.cell (A.actPoint v c) ((hA.over_actPoint v c hc).trans hpv.symm) :=
    lift_congr hA rfl hpt _ _
  rw [add_of_val_zero _ _ z₂, fin_zero_add z₁, β.compositor_congr hfac rfl h₂ hp,
    β.compositor_congr hlift rfl hLl (hA.tgt_id _).symm] at e
  exact e.symm

/-- **The compositor of a factorisation-normal pseudofunctor, reconstructed** (support; ledger
L.encoding; H8-13c, l. 36: "C_N((w,k),(u,h))=c_z(k,A(w)h)+b_w(h)+t_(w,u)(a)"). -/
theorem reconstruction_compositor (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit)
    (hF : β.FactorisationNormal) (g f : TotalArrow G A) (h : g.point = A.tgt f.arrow) :
    β.compositor g f h =
      curryC β g.arrow (A.actArrow g.cell f.arrow) (TotalArrow.arrows_composable hA h) +
        curryB β g.cell f.arrow (TotalArrow.over_src_of_composable hA h) +
        curryT β g.cell f.cell f.point (TotalArrow.cells_composable hA h) f.over_point := by
  have hVL := TotalArrow.factor_composable hG hA f
  have hfac := factor hG hA f
  have hgV : g.point = A.tgt (TotalArrow.vertical hG hA f.arrow).arrow := h
  have hob := TotalArrow.over_src_of_composable hA h
  have h₁ : g.point = A.tgt ((total G A hG hA).comp1 (TotalArrow.vertical hG hA f.arrow)
      (TotalArrow.lift hA f.cell f.point f.over_point)).arrow := by
    rw [hfac]
    exact h
  have h₂ : ((total G A hG hA).comp1 g (TotalArrow.vertical hG hA f.arrow)).point =
      A.tgt (TotalArrow.lift hA f.cell f.point f.over_point).arrow := by
    rw [total_src1_comp1 hG hA g _ hgV]
    exact hVL
  have hcell : ((total G A hG hA).comp1 g (TotalArrow.vertical hG hA f.arrow)).cell = g.cell := by
    rw [total_comp1_cell hG hA g _ hgV]
    show G.comp1 g.cell (G.id1 (A.over (A.src f.arrow))) = g.cell
    rw [hob]
    exact hG.comp1_id1 _
  have hpv : G.src1 ((total G A hG hA).comp1 g (TotalArrow.vertical hG hA f.arrow)).cell =
      G.tgt1 f.cell := by
    rw [hcell]
    exact TotalArrow.cells_composable hA h
  have e := hN.assoc g (TotalArrow.vertical hG hA f.arrow)
    (TotalArrow.lift hA f.cell f.point f.over_point) hgV hVL h₁ h₂
  have z : (β.compositor (TotalArrow.vertical hG hA f.arrow)
      (TotalArrow.lift hA f.cell f.point f.over_point) hVL).val = 0 := hF f
  have hT : curryT β ((total G A hG hA).comp1 g (TotalArrow.vertical hG hA f.arrow)).cell f.cell
      f.point hpv f.over_point =
        curryT β g.cell f.cell f.point (TotalArrow.cells_composable hA h) f.over_point :=
    β.compositor_congr (lift_congr hA hcell rfl _ _) rfl _ _
  rw [fin_zero_add z, β.compositor_congr rfl hfac h₁ h,
    compositor_vertical β hN hF g f.arrow hgV hob (TotalArrow.arrows_composable hA h),
    compositor_lift β hN hF _ f.cell f.point f.over_point h₂ hpv, hT] at e
  rw [e, fin_add_comm (curryB β _ _ _)]

/-- **The canonical 2-cell, whiskered by `V_k`, is the 2-cell** (support; ledger L.encoding;
H8-13c, l. 39: "postwhiskering the canonical comparison by V_k"): `θ : (u, k ∘ α_a) ⇒ (u′, k)` is
`1_(V_k) * θ̂_a`. -/
theorem whisker_canonical (hG' : G.IsStrict) (hA' : A.IsStrict) (Θ : TotalCell G A)
    (hc : (TotalCell.identity hG' hA' (TotalArrow.vertical hG' hA' Θ.target.arrow)).source.point =
      A.tgt (TotalCell.canonical hG' hA' Θ.base Θ.source.point Θ.over_point).source.arrow) :
    (total G A hG' hA').hcomp
      (TotalCell.identity hG' hA' (TotalArrow.vertical hG' hA' Θ.target.arrow))
      (TotalCell.canonical hG' hA' Θ.base Θ.source.point Θ.over_point) = Θ := by
  rw [total_hcomp hG' hA' _ _ hc]
  have hk : A.over (A.src Θ.target.arrow) = G.tgt1 (G.src2 Θ.base) := by
    rw [Θ.target.over_src hA', Θ.target_cell]
    exact (hG'.tgt1_src2 _).symm
  have hα : A.over (A.src (A.component Θ.base Θ.source.point)) =
      A.over (A.src Θ.target.arrow) := by
    rw [hA'.over_src_tgt, Θ.target_composable hA']
  apply TotalCell.ext
  · show G.hcomp (G.id2 (G.id1 (A.over (A.src Θ.target.arrow)))) Θ.base = Θ.base
    rw [hk]
    exact hG'.id2_hcomp _
  · apply TotalArrow.ext
    · rfl
    · show G.comp1 (G.id1 (A.over (A.src Θ.target.arrow))) (G.src2 Θ.base) = Θ.source.cell
      rw [hk, hG'.id1_comp1, Θ.source_cell]
    · show A.comp Θ.target.arrow (A.actArrow (G.id1 (A.over (A.src Θ.target.arrow)))
          (A.component Θ.base Θ.source.point)) = Θ.source.arrow
      rw [← hα, hA'.actArrow_id1, Θ.arrow_eq]
  · apply TotalArrow.ext
    · exact Θ.point_eq
    · show G.comp1 (G.id1 (A.over (A.src Θ.target.arrow))) (G.tgt2 Θ.base) = Θ.target.cell
      rw [hk, hG'.tgt1_src2, hG'.id1_comp1, Θ.target_cell]
    · show A.comp Θ.target.arrow (A.actArrow (G.id1 (A.over (A.src Θ.target.arrow)))
          (A.id (A.actPoint (G.tgt2 Θ.base) Θ.source.point))) = Θ.target.arrow
      have hs : A.src Θ.target.arrow = A.actPoint (G.tgt2 Θ.base) Θ.source.point := by
        rw [Θ.target.src_arrow, Θ.target_cell, Θ.point_eq]
      rw [hs, hA'.actArrow_id _ _ (hG'.src1_id1 _).symm, hA'.actPoint_id1, ← hs, hA'.comp_id]

/-- **The 2-action of a factorisation-normal pseudofunctor, reconstructed** (support; ledger
L.encoding; H8-13c, l. 38: "L_N(θtot)=-z_a-c_y(k,α_a)"): by the horizontal law at `1_(V_k)` and
`θ̂_a`, whose composite is the 2-cell (`whisker_canonical`). -/
theorem reconstruction_action (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit)
    (hF : β.FactorisationNormal) (Θ : TotalCell G A) :
    β.action Θ = -curryZ β Θ.base Θ.source.point Θ.over_point -
      curryC β Θ.target.arrow (A.component Θ.base Θ.source.point) (Θ.target_composable hA) := by
  have hc : (TotalCell.identity hG hA (TotalArrow.vertical hG hA Θ.target.arrow)).source.point =
      A.tgt (TotalCell.canonical hG hA Θ.base Θ.source.point Θ.over_point).source.arrow :=
    Θ.target_composable hA
  have ht : (TotalCell.identity hG hA (TotalArrow.vertical hG hA Θ.target.arrow)).target.point =
      A.tgt (TotalCell.canonical hG hA Θ.base Θ.source.point Θ.over_point).target.arrow := by
    show A.src Θ.target.arrow = A.tgt (A.id (A.actPoint (G.tgt2 Θ.base) Θ.source.point))
    rw [hA.tgt_id, Θ.target.src_arrow, Θ.target_cell, Θ.point_eq]
  have e : β.action ((total G A hG hA).hcomp
        (TotalCell.identity hG hA (TotalArrow.vertical hG hA Θ.target.arrow))
        (TotalCell.canonical hG hA Θ.base Θ.source.point Θ.over_point)) +
      β.compositor (TotalArrow.vertical hG hA Θ.target.arrow)
        (TotalCell.canonical hG hA Θ.base Θ.source.point Θ.over_point).source hc =
      β.compositor (TotalArrow.vertical hG hA Θ.target.arrow)
          (TotalArrow.lift hA (G.tgt2 Θ.base) Θ.source.point
            (Θ.over_point.trans (hG.src1_src2 Θ.base))) ht +
        β.action (TotalCell.identity hG hA (TotalArrow.vertical hG hA Θ.target.arrow)) +
        β.action (TotalCell.canonical hG hA Θ.base Θ.source.point Θ.over_point) :=
    hN.horizontal (TotalCell.identity hG hA (TotalArrow.vertical hG hA Θ.target.arrow))
      (TotalCell.canonical hG hA Θ.base Θ.source.point Θ.over_point) hc ht
  have z₁ : (β.compositor (TotalArrow.vertical hG hA Θ.target.arrow)
      (TotalArrow.lift hA (G.tgt2 Θ.base) Θ.source.point
        (Θ.over_point.trans (hG.src1_src2 Θ.base))) ht).val = 0 := by
    have hcg := β.compositor_congr (g := TotalArrow.vertical hG hA Θ.target.arrow)
      (g' := TotalArrow.vertical hG hA Θ.target.arrow) rfl
      (lift_congr hA Θ.target_cell Θ.point_eq.symm Θ.target.over_point
        (Θ.over_point.trans (hG.src1_src2 Θ.base)))
      (TotalArrow.factor_composable hG hA Θ.target) ht
    rw [← hcg]
    exact hF Θ.target
  have z₂ : (β.action (TotalCell.identity hG hA
      (TotalArrow.vertical hG hA Θ.target.arrow))).val = 0 :=
    hN.action_id2 _
  rw [whisker_canonical hG hA Θ hc,
    compositor_vertical_after β hN hF Θ.target.arrow
      (TotalCell.canonical hG hA Θ.base Θ.source.point Θ.over_point).source hc, fin_zero_add z₁,
    fin_zero_add z₂] at e
  rw [fin_eq_sub_of_add_eq e]
  show _ = -(-β.action (TotalCell.canonical hG hA Θ.base Θ.source.point Θ.over_point)) - _
  rw [fin_neg_neg]
  rfl

end Reconstruction

end CentralTwoCategories

namespace CentralComparison

open CentralLaws CentralTables CentralBundles CentralTwoCategories

/-! ## 5. The equivalence at the tables

The value lemmas read the decoded compositor and 2-action through #540's accessors; the seven
laws make a decoding normal-unit, and a normal-unit decoding satisfies them; the canonical values
give encoding after decoding; and the encoded accessors, with H8-13c's reconstruction, give
decoding after encoding. -/

section Values

variable (C : Checked) {m : Nat}

/-- **Differences respect congruences** (support; ledger L.encoding). -/
theorem eqMod_sub {x x' y y' : Int} (h : EqMod m x x') (h' : EqMod m y y') :
    EqMod m (x - y) (x' - y') := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact h.add h'.neg

/-- **A residue congruent to `0` is `0`** (support; ledger L.encoding). -/
theorem val_eq_zero_of_eqMod {x : Fin m} (h : EqMod m (x.val : Int) 0) : x.val = 0 := by
  have hx : ((x.val : Int)) % (m : Int) = x.val :=
    Int.emod_eq_of_lt (by omega) (by have := x.isLt; omega)
  have h' : ((x.val : Int)) % (m : Int) = (0 : Int) % (m : Int) := h
  rw [hx, Int.zero_emod] at h'
  omega

/-- **An identity arrow is an identity, at well-formed tables** (support; ledger L.encoding). -/
theorem isIdent_ident {p : Nat} (hp : p < C.tables.points) :
    C.tables.isIdent (C.tables.ident p) = true := by
  obtain ⟨-, -, -, -, -, -, -, i8, -⟩ := C.wellFormed.2
  rw [isIdent_iff_eq C (C.wellFormed.ident_lt hp), (i8 _ hp).1]

/-- **An identity 1-cell is an identity, at well-formed tables** (support; ledger L.encoding). -/
theorem isIdent1_ident1 {x : Nat} (hx : x < objects C.tables) :
    C.tables.isIdent1 (C.tables.ident1 x) = true := by
  obtain ⟨i1, -⟩ := C.wellFormed.2
  rw [isIdent1_iff_eq C (C.wellFormed.ident1_lt hx), (i1 _ hx).1]

/-- **An identity 2-cell is an identity, at well-formed tables** (support; ledger L.encoding). -/
theorem isIdent2_ident2 {u : Nat} (hu : u < C.tables.cells1) :
    C.tables.isIdent2 (C.tables.ident2 u) = true := by
  obtain ⟨-, -, -, i4, -⟩ := C.wellFormed.2
  rw [isIdent2_iff_eq C (C.wellFormed.ident2_lt hu), (i4 _ hu).1]

variable (hm : 0 < C.tables.modulus) (hG : (decodeBase C).IsStrictTwoGroupoid)
  (hA : (decodeAction C).IsStrict) (c : Code C.tables)

/-- **The decoded compositor, read through #540's accessors** (support; ledger L.encoding; H8-13c,
l. 36): `C((w,k),(u,h)) = c(k, A_w h) + b_w(h) + t_(w,u)(a)`, in `Z/m`. -/
theorem decode_compositor_eqMod (g f : TotalArrow (decodeBase C) (decodeAction C))
    (h : g.point = (decodeAction C).tgt f.arrow) :
    EqMod C.tables.modulus ((decode C hG hA hm c).compositor g f h).val
      (C.tables.c c.toRecord (Fin.val g.arrow)
          (C.tables.actArr (Fin.val g.cell) (Fin.val f.arrow)) +
        C.tables.b c.toRecord (Fin.val g.cell) (Fin.val f.arrow) +
        C.tables.t c.toRecord (Fin.val g.cell) (Fin.val f.cell) (Fin.val f.point)) :=
  (val_add_eqMod _ _).trans (EqMod.add ((val_add_eqMod _ _).trans
    (EqMod.add (ofInt_eqMod hm _) (ofInt_eqMod hm _))) (ofInt_eqMod hm _))

/-- **The decoded 2-action, read through #540's accessors** (support; ledger L.encoding; H8-13c,
l. 38): `L(θ) = −z_θ(a) − c(k, (A_θ)_a)`, in `Z/m`. -/
theorem decode_action_eqMod (Θ : TotalCell (decodeBase C) (decodeAction C)) :
    EqMod C.tables.modulus ((decode C hG hA hm c).action Θ).val
      (-C.tables.z c.toRecord (Fin.val Θ.base) (Fin.val Θ.source.point) -
        C.tables.c c.toRecord (Fin.val Θ.target.arrow)
          (C.tables.actCell (Fin.val Θ.base) (Fin.val Θ.source.point))) :=
  (val_sub_eqMod _ _).trans (eqMod_sub ((val_neg_eqMod _).trans (ofInt_eqMod hm _).neg)
    (ofInt_eqMod hm _))

/-- **The decoded compositor after a composite** (support; ledger L.encoding). -/
theorem decode_compositor_comp_eqMod (e g f : TotalArrow (decodeBase C) (decodeAction C))
    (hgf : g.point = (decodeAction C).tgt f.arrow)
    (h : e.point = (decodeAction C).tgt ((decodedTotal C hG hA).comp1 g f).arrow) :
    EqMod C.tables.modulus ((decode C hG hA hm c).compositor e
        ((decodedTotal C hG hA).comp1 g f) h).val
      (C.tables.c c.toRecord (Fin.val e.arrow) (C.tables.actArr (Fin.val e.cell)
          (C.tables.comp (Fin.val g.arrow) (C.tables.actArr (Fin.val g.cell) (Fin.val f.arrow)))) +
        C.tables.b c.toRecord (Fin.val e.cell)
          (C.tables.comp (Fin.val g.arrow) (C.tables.actArr (Fin.val g.cell) (Fin.val f.arrow))) +
        C.tables.t c.toRecord (Fin.val e.cell)
          (C.tables.comp1 (Fin.val g.cell) (Fin.val f.cell)) (Fin.val f.point)) := by
  have h' : e.point = (decodeAction C).tgt (TotalArrow.comp hG.toIsStrict hA g f hgf).arrow := by
    rw [← total_comp1 hG.toIsStrict hA g f hgf]
    exact h
  rw [(decode C hG hA hm c).compositor_congr rfl (total_comp1 hG.toIsStrict hA g f hgf) h h']
  exact decode_compositor_eqMod C hm hG hA c e _ h'

/-- **The decoded compositor before a composite** (support; ledger L.encoding). -/
theorem decode_comp_compositor_eqMod (e g f : TotalArrow (decodeBase C) (decodeAction C))
    (heg : e.point = (decodeAction C).tgt g.arrow)
    (h : ((decodedTotal C hG hA).comp1 e g).point = (decodeAction C).tgt f.arrow) :
    EqMod C.tables.modulus ((decode C hG hA hm c).compositor
        ((decodedTotal C hG hA).comp1 e g) f h).val
      (C.tables.c c.toRecord
          (C.tables.comp (Fin.val e.arrow) (C.tables.actArr (Fin.val e.cell) (Fin.val g.arrow)))
          (C.tables.actArr (C.tables.comp1 (Fin.val e.cell) (Fin.val g.cell)) (Fin.val f.arrow)) +
        C.tables.b c.toRecord (C.tables.comp1 (Fin.val e.cell) (Fin.val g.cell)) (Fin.val f.arrow) +
        C.tables.t c.toRecord (C.tables.comp1 (Fin.val e.cell) (Fin.val g.cell))
          (Fin.val f.cell) (Fin.val f.point)) := by
  have h' : (TotalArrow.comp hG.toIsStrict hA e g heg).point = (decodeAction C).tgt f.arrow := by
    rw [← total_comp1 hG.toIsStrict hA e g heg]
    exact h
  rw [(decode C hG hA hm c).compositor_congr (total_comp1 hG.toIsStrict hA e g heg) rfl h h']
  exact decode_compositor_eqMod C hm hG hA c _ f h'

/-- **The decoded 2-action at a vertical composite** (support; ledger L.encoding). -/
theorem decode_vcomp_eqMod (η θ : TotalCell (decodeBase C) (decodeAction C))
    (hc : η.source = θ.target) :
    EqMod C.tables.modulus ((decode C hG hA hm c).action ((decodedTotal C hG hA).vcomp η θ)).val
      (-C.tables.z c.toRecord (C.tables.vcomp (Fin.val η.base) (Fin.val θ.base))
          (Fin.val θ.source.point) -
        C.tables.c c.toRecord (Fin.val η.target.arrow)
          (C.tables.actCell (C.tables.vcomp (Fin.val η.base) (Fin.val θ.base))
            (Fin.val θ.source.point))) := by
  rw [show (decodedTotal C hG hA).vcomp η θ = TotalCell.vcomp hG.toIsStrict hA η θ hc from
    total_vcomp hG.toIsStrict hA η θ hc]
  exact decode_action_eqMod C hm hG hA c _

/-- **The decoded 2-action at a horizontal composite** (support; ledger L.encoding). -/
theorem decode_hcomp_eqMod (φ θ : TotalCell (decodeBase C) (decodeAction C))
    (hc : φ.source.point = (decodeAction C).tgt θ.source.arrow) :
    EqMod C.tables.modulus ((decode C hG hA hm c).action ((decodedTotal C hG hA).hcomp φ θ)).val
      (-C.tables.z c.toRecord (C.tables.hcomp (Fin.val φ.base) (Fin.val θ.base))
          (Fin.val θ.source.point) -
        C.tables.c c.toRecord
          (C.tables.comp (Fin.val φ.target.arrow)
            (C.tables.actArr (Fin.val φ.target.cell) (Fin.val θ.target.arrow)))
          (C.tables.actCell (C.tables.hcomp (Fin.val φ.base) (Fin.val θ.base))
            (Fin.val θ.source.point))) := by
  rw [show (decodedTotal C hG hA).hcomp φ θ = TotalCell.hcomp hG.toIsStrict hA φ θ hc from
    total_hcomp hG.toIsStrict hA φ θ hc]
  exact decode_action_eqMod C hm hG hA c _

end Values


section LawsToPseudofunctor

variable (C : Checked) (hm : 0 < C.tables.modulus) (hG : (decodeBase C).IsStrictTwoGroupoid)
  (hA : (decodeAction C).IsStrict) (c : Code C.tables)

/-- **The decoded compositor after an identity is `0`** (support; ledger L.encoding): every term
of the formula reads an identity, which the normalisation makes zero. -/
theorem decode_unit_left (f : TotalArrow (decodeBase C) (decodeAction C))
    (h : ((decodedTotal C hG hA).id1 (decodedTotal C hG hA |>.tgt1 f)).point =
      (decodeAction C).tgt f.arrow) :
    ((decode C hG hA hm c).compositor ((decodedTotal C hG hA).id1
      ((decodedTotal C hG hA).tgt1 f)) f h).val = 0 := by
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, hbz, -, htz⟩ := hval c.toRecord
  have hx : C.tables.tgt (Fin.val f.arrow) < C.tables.points :=
    Fin.isLt ((decodeAction C).tgt f.arrow)
  have hy : C.tables.over (C.tables.tgt (Fin.val f.arrow)) < objects C.tables :=
    Fin.isLt ((decodeAction C).over ((decodeAction C).tgt f.arrow))
  have v : EqMod C.tables.modulus ((decode C hG hA hm c).compositor ((decodedTotal C hG hA).id1
      ((decodedTotal C hG hA).tgt1 f)) f h).val
      (C.tables.c c.toRecord (C.tables.ident (C.tables.tgt (Fin.val f.arrow)))
          (C.tables.actArr (C.tables.ident1 (C.tables.over (C.tables.tgt (Fin.val f.arrow))))
            (Fin.val f.arrow)) +
        C.tables.b c.toRecord (C.tables.ident1 (C.tables.over (C.tables.tgt (Fin.val f.arrow))))
          (Fin.val f.arrow) +
        C.tables.t c.toRecord (C.tables.ident1 (C.tables.over (C.tables.tgt (Fin.val f.arrow))))
          (Fin.val f.cell) (Fin.val f.point)) :=
    decode_compositor_eqMod C hm hG hA c _ f h
  rw [hcz _ _ (Or.inl (isIdent_ident C hx)), hbz _ _ (Or.inl (isIdent1_ident1 C hy)),
    htz _ _ _ (Or.inl (isIdent1_ident1 C hy)), Int.add_zero, Int.add_zero] at v
  exact val_eq_zero_of_eqMod v

/-- **The decoded compositor before an identity is `0`** (support; ledger L.encoding): `A_u`
keeps identities (`ActionStrict`). -/
theorem decode_unit_right (hS : StrictLaws C.tables)
    (f : TotalArrow (decodeBase C) (decodeAction C))
    (h : f.point = (decodeAction C).tgt ((decodedTotal C hG hA).id1
      ((decodedTotal C hG hA).src1 f)).arrow) :
    ((decode C hG hA hm c).compositor f ((decodedTotal C hG hA).id1
      ((decodedTotal C hG hA).src1 f)) h).val = 0 := by
  obtain ⟨-, -, -, -, ⟨a1, -⟩, -⟩ := hS
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, hbz, -, htz⟩ := hval c.toRecord
  have hp : Fin.val f.point < C.tables.points := Fin.isLt f.point
  have hy : C.tables.over (Fin.val f.point) < objects C.tables :=
    Fin.isLt ((decodeAction C).over f.point)
  have hq : C.tables.actObj (Fin.val f.cell) (Fin.val f.point) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint f.cell f.point)
  have ho : C.tables.pointOver (Fin.val f.cell) (Fin.val f.point) = true :=
    pointOver_iff.mpr (congrArg Fin.val f.over_point)
  have v : EqMod C.tables.modulus ((decode C hG hA hm c).compositor f ((decodedTotal C hG hA).id1
      ((decodedTotal C hG hA).src1 f)) h).val
      (C.tables.c c.toRecord (Fin.val f.arrow)
          (C.tables.actArr (Fin.val f.cell) (C.tables.ident (Fin.val f.point))) +
        C.tables.b c.toRecord (Fin.val f.cell) (C.tables.ident (Fin.val f.point)) +
        C.tables.t c.toRecord (Fin.val f.cell) (C.tables.ident1 (C.tables.over (Fin.val f.point)))
          (Fin.val f.point)) :=
    decode_compositor_eqMod C hm hG hA c f _ h
  rw [a1 _ (Fin.isLt f.cell) _ hp ho, hcz _ _ (Or.inr (isIdent_ident C hq)),
    hbz _ _ (Or.inr (isIdent_ident C hp)), htz _ _ _ (Or.inr (isIdent1_ident1 C hy)),
    Int.add_zero, Int.add_zero] at v
  exact val_eq_zero_of_eqMod v

/-- **The decoded 2-action at an identity 2-cell is `0`** (support; ledger L.encoding): the
components of an identity are identities (`ComponentsStrict`). -/
theorem decode_action_id2 (hS : StrictLaws C.tables)
    (f : TotalArrow (decodeBase C) (decodeAction C)) :
    ((decode C hG hA hm c).action ((decodedTotal C hG hA).id2 f)).val = 0 := by
  obtain ⟨-, -, -, -, -, ⟨-, k2, -⟩⟩ := hS
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, -, hzz, -⟩ := hval c.toRecord
  have hu : Fin.val f.cell < C.tables.cells1 := Fin.isLt f.cell
  have hq : C.tables.actObj (Fin.val f.cell) (Fin.val f.point) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint f.cell f.point)
  have ho : C.tables.pointOver (Fin.val f.cell) (Fin.val f.point) = true :=
    pointOver_iff.mpr (congrArg Fin.val f.over_point)
  have v : EqMod C.tables.modulus ((decode C hG hA hm c).action ((decodedTotal C hG hA).id2 f)).val
      (-C.tables.z c.toRecord (C.tables.ident2 (Fin.val f.cell)) (Fin.val f.point) -
        C.tables.c c.toRecord (Fin.val f.arrow)
          (C.tables.actCell (C.tables.ident2 (Fin.val f.cell)) (Fin.val f.point))) :=
    decode_action_eqMod C hm hG hA c _
  rw [k2 _ hu _ (Fin.isLt f.point) ho, hzz _ _ (isIdent2_ident2 C hu),
    hcz _ _ (Or.inr (isIdent_ident C hq)), Int.neg_zero, Int.sub_zero] at v
  exact val_eq_zero_of_eqMod v

/-- **The decoded compositor is associative, from the cocycle, functor, compositor naturality
and associativity laws** (support; ledger L.encoding; H8-13c, l. 39). -/
theorem decode_assoc (hS : StrictLaws C.tables) (hL : C.tables.Laws c.toRecord)
    (e g f : TotalArrow (decodeBase C) (decodeAction C))
    (heg : e.point = (decodeAction C).tgt g.arrow) (hgf : g.point = (decodeAction C).tgt f.arrow)
    (h₁ : e.point = (decodeAction C).tgt ((decodedTotal C hG hA).comp1 g f).arrow)
    (h₂ : ((decodedTotal C hG hA).comp1 e g).point = (decodeAction C).tgt f.arrow) :
    (decode C hG hA hm c).compositor g f hgf +
        (decode C hG hA hm c).compositor e ((decodedTotal C hG hA).comp1 g f) h₁ =
      (decode C hG hA hm c).compositor e g heg +
        (decode C hG hA hm c).compositor ((decodedTotal C hG hA).comp1 e g) f h₂ := by
  obtain ⟨-, -, -, -, ⟨-, a2, -, -, -, a6⟩, -⟩ := hS
  obtain ⟨hco, hfu, -, -, hcp, has, -⟩ := hL
  have hcg := TotalArrow.cells_composable hA heg
  have hcf := TotalArrow.cells_composable hA hgf
  have hof := TotalArrow.over_src_of_composable hA hgf
  have hog := TotalArrow.over_src_of_composable hA heg
  have hag := TotalArrow.arrows_composable hA heg
  have haf := TotalArrow.arrows_composable hA hgf
  have hoX : (decodeAction C).over ((decodeAction C).src
      ((decodeAction C).actArrow g.cell f.arrow)) =
      (decodeBase C).src1 e.cell :=
    (TotalArrow.over_src_actArrow hA hgf).trans hcg.symm
  have hcX : (decodeAction C).src ((decodeAction C).actArrow e.cell g.arrow) =
      (decodeAction C).tgt ((decodeAction C).actArrow e.cell
        ((decodeAction C).actArrow g.cell f.arrow)) := by
    rw [hA.src_actArrow _ _ hog, hA.tgt_actArrow _ _ hoX, haf]
  have bX : C.tables.actArr (Fin.val g.cell) (Fin.val f.arrow) < C.tables.arrows :=
    Fin.isLt ((decodeAction C).actArrow g.cell f.arrow)
  have bvk : C.tables.actArr (Fin.val e.cell) (Fin.val g.arrow) < C.tables.arrows :=
    Fin.isLt ((decodeAction C).actArrow e.cell g.arrow)
  have bvX : C.tables.actArr (Fin.val e.cell) (C.tables.actArr (Fin.val g.cell) (Fin.val f.arrow)) <
      C.tables.arrows :=
    Fin.isLt ((decodeAction C).actArrow e.cell ((decodeAction C).actArrow g.cell f.arrow))
  have S1 := a2 _ (Fin.isLt e.cell) _ (Fin.isLt g.arrow) _ bX
    (arrowOver_iff.mpr (congrArg Fin.val hoX)) (composable_iff.mpr (congrArg Fin.val haf))
  have S2 := a6 _ (Fin.isLt e.cell) _ (Fin.isLt g.cell) _ (Fin.isLt f.arrow)
    (composable1_iff.mpr (congrArg Fin.val hcg)) (arrowOver_iff.mpr (congrArg Fin.val hof))
  have S3 : Fin.val g.point = C.tables.tgt (Fin.val f.arrow) := congrArg Fin.val hgf
  have S4 : C.tables.src (Fin.val f.arrow) = C.tables.actObj (Fin.val f.cell) (Fin.val f.point) :=
    congrArg Fin.val f.src_arrow
  have F := hfu _ _ _ (Fin.isLt e.cell) bX (Fin.isLt g.arrow)
    (arrowOver_iff.mpr (congrArg Fin.val hoX)) (composable_iff.mpr (congrArg Fin.val haf))
  have P := hcp _ _ _ (Fin.isLt e.cell) (Fin.isLt g.cell) (Fin.isLt f.arrow)
    (composable1_iff.mpr (congrArg Fin.val hcg)) (arrowOver_iff.mpr (congrArg Fin.val hof))
  have As := has _ _ _ _ (Fin.isLt e.cell) (Fin.isLt g.cell) (Fin.isLt f.cell) (Fin.isLt f.point)
    (composable1_iff.mpr (congrArg Fin.val hcg)) (composable1_iff.mpr (congrArg Fin.val hcf))
    (pointOver_iff.mpr (congrArg Fin.val f.over_point))
  have Co := hco _ _ _ bvX bvk (Fin.isLt e.arrow) (composable_iff.mpr (congrArg Fin.val hcX))
    (composable_iff.mpr (congrArg Fin.val hag))
  apply fin_eq_of_eqMod
  refine ((val_add_eqMod _ _).trans (EqMod.add (decode_compositor_eqMod C hm hG hA c g f hgf)
    (decode_compositor_comp_eqMod C hm hG hA c e g f hgf h₁))).trans
    (EqMod.trans ?_ ((val_add_eqMod _ _).trans (EqMod.add
      (decode_compositor_eqMod C hm hG hA c e g heg)
      (decode_comp_compositor_eqMod C hm hG hA c e g f heg h₂))).symm)
  rw [S1, S2, S3]
  rw [← S4] at As
  apply eqMod_of_dvd
  obtain ⟨q₁, hq₁⟩ := dvd_of_eqMod F
  obtain ⟨q₂, hq₂⟩ := dvd_of_eqMod P
  obtain ⟨q₃, hq₃⟩ := dvd_of_eqMod As
  obtain ⟨q₄, hq₄⟩ := dvd_of_eqMod Co
  refine ⟨-q₁ - q₂ + q₃ + q₄, ?_⟩
  simp only [Int.mul_add, Int.mul_sub, Int.mul_neg]
  omega

/-- **The decoded 2-action respects vertical composition, from the vertical and cocycle laws**
(support; ledger L.encoding; H8-13c, l. 39). -/
theorem decode_vertical (hS : StrictLaws C.tables) (hL : C.tables.Laws c.toRecord)
    (η θ : TotalCell (decodeBase C) (decodeAction C)) (hc : η.source = θ.target) :
    (decode C hG hA hm c).action ((decodedTotal C hG hA).vcomp η θ) =
      (decode C hG hA hm c).action η + (decode C hG hA hm c).action θ := by
  obtain ⟨-, -, -, -, -, ⟨-, -, k3, -⟩⟩ := hS
  obtain ⟨hco, -, -, hve, -, -, -⟩ := hL
  have hb : (decodeBase C).src2 η.base = (decodeBase C).tgt2 θ.base :=
    η.source_cell.symm.trans ((congrArg TotalArrow.cell hc).trans θ.target_cell)
  have hp : η.source.point = θ.source.point := (congrArg TotalArrow.point hc).trans θ.point_eq.symm
  have hθo := θ.over_point
  have hηo : (decodeAction C).over θ.source.point =
      (decodeBase C).src1 ((decodeBase C).src2 η.base) :=
    hp ▸ η.over_point
  have hβα : (decodeAction C).src ((decodeAction C).component η.base θ.source.point) =
      (decodeAction C).tgt ((decodeAction C).component θ.base θ.source.point) := by
    rw [hA.src_component _ _ hηo, hA.tgt_component _ _ hθo, hb]
  have hlβ : (decodeAction C).src η.target.arrow =
      (decodeAction C).tgt ((decodeAction C).component η.base θ.source.point) :=
    hp ▸ η.target_composable hA
  have Pη : Fin.val η.source.point = Fin.val θ.source.point := congrArg Fin.val hp
  have Kθ : Fin.val θ.target.arrow = C.tables.comp (Fin.val η.target.arrow)
      (C.tables.actCell (Fin.val η.base) (Fin.val η.source.point)) := by
    have e₁ : Fin.val η.source.arrow = Fin.val θ.target.arrow :=
      congrArg (fun x : TotalArrow (decodeBase C) (decodeAction C) => Fin.val x.arrow) hc
    rw [← e₁]
    exact congrArg Fin.val η.arrow_eq
  have Kv := k3 _ (Fin.isLt η.base) _ (Fin.isLt θ.base) _ (Fin.isLt θ.source.point)
    (composable2_iff.mpr (congrArg Fin.val hb)) (pointOver_iff.mpr (congrArg Fin.val hθo))
  have Ve := hve _ _ _ (Fin.isLt θ.base) (Fin.isLt η.base) (Fin.isLt θ.source.point)
    (composable2_iff.mpr (congrArg Fin.val hb)) (pointOver_iff.mpr (congrArg Fin.val hθo))
  have bα : C.tables.actCell (Fin.val θ.base) (Fin.val θ.source.point) < C.tables.arrows :=
    Fin.isLt ((decodeAction C).component θ.base θ.source.point)
  have bβ : C.tables.actCell (Fin.val η.base) (Fin.val θ.source.point) < C.tables.arrows :=
    Fin.isLt ((decodeAction C).component η.base θ.source.point)
  have Co := hco _ _ _ bα bβ (Fin.isLt η.target.arrow)
    (composable_iff.mpr (congrArg Fin.val hβα)) (composable_iff.mpr (congrArg Fin.val hlβ))
  apply fin_eq_of_eqMod
  refine (decode_vcomp_eqMod C hm hG hA c η θ hc).trans (EqMod.trans ?_ ((val_add_eqMod _ _).trans
    (EqMod.add (decode_action_eqMod C hm hG hA c η) (decode_action_eqMod C hm hG hA c θ))).symm)
  rw [Kθ, Pη, Kv]
  apply eqMod_of_dvd
  obtain ⟨q₁, hq₁⟩ := dvd_of_eqMod Ve
  obtain ⟨q₂, hq₂⟩ := dvd_of_eqMod Co
  refine ⟨-q₁ - q₂, ?_⟩
  simp only [Int.mul_sub, Int.mul_neg]
  omega

/-- **The decoded compositor is horizontally natural, from the horizontal, naturality, functor and
cocycle laws** (support; ledger L.encoding; H8-13c, l. 39): with `w`, `w′`, `u′` the 1-cells of
`φ` and `θ`, `k` and `m` the target arrows, `α` and `β` the components, `X = A_w α`,
`Y = β_(A_u′ a)`, `K = A_w′ k`, `K₀ = A_w k` and `B = β_b`, the difference of the two sides is the
horizontal law, less the naturality and functor laws, and four cocycle laws, at
`(X, Y, m K)`, `(Y, K, m)`, `(X, K₀, m B)` and `(K₀, B, m)`, read with `K Y = B K₀`. -/
theorem decode_horizontal (hS : StrictLaws C.tables) (hL : C.tables.Laws c.toRecord)
    (φ θ : TotalCell (decodeBase C) (decodeAction C))
    (hs : φ.source.point = (decodeAction C).tgt θ.source.arrow)
    (ht : φ.target.point = (decodeAction C).tgt θ.target.arrow) :
    (decode C hG hA hm c).action ((decodedTotal C hG hA).hcomp φ θ) +
        (decode C hG hA hm c).compositor φ.source θ.source hs =
      (decode C hG hA hm c).compositor φ.target θ.target ht +
        (decode C hG hA hm c).action φ + (decode C hG hA hm c).action θ := by
  obtain ⟨-, -, -, ⟨f1, -, -⟩, ⟨-, a2, -, -, -, -⟩, ⟨k1, -, -, k4⟩⟩ := hS
  obtain ⟨hco, hfu, hna, -, -, -, hho⟩ := hL
  -- the incidences, at the decoded cells
  have hθo := θ.over_point
  have hφo := φ.over_point
  have hcell : (decodeBase C).src1 ((decodeBase C).src2 φ.base) =
      (decodeBase C).tgt1 ((decodeBase C).src2 θ.base) := by
    rw [← φ.source_cell, ← θ.source_cell]
    exact TotalArrow.cells_composable hA hs
  have hb : φ.source.point = (decodeAction C).tgt θ.target.arrow := hs.trans (θ.tgt_eq hA)
  have hsrck : (decodeAction C).src θ.target.arrow =
      (decodeAction C).actPoint ((decodeBase C).tgt2 θ.base) θ.source.point := by
    rw [θ.target.src_arrow, θ.target_cell, θ.point_eq]
  have hk : (decodeAction C).over ((decodeAction C).src θ.target.arrow) =
      (decodeBase C).src1 ((decodeBase C).src2 φ.base) := by
    rw [← φ.source_cell]
    exact TotalArrow.over_src_of_composable hA hb
  have hk' : (decodeAction C).over ((decodeAction C).src θ.target.arrow) =
      (decodeBase C).src1 ((decodeBase C).tgt2 φ.base) := hk.trans (hG.src1_src2 _)
  have hα : (decodeAction C).over ((decodeAction C).src
      ((decodeAction C).component θ.base θ.source.point)) =
        (decodeBase C).src1 ((decodeBase C).src2 φ.base) := by
    rw [hA.src_component _ _ hθo, hA.over_actPoint _ _ hθo]
    exact hcell.symm
  have hkα : (decodeAction C).src θ.target.arrow =
      (decodeAction C).tgt ((decodeAction C).component θ.base θ.source.point) :=
    θ.target_composable hA
  have hβs : (decodeAction C).over ((decodeAction C).actPoint ((decodeBase C).tgt2 θ.base)
      θ.source.point) = (decodeBase C).src1 ((decodeBase C).src2 φ.base) := hsrck ▸ hk
  -- the composabilities of the four cocycles
  have cQZ : (decodeAction C).src ((decodeAction C).component φ.base
      ((decodeAction C).actPoint ((decodeBase C).tgt2 θ.base) θ.source.point)) =
        (decodeAction C).tgt ((decodeAction C).actArrow ((decodeBase C).src2 φ.base)
          ((decodeAction C).component θ.base θ.source.point)) := by
    rw [hA.src_component _ _ hβs, hA.tgt_actArrow _ _ hα, hA.tgt_component _ _ hθo]
  have cPQ : (decodeAction C).src ((decodeAction C).actArrow ((decodeBase C).tgt2 φ.base)
      θ.target.arrow) = (decodeAction C).tgt ((decodeAction C).component φ.base
        ((decodeAction C).actPoint ((decodeBase C).tgt2 θ.base) θ.source.point)) := by
    rw [hA.src_actArrow _ _ hk', hA.tgt_component _ _ hβs, hsrck]
  have cmP : (decodeAction C).src φ.target.arrow = (decodeAction C).tgt
      ((decodeAction C).actArrow ((decodeBase C).tgt2 φ.base) θ.target.arrow) := by
    rw [φ.target.src_arrow, hA.tgt_actArrow _ _ hk', ← hb, φ.target_cell, φ.point_eq]
  have cYZ : (decodeAction C).src ((decodeAction C).actArrow ((decodeBase C).src2 φ.base)
      θ.target.arrow) = (decodeAction C).tgt ((decodeAction C).actArrow
        ((decodeBase C).src2 φ.base) ((decodeAction C).component θ.base θ.source.point)) := by
    rw [hA.src_actArrow _ _ hk, hA.tgt_actArrow _ _ hα, hkα]
  have cXY : (decodeAction C).src ((decodeAction C).component φ.base φ.source.point) =
      (decodeAction C).tgt ((decodeAction C).actArrow ((decodeBase C).src2 φ.base)
        θ.target.arrow) := by
    rw [hA.src_component _ _ hφo, hA.tgt_actArrow _ _ hk, ← hb]
  have cmX : (decodeAction C).src φ.target.arrow =
      (decodeAction C).tgt ((decodeAction C).component φ.base φ.source.point) :=
    φ.target_composable hA
  have cMKY : (decodeAction C).src ((decodeAction C).comp φ.target.arrow
      ((decodeAction C).actArrow ((decodeBase C).tgt2 φ.base) θ.target.arrow)) =
        (decodeAction C).tgt ((decodeAction C).component φ.base
          ((decodeAction C).actPoint ((decodeBase C).tgt2 θ.base) θ.source.point)) := by
    rw [hA.src_comp _ _ cmP]
    exact cPQ
  have cMBK : (decodeAction C).src ((decodeAction C).comp φ.target.arrow
      ((decodeAction C).component φ.base φ.source.point)) =
        (decodeAction C).tgt ((decodeAction C).actArrow ((decodeBase C).src2 φ.base)
          θ.target.arrow) := by
    rw [hA.src_comp _ _ cmX]
    exact cXY
  -- the arrows, bounded
  have bα : C.tables.actCell (Fin.val θ.base) (Fin.val θ.source.point) < C.tables.arrows :=
    Fin.isLt ((decodeAction C).component θ.base θ.source.point)
  have bX : C.tables.actArr (C.tables.src2 (Fin.val φ.base))
      (C.tables.actCell (Fin.val θ.base) (Fin.val θ.source.point)) < C.tables.arrows :=
    Fin.isLt ((decodeAction C).actArrow ((decodeBase C).src2 φ.base)
      ((decodeAction C).component θ.base θ.source.point))
  have bY : C.tables.actCell (Fin.val φ.base) (C.tables.actObj (C.tables.tgt2 (Fin.val θ.base))
      (Fin.val θ.source.point)) < C.tables.arrows :=
    Fin.isLt ((decodeAction C).component φ.base
      ((decodeAction C).actPoint ((decodeBase C).tgt2 θ.base) θ.source.point))
  have bK : C.tables.actArr (C.tables.tgt2 (Fin.val φ.base)) (Fin.val θ.target.arrow) <
      C.tables.arrows :=
    Fin.isLt ((decodeAction C).actArrow ((decodeBase C).tgt2 φ.base) θ.target.arrow)
  have bK₀ : C.tables.actArr (C.tables.src2 (Fin.val φ.base)) (Fin.val θ.target.arrow) <
      C.tables.arrows :=
    Fin.isLt ((decodeAction C).actArrow ((decodeBase C).src2 φ.base) θ.target.arrow)
  have bB : C.tables.actCell (Fin.val φ.base) (Fin.val φ.source.point) < C.tables.arrows :=
    Fin.isLt ((decodeAction C).component φ.base φ.source.point)
  have bMK : C.tables.comp (Fin.val φ.target.arrow)
      (C.tables.actArr (C.tables.tgt2 (Fin.val φ.base)) (Fin.val θ.target.arrow)) <
        C.tables.arrows :=
    Fin.isLt ((decodeAction C).comp φ.target.arrow
      ((decodeAction C).actArrow ((decodeBase C).tgt2 φ.base) θ.target.arrow))
  have bMB : C.tables.comp (Fin.val φ.target.arrow) (C.tables.actCell (Fin.val φ.base)
      (Fin.val φ.source.point)) < C.tables.arrows :=
    Fin.isLt ((decodeAction C).comp φ.target.arrow
      ((decodeAction C).component φ.base φ.source.point))
  have bW : C.tables.src2 (Fin.val φ.base) < C.tables.cells1 :=
    Fin.isLt ((decodeBase C).src2 φ.base)
  -- the equations at the table
  have R1 : Fin.val φ.source.cell = C.tables.src2 (Fin.val φ.base) := congrArg Fin.val φ.source_cell
  have R2 : Fin.val φ.target.cell = C.tables.tgt2 (Fin.val φ.base) := congrArg Fin.val φ.target_cell
  have R3 : Fin.val θ.source.cell = C.tables.src2 (Fin.val θ.base) := congrArg Fin.val θ.source_cell
  have R4 : Fin.val θ.target.cell = C.tables.tgt2 (Fin.val θ.base) := congrArg Fin.val θ.target_cell
  have R5 : Fin.val θ.target.point = Fin.val θ.source.point := congrArg Fin.val θ.point_eq.symm
  have R6 : Fin.val φ.source.arrow = C.tables.comp (Fin.val φ.target.arrow)
      (C.tables.actCell (Fin.val φ.base) (Fin.val φ.source.point)) := congrArg Fin.val φ.arrow_eq
  have R7 : Fin.val θ.source.arrow = C.tables.comp (Fin.val θ.target.arrow)
      (C.tables.actCell (Fin.val θ.base) (Fin.val θ.source.point)) := congrArg Fin.val θ.arrow_eq
  have R8 := a2 _ bW _ (Fin.isLt θ.target.arrow) _ bα
    (arrowOver_iff.mpr (congrArg Fin.val hα)) (composable_iff.mpr (congrArg Fin.val hkα))
  have R9 := k4 _ (Fin.isLt φ.base) _ (Fin.isLt θ.base) _ (Fin.isLt θ.source.point)
    (composable1_iff.mpr (congrArg Fin.val hcell)) (pointOver_iff.mpr (congrArg Fin.val hθo))
  have Rb : C.tables.tgt (Fin.val θ.target.arrow) = Fin.val φ.source.point :=
    (congrArg Fin.val hb).symm
  have Rs : C.tables.src (Fin.val θ.target.arrow) =
      C.tables.actObj (C.tables.tgt2 (Fin.val θ.base)) (Fin.val θ.source.point) :=
    congrArg Fin.val hsrck
  have nat := k1 _ (Fin.isLt φ.base) _ (Fin.isLt θ.target.arrow)
    (arrowOver_iff.mpr (congrArg Fin.val hk))
  rw [Rb, Rs] at nat
  have E1 := f1 _ (Fin.isLt φ.target.arrow) _ bK _ bY (composable_iff.mpr (congrArg Fin.val cmP))
    (composable_iff.mpr (congrArg Fin.val cPQ))
  have E2 := f1 _ (Fin.isLt φ.target.arrow) _ bB _ bK₀ (composable_iff.mpr (congrArg Fin.val cmX))
    (composable_iff.mpr (congrArg Fin.val cXY))
  have R13 := nat.symm
  have R12 := E1.symm.trans ((congrArg (C.tables.comp (Fin.val φ.target.arrow)) R13).trans E2)
  -- the seven law instances
  have H := hho _ _ _ (Fin.isLt φ.base) (Fin.isLt θ.base) (Fin.isLt θ.source.point)
    (composable1_iff.mpr (congrArg Fin.val hcell)) (pointOver_iff.mpr (congrArg Fin.val hθo))
  have N := hna _ _ (Fin.isLt φ.base) (Fin.isLt θ.target.arrow)
    (arrowOver_iff.mpr (congrArg Fin.val hk))
  rw [Rb, Rs] at N
  have F := hfu _ _ _ bW bα (Fin.isLt θ.target.arrow)
    (arrowOver_iff.mpr (congrArg Fin.val hα)) (composable_iff.mpr (congrArg Fin.val hkα))
  have C1 := hco _ _ _ bX bY bMK (composable_iff.mpr (congrArg Fin.val cQZ))
    (composable_iff.mpr (congrArg Fin.val cMKY))
  have C2 := hco _ _ _ bY bK (Fin.isLt φ.target.arrow) (composable_iff.mpr (congrArg Fin.val cPQ))
    (composable_iff.mpr (congrArg Fin.val cmP))
  have C3 := hco _ _ _ bX bK₀ bMB (composable_iff.mpr (congrArg Fin.val cYZ))
    (composable_iff.mpr (congrArg Fin.val cMBK))
  have C4 := hco _ _ _ bK₀ bB (Fin.isLt φ.target.arrow) (composable_iff.mpr (congrArg Fin.val cXY))
    (composable_iff.mpr (congrArg Fin.val cmX))
  rw [R12] at C1
  rw [R13] at C2
  apply fin_eq_of_eqMod
  refine ((val_add_eqMod _ _).trans (EqMod.add (decode_hcomp_eqMod C hm hG hA c φ θ hs)
    (decode_compositor_eqMod C hm hG hA c φ.source θ.source hs))).trans
    (EqMod.trans ?_ ((val_add_eqMod _ _).trans (EqMod.add ((val_add_eqMod _ _).trans (EqMod.add
      (decode_compositor_eqMod C hm hG hA c φ.target θ.target ht)
      (decode_action_eqMod C hm hG hA c φ))) (decode_action_eqMod C hm hG hA c θ))).symm)
  rw [R7, R6, R1, R2, R3, R4, R5, R8, R9]
  apply eqMod_of_dvd
  obtain ⟨q₁, hq₁⟩ := dvd_of_eqMod H
  obtain ⟨q₂, hq₂⟩ := dvd_of_eqMod N
  obtain ⟨q₃, hq₃⟩ := dvd_of_eqMod F
  obtain ⟨q₄, hq₄⟩ := dvd_of_eqMod C1
  obtain ⟨q₅, hq₅⟩ := dvd_of_eqMod C2
  obtain ⟨q₆, hq₆⟩ := dvd_of_eqMod C3
  obtain ⟨q₇, hq₇⟩ := dvd_of_eqMod C4
  refine ⟨q₁ - q₂ - q₃ + q₆ - q₄ + q₅ - q₇, ?_⟩
  simp only [Int.mul_add, Int.mul_sub]
  omega

/-- **The decoded data satisfies `StrictLaws`' consequences** (support; ledger L.encoding): the
decoded laws give `StrictLaws`, by `strict_of_decodeBase` and `strict_of_decodeAction`. -/
theorem strictLaws_of_decoded (hG : (decodeBase C).IsStrictTwoGroupoid)
    (hA : (decodeAction C).IsStrict) : StrictLaws C.tables :=
  have h₁ := strict_of_decodeBase C hG
  have h₂ := strict_of_decodeAction C hA
  ⟨h₁.1, h₁.2.1, h₁.2.2, h₂.1, h₂.2.1, h₂.2.2⟩

/-- **The seven laws make the decoding a normal-unit pseudofunctor** (support; ledger L.encoding;
H8-13c, l. 39: "These match e n⁺ exactly"). -/
theorem normalUnit_of_laws (hL : C.tables.Laws c.toRecord) :
    (decode C hG hA hm c).NormalUnit :=
  have hS := strictLaws_of_decoded C hG hA
  { unit_left := fun f h => decode_unit_left C hm hG hA c f h
    unit_right := fun f h => decode_unit_right C hm hG hA c hS f h
    action_id2 := fun f => decode_action_id2 C hm hG hA c hS f
    assoc := fun e g f heg hgf h₁ h₂ => decode_assoc C hm hG hA c hS hL e g f heg hgf h₁ h₂
    vertical := fun η θ hc => decode_vertical C hm hG hA c hS hL η θ hc
    horizontal := fun φ θ hs ht => decode_horizontal C hm hG hA c hS hL φ θ hs ht }

end LawsToPseudofunctor


section CanonicalValues

variable (C : Checked) (hm : 0 < C.tables.modulus) (hG : (decodeBase C).IsStrictTwoGroupoid)
  (hA : (decodeAction C).IsStrict) (c : Code C.tables)

/-- **Two numbers below `m`, congruent, are equal** (support; ledger L.encoding). -/
theorem nat_eq_of_eqMod {m x y : Nat} (hx : x < m) (hy : y < m) (h : EqMod m (x : Int) (y : Int)) :
    x = y :=
  congrArg Fin.val (fin_eq_of_eqMod (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) h)

/-- **The decoded compositor at two vertical arrows is `c(k, h)`** (support; ledger L.encoding;
H8-13c, l. 31: "c_x restriction of C_N"): `C(V_k, V_h) = c(k, h)`, in `Z/m`. -/
theorem decode_vertical_vertical (k h : (decodeAction C).Arrow)
    (hkh : (decodeAction C).src k = (decodeAction C).tgt h) :
    EqMod C.tables.modulus ((decode C hG hA hm c).compositor
      (TotalArrow.vertical hG.toIsStrict hA k) (TotalArrow.vertical hG.toIsStrict hA h) hkh).val
      (C.tables.c c.toRecord (Fin.val k) (Fin.val h)) := by
  obtain ⟨-, -, -, -, ⟨-, -, -, a4, -, -⟩, -⟩ := strictLaws_of_decoded C hG hA
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, -, hbz, -, htz⟩ := hval c.toRecord
  have hx : C.tables.over (C.tables.src (Fin.val h)) < objects C.tables :=
    Fin.isLt ((decodeAction C).over ((decodeAction C).src h))
  have ek : C.tables.over (C.tables.src (Fin.val k)) = C.tables.over (C.tables.src (Fin.val h)) :=
    (congrArg Fin.val (congrArg (decodeAction C).over hkh)).trans
      (congrArg Fin.val (hA.over_src_tgt h)).symm
  have v : EqMod C.tables.modulus ((decode C hG hA hm c).compositor
      (TotalArrow.vertical hG.toIsStrict hA k) (TotalArrow.vertical hG.toIsStrict hA h) hkh).val
      (C.tables.c c.toRecord (Fin.val k)
          (C.tables.actArr (C.tables.ident1 (C.tables.over (C.tables.src (Fin.val k))))
            (Fin.val h)) +
        C.tables.b c.toRecord (C.tables.ident1 (C.tables.over (C.tables.src (Fin.val k))))
          (Fin.val h) +
        C.tables.t c.toRecord (C.tables.ident1 (C.tables.over (C.tables.src (Fin.val k))))
          (C.tables.ident1 (C.tables.over (C.tables.src (Fin.val h))))
          (C.tables.src (Fin.val h))) :=
    decode_compositor_eqMod C hm hG hA c _ _ hkh
  rw [ek, a4 _ (Fin.isLt h), hbz _ _ (Or.inl (isIdent1_ident1 C hx)),
    htz _ _ _ (Or.inl (isIdent1_ident1 C hx)), Int.add_zero, Int.add_zero] at v
  exact v

/-- **The decoded compositor at a lift after a vertical arrow is `b_u(h)`** (support; ledger
L.encoding; H8-13c, l. 31: "b_u(h)=C_N(L_u(b),V_h)"), in `Z/m`. -/
theorem decode_lift_vertical (u : (decodeBase C).Cell1) (h : (decodeAction C).Arrow)
    (hh : (decodeAction C).over ((decodeAction C).src h) = (decodeBase C).src1 u) :
    EqMod C.tables.modulus ((decode C hG hA hm c).compositor
      (TotalArrow.lift hA u ((decodeAction C).tgt h) ((hA.over_src_tgt h).symm.trans hh))
      (TotalArrow.vertical hG.toIsStrict hA h) rfl).val
      (C.tables.b c.toRecord (Fin.val u) (Fin.val h)) := by
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, -, -, htz⟩ := hval c.toRecord
  have hx : C.tables.over (C.tables.src (Fin.val h)) < objects C.tables :=
    Fin.isLt ((decodeAction C).over ((decodeAction C).src h))
  have hq : C.tables.actObj (Fin.val u) (C.tables.tgt (Fin.val h)) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint u ((decodeAction C).tgt h))
  have v : EqMod C.tables.modulus ((decode C hG hA hm c).compositor
      (TotalArrow.lift hA u ((decodeAction C).tgt h) ((hA.over_src_tgt h).symm.trans hh))
      (TotalArrow.vertical hG.toIsStrict hA h) rfl).val
      (C.tables.c c.toRecord (C.tables.ident (C.tables.actObj (Fin.val u)
            (C.tables.tgt (Fin.val h))))
          (C.tables.actArr (Fin.val u) (Fin.val h)) +
        C.tables.b c.toRecord (Fin.val u) (Fin.val h) +
        C.tables.t c.toRecord (Fin.val u) (C.tables.ident1 (C.tables.over
          (C.tables.src (Fin.val h)))) (C.tables.src (Fin.val h))) :=
    decode_compositor_eqMod C hm hG hA c _ _ rfl
  rw [hcz _ _ (Or.inl (isIdent_ident C hq)), htz _ _ _ (Or.inr (isIdent1_ident1 C hx)),
    Int.zero_add, Int.add_zero] at v
  exact v

/-- **The decoded compositor at two lifts is `t_(w,u)(a)`** (support; ledger L.encoding; H8-13c,
l. 33: "t=C_N(L_w,L_u)"), in `Z/m`. -/
theorem decode_lift_lift (w u : (decodeBase C).Cell1) (a : (decodeAction C).Point)
    (hwu : (decodeBase C).src1 w = (decodeBase C).tgt1 u)
    (ha : (decodeAction C).over a = (decodeBase C).src1 u) :
    EqMod C.tables.modulus ((decode C hG hA hm c).compositor
      (TotalArrow.lift hA w ((decodeAction C).actPoint u a)
        ((hA.over_actPoint u a ha).trans hwu.symm))
      (TotalArrow.lift hA u a ha) (hA.tgt_id _).symm).val
      (C.tables.t c.toRecord (Fin.val w) (Fin.val u) (Fin.val a)) := by
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, hbz, -, -⟩ := hval c.toRecord
  have hq : C.tables.actObj (Fin.val u) (Fin.val a) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint u a)
  have hq' : C.tables.actObj (Fin.val w) (C.tables.actObj (Fin.val u) (Fin.val a)) <
      C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint w ((decodeAction C).actPoint u a))
  have v : EqMod C.tables.modulus ((decode C hG hA hm c).compositor
      (TotalArrow.lift hA w ((decodeAction C).actPoint u a)
        ((hA.over_actPoint u a ha).trans hwu.symm))
      (TotalArrow.lift hA u a ha) (hA.tgt_id _).symm).val
      (C.tables.c c.toRecord (C.tables.ident (C.tables.actObj (Fin.val w)
            (C.tables.actObj (Fin.val u) (Fin.val a))))
          (C.tables.actArr (Fin.val w) (C.tables.ident (C.tables.actObj (Fin.val u)
            (Fin.val a)))) +
        C.tables.b c.toRecord (Fin.val w) (C.tables.ident (C.tables.actObj (Fin.val u)
          (Fin.val a))) +
        C.tables.t c.toRecord (Fin.val w) (Fin.val u) (Fin.val a)) :=
    decode_compositor_eqMod C hm hG hA c _ _ _
  rw [hcz _ _ (Or.inl (isIdent_ident C hq')), hbz _ _ (Or.inr (isIdent_ident C hq)),
    Int.zero_add, Int.zero_add] at v
  exact v

/-- **The decoded 2-action at a canonical 2-cell is `−z_θ(a)`** (support; ledger L.encoding;
H8-13c, l. 31: "Its label is -L_N of that comparison"), in `Z/m`. -/
theorem decode_canonical (θ : (decodeBase C).Cell2) (a : (decodeAction C).Point)
    (ha : (decodeAction C).over a = (decodeBase C).src1 ((decodeBase C).src2 θ)) :
    EqMod C.tables.modulus
      ((decode C hG hA hm c).action (TotalCell.canonical hG.toIsStrict hA θ a ha)).val
      (-C.tables.z c.toRecord (Fin.val θ) (Fin.val a)) := by
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, -, -, -⟩ := hval c.toRecord
  have hq : C.tables.actObj (C.tables.tgt2 (Fin.val θ)) (Fin.val a) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint ((decodeBase C).tgt2 θ) a)
  have v : EqMod C.tables.modulus
      ((decode C hG hA hm c).action (TotalCell.canonical hG.toIsStrict hA θ a ha)).val
      (-C.tables.z c.toRecord (Fin.val θ) (Fin.val a) -
        C.tables.c c.toRecord (C.tables.ident (C.tables.actObj (C.tables.tgt2 (Fin.val θ))
          (Fin.val a))) (C.tables.actCell (Fin.val θ) (Fin.val a))) :=
    decode_action_eqMod C hm hG hA c _
  rw [hcz _ _ (Or.inl (isIdent_ident C hq)), Int.sub_zero] at v
  exact v

/-- **Every decoding is factorisation-normal** (support; ledger L.encoding; H8-13c, l. 29:
"C_N(V_h,L_u)=0"): at `V_h ∘ ℓ_u(a)` the formula reads `c(h, 1)`, `b_1` and `t_(1,u)`, zeros of
the normalisation, `A_1` keeping the identity. -/
theorem factorisationNormal_decode : (decode C hG hA hm c).FactorisationNormal := by
  intro f
  obtain ⟨-, -, -, -, ⟨-, -, -, a4, -, -⟩, -⟩ := strictLaws_of_decoded C hG hA
  obtain ⟨-, -, -, -, -, -, -, i8, -⟩ := C.wellFormed.2
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, hbz, -, htz⟩ := hval c.toRecord
  have hx : C.tables.over (C.tables.src (Fin.val f.arrow)) < objects C.tables :=
    Fin.isLt ((decodeAction C).over ((decodeAction C).src f.arrow))
  have hq : C.tables.actObj (Fin.val f.cell) (Fin.val f.point) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint f.cell f.point)
  have e2 : C.tables.actObj (Fin.val f.cell) (Fin.val f.point) = C.tables.src (Fin.val f.arrow) :=
    (congrArg Fin.val f.src_arrow).symm
  have v : EqMod C.tables.modulus ((decode C hG hA hm c).compositor
      (TotalArrow.vertical hG.toIsStrict hA f.arrow)
      (TotalArrow.lift hA f.cell f.point f.over_point)
      (TotalArrow.factor_composable hG.toIsStrict hA f)).val
      (C.tables.c c.toRecord (Fin.val f.arrow)
          (C.tables.actArr (C.tables.ident1 (C.tables.over (C.tables.src (Fin.val f.arrow))))
            (C.tables.ident (C.tables.actObj (Fin.val f.cell) (Fin.val f.point)))) +
        C.tables.b c.toRecord (C.tables.ident1 (C.tables.over (C.tables.src (Fin.val f.arrow))))
          (C.tables.ident (C.tables.actObj (Fin.val f.cell) (Fin.val f.point))) +
        C.tables.t c.toRecord (C.tables.ident1 (C.tables.over (C.tables.src (Fin.val f.arrow))))
          (Fin.val f.cell) (Fin.val f.point)) :=
    decode_compositor_eqMod C hm hG hA c _ _ _
  have hid := a4 _ (C.wellFormed.ident_lt hq)
  rw [(i8 _ hq).1, e2] at hid
  rw [e2, hid, hcz _ _ (Or.inr (isIdent_ident C (e2 ▸ hq))),
    hbz _ _ (Or.inl (isIdent1_ident1 C hx)), htz _ _ _ (Or.inl (isIdent1_ident1 C hx)),
    Int.add_zero, Int.add_zero] at v
  exact val_eq_zero_of_eqMod v

/-- **The record's value at a coordinate is the code's entry** (support; ledger L.encoding): the
`j`-th coordinate reads `c j`. -/
theorem value_coordinate (j : Fin C.tables.coordinates.length) :
    C.tables.value c.toRecord (C.tables.coordinates.get j) = (c j : Int) := by
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨hslot, -, -, -, -, -⟩ := hval c.toRecord
  have hj : C.tables.coordinates[j.val]? = some (C.tables.coordinates.get j) := by
    rw [List.get_eq_getElem]
    exact List.getElem?_eq_getElem j.isLt
  rw [hslot _ _ hj]
  show ((if h : j.val < C.tables.coordinates.length then c ⟨j.val, h⟩ else 0 : Nat) : Int) = _
  rw [dite_eq_left j.isLt]

/-- **Encoding after decoding is the identity on codes in range** (support; ledger L.encoding;
H8-13c, l. 39: "curry/uncurry are inverse"): at each coordinate, the canonical value of the
decoding is the code's entry, in `Z/m`, and both are below `m`. -/
theorem encode_decode (hc : C.tables.IsRecord c.toRecord) :
    encode C hG hA (decode C hG hA hm c) = c := by
  funext j
  obtain ⟨-, hmc, hmb, hmt, hmz, -⟩ := centralLaws_normalisation_holds C.tables
  have hlt : c j < C.tables.modulus := by
    have h := hc j.val j.isLt
    unfold Code.toRecord at h
    rwa [dite_eq_left j.isLt] at h
  have hv := value_coordinate C c j
  have hmem : C.tables.coordinates.get j ∈ C.tables.coordinates := List.get_mem _ _
  show valueAt C hG hA (decode C hG hA hm c) (C.tables.coordinates.get j) = c j
  revert hv hmem
  generalize C.tables.coordinates.get j = x
  intro hv hmem
  cases x with
  | c k h =>
    obtain ⟨hk, hh, hkh, -, -⟩ := (hmc k h).mp hmem
    dsimp only [valueAt]
    rw [dite_eq_left hk, dite_eq_left hh, dite_eq_left (composable_iff.mp hkh)]
    refine nat_eq_of_eqMod (Fin.isLt _) hlt ?_
    rw [← hv]
    exact decode_vertical_vertical C hm hG hA c ⟨k, hk⟩ ⟨h, hh⟩ _
  | b u h =>
    obtain ⟨hu, hh, -, ho, -⟩ := (hmb u h).mp hmem
    dsimp only [valueAt]
    rw [dite_eq_left hu, dite_eq_left hh, dite_eq_left (arrowOver_iff.mp ho)]
    refine nat_eq_of_eqMod (Fin.isLt _) hlt ?_
    rw [← hv]
    exact decode_lift_vertical C hm hG hA c ⟨u, hu⟩ ⟨h, hh⟩ (Fin.ext (arrowOver_iff.mp ho))
  | t w u p =>
    obtain ⟨hw, hu, hp, hwu, -, -, ho⟩ := (hmt w u p).mp hmem
    dsimp only [valueAt]
    rw [dite_eq_left hw, dite_eq_left hu, dite_eq_left hp, dite_eq_left (composable1_iff.mp hwu),
      dite_eq_left (pointOver_iff.mp ho)]
    refine nat_eq_of_eqMod (Fin.isLt _) hlt ?_
    rw [← hv]
    exact decode_lift_lift C hm hG hA c ⟨w, hw⟩ ⟨u, hu⟩ ⟨p, hp⟩ (Fin.ext (composable1_iff.mp hwu))
      (Fin.ext (pointOver_iff.mp ho))
  | z θ p =>
    obtain ⟨hθ, hp, -, ho⟩ := (hmz θ p).mp hmem
    dsimp only [valueAt]
    rw [dite_eq_left hθ, dite_eq_left hp, dite_eq_left (pointOver_iff.mp ho)]
    refine nat_eq_of_eqMod (Fin.isLt _) hlt ?_
    rw [← hv]
    have v := (val_neg_eqMod _).trans (decode_canonical C hm hG hA c ⟨θ, hθ⟩ ⟨p, hp⟩
      (Fin.ext (pointOver_iff.mp ho))).neg
    rw [Int.neg_neg] at v
    exact v

end CanonicalValues


section PseudofunctorToLaws

/-- **An equation of residues `x + y = z + w`, read as a congruence** (support; ledger
L.encoding). -/
theorem eqMod_of_add_eq_add {m : Nat} {x y z w : Fin m} (h : x + y = z + w) {X Y Z W : Int}
    (hx : EqMod m (x.val : Int) X) (hy : EqMod m (y.val : Int) Y) (hz : EqMod m (z.val : Int) Z)
    (hw : EqMod m (w.val : Int) W) : EqMod m (X + Y) (Z + W) :=
  ((hx.add hy).symm.trans ((val_add_eqMod x y).symm.trans ((eqMod_of_fin_eq h).trans
    (val_add_eqMod z w)))).trans (hz.add hw)

/-- **An equation of residues `x = y + z`, read as a congruence** (support; ledger L.encoding). -/
theorem eqMod_of_eq_add {m : Nat} {x y z : Fin m} (h : x = y + z) {X Y Z : Int}
    (hx : EqMod m (x.val : Int) X) (hy : EqMod m (y.val : Int) Y)
    (hz : EqMod m (z.val : Int) Z) : EqMod m X (Y + Z) :=
  hx.symm.trans ((eqMod_of_fin_eq h).trans ((val_add_eqMod y z).trans (hy.add hz)))

/-- **An equation of residues `x + y = z + w + v`, read as a congruence** (support; ledger
L.encoding). -/
theorem eqMod_of_add_eq_add_add {m : Nat} {x y z w v : Fin m} (h : x + y = z + w + v)
    {X Y Z W V : Int} (hx : EqMod m (x.val : Int) X) (hy : EqMod m (y.val : Int) Y)
    (hz : EqMod m (z.val : Int) Z) (hw : EqMod m (w.val : Int) W)
    (hv : EqMod m (v.val : Int) V) : EqMod m (X + Y) (Z + W + V) :=
  ((hx.add hy).symm.trans ((val_add_eqMod x y).symm.trans ((eqMod_of_fin_eq h).trans
    ((val_add_eqMod _ v).trans ((val_add_eqMod z w).add (EqMod.refl _ _)))))).trans
    ((hz.add hw).add hv)

variable (C : Checked) (hm : 0 < C.tables.modulus) (hG : (decodeBase C).IsStrictTwoGroupoid)
  (hA : (decodeAction C).IsStrict) (c : Code C.tables)

/-- **A normal-unit decoding satisfies the cocycle law** (support; ledger L.encoding; H8-13c,
l. 39): the compositor's associativity at `V_l`, `V_k` and `V_h`. -/
theorem cocycle_of_normalUnit (hN : (decode C hG hA hm c).NormalUnit) :
    C.tables.CocycleLaw c.toRecord := by
  intro h k l hh hk hl hkh hlk
  obtain ⟨H, rfl⟩ : ∃ H : (decodeAction C).Arrow, Fin.val H = h := ⟨⟨h, hh⟩, rfl⟩
  obtain ⟨K, rfl⟩ : ∃ K : (decodeAction C).Arrow, Fin.val K = k := ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨L, rfl⟩ : ∃ L : (decodeAction C).Arrow, Fin.val L = l := ⟨⟨l, hl⟩, rfl⟩
  obtain ⟨⟨-, c2, -⟩, -, -, -, ⟨-, -, -, a4, -, -⟩, -⟩ := strictLaws_of_decoded C hG hA
  obtain ⟨i1, -, -, -, -, -, -, -, i9, -⟩ := C.wellFormed.2
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, -, hbz, -, htz⟩ := hval c.toRecord
  have hKH : (decodeAction C).src K = (decodeAction C).tgt H := Fin.ext (composable_iff.mp hkh)
  have hLK : (decodeAction C).src L = (decodeAction C).tgt K := Fin.ext (composable_iff.mp hlk)
  have h₁ := hLK.trans (total_tgt1_comp1 hG.toIsStrict hA
    (TotalArrow.vertical hG.toIsStrict hA K) (TotalArrow.vertical hG.toIsStrict hA H) hKH).symm
  have h₂ := (total_src1_comp1 hG.toIsStrict hA (TotalArrow.vertical hG.toIsStrict hA L)
    (TotalArrow.vertical hG.toIsStrict hA K) hLK).trans hKH
  have E := eqMod_of_add_eq_add (hN.assoc (TotalArrow.vertical hG.toIsStrict hA L)
      (TotalArrow.vertical hG.toIsStrict hA K) (TotalArrow.vertical hG.toIsStrict hA H)
      hLK hKH h₁ h₂)
    (decode_vertical_vertical C hm hG hA c K H hKH)
    (decode_compositor_comp_eqMod C hm hG hA c (TotalArrow.vertical hG.toIsStrict hA L)
      (TotalArrow.vertical hG.toIsStrict hA K) (TotalArrow.vertical hG.toIsStrict hA H) hKH h₁)
    (decode_vertical_vertical C hm hG hA c L K hLK)
    (decode_comp_compositor_eqMod C hm hG hA c (TotalArrow.vertical hG.toIsStrict hA L)
      (TotalArrow.vertical hG.toIsStrict hA K) (TotalArrow.vertical hG.toIsStrict hA H) hLK h₂)
  dsimp only [TotalArrow.vertical, decodeBase, decodeAction] at E
  have hx : C.tables.over (C.tables.src (Fin.val H)) < objects C.tables :=
    Fin.isLt ((decodeAction C).over ((decodeAction C).src H))
  have eK : C.tables.over (C.tables.src (Fin.val K)) = C.tables.over (C.tables.src (Fin.val H)) :=
    (congrArg Fin.val (congrArg (decodeAction C).over hKH)).trans
      (congrArg Fin.val (hA.over_src_tgt H)).symm
  have eL : C.tables.over (C.tables.src (Fin.val L)) = C.tables.over (C.tables.src (Fin.val H)) :=
    ((congrArg Fin.val (congrArg (decodeAction C).over hLK)).trans
      (congrArg Fin.val (hA.over_src_tgt K)).symm).trans eK
  have i11 : C.tables.comp1 (C.tables.ident1 (C.tables.over (C.tables.src (Fin.val H))))
      (C.tables.ident1 (C.tables.over (C.tables.src (Fin.val H)))) =
        C.tables.ident1 (C.tables.over (C.tables.src (Fin.val H))) := by
    have e := (c2 _ (C.wellFormed.ident1_lt hx)).1
    rwa [(i1 _ hx).1] at e
  have aK := a4 _ (Fin.isLt K)
  rw [eK] at aK
  have aKH := a4 _ (C.wellFormed.comp_lt (Fin.isLt K) (Fin.isLt H))
  rw [(i9 _ (Fin.isLt K) _ (Fin.isLt H) hkh).1] at aKH
  rw [eK, eL, i11, a4 _ (Fin.isLt H), aK, aKH, hbz _ _ (Or.inl (isIdent1_ident1 C hx)),
    hbz _ _ (Or.inl (isIdent1_ident1 C hx)), htz _ _ _ (Or.inl (isIdent1_ident1 C hx))] at E
  apply eqMod_of_dvd
  obtain ⟨q, hq⟩ := dvd_of_eqMod E
  exact ⟨q, by omega⟩

/-- **A normal-unit decoding satisfies the functor law** (support; ledger L.encoding; H8-13c,
l. 39): the compositor's associativity at `ℓ_u(c)`, `V_k` and `V_h`, for `h : a → b` and
`k : b → c`. -/
theorem functor_of_normalUnit (hN : (decode C hG hA hm c).NormalUnit) :
    C.tables.FunctorLaw c.toRecord := by
  intro u h k hu hh hk ho hkh
  obtain ⟨U, rfl⟩ : ∃ U : (decodeBase C).Cell1, Fin.val U = u := ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨H, rfl⟩ : ∃ H : (decodeAction C).Arrow, Fin.val H = h := ⟨⟨h, hh⟩, rfl⟩
  obtain ⟨K, rfl⟩ : ∃ K : (decodeAction C).Arrow, Fin.val K = k := ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨⟨-, c2, -⟩, -, -, ⟨-, f2, -⟩, ⟨-, -, -, a4, -, -⟩, -⟩ := strictLaws_of_decoded C hG hA
  obtain ⟨i1, -, -, -, -, -, -, -, -, -, i11, -⟩ := C.wellFormed.2
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, -, -, htz⟩ := hval c.toRecord
  have hKH : (decodeAction C).src K = (decodeAction C).tgt H := Fin.ext (composable_iff.mp hkh)
  have hHo : (decodeAction C).over ((decodeAction C).src H) = (decodeBase C).src1 U :=
    Fin.ext (arrowOver_iff.mp ho)
  have hKo : (decodeAction C).over ((decodeAction C).src K) = (decodeBase C).src1 U :=
    (congrArg (decodeAction C).over hKH).trans ((hA.over_src_tgt H).symm.trans hHo)
  have heg : (TotalArrow.lift hA U ((decodeAction C).tgt K)
      ((hA.over_src_tgt K).symm.trans hKo)).point =
        (decodeAction C).tgt (TotalArrow.vertical hG.toIsStrict hA K).arrow := rfl
  have h₁ := heg.trans (total_tgt1_comp1 hG.toIsStrict hA
    (TotalArrow.vertical hG.toIsStrict hA K) (TotalArrow.vertical hG.toIsStrict hA H) hKH).symm
  have h₂ := (total_src1_comp1 hG.toIsStrict hA (TotalArrow.lift hA U ((decodeAction C).tgt K)
    ((hA.over_src_tgt K).symm.trans hKo)) (TotalArrow.vertical hG.toIsStrict hA K) heg).trans hKH
  have E := eqMod_of_add_eq_add (hN.assoc (TotalArrow.lift hA U ((decodeAction C).tgt K)
      ((hA.over_src_tgt K).symm.trans hKo)) (TotalArrow.vertical hG.toIsStrict hA K)
      (TotalArrow.vertical hG.toIsStrict hA H) heg hKH h₁ h₂)
    (decode_vertical_vertical C hm hG hA c K H hKH)
    (decode_compositor_comp_eqMod C hm hG hA c (TotalArrow.lift hA U ((decodeAction C).tgt K)
      ((hA.over_src_tgt K).symm.trans hKo)) (TotalArrow.vertical hG.toIsStrict hA K)
      (TotalArrow.vertical hG.toIsStrict hA H) hKH h₁)
    (decode_lift_vertical C hm hG hA c U K hKo)
    (decode_comp_compositor_eqMod C hm hG hA c (TotalArrow.lift hA U ((decodeAction C).tgt K)
      ((hA.over_src_tgt K).symm.trans hKo)) (TotalArrow.vertical hG.toIsStrict hA K)
      (TotalArrow.vertical hG.toIsStrict hA H) heg h₂)
  dsimp only [TotalArrow.vertical, TotalArrow.lift, decodeBase, decodeAction] at E
  have hx : C.tables.src1 (Fin.val U) < objects C.tables := Fin.isLt ((decodeBase C).src1 U)
  have hq : C.tables.actObj (Fin.val U) (C.tables.tgt (Fin.val K)) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint U ((decodeAction C).tgt K))
  have eK : C.tables.over (C.tables.src (Fin.val K)) = C.tables.src1 (Fin.val U) :=
    congrArg Fin.val hKo
  have eH : C.tables.over (C.tables.src (Fin.val H)) = C.tables.src1 (Fin.val U) :=
    arrowOver_iff.mp ho
  have i11x : C.tables.comp1 (C.tables.ident1 (C.tables.src1 (Fin.val U)))
      (C.tables.ident1 (C.tables.src1 (Fin.val U))) =
        C.tables.ident1 (C.tables.src1 (Fin.val U)) := by
    have e := (c2 _ (C.wellFormed.ident1_lt hx)).1
    rwa [(i1 _ hx).1] at e
  have aH := a4 _ (Fin.isLt H)
  rw [eH] at aH
  have eA : C.tables.comp (C.tables.ident (C.tables.actObj (Fin.val U) (C.tables.tgt (Fin.val K))))
      (C.tables.actArr (Fin.val U) (Fin.val K)) = C.tables.actArr (Fin.val U) (Fin.val K) := by
    have bA : C.tables.actArr (Fin.val U) (Fin.val K) < C.tables.arrows :=
      Fin.isLt ((decodeAction C).actArrow U K)
    have e := (f2 _ bA).2
    rwa [(i11 _ (Fin.isLt U) _ (Fin.isLt K) (arrowOver_iff.mpr eK)).2] at e
  rw [eK, eH, i11x, (c2 _ (Fin.isLt U)).1, aH, eA, hcz _ _ (Or.inl (isIdent_ident C hq)),
    htz _ _ _ (Or.inr (isIdent1_ident1 C hx))] at E
  apply eqMod_of_dvd
  obtain ⟨q, hq⟩ := dvd_of_eqMod E
  exact ⟨-q, by rw [Int.mul_neg]; omega⟩

/-- **A normal-unit decoding satisfies the naturality law** (support; ledger L.encoding; H8-13c,
l. 39): horizontal naturality at `θ̂_b` and the identity 2-cell of `V_h`, for `h : a → b`. -/
theorem naturality_of_normalUnit (hN : (decode C hG hA hm c).NormalUnit) :
    C.tables.NaturalityLaw c.toRecord := by
  intro θ h hθ hh ho
  obtain ⟨Θ, rfl⟩ : ∃ Θ : (decodeBase C).Cell2, Fin.val Θ = θ := ⟨⟨θ, hθ⟩, rfl⟩
  obtain ⟨H, rfl⟩ : ∃ H : (decodeAction C).Arrow, Fin.val H = h := ⟨⟨h, hh⟩, rfl⟩
  obtain ⟨-, -, ⟨-, h2, -, -⟩, ⟨-, f2, -⟩, -, ⟨-, k2, -, -⟩⟩ := strictLaws_of_decoded C hG hA
  obtain ⟨i1, -, i3, -, -, -, -, -, -, -, i11, -⟩ := C.wellFormed.2
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, -, hzz, htz⟩ := hval c.toRecord
  have hHo : (decodeAction C).over ((decodeAction C).src H) =
      (decodeBase C).src1 ((decodeBase C).src2 Θ) := Fin.ext (arrowOver_iff.mp ho)
  have hb : (decodeAction C).over ((decodeAction C).tgt H) =
      (decodeBase C).src1 ((decodeBase C).src2 Θ) := (hA.over_src_tgt H).symm.trans hHo
  have E := eqMod_of_add_eq_add_add
    (hN.horizontal (TotalCell.canonical hG.toIsStrict hA Θ ((decodeAction C).tgt H) hb)
      ((decodedTotal C hG hA).id2 (TotalArrow.vertical hG.toIsStrict hA H)) rfl rfl)
    (decode_hcomp_eqMod C hm hG hA c
      (TotalCell.canonical hG.toIsStrict hA Θ ((decodeAction C).tgt H) hb)
      ((decodedTotal C hG hA).id2 (TotalArrow.vertical hG.toIsStrict hA H)) rfl)
    (decode_compositor_eqMod C hm hG hA c
      (TotalCell.canonical hG.toIsStrict hA Θ ((decodeAction C).tgt H) hb).source
      ((decodedTotal C hG hA).id2 (TotalArrow.vertical hG.toIsStrict hA H)).source rfl)
    (decode_compositor_eqMod C hm hG hA c
      (TotalCell.canonical hG.toIsStrict hA Θ ((decodeAction C).tgt H) hb).target
      ((decodedTotal C hG hA).id2 (TotalArrow.vertical hG.toIsStrict hA H)).target rfl)
    (decode_canonical C hm hG hA c Θ ((decodeAction C).tgt H) hb)
    (decode_action_eqMod C hm hG hA c
      ((decodedTotal C hG hA).id2 (TotalArrow.vertical hG.toIsStrict hA H)))
  dsimp only [TotalCell.canonical, TotalCell.identity, TotalArrow.vertical, TotalArrow.lift,
    decodedTotal, total, decodeBase, decodeAction] at E
  have hx : C.tables.src1 (C.tables.src2 (Fin.val Θ)) < objects C.tables :=
    Fin.isLt ((decodeBase C).src1 ((decodeBase C).src2 Θ))
  have hi : C.tables.ident1 (C.tables.src1 (C.tables.src2 (Fin.val Θ))) < C.tables.cells1 :=
    C.wellFormed.ident1_lt hx
  have hq : C.tables.actObj (C.tables.tgt2 (Fin.val Θ)) (C.tables.tgt (Fin.val H)) <
      C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint ((decodeBase C).tgt2 Θ) ((decodeAction C).tgt H))
  have hs : C.tables.src (Fin.val H) < C.tables.points := Fin.isLt ((decodeAction C).src H)
  have eH : C.tables.over (C.tables.src (Fin.val H)) = C.tables.src1 (C.tables.src2 (Fin.val Θ)) :=
    arrowOver_iff.mp ho
  have eY : C.tables.comp (C.tables.ident (C.tables.actObj (C.tables.tgt2 (Fin.val Θ))
      (C.tables.tgt (Fin.val H)))) (C.tables.actArr (C.tables.tgt2 (Fin.val Θ)) (Fin.val H)) =
        C.tables.actArr (C.tables.tgt2 (Fin.val Θ)) (Fin.val H) := by
    have bT : C.tables.tgt2 (Fin.val Θ) < C.tables.cells1 := Fin.isLt ((decodeBase C).tgt2 Θ)
    have bA : C.tables.actArr (C.tables.tgt2 (Fin.val Θ)) (Fin.val H) < C.tables.arrows :=
      Fin.isLt ((decodeAction C).actArrow ((decodeBase C).tgt2 Θ) H)
    have e := (f2 _ bA).2
    rwa [(i11 _ bT _ (Fin.isLt H)
      (arrowOver_iff.mpr (eH.trans (i3 _ (Fin.isLt Θ)).1))).2] at e
  have ek : C.tables.actCell (C.tables.ident2 (C.tables.ident1 (C.tables.src1 (C.tables.src2
      (Fin.val Θ))))) (C.tables.src (Fin.val H)) = C.tables.ident (C.tables.actObj
        (C.tables.ident1 (C.tables.src1 (C.tables.src2 (Fin.val Θ)))) (C.tables.src (Fin.val H))) :=
    k2 _ hi _ hs (pointOver_iff.mpr (eH.trans (i1 _ hx).1.symm))
  rw [eH, (h2 _ (Fin.isLt Θ)).1, eY, ek, hcz _ _ (Or.inl (isIdent_ident C hq)),
    hcz _ _ (Or.inr (isIdent_ident C (C.wellFormed.actObj_lt hi hs))),
    hzz _ _ (isIdent2_ident2 C hi), htz _ _ _ (Or.inr (isIdent1_ident1 C hx)),
    htz _ _ _ (Or.inr (isIdent1_ident1 C hx))] at E
  apply eqMod_of_dvd
  obtain ⟨q, hq⟩ := dvd_of_eqMod E
  exact ⟨-q, by rw [Int.mul_neg]; omega⟩

/-- **A normal-unit decoding satisfies the vertical law** (support; ledger L.encoding; H8-13c,
l. 39): the vertical law at `η̂_a` after the 2-cell over `θ` from `(u, β_a ∘ α_a)` to `(u′, β_a)`,
whose composite is `(η ∘ θ)^_a`. -/
theorem vertical_of_normalUnit (hN : (decode C hG hA hm c).NormalUnit) :
    C.tables.VerticalLaw c.toRecord := by
  intro θ η p hθ hη hp hc ho
  obtain ⟨Θ, rfl⟩ : ∃ Θ : (decodeBase C).Cell2, Fin.val Θ = θ := ⟨⟨θ, hθ⟩, rfl⟩
  obtain ⟨Η, rfl⟩ : ∃ Η : (decodeBase C).Cell2, Fin.val Η = η := ⟨⟨η, hη⟩, rfl⟩
  obtain ⟨P, rfl⟩ : ∃ P : (decodeAction C).Point, Fin.val P = p := ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, -, -, -⟩ := hval c.toRecord
  have hb : (decodeBase C).src2 Η = (decodeBase C).tgt2 Θ := Fin.ext (composable2_iff.mp hc)
  have hPo : (decodeAction C).over P = (decodeBase C).src1 ((decodeBase C).src2 Θ) :=
    Fin.ext (pointOver_iff.mp ho)
  have hPη : (decodeAction C).over P = (decodeBase C).src1 ((decodeBase C).src2 Η) :=
    hPo.trans ((hG.src1_src2 Θ).trans (congrArg (decodeBase C).src1 hb.symm))
  have hβα : (decodeAction C).src ((decodeAction C).component Η P) =
      (decodeAction C).tgt ((decodeAction C).component Θ P) := by
    rw [hA.src_component _ _ hPη, hA.tgt_component _ _ hPo, hb]
  have E := eqMod_of_eq_add (hN.vertical (TotalCell.canonical hG.toIsStrict hA Η P hPη)
      ⟨Θ, ⟨P, (decodeBase C).src2 Θ, (decodeAction C).comp ((decodeAction C).component Η P)
          ((decodeAction C).component Θ P), hPo,
          (hA.src_comp _ _ hβα).trans (hA.src_component _ _ hPo)⟩,
        ⟨P, (decodeBase C).src2 Η, (decodeAction C).component Η P, hPη,
          hA.src_component _ _ hPη⟩, rfl, hb, rfl, rfl⟩ rfl)
    (decode_vcomp_eqMod C hm hG hA c _ _ (by rfl))
    (decode_canonical C hm hG hA c Η P hPη)
    (decode_action_eqMod C hm hG hA c _)
  dsimp only [TotalCell.canonical, TotalArrow.lift, decodeBase, decodeAction] at E
  have hq : C.tables.actObj (C.tables.tgt2 (Fin.val Η)) (Fin.val P) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint ((decodeBase C).tgt2 Η) P)
  rw [hcz _ _ (Or.inl (isIdent_ident C hq))] at E
  apply eqMod_of_dvd
  obtain ⟨q, hq⟩ := dvd_of_eqMod E
  exact ⟨-q, by rw [Int.mul_neg]; omega⟩

/-- **A normal-unit decoding satisfies the compositor naturality law** (support; ledger
L.encoding; H8-13c, l. 39): the compositor's associativity at `ℓ_w(A_u b)`, `ℓ_u(b)` and `V_h`,
for `h : a → b`. -/
theorem compositor_of_normalUnit (hN : (decode C hG hA hm c).NormalUnit) :
    C.tables.CompositorLaw c.toRecord := by
  intro w u h hw hu hh hwu ho
  obtain ⟨W, rfl⟩ : ∃ W : (decodeBase C).Cell1, Fin.val W = w := ⟨⟨w, hw⟩, rfl⟩
  obtain ⟨U, rfl⟩ : ∃ U : (decodeBase C).Cell1, Fin.val U = u := ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨H, rfl⟩ : ∃ H : (decodeAction C).Arrow, Fin.val H = h := ⟨⟨h, hh⟩, rfl⟩
  obtain ⟨⟨-, c2, -⟩, -, -, ⟨-, f2, -⟩, ⟨a1, -, -, -, -, -⟩, -⟩ := strictLaws_of_decoded C hG hA
  obtain ⟨-, -, -, -, -, -, -, i8, -, i10, i11, -⟩ := C.wellFormed.2
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, -, -, htz⟩ := hval c.toRecord
  have hWU : (decodeBase C).src1 W = (decodeBase C).tgt1 U := Fin.ext (composable1_iff.mp hwu)
  have hHo : (decodeAction C).over ((decodeAction C).src H) = (decodeBase C).src1 U :=
    Fin.ext (arrowOver_iff.mp ho)
  have hb : (decodeAction C).over ((decodeAction C).tgt H) = (decodeBase C).src1 U :=
    (hA.over_src_tgt H).symm.trans hHo
  have heg : (TotalArrow.lift hA W ((decodeAction C).actPoint U ((decodeAction C).tgt H))
      ((hA.over_actPoint U _ hb).trans hWU.symm)).point =
        (decodeAction C).tgt (TotalArrow.lift hA U ((decodeAction C).tgt H) hb).arrow :=
    (hA.tgt_id _).symm
  have hgf : (TotalArrow.lift hA U ((decodeAction C).tgt H) hb).point =
      (decodeAction C).tgt (TotalArrow.vertical hG.toIsStrict hA H).arrow := rfl
  have h₁ := heg.trans (total_tgt1_comp1 hG.toIsStrict hA
    (TotalArrow.lift hA U ((decodeAction C).tgt H) hb) (TotalArrow.vertical hG.toIsStrict hA H)
    hgf).symm
  have h₂ := (total_src1_comp1 hG.toIsStrict hA
    (TotalArrow.lift hA W ((decodeAction C).actPoint U ((decodeAction C).tgt H))
      ((hA.over_actPoint U _ hb).trans hWU.symm))
    (TotalArrow.lift hA U ((decodeAction C).tgt H) hb) heg).trans hgf
  have E := eqMod_of_add_eq_add (hN.assoc
      (TotalArrow.lift hA W ((decodeAction C).actPoint U ((decodeAction C).tgt H))
        ((hA.over_actPoint U _ hb).trans hWU.symm))
      (TotalArrow.lift hA U ((decodeAction C).tgt H) hb) (TotalArrow.vertical hG.toIsStrict hA H)
      heg hgf h₁ h₂)
    (decode_lift_vertical C hm hG hA c U H hHo)
    (decode_compositor_comp_eqMod C hm hG hA c
      (TotalArrow.lift hA W ((decodeAction C).actPoint U ((decodeAction C).tgt H))
        ((hA.over_actPoint U _ hb).trans hWU.symm))
      (TotalArrow.lift hA U ((decodeAction C).tgt H) hb) (TotalArrow.vertical hG.toIsStrict hA H)
      hgf h₁)
    (decode_lift_lift C hm hG hA c W U ((decodeAction C).tgt H) hWU hb)
    (decode_comp_compositor_eqMod C hm hG hA c
      (TotalArrow.lift hA W ((decodeAction C).actPoint U ((decodeAction C).tgt H))
        ((hA.over_actPoint U _ hb).trans hWU.symm))
      (TotalArrow.lift hA U ((decodeAction C).tgt H) hb) (TotalArrow.vertical hG.toIsStrict hA H)
      heg h₂)
  dsimp only [TotalArrow.vertical, TotalArrow.lift, decodeBase, decodeAction] at E
  have hx : C.tables.src1 (Fin.val U) < objects C.tables := Fin.isLt ((decodeBase C).src1 U)
  have bX : C.tables.actObj (Fin.val U) (C.tables.tgt (Fin.val H)) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint U ((decodeAction C).tgt H))
  have bY : C.tables.actObj (Fin.val W) (C.tables.actObj (Fin.val U) (C.tables.tgt (Fin.val H))) <
      C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint W ((decodeAction C).actPoint U ((decodeAction C).tgt H)))
  have bA : C.tables.actArr (Fin.val U) (Fin.val H) < C.tables.arrows :=
    Fin.isLt ((decodeAction C).actArrow U H)
  have bt : C.tables.tgt (Fin.val H) < C.tables.points := Fin.isLt ((decodeAction C).tgt H)
  have eH : C.tables.over (C.tables.src (Fin.val H)) = C.tables.src1 (Fin.val U) :=
    arrowOver_iff.mp ho
  have eA : C.tables.comp (C.tables.ident (C.tables.actObj (Fin.val U) (C.tables.tgt (Fin.val H))))
      (C.tables.actArr (Fin.val U) (Fin.val H)) = C.tables.actArr (Fin.val U) (Fin.val H) := by
    have e := (f2 _ bA).2
    rwa [(i11 _ (Fin.isLt U) _ (Fin.isLt H) ho).2] at e
  have hXo : C.tables.pointOver (Fin.val W) (C.tables.actObj (Fin.val U)
      (C.tables.tgt (Fin.val H))) = true := by
    rw [pointOver_iff, i10 _ (Fin.isLt U) _ bt (pointOver_iff.mpr (congrArg Fin.val hb))]
    exact (composable1_iff.mp hwu).symm
  have aW := a1 _ (Fin.isLt W) _ bX hXo
  have iY : C.tables.comp (C.tables.ident (C.tables.actObj (Fin.val W) (C.tables.actObj
      (Fin.val U) (C.tables.tgt (Fin.val H))))) (C.tables.ident (C.tables.actObj (Fin.val W)
        (C.tables.actObj (Fin.val U) (C.tables.tgt (Fin.val H))))) =
          C.tables.ident (C.tables.actObj (Fin.val W) (C.tables.actObj (Fin.val U)
            (C.tables.tgt (Fin.val H)))) := by
    have e := (f2 _ (C.wellFormed.ident_lt bY)).1
    rwa [(i8 _ bY).1] at e
  rw [eH, (c2 _ (Fin.isLt U)).1, eA, aW, iY, hcz _ _ (Or.inl (isIdent_ident C bY)),
    hcz _ _ (Or.inl (isIdent_ident C bY)), htz _ _ _ (Or.inr (isIdent1_ident1 C hx))] at E
  apply eqMod_of_dvd
  obtain ⟨q, hq⟩ := dvd_of_eqMod E
  exact ⟨-q, by rw [Int.mul_neg]; omega⟩

/-- **A normal-unit decoding satisfies the associativity law** (support; ledger L.encoding;
H8-13c, l. 39): the compositor's associativity at the three lifts `ℓ_v`, `ℓ_w` and `ℓ_u`. -/
theorem associativity_of_normalUnit (hN : (decode C hG hA hm c).NormalUnit) :
    C.tables.AssociativityLaw c.toRecord := by
  intro v w u p hv hw hu hp hvw hwu ho
  obtain ⟨Vc, rfl⟩ : ∃ Vc : (decodeBase C).Cell1, Fin.val Vc = v := ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨W, rfl⟩ : ∃ W : (decodeBase C).Cell1, Fin.val W = w := ⟨⟨w, hw⟩, rfl⟩
  obtain ⟨U, rfl⟩ : ∃ U : (decodeBase C).Cell1, Fin.val U = u := ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨P, rfl⟩ : ∃ P : (decodeAction C).Point, Fin.val P = p := ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨-, -, -, ⟨-, f2, -⟩, ⟨a1, -, -, -, -, -⟩, -⟩ := strictLaws_of_decoded C hG hA
  obtain ⟨-, i2, -, -, -, -, -, i8, -, -, -, -⟩ := C.wellFormed.2
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, hbz, -, -⟩ := hval c.toRecord
  have hVW : (decodeBase C).src1 Vc = (decodeBase C).tgt1 W := Fin.ext (composable1_iff.mp hvw)
  have hWU : (decodeBase C).src1 W = (decodeBase C).tgt1 U := Fin.ext (composable1_iff.mp hwu)
  have hPo : (decodeAction C).over P = (decodeBase C).src1 U := Fin.ext (pointOver_iff.mp ho)
  have hg : (decodeAction C).over ((decodeAction C).actPoint U P) = (decodeBase C).src1 W :=
    (hA.over_actPoint U P hPo).trans hWU.symm
  have he : (decodeAction C).over ((decodeAction C).actPoint W ((decodeAction C).actPoint U P)) =
      (decodeBase C).src1 Vc :=
    (hA.over_actPoint W _ hg).trans hVW.symm
  have heg : (TotalArrow.lift hA Vc ((decodeAction C).actPoint W ((decodeAction C).actPoint U P))
      he).point = (decodeAction C).tgt (TotalArrow.lift hA W
        ((decodeAction C).actPoint U P) hg).arrow := (hA.tgt_id _).symm
  have hgf : (TotalArrow.lift hA W ((decodeAction C).actPoint U P) hg).point =
      (decodeAction C).tgt (TotalArrow.lift hA U P hPo).arrow := (hA.tgt_id _).symm
  have h₁ := heg.trans (total_tgt1_comp1 hG.toIsStrict hA
    (TotalArrow.lift hA W ((decodeAction C).actPoint U P) hg) (TotalArrow.lift hA U P hPo)
    hgf).symm
  have h₂ := (total_src1_comp1 hG.toIsStrict hA
    (TotalArrow.lift hA Vc ((decodeAction C).actPoint W ((decodeAction C).actPoint U P)) he)
    (TotalArrow.lift hA W ((decodeAction C).actPoint U P) hg) heg).trans hgf
  have E := eqMod_of_add_eq_add (hN.assoc
      (TotalArrow.lift hA Vc ((decodeAction C).actPoint W ((decodeAction C).actPoint U P)) he)
      (TotalArrow.lift hA W ((decodeAction C).actPoint U P) hg) (TotalArrow.lift hA U P hPo)
      heg hgf h₁ h₂)
    (decode_lift_lift C hm hG hA c W U P hWU hPo)
    (decode_compositor_comp_eqMod C hm hG hA c
      (TotalArrow.lift hA Vc ((decodeAction C).actPoint W ((decodeAction C).actPoint U P)) he)
      (TotalArrow.lift hA W ((decodeAction C).actPoint U P) hg) (TotalArrow.lift hA U P hPo)
      hgf h₁)
    (decode_lift_lift C hm hG hA c Vc W ((decodeAction C).actPoint U P) hVW hg)
    (decode_comp_compositor_eqMod C hm hG hA c
      (TotalArrow.lift hA Vc ((decodeAction C).actPoint W ((decodeAction C).actPoint U P)) he)
      (TotalArrow.lift hA W ((decodeAction C).actPoint U P) hg) (TotalArrow.lift hA U P hPo)
      heg h₂)
  dsimp only [TotalArrow.lift, decodeBase, decodeAction] at E
  have bX : C.tables.actObj (Fin.val U) (Fin.val P) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint U P)
  have bY : C.tables.actObj (Fin.val W) (C.tables.actObj (Fin.val U) (Fin.val P)) <
      C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint W ((decodeAction C).actPoint U P))
  have bZ : C.tables.actObj (Fin.val Vc) (C.tables.actObj (Fin.val W) (C.tables.actObj
      (Fin.val U) (Fin.val P))) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint Vc ((decodeAction C).actPoint W
      ((decodeAction C).actPoint U P)))
  have bVW : C.tables.comp1 (Fin.val Vc) (Fin.val W) < C.tables.cells1 :=
    C.wellFormed.comp1_lt (Fin.isLt Vc) (Fin.isLt W)
  have aW := a1 _ (Fin.isLt W) _ bX (pointOver_iff.mpr (congrArg Fin.val hg))
  have iY : C.tables.comp (C.tables.ident (C.tables.actObj (Fin.val W) (C.tables.actObj
      (Fin.val U) (Fin.val P)))) (C.tables.ident (C.tables.actObj (Fin.val W) (C.tables.actObj
        (Fin.val U) (Fin.val P)))) = C.tables.ident (C.tables.actObj (Fin.val W)
          (C.tables.actObj (Fin.val U) (Fin.val P))) := by
    have e := (f2 _ (C.wellFormed.ident_lt bY)).1
    rwa [(i8 _ bY).1] at e
  have hXo : C.tables.pointOver (C.tables.comp1 (Fin.val Vc) (Fin.val W))
      (C.tables.actObj (Fin.val U) (Fin.val P)) = true := by
    rw [pointOver_iff, (i2 _ (Fin.isLt Vc) _ (Fin.isLt W) hvw).1]
    exact congrArg Fin.val hg
  have aVW := a1 _ bVW _ bX hXo
  rw [aW, iY, aVW, hcz _ _ (Or.inl (isIdent_ident C bZ)),
    hcz _ _ (Or.inr (isIdent_ident C (C.wellFormed.actObj_lt bVW bX))),
    hbz _ _ (Or.inr (isIdent_ident C bY)), hbz _ _ (Or.inr (isIdent_ident C bX))] at E
  apply eqMod_of_dvd
  obtain ⟨q, hq⟩ := dvd_of_eqMod E
  exact ⟨q, by omega⟩

/-- **A normal-unit decoding satisfies the horizontal law** (support; ledger L.encoding; H8-13c,
l. 39): horizontal naturality at the canonical 2-cells `η̂_(A_u′ a)` and `θ̂_a`. -/
theorem horizontal_of_normalUnit (hN : (decode C hG hA hm c).NormalUnit) :
    C.tables.HorizontalLaw c.toRecord := by
  intro η θ p hη hθ hp hc ho
  obtain ⟨Η, rfl⟩ : ∃ Η : (decodeBase C).Cell2, Fin.val Η = η := ⟨⟨η, hη⟩, rfl⟩
  obtain ⟨Θ, rfl⟩ : ∃ Θ : (decodeBase C).Cell2, Fin.val Θ = θ := ⟨⟨θ, hθ⟩, rfl⟩
  obtain ⟨P, rfl⟩ : ∃ P : (decodeAction C).Point, Fin.val P = p := ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨-, -, -, ⟨-, f2, -⟩, ⟨a1, -, -, -, -, -⟩, -⟩ := strictLaws_of_decoded C hG hA
  obtain ⟨-, -, i3, -, -, -, -, i8, -, -, -, -⟩ := C.wellFormed.2
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, -, hcz, -, -, -⟩ := hval c.toRecord
  have hcell : (decodeBase C).src1 ((decodeBase C).src2 Η) =
      (decodeBase C).tgt1 ((decodeBase C).src2 Θ) := Fin.ext (composable1_iff.mp hc)
  have hPo : (decodeAction C).over P = (decodeBase C).src1 ((decodeBase C).src2 Θ) :=
    Fin.ext (pointOver_iff.mp ho)
  have hPt : (decodeAction C).over P = (decodeBase C).src1 ((decodeBase C).tgt2 Θ) :=
    hPo.trans (hG.src1_src2 Θ)
  have hq : (decodeAction C).over ((decodeAction C).actPoint ((decodeBase C).tgt2 Θ) P) =
      (decodeBase C).src1 ((decodeBase C).src2 Η) :=
    (hA.over_actPoint _ _ hPt).trans ((hG.tgt1_src2 Θ).symm.trans hcell.symm)
  have hwu : (decodeBase C).src1 ((decodeBase C).tgt2 Η) =
      (decodeBase C).tgt1 ((decodeBase C).tgt2 Θ) :=
    (hG.src1_src2 Η).symm.trans (hcell.trans (hG.tgt1_src2 Θ))
  have hs : (TotalCell.canonical hG.toIsStrict hA Η
      ((decodeAction C).actPoint ((decodeBase C).tgt2 Θ) P) hq).source.point =
        (decodeAction C).tgt (TotalCell.canonical hG.toIsStrict hA Θ P hPo).source.arrow :=
    (hA.tgt_component Θ P hPo).symm
  have ht : (TotalCell.canonical hG.toIsStrict hA Η
      ((decodeAction C).actPoint ((decodeBase C).tgt2 Θ) P) hq).target.point =
        (decodeAction C).tgt (TotalCell.canonical hG.toIsStrict hA Θ P hPo).target.arrow :=
    (hA.tgt_id _).symm
  have E := eqMod_of_add_eq_add_add (hN.horizontal (TotalCell.canonical hG.toIsStrict hA Η
      ((decodeAction C).actPoint ((decodeBase C).tgt2 Θ) P) hq)
      (TotalCell.canonical hG.toIsStrict hA Θ P hPo) hs ht)
    (decode_hcomp_eqMod C hm hG hA c (TotalCell.canonical hG.toIsStrict hA Η
      ((decodeAction C).actPoint ((decodeBase C).tgt2 Θ) P) hq)
      (TotalCell.canonical hG.toIsStrict hA Θ P hPo) hs)
    (decode_compositor_eqMod C hm hG hA c (TotalCell.canonical hG.toIsStrict hA Η
      ((decodeAction C).actPoint ((decodeBase C).tgt2 Θ) P) hq).source
      (TotalCell.canonical hG.toIsStrict hA Θ P hPo).source hs)
    (decode_lift_lift C hm hG hA c ((decodeBase C).tgt2 Η) ((decodeBase C).tgt2 Θ) P hwu hPt)
    (decode_canonical C hm hG hA c Η ((decodeAction C).actPoint ((decodeBase C).tgt2 Θ) P) hq)
    (decode_canonical C hm hG hA c Θ P hPo)
  dsimp only [TotalCell.canonical, TotalArrow.lift, decodeBase, decodeAction] at E
  have bq : C.tables.actObj (C.tables.tgt2 (Fin.val Θ)) (Fin.val P) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint ((decodeBase C).tgt2 Θ) P)
  have bY : C.tables.actObj (C.tables.tgt2 (Fin.val Η)) (C.tables.actObj
      (C.tables.tgt2 (Fin.val Θ)) (Fin.val P)) < C.tables.points :=
    Fin.isLt ((decodeAction C).actPoint ((decodeBase C).tgt2 Η)
      ((decodeAction C).actPoint ((decodeBase C).tgt2 Θ) P))
  have bT : C.tables.tgt2 (Fin.val Η) < C.tables.cells1 := Fin.isLt ((decodeBase C).tgt2 Η)
  have hqo : C.tables.pointOver (C.tables.tgt2 (Fin.val Η))
      (C.tables.actObj (C.tables.tgt2 (Fin.val Θ)) (Fin.val P)) = true := by
    rw [pointOver_iff, ← (i3 _ (Fin.isLt Η)).1]
    exact congrArg Fin.val hq
  have aη := a1 _ bT _ bq hqo
  have iY : C.tables.comp (C.tables.ident (C.tables.actObj (C.tables.tgt2 (Fin.val Η))
      (C.tables.actObj (C.tables.tgt2 (Fin.val Θ)) (Fin.val P)))) (C.tables.ident
        (C.tables.actObj (C.tables.tgt2 (Fin.val Η)) (C.tables.actObj (C.tables.tgt2 (Fin.val Θ))
          (Fin.val P)))) = C.tables.ident (C.tables.actObj (C.tables.tgt2 (Fin.val Η))
            (C.tables.actObj (C.tables.tgt2 (Fin.val Θ)) (Fin.val P))) := by
    have e := (f2 _ (C.wellFormed.ident_lt bY)).1
    rwa [(i8 _ bY).1] at e
  rw [aη, iY, hcz _ _ (Or.inl (isIdent_ident C bY))] at E
  apply eqMod_of_dvd
  obtain ⟨q, hq⟩ := dvd_of_eqMod E
  exact ⟨q, by omega⟩

/-- **A normal-unit decoding satisfies the seven laws** (support; ledger L.encoding; H8-13c,
l. 39): each law is one pseudofunctor law at canonical cells, read through the reconstruction
formulas. -/
theorem laws_of_normalUnit (hN : (decode C hG hA hm c).NormalUnit) : C.tables.Laws c.toRecord :=
  ⟨cocycle_of_normalUnit C hm hG hA c hN, functor_of_normalUnit C hm hG hA c hN,
    naturality_of_normalUnit C hm hG hA c hN, vertical_of_normalUnit C hm hG hA c hN,
    compositor_of_normalUnit C hm hG hA c hN, associativity_of_normalUnit C hm hG hA c hN,
    horizontal_of_normalUnit C hm hG hA c hN⟩

end PseudofunctorToLaws

end CentralComparison

namespace CentralTwoCategories

/-- **Pseudofunctor data with the same compositors and 2-actions are equal** (support; ledger
L.encoding). -/
theorem PseudofunctorData.eq_of_values {K : TwoCategoryData} {m : Nat}
    {β β' : PseudofunctorData K m} (hc : ∀ g f h, β.compositor g f h = β'.compositor g f h)
    (ha : ∀ Θ, β.action Θ = β'.action Θ) : β = β' := by
  obtain ⟨c, a⟩ := β
  obtain ⟨c', a'⟩ := β'
  have e₁ : c = c' := funext fun g => funext fun f => funext fun h => hc g f h
  have e₂ : a = a' := funext ha
  subst e₁
  subst e₂
  rfl

section Identities

variable {G : TwoCategoryData} {A : ActionData G} [DecidableEq A.Point] [DecidableEq G.Cell1]
  [DecidableEq A.Arrow]

/-- **The lift along an identity 1-cell is the identity arrow** (support; ledger L.encoding). -/
theorem lift_id1 (hG : G.IsStrict) (hA : A.IsStrict) (u : G.Cell1) (a : A.Point)
    (ha : A.over a = G.src1 u) (hu : u = G.id1 (G.src1 u)) :
    TotalArrow.lift hA u a ha = (total G A hG hA).id1 a := by
  apply TotalArrow.ext
  · rfl
  · show u = G.id1 (A.over a)
    rw [ha]
    exact hu
  · show A.id (A.actPoint u a) = A.id a
    rw [hu, ← ha, hA.actPoint_id1]

/-- **The canonical 2-cell of an identity 2-cell is an identity** (support; ledger
L.encoding). -/
theorem canonical_id2 (hG : G.IsStrict) (hA : A.IsStrict) (θ : G.Cell2) (a : A.Point)
    (ha : A.over a = G.src1 (G.src2 θ)) (hθ : θ = G.id2 (G.src2 θ)) :
    TotalCell.canonical hG hA θ a ha =
      (total G A hG hA).id2 (TotalArrow.lift hA (G.src2 θ) a ha) := by
  have ht : G.tgt2 θ = G.src2 θ := by
    rw [hθ, hG.tgt2_id2, hG.src2_id2]
  apply TotalCell.ext
  · exact hθ
  · apply TotalArrow.ext
    · rfl
    · rfl
    · show A.component θ a = A.id (A.actPoint (G.src2 θ) a)
      rw [← hA.component_id2 _ _ ha, ← hθ]
  · exact lift_congr hA ht rfl _ _

end Identities

end CentralTwoCategories

namespace CentralComparison

open CentralLaws CentralTables CentralBundles CentralTwoCategories

section Encoding

variable (C : Checked) (hm : 0 < C.tables.modulus) (hG : (decodeBase C).IsStrictTwoGroupoid)
  (hA : (decodeAction C).IsStrict)

/-- **The encoded record at a coordinate is the value of the pseudofunctor** (support; ledger
L.encoding). -/
theorem value_encode (β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus)
    {x : Unknown} (hx : x ∈ C.tables.coordinates) :
    C.tables.value (encode C hG hA β).toRecord x = (valueAt C hG hA β x : Int) := by
  obtain ⟨-, -, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨hslot, -, -, -, -, -⟩ := hval (encode C hG hA β).toRecord
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨hlen, hget⟩ := List.getElem?_eq_some_iff.mp hi
  rw [hslot _ _ hi]
  have e : C.tables.coordinates.get ⟨i, hlen⟩ = x := by
    rw [List.get_eq_getElem]
    exact hget
  show ((if h : i < C.tables.coordinates.length then
    valueAt C hG hA β (C.tables.coordinates.get ⟨i, h⟩) else 0 : Nat) : Int) = _
  rw [dite_eq_left hlen, e]

/-- **`0`, read in `Z/m`, is a residue whose number is `0`** (support; ledger L.encoding). -/
theorem ofInt_zero {m : Nat} (hm : 0 < m) {x : Fin m} (hx : x.val = 0) : ofInt hm 0 = x :=
  fin_eq_of_eqMod (by rw [hx]; exact ofInt_eqMod hm 0)

/-- **The encoded `c(k, h)` reads `C(V_k, V_h)`** (support; ledger L.encoding; H8-13c, l. 31), for
a normal-unit pseudofunctor: at a coordinate by the encoding, and otherwise `k` or `h` is an
identity, whose vertical arrow is an identity, so that both are `0`. -/
theorem encode_c (β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus)
    (hN : β.NormalUnit) (k h : (decodeAction C).Arrow)
    (hkh : (decodeAction C).src k = (decodeAction C).tgt h) :
    ofInt hm (C.tables.c (encode C hG hA β).toRecord (Fin.val k) (Fin.val h)) =
      curryC β k h hkh := by
  obtain ⟨-, hmc, -, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, hnone, -, -, -, -⟩ := hval (encode C hG hA β).toRecord
  show ofInt hm (C.tables.value _ (Unknown.c (Fin.val k) (Fin.val h))) = _
  by_cases hmem : Unknown.c (Fin.val k) (Fin.val h) ∈ C.tables.coordinates
  · rw [value_encode C hG hA β hmem]
    dsimp only [valueAt]
    rw [dite_eq_left (Fin.isLt k), dite_eq_left (Fin.isLt h),
      dite_eq_left (show C.tables.src (Fin.val k) = C.tables.tgt (Fin.val h) from
        congrArg Fin.val hkh)]
    exact ofInt_val hm _
  · rw [hnone _ hmem]
    refine ofInt_zero hm ?_
    cases hk' : C.tables.isIdent (Fin.val k) with
    | true =>
      have ek : k = (decodeAction C).id ((decodeAction C).src k) := (isIdentity_iff C k).mpr hk'
      have eV : TotalArrow.vertical hG.toIsStrict hA k =
          (decodedTotal C hG hA).id1 ((decodeAction C).tgt h) :=
        (congrArg (TotalArrow.vertical hG.toIsStrict hA) ek).trans
          ((vertical_id hG.toIsStrict hA _).trans (congrArg (decodedTotal C hG hA).id1 hkh))
      exact (congrArg Fin.val (β.compositor_congr (f := TotalArrow.vertical hG.toIsStrict hA h)
        (f' := TotalArrow.vertical hG.toIsStrict hA h) eV rfl hkh
        rfl)).trans (hN.unit_left (TotalArrow.vertical hG.toIsStrict hA h) _)
    | false =>
      cases hh' : C.tables.isIdent (Fin.val h) with
      | true =>
        have eh : h = (decodeAction C).id ((decodeAction C).src h) :=
          (isIdentity_iff C h).mpr hh'
        have ht : (decodeAction C).tgt h = (decodeAction C).src h :=
          (congrArg (decodeAction C).tgt eh).trans (hA.tgt_id _)
        have eV : TotalArrow.vertical hG.toIsStrict hA h =
            (decodedTotal C hG hA).id1 ((decodeAction C).src k) :=
          (congrArg (TotalArrow.vertical hG.toIsStrict hA) eh).trans
            ((vertical_id hG.toIsStrict hA _).trans
              (congrArg (decodedTotal C hG hA).id1 (hkh.trans ht).symm))
        exact (congrArg Fin.val (β.compositor_congr (g := TotalArrow.vertical hG.toIsStrict hA k)
          (g' := TotalArrow.vertical hG.toIsStrict hA k) rfl eV hkh
          (hA.tgt_id _).symm)).trans (hN.unit_right _ _)
      | false =>
        exact absurd ((hmc _ _).mpr ⟨Fin.isLt k, Fin.isLt h,
          composable_iff.mpr (congrArg Fin.val hkh), hk', hh'⟩) hmem

/-- **The encoded `b_u(h)` reads `C(ℓ_u(b), V_h)`** (support; ledger L.encoding; H8-13c, l. 31),
for a normal-unit pseudofunctor: otherwise `u` or `h` is an identity, and so is the lift or the
vertical arrow. -/
theorem encode_b (β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus)
    (hN : β.NormalUnit) (u : (decodeBase C).Cell1) (h : (decodeAction C).Arrow)
    (hh : (decodeAction C).over ((decodeAction C).src h) = (decodeBase C).src1 u) :
    ofInt hm (C.tables.b (encode C hG hA β).toRecord (Fin.val u) (Fin.val h)) =
      curryB β u h hh := by
  obtain ⟨-, -, hmb, -, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, hnone, -, -, -, -⟩ := hval (encode C hG hA β).toRecord
  show ofInt hm (C.tables.value _ (Unknown.b (Fin.val u) (Fin.val h))) = _
  by_cases hmem : Unknown.b (Fin.val u) (Fin.val h) ∈ C.tables.coordinates
  · rw [value_encode C hG hA β hmem]
    dsimp only [valueAt]
    rw [dite_eq_left (Fin.isLt u), dite_eq_left (Fin.isLt h),
      dite_eq_left (show C.tables.over (C.tables.src (Fin.val h)) = C.tables.src1 (Fin.val u)
        from congrArg Fin.val hh)]
    exact ofInt_val hm _
  · rw [hnone _ hmem]
    refine ofInt_zero hm ?_
    cases hu' : C.tables.isIdent1 (Fin.val u) with
    | true =>
      have eL : TotalArrow.lift hA u ((decodeAction C).tgt h)
          ((hA.over_src_tgt h).symm.trans hh) =
            (decodedTotal C hG hA).id1 ((decodeAction C).tgt h) :=
        lift_id1 hG.toIsStrict hA u _ _ ((isIdentity1_iff C u).mpr hu')
      exact (congrArg Fin.val (β.compositor_congr (f := TotalArrow.vertical hG.toIsStrict hA h)
        (f' := TotalArrow.vertical hG.toIsStrict hA h) eL rfl rfl
        rfl)).trans (hN.unit_left (TotalArrow.vertical hG.toIsStrict hA h) _)
    | false =>
      cases hh' : C.tables.isIdent (Fin.val h) with
      | true =>
        have eh : h = (decodeAction C).id ((decodeAction C).src h) :=
          (isIdentity_iff C h).mpr hh'
        have ht : (decodeAction C).tgt h = (decodeAction C).src h :=
          (congrArg (decodeAction C).tgt eh).trans (hA.tgt_id _)
        have eV : TotalArrow.vertical hG.toIsStrict hA h =
            (decodedTotal C hG hA).id1 ((decodeAction C).tgt h) :=
          (congrArg (TotalArrow.vertical hG.toIsStrict hA) eh).trans
            ((vertical_id hG.toIsStrict hA _).trans
              (congrArg (decodedTotal C hG hA).id1 ht.symm))
        exact (congrArg Fin.val (β.compositor_congr
          (g := TotalArrow.lift hA u ((decodeAction C).tgt h) ((hA.over_src_tgt h).symm.trans hh))
          (g' := TotalArrow.lift hA u ((decodeAction C).tgt h) ((hA.over_src_tgt h).symm.trans hh))
          rfl eV rfl (hA.tgt_id _).symm)).trans (hN.unit_right _ _)
      | false =>
        exact absurd ((hmb _ _).mpr ⟨Fin.isLt u, Fin.isLt h, hu',
          arrowOver_iff.mpr (congrArg Fin.val hh), hh'⟩) hmem

/-- **The encoded `t_(w,u)(a)` reads `C(ℓ_w(A_u a), ℓ_u(a))`** (support; ledger L.encoding;
H8-13c, l. 33), for a normal-unit pseudofunctor: otherwise `w` or `u` is an identity, and so is
its lift. -/
theorem encode_t (β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus)
    (hN : β.NormalUnit) (w u : (decodeBase C).Cell1) (a : (decodeAction C).Point)
    (hwu : (decodeBase C).src1 w = (decodeBase C).tgt1 u)
    (ha : (decodeAction C).over a = (decodeBase C).src1 u) :
    ofInt hm (C.tables.t (encode C hG hA β).toRecord (Fin.val w) (Fin.val u) (Fin.val a)) =
      curryT β w u a hwu ha := by
  obtain ⟨-, -, -, hmt, -, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, hnone, -, -, -, -⟩ := hval (encode C hG hA β).toRecord
  show ofInt hm (C.tables.value _ (Unknown.t (Fin.val w) (Fin.val u) (Fin.val a))) = _
  by_cases hmem : Unknown.t (Fin.val w) (Fin.val u) (Fin.val a) ∈ C.tables.coordinates
  · rw [value_encode C hG hA β hmem]
    dsimp only [valueAt]
    rw [dite_eq_left (Fin.isLt w), dite_eq_left (Fin.isLt u), dite_eq_left (Fin.isLt a),
      dite_eq_left (show C.tables.src1 (Fin.val w) = C.tables.tgt1 (Fin.val u) from
        congrArg Fin.val hwu),
      dite_eq_left (show C.tables.over (Fin.val a) = C.tables.src1 (Fin.val u) from
        congrArg Fin.val ha)]
    exact ofInt_val hm _
  · rw [hnone _ hmem]
    refine ofInt_zero hm ?_
    cases hw' : C.tables.isIdent1 (Fin.val w) with
    | true =>
      have eL : TotalArrow.lift hA w ((decodeAction C).actPoint u a)
          ((hA.over_actPoint u a ha).trans hwu.symm) = (decodedTotal C hG hA).id1
            ((decodeAction C).tgt (TotalArrow.lift hA u a ha).arrow) :=
        (lift_id1 hG.toIsStrict hA w _ _ ((isIdentity1_iff C w).mpr hw')).trans
          (congrArg (decodedTotal C hG hA).id1 (hA.tgt_id _).symm)
      exact (congrArg Fin.val (β.compositor_congr (f := TotalArrow.lift hA u a ha)
        (f' := TotalArrow.lift hA u a ha) eL rfl (hA.tgt_id _).symm rfl)).trans
        (hN.unit_left (TotalArrow.lift hA u a ha) _)
    | false =>
      cases hu' : C.tables.isIdent1 (Fin.val u) with
      | true =>
        have eu : u = (decodeBase C).id1 ((decodeBase C).src1 u) := (isIdentity1_iff C u).mpr hu'
        have eA : (decodeAction C).actPoint u a = a := by
          rw [eu, ← ha, hA.actPoint_id1]
        have eL : TotalArrow.lift hA u a ha =
            (decodedTotal C hG hA).id1 ((decodeAction C).actPoint u a) :=
          (lift_id1 hG.toIsStrict hA u _ _ eu).trans
            (congrArg (decodedTotal C hG hA).id1 eA.symm)
        exact (congrArg Fin.val (β.compositor_congr
          (g := TotalArrow.lift hA w ((decodeAction C).actPoint u a)
            ((hA.over_actPoint u a ha).trans hwu.symm))
          (g' := TotalArrow.lift hA w ((decodeAction C).actPoint u a)
            ((hA.over_actPoint u a ha).trans hwu.symm))
          rfl eL (hA.tgt_id _).symm (hA.tgt_id _).symm)).trans (hN.unit_right _ _)
      | false =>
        exact absurd ((hmt _ _ _).mpr ⟨Fin.isLt w, Fin.isLt u, Fin.isLt a,
          composable1_iff.mpr (congrArg Fin.val hwu), hw', hu',
          pointOver_iff.mpr (congrArg Fin.val ha)⟩) hmem

/-- **The encoded `z_θ(a)` reads minus the 2-action at `θ̂_a`** (support; ledger L.encoding;
H8-13c, l. 31), for a normal-unit pseudofunctor: otherwise `θ` is an identity 2-cell, and so is
`θ̂_a`. -/
theorem encode_z (β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus)
    (hN : β.NormalUnit) (θ : (decodeBase C).Cell2) (a : (decodeAction C).Point)
    (ha : (decodeAction C).over a = (decodeBase C).src1 ((decodeBase C).src2 θ)) :
    ofInt hm (C.tables.z (encode C hG hA β).toRecord (Fin.val θ) (Fin.val a)) =
      curryZ β θ a ha := by
  obtain ⟨-, -, -, -, hmz, hval⟩ := centralLaws_normalisation_holds C.tables
  obtain ⟨-, hnone, -, -, -, -⟩ := hval (encode C hG hA β).toRecord
  show ofInt hm (C.tables.value _ (Unknown.z (Fin.val θ) (Fin.val a))) = _
  by_cases hmem : Unknown.z (Fin.val θ) (Fin.val a) ∈ C.tables.coordinates
  · rw [value_encode C hG hA β hmem]
    dsimp only [valueAt]
    rw [dite_eq_left (Fin.isLt θ), dite_eq_left (Fin.isLt a),
      dite_eq_left (show C.tables.over (Fin.val a) = C.tables.src1 (C.tables.src2 (Fin.val θ))
        from congrArg Fin.val ha)]
    exact ofInt_val hm _
  · rw [hnone _ hmem]
    refine ofInt_zero hm ?_
    cases hθ' : C.tables.isIdent2 (Fin.val θ) with
    | true =>
      have h0 : (β.action (TotalCell.canonical hG.toIsStrict hA θ a ha)).val = 0 := by
        rw [canonical_id2 hG.toIsStrict hA θ a ha ((isIdentity2_iff C θ).mpr hθ')]
        exact hN.action_id2 _
      have v := val_neg_eqMod (β.action (TotalCell.canonical hG.toIsStrict hA θ a ha))
      rw [h0] at v
      exact val_eq_zero_of_eqMod v
    | false =>
      exact absurd ((hmz _ _).mpr ⟨Fin.isLt θ, Fin.isLt a, hθ',
        pointOver_iff.mpr (congrArg Fin.val ha)⟩) hmem

/-- **Decoding after encoding is the identity on normal-unit, factorisation-normal pseudofunctor
data** (support; ledger L.encoding; H8-13c, l. 39: "curry/uncurry are inverse ON
factorization-normal record data"): by H8-13c's reconstruction
(`centralComparison_reconstruction`) and the encoded accessors. -/
theorem decode_encode (β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus)
    (hN : β.NormalUnit) (hF : β.FactorisationNormal) :
    decode C hG hA hm (encode C hG hA β) = β := by
  apply PseudofunctorData.eq_of_values
  · intro g f h
    show ofInt hm (C.tables.c (encode C hG hA β).toRecord (Fin.val g.arrow)
        (Fin.val ((decodeAction C).actArrow g.cell f.arrow))) +
      ofInt hm (C.tables.b (encode C hG hA β).toRecord (Fin.val g.cell) (Fin.val f.arrow)) +
      ofInt hm (C.tables.t (encode C hG hA β).toRecord (Fin.val g.cell) (Fin.val f.cell)
        (Fin.val f.point)) = β.compositor g f h
    rw [encode_c C hm hG hA β hN _ _ (TotalArrow.arrows_composable hA h),
      encode_b C hm hG hA β hN _ _ (TotalArrow.over_src_of_composable hA h),
      encode_t C hm hG hA β hN _ _ _ (TotalArrow.cells_composable hA h) f.over_point]
    exact (reconstruction_compositor β hN hF g f h).symm
  · intro Θ
    show -ofInt hm (C.tables.z (encode C hG hA β).toRecord (Fin.val Θ.base)
        (Fin.val Θ.source.point)) -
      ofInt hm (C.tables.c (encode C hG hA β).toRecord (Fin.val Θ.target.arrow)
        (Fin.val ((decodeAction C).component Θ.base Θ.source.point))) = β.action Θ
    rw [encode_z C hm hG hA β hN _ _ Θ.over_point,
      encode_c C hm hG hA β hN _ _ (Θ.target_composable hA)]
    exact (reconstruction_action β hN hF Θ).symm

/-- **A choice of numbers below `m` is below `m`** (support; ledger L.encoding). -/
theorem dite_lt {p : Prop} [hp : Decidable p] {m : Nat} {a : p → Nat} {b : ¬p → Nat}
    (ha : ∀ h, a h < m) (hb : ∀ h, b h < m) : dite p a b < m := by
  cases hp with
  | isTrue h => exact ha h
  | isFalse h => exact hb h

include hm in
/-- **Every value of pseudofunctor data is below `m`** (support; ledger L.encoding). -/
theorem valueAt_lt (β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus)
    (x : Unknown) : valueAt C hG hA β x < C.tables.modulus := by
  cases x with
  | c k h =>
    exact dite_lt (fun _ => dite_lt (fun _ => dite_lt (fun _ => Fin.isLt _) (fun _ => hm))
      (fun _ => hm)) (fun _ => hm)
  | b u h =>
    exact dite_lt (fun _ => dite_lt (fun _ => dite_lt (fun _ => Fin.isLt _) (fun _ => hm))
      (fun _ => hm)) (fun _ => hm)
  | t w u p =>
    exact dite_lt (fun _ => dite_lt (fun _ => dite_lt (fun _ => dite_lt (fun _ =>
      dite_lt (fun _ => Fin.isLt _) (fun _ => hm)) (fun _ => hm)) (fun _ => hm))
      (fun _ => hm)) (fun _ => hm)
  | z θ p =>
    exact dite_lt (fun _ => dite_lt (fun _ => dite_lt (fun _ => Fin.isLt _) (fun _ => hm))
      (fun _ => hm)) (fun _ => hm)

include hm in
/-- **The encoding is in range** (support; ledger L.encoding). -/
theorem isRecord_encode (β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus) :
    C.tables.IsRecord (encode C hG hA β).toRecord := by
  intro i hi
  show (if h : i < C.tables.coordinates.length then
    valueAt C hG hA β (C.tables.coordinates.get ⟨i, h⟩) else 0) < C.tables.modulus
  rw [dite_eq_left hi]
  exact valueAt_lt C hm hG hA β _

end Encoding

end CentralComparison

/-! ## The statements, proved -/

section Holds

open CentralLaws CentralTables CentralBundles CentralTwoCategories CentralComparison

/-- **(1a) The decoded operations are the tables' entries, proved** (generated; ledger G1.rel,
given L.encoding): `centralComparison_decode`. Each type and each operation is the tables' entry
by definition. No axiom of choice. -/
theorem centralComparison_decode_holds : centralComparison_decode := fun _ =>
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- **(1b) The laws, against the independent definitions, both ways, proved** (generated; ledger
G1.rel, given L.encoding): `centralComparison_laws`. The decoded base and action satisfy the
independent laws iff #544's three groups of each hold (`CentralComparison.decodeBase_of_strict`,
`CentralComparison.strict_of_decodeBase`, `CentralComparison.decodeAction_of_strict`,
`CentralComparison.strict_of_decodeAction`); so both do iff `StrictLaws` holds. No axiom of
choice. -/
theorem centralComparison_laws_holds : centralComparison_laws := fun C =>
  have hB : (decodeBase C).IsStrictTwoGroupoid ↔
      CellsStrict C.tables ∧ VerticalStrict C.tables ∧ HorizontalStrict C.tables :=
    ⟨strict_of_decodeBase C, fun ⟨h1, h2, h3⟩ => decodeBase_of_strict C h1 h2 h3⟩
  have hA : (decodeAction C).IsStrict ↔
      FibresStrict C.tables ∧ ActionStrict C.tables ∧ ComponentsStrict C.tables :=
    ⟨strict_of_decodeAction C, fun ⟨h1, h2, h3⟩ => decodeAction_of_strict C h1 h2 h3⟩
  ⟨hB, hA, by
    rw [hB, hA]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ => ⟨h1, h2, h3, h4, h5, h6⟩,
      fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩⟩⟩

/-- **(1c) The record's coordinates are the categorical indices, proved** (generated; ledger
G1.rel, given L.encoding): `centralComparison_coordinates`. #540's characterisation of the
coordinates (`centralLaws_normalisation`), read at the decoded cells, with #540's identity tests
as `CentralTwoCategories`' identities at well-formed tables
(`CentralComparison.not_isIdentity_iff` and its companions). No axiom of choice. -/
theorem centralComparison_coordinates_holds : centralComparison_coordinates := fun C => by
  obtain ⟨-, hc, hb, ht, hz, -⟩ := centralLaws_normalisation_holds C.tables
  refine ⟨fun k h => ?_, fun u h => ?_, fun w u p => ?_, fun θ p => ?_⟩
  · rw [hc]
    constructor
    · rintro ⟨hk, hh, hkh, nk, nh⟩
      exact ⟨⟨k, hk⟩, ⟨h, hh⟩, rfl, rfl, Fin.ext (composable_iff.mp hkh),
        (not_isIdentity_iff C ⟨k, hk⟩).mpr nk, (not_isIdentity_iff C ⟨h, hh⟩).mpr nh⟩
    · rintro ⟨k', h', rfl, rfl, hkh, nk, nh⟩
      exact ⟨Fin.isLt k', Fin.isLt h', composable_iff.mpr (congrArg Fin.val hkh),
        (not_isIdentity_iff C k').mp nk, (not_isIdentity_iff C h').mp nh⟩
  · rw [hb]
    constructor
    · rintro ⟨hu, hh, nu, ho, nh⟩
      exact ⟨⟨u, hu⟩, ⟨h, hh⟩, rfl, rfl, Fin.ext (arrowOver_iff.mp ho),
        (not_isIdentity1_iff C ⟨u, hu⟩).mpr nu, (not_isIdentity_iff C ⟨h, hh⟩).mpr nh⟩
    · rintro ⟨u', h', rfl, rfl, ho, nu, nh⟩
      exact ⟨Fin.isLt u', Fin.isLt h', (not_isIdentity1_iff C u').mp nu,
        arrowOver_iff.mpr (congrArg Fin.val ho), (not_isIdentity_iff C h').mp nh⟩
  · rw [ht]
    constructor
    · rintro ⟨hw, hu, hp, hwu, nw, nu, ho⟩
      exact ⟨⟨w, hw⟩, ⟨u, hu⟩, ⟨p, hp⟩, rfl, rfl, rfl, Fin.ext (composable1_iff.mp hwu),
        Fin.ext (pointOver_iff.mp ho), (not_isIdentity1_iff C ⟨w, hw⟩).mpr nw,
        (not_isIdentity1_iff C ⟨u, hu⟩).mpr nu⟩
    · rintro ⟨w', u', p', rfl, rfl, rfl, hwu, ho, nw, nu⟩
      exact ⟨Fin.isLt w', Fin.isLt u', Fin.isLt p', composable1_iff.mpr (congrArg Fin.val hwu),
        (not_isIdentity1_iff C w').mp nw, (not_isIdentity1_iff C u').mp nu,
        pointOver_iff.mpr (congrArg Fin.val ho)⟩
  · rw [hz]
    constructor
    · rintro ⟨hθ, hp, nθ, ho⟩
      exact ⟨⟨θ, hθ⟩, ⟨p, hp⟩, rfl, rfl, Fin.ext (pointOver_iff.mp ho),
        (not_isIdentity2_iff C ⟨θ, hθ⟩).mpr nθ⟩
    · rintro ⟨θ', p', rfl, rfl, ho, nθ⟩
      exact ⟨Fin.isLt θ', Fin.isLt p', (not_isIdentity2_iff C θ').mp nθ,
        pointOver_iff.mpr (congrArg Fin.val ho)⟩

/-- **(2) The total category is a strict 2-groupoid with groupoid fibres, proved** (generated;
ledger G1.rel, given L.encoding): `centralComparison_total`. `B²(Z/m)` and the total category
are strict 2-groupoids (`bTwo_isStrictTwoGroupoid`, `total_isStrictTwoGroupoid`), the projection
is strict, the vertical arrows are the fibres (`vertical_comp`, `vertical_id`, `eq_vertical`), and
at checked tables with `StrictLaws` the decoded data has its laws (`centralComparison_laws`). No
axiom of choice. -/
theorem centralComparison_total_holds : centralComparison_total :=
  ⟨fun m hm => bTwo_isStrictTwoGroupoid m hm,
    fun _ _ _ _ _ hG hA =>
      ⟨total_isStrictTwoGroupoid hG hA,
        fun g f h => total_comp1_cell hG.toIsStrict hA g f h,
        fun _ => rfl,
        fun _ => rfl,
        fun η θ h => total_vcomp_base hG.toIsStrict hA η θ h,
        fun φ θ h => total_hcomp_base hG.toIsStrict hA φ θ h,
        fun k h hkh => vertical_comp hG.toIsStrict hA k h hkh,
        fun a => vertical_id hG.toIsStrict hA a,
        fun _ _ he => congrArg TotalArrow.arrow he,
        fun f hf => eq_vertical hG.toIsStrict hA f hf⟩,
    fun C hS =>
      have h := (centralComparison_laws_holds C).2.2.mpr hS
      ⟨h.1, h.2, total_isStrictTwoGroupoid h.1 h.2⟩⟩

/-- **(2) The canonical factorisation and the lifting of 2-cells, proved** (generated; ledger
G1.rel, given L.encoding): `centralComparison_factorisation`, by `factor`, `factor_unique`,
`lift_source` and `lift_target`. No axiom of choice. -/
theorem centralComparison_factorisation_holds : centralComparison_factorisation :=
  fun _ _ _ _ _ hG hA =>
    ⟨fun f => factor hG.toIsStrict hA f,
      fun f h u a ha hc he => factor_unique hG.toIsStrict hA f h u a ha hc he,
      fun θ f hf => lift_source hG.toIsStrict hA θ f hf,
      fun θ g hg => lift_target hG.toIsStrict hA θ g hg⟩

/-- **(3) A factorisation-normal pseudofunctor is its reconstruction, proved** (generated; ledger
G1.rel, given L.encoding): `centralComparison_reconstruction`. H8-13c's two formulas,
`reconstruction_compositor` and `reconstruction_action`, from the independent laws alone. No
axiom of choice. -/
theorem centralComparison_reconstruction_holds : centralComparison_reconstruction :=
  fun _ _ _ _ _ _ _ _ β hN hF =>
    ⟨fun g f h => reconstruction_compositor β hN hF g f h,
      fun Θ => reconstruction_action β hN hF Θ⟩

/-- **(3) Admitted codes and factorisation-normal pseudofunctors, by explicit encoding and
decoding, proved** (generated; ledger G1.rel, given S0.* and L.encoding; the review of #556,
item 6): `centralComparison_equivalence`. The seven laws give a normal-unit decoding
(`CentralComparison.normalUnit_of_laws`: each pseudofunctor law reduces, through the value
lemmas, to integer congruences closed by the laws), and a normal-unit decoding gives the seven laws
(`CentralComparison.laws_of_normalUnit`: each law is one pseudofunctor law at canonical cells);
every decoding is factorisation-normal (`CentralComparison.factorisationNormal_decode`);
admission is a record in range with the seven laws (#556's `CentralBundles.admitted_value_iff`,
the clause of `centralBundles_classes` that uses no choice); encoding after decoding is the
identity on codes in range (`CentralComparison.encode_decode`), and decoding after encoding on
normal-unit, factorisation-normal data (`CentralComparison.decode_encode`, through H8-13c's
reconstruction). No axiom of choice. -/
theorem centralComparison_equivalence_holds : centralComparison_equivalence := by
  intro C hm hG hA
  have hclass : ∀ c : Code C.tables,
      c.Admitted ↔ C.tables.IsRecord c.toRecord ∧ C.tables.Laws c.toRecord :=
    fun c => CentralBundles.admitted_value_iff C.tables c.toRecord
  refine ⟨fun c => ⟨normalUnit_of_laws C hm hG hA c, laws_of_normalUnit C hm hG hA c⟩,
    factorisationNormal_decode C hm hG hA, fun c => ?_, fun c hc => encode_decode C hm hG hA c hc,
    fun β hN hF => ⟨?_, decode_encode C hm hG hA β hN hF⟩⟩
  · rw [hclass c]
    exact ⟨fun ⟨hr, hl⟩ => ⟨hr, normalUnit_of_laws C hm hG hA c hl,
        factorisationNormal_decode C hm hG hA c⟩,
      fun ⟨hr, hn, _⟩ => ⟨hr, laws_of_normalUnit C hm hG hA c hn⟩⟩
  · rw [hclass]
    refine ⟨isRecord_encode C hm hG hA β, laws_of_normalUnit C hm hG hA _ ?_⟩
    rw [decode_encode C hm hG hA β hN hF]
    exact hN
end Holds

end TranscendentalSyntax.MLL.CaseTyped
