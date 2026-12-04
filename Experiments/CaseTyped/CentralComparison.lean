import Experiments.CaseTyped.CentralTwoCategories
import Experiments.CaseTyped.CentralBundles
import Experiments.CaseTyped.CentralFixtures

/-!
# R_c⁺: the central tables decoded and compared with independent categorical data, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the statement-first specification of the
decisive H8 gate that the review of #556 sets (review 6177271465, items 5 and 6): the supplied
central tables, checked, decoded as a strict finite 2-groupoid with a strict action on groupoids,
and compared with the independently defined data of `CaseTyped.CentralTwoCategories`. Every target
and every fixture is a `def … : Prop`, stated here before any proof: the targets are proved in
`CaseTyped.CentralComparisonProofs`, and the fixtures in `CaseTyped.CentralComparisonCalibration`,
which nothing imports. No existing module or statement changes.

**Three things are kept apart.**
- *The independent data*, `CaseTyped.CentralTwoCategories`'s: strict 2-groupoids, strict actions,
  the total category, `B²(Z/m)`, normal-unit and factorisation-normal pseudofunctors, icons,
  currying and uncurrying, normalisation and strict base change. Nothing there reads a table.
- *The tables*, #540's to #556's: `Checked` (#556) carries `WellFormed`, and `StrictLaws` and a
  positive modulus are hypotheses apart; the seven laws on records (#540), the codes, their
  admission and their restriction along carriers (#556).
- *The comparison*, this module's: the decoding of checked tables as independent data, and the
  encoding and decoding between codes and pseudofunctor data.

**What it defines.** All in the namespace `CentralComparison`.
- *The decoding* (`decodeBase`, `decodeAction`): at checked tables, the objects, 1-cells, 2-cells,
  points and arrows are the numbers below their declared sizes, `Fin`, and every operation is the
  tables' entry; well-formedness puts each entry in its range. `decodedTotal` is the total
  category of the decoded data, given its laws.
- *Codes to pseudofunctor data* (`ofInt`, `decode`): a code's values read as `Z/m`, put into
  H8-13c's reconstruction formulas (`CentralTwoCategories.uncurry`) through #540's accessors, at
  the decoded indices.
- *Pseudofunctor data to codes* (`valueAt`, `encode`): at each coordinate, the value of H8-13c's
  currying (`CentralTwoCategories.curryC` and its three companions) at the decoded indices.
- *Carriers to strict maps* (`decodeMap`): a carrier of #556, with #549's induced map on objects.
- *The fixtures' data*: H8-13d's splitting tables (`splitting`), the class of a fibre cocycle
  (`FibreClass`); H8-12e's mixed tables (`mixed`); and a coboundary's code
  (`coboundaryValue`, `coboundaryCode`), the admitted codes chosen at #552's tables.

**What it states.** Each a `Prop`; none is proved here. The seven of 1 to 3 are proved in
`CaseTyped.CentralComparisonProofs`, each by its `_holds` theorem, and the two of 4 in
`CaseTyped.CentralComparisonGate`.
1. *The decoding* (the review's item 6, first sentence).
   - `centralComparison_decode`: every operation of the decoded data is the tables' entry, and the
     carriers are the declared ranges.
   - `centralComparison_laws`: at checked tables, the decoded data satisfies the independent laws
     iff the tables satisfy `StrictLaws`, group by group, both ways.
   - `centralComparison_coordinates`: the record's coordinates are, under the decoding, the
     categorical indices, both ways.
2. *The total category* (the review's item 6, second sentence).
   - `centralComparison_total`: `B²(Z/m)` is a strict 2-groupoid; `∫_Γ A` is a strict 2-groupoid,
     strictly over `Γ`, with the fibres as its vertical arrows; and at checked tables with
     `StrictLaws`, so is the decoded one.
   - `centralComparison_factorisation`: every arrow is `V_h ∘ ℓ_u(a)`, uniquely; every 2-cell
     with its source lift has a unique target lift, and with its target lift a unique source lift.
3. *The comparison* (the review's item 6, third sentence).
   - `centralComparison_reconstruction`: a normal-unit, factorisation-normal pseudofunctor is given
     by H8-13c's formulas in its own curried values.
   - `centralComparison_equivalence`: at checked tables with the decoded laws and `m > 0`, the
     seven laws of a code are the normal-unit laws of its decoding, which is always
     factorisation-normal; a code is admitted iff it is in range and its decoding is a normal-unit,
     factorisation-normal pseudofunctor; encoding after decoding is the identity on codes in range;
     and decoding after encoding is the identity on normal-unit, factorisation-normal
     pseudofunctors, whose codes are admitted.
4. *Normalisation and base change* (the review's item 6, two remaining sentences).
   - `centralComparison_normalisation`: `N β` is normal-unit and factorisation-normal, `B` is an
     icon `N β ⇒ β` with the inverse icon `−B`, `N` fixes the factorisation-normal ones and
     `N (N β) = N β`; and at checked tables, decoding after encoding `N β` gives `N β`.
   - `centralComparison_baseChange`: a strict map of actions induces a strict functor `σ⁺` of
     total categories that keeps the canonical cells; `β ∘ σ⁺` keeps both normalisations and
     `N (β ∘ σ⁺) = (N β) ∘ σ⁺`; and at checked tables, a carrier that commutes decodes to a strict
     map, along which encoding `β ∘ σ⁺` is restricting the encoding of `β`.

**The fixtures,** each a `Prop`; `CaseTyped.CentralComparisonCalibration` proves the first,
`CaseTyped.CentralComparisonGateCalibration` proves `fixtureSplittingThree` and `fixtureSlices`, and
`CaseTyped.CentralComparisonMixedCalibration` proves `fixtureMixed`.
- `CentralComparison.fixtureSplittingTwo` and `CentralComparison.fixtureSplittingThree`: H8-13d's
  splitting obstruction, the numbers of factorisation-normal pseudofunctors over each fibre class.
- `CentralComparison.fixtureMixed`: H8-12e's mixed cocycle.
- `CentralComparison.fixtureSlices`: an admitted code at each of #552's three tables, decoded and
  encoded back.

**The numbers, and their standing.** [hand] is H8-13's or H8-12's Python, as the records report it;
a number is [Lean] once its fixture's `_holds` theorem is proved.
- H8-13d, l. 53: `[2, 2]` at `ε = 0` and `[2, 0]` at `ε = 1` for `C2` [Lean]; `[3, 3, 3]` and
  `[3, 0, 0]` for `C3` [Lean].
- H8-12e, l. 31: 512 normal-unit cochains, 16 cocycles, and 8 factorisation-normal forms, each with
  two cocycles over it. [Lean]

**Source contract.**
- The review of #556 (review 6177271465), items 5 and 6, the brief's quotation; and its item 4:
  "strictCategory … is a legitimate ordinary category of checked tables and strict carriers. It is
  not a 2-category, its objects need not be groupoids, its maps have not been identified with
  strict 2-functors, and it includes modulus zero."
- H8-13 (#58 record 7341828593), §b–§d, ll. 15–43; H8-12 (#58 record 7341647813), §e, ll. 21–23;
  H8-15 (#58 record 7342327667), §b, ll. 15–25.
- `CaseTyped.CentralTwoCategories`: every independent definition.
- `CaseTyped.CentralLaws` (#540): `Tables`, its readers, `Tables.coordinates`, the accessors
  `Tables.c`, `Tables.b`, `Tables.t`, `Tables.z`, `Tables.IsRecord` and `Tables.Laws`.
- `CaseTyped.CentralTables` (#544): `objects`, `WellFormed`, `StrictLaws` and its six groups.
  `CaseTyped.CentralTableProofs`: the ranges `CentralTables.WellFormed.src1_lt` and its companions,
  which the decoding's definitions read, as #556's `check` reads `validate_iff`.
- `CaseTyped.CentralBundles` (#556): `Checked`, `check`, `Carrier`, `extendByZero`, `Code`,
  `Code.toRecord`, `Code.Admitted`, `Carrier.Commutes` and `Carrier.restrict`.
- `CaseTyped.CentralStrictMaps` (#549): `objectMap`, the map on objects of a carrier.
- `CaseTyped.CentralFixtures` (#552): the tables `translation`, `symmetric` and `semidirect`.

**What is not claimed.**
- Any proof in this module, beyond the ranges that the decoding's definitions read.
- That a strict carrier is a strict 2-functor in general: `centralComparison_baseChange` says that
  one that commutes decodes to a strict map of the decoded data, at checked tables, and nothing of
  #556's `strictCategory`, which stays an ordinary category including modulus zero.
- A comparison of mapping bicategories on transformations of names; anything for an arbitrary
  target `W`; a classification up to icons or cohomology; a quotient by icons.
- Stellar execution: the comparison is of supplied tables, records and categorical data.
- Anything about dependent or higher types, identity types or univalence. It closes none of C3,
  B1.5 or H8.

**Choices made here,** where the sources leave something open.
- *The laws of the decoded data are hypotheses* of the comparison's statements, as the independent
  structures' laws are, and `centralComparison_laws` makes them equivalent to `StrictLaws` at
  checked tables: so each statement is about the decoded data of checked tables with `StrictLaws`.
  The total category needs them to be built, and a definition cannot assume what a target states.
- *`Z/m` is `Fin m`*, the reading at `m > 0`; a code's value is read modulo `m` (`ofInt`).
- *Encoding reads the coordinates only*, through `valueAt`, which is `0` at an ill-typed unknown;
  decoding reads #540's accessors, which are `0` at a normalised unknown.
- *The map on objects of a carrier is #549's `objectMap`*; a carrier has no component on objects.

**Choice.** No declaration of this module uses `Classical.choice`.

**Ledger** (plan §4). Scope: base. Supplied here: the decoding, `ofInt`, `decode`, `valueAt`,
`encode`, `decodeMap` (L.encoding). Generated here: the nine statements (G1.rel, given
L.encoding; the equivalence given S0.* and L.encoding, as it reads admission), lean target until
each is proved: seven are, by `CaseTyped.CentralComparisonProofs`, and the two of 4, by
`CaseTyped.CentralComparisonGate`.
Calibration: the fixtures' tables and codes and `FibreClass` (L.encoding; lean target, as fixture
data), and the fixtures with `SplittingCounts` and `SliceAt` (G1.rel, given S0.* and L.encoding;
lean target until proved: `CaseTyped.CentralComparisonCalibration` proves `fixtureSplittingTwo`,
`CaseTyped.CentralComparisonGateCalibration` `fixtureSplittingThree` and `fixtureSlices`, and
`CaseTyped.CentralComparisonMixedCalibration` `fixtureMixed`).

**Imports.** `CaseTyped.CentralTwoCategories`, the independent data. `CaseTyped.CentralBundles`
(#556), for `Checked`, `Code`, `Carrier` and the restriction, and through it #540's to #549's
tables, laws and maps, and #544's range lemmas. `CaseTyped.CentralFixtures` (#552), for its three
tables. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralComparison

open CentralLaws CentralTables CentralBundles CentralTwoCategories

/-! ## 1. The decoding -/

/-- **The base of checked tables, decoded** (supplied; ledger L.encoding; the review of #556,
review 6177271465, item 6: "decode the finite tables as a strict finite 2-groupoid"): the objects,
1-cells and 2-cells are the numbers below the declared sizes, and every operation is the tables'
entry, in range by well-formedness. Its laws are a hypothesis, equivalent to the first three
groups of `CentralTables.StrictLaws` (`centralComparison_laws`). -/
def decodeBase (C : Checked) : TwoCategoryData where
  Obj := Fin (objects C.tables)
  Cell1 := Fin C.tables.cells1
  Cell2 := Fin C.tables.cells2
  src1 u := ⟨C.tables.src1 (Fin.val u), C.wellFormed.src1_lt (Fin.isLt u)⟩
  tgt1 u := ⟨C.tables.tgt1 (Fin.val u), C.wellFormed.tgt1_lt (Fin.isLt u)⟩
  id1 x := ⟨C.tables.ident1 (Fin.val x), C.wellFormed.ident1_lt (Fin.isLt x)⟩
  comp1 w u := ⟨C.tables.comp1 (Fin.val w) (Fin.val u),
    C.wellFormed.comp1_lt (Fin.isLt w) (Fin.isLt u)⟩
  src2 θ := ⟨C.tables.src2 (Fin.val θ), C.wellFormed.src2_lt (Fin.isLt θ)⟩
  tgt2 θ := ⟨C.tables.tgt2 (Fin.val θ), C.wellFormed.tgt2_lt (Fin.isLt θ)⟩
  id2 u := ⟨C.tables.ident2 (Fin.val u), C.wellFormed.ident2_lt (Fin.isLt u)⟩
  vcomp η θ := ⟨C.tables.vcomp (Fin.val η) (Fin.val θ),
    C.wellFormed.vcomp_lt (Fin.isLt η) (Fin.isLt θ)⟩
  hcomp η θ := ⟨C.tables.hcomp (Fin.val η) (Fin.val θ),
    C.wellFormed.hcomp_lt (Fin.isLt η) (Fin.isLt θ)⟩

/-- **The action of checked tables, decoded** (supplied; ledger L.encoding; the review of #556,
item 6: "a strict groupoid-valued action"): the points and arrows are the numbers below the
declared sizes, and every operation is the tables' entry. Its laws are a hypothesis, equivalent to
the last three groups of `CentralTables.StrictLaws` (`centralComparison_laws`). -/
def decodeAction (C : Checked) : ActionData (decodeBase C) where
  Point := Fin C.tables.points
  Arrow := Fin C.tables.arrows
  over a := ⟨C.tables.over (Fin.val a), C.wellFormed.over_lt (Fin.isLt a)⟩
  src h := ⟨C.tables.src (Fin.val h), C.wellFormed.src_lt (Fin.isLt h)⟩
  tgt h := ⟨C.tables.tgt (Fin.val h), C.wellFormed.tgt_lt (Fin.isLt h)⟩
  id a := ⟨C.tables.ident (Fin.val a), C.wellFormed.ident_lt (Fin.isLt a)⟩
  comp k h := ⟨C.tables.comp (Fin.val k) (Fin.val h),
    C.wellFormed.comp_lt (Fin.isLt k) (Fin.isLt h)⟩
  actPoint u a := ⟨C.tables.actObj (Fin.val u) (Fin.val a),
    C.wellFormed.actObj_lt (Fin.isLt u) (Fin.isLt a)⟩
  actArrow u h := ⟨C.tables.actArr (Fin.val u) (Fin.val h),
    C.wellFormed.actArr_lt (Fin.isLt u) (Fin.isLt h)⟩
  component θ a := ⟨C.tables.actCell (Fin.val θ) (Fin.val a),
    C.wellFormed.actCell_lt (Fin.isLt θ) (Fin.isLt a)⟩

/-- **Decoded 1-cells have decidable equality** (supplied; ledger L.encoding): that of `Fin`. -/
instance decEqCell1 (C : Checked) : DecidableEq (decodeBase C).Cell1 :=
  inferInstanceAs (DecidableEq (Fin C.tables.cells1))

/-- **Decoded points have decidable equality** (supplied; ledger L.encoding): that of `Fin`. -/
instance decEqPoint (C : Checked) : DecidableEq (decodeAction C).Point :=
  inferInstanceAs (DecidableEq (Fin C.tables.points))

/-- **Decoded arrows have decidable equality** (supplied; ledger L.encoding): that of `Fin`. -/
instance decEqArrow (C : Checked) : DecidableEq (decodeAction C).Arrow :=
  inferInstanceAs (DecidableEq (Fin C.tables.arrows))

/-- **The total category of the decoded data** (supplied; ledger L.encoding; H8-13c, l. 29,
"T=∫_Γ A"): `CentralTwoCategories.total` of the decoding, given the decoded laws. -/
abbrev decodedTotal (C : Checked) (hG : (decodeBase C).IsStrictTwoGroupoid)
    (hA : (decodeAction C).IsStrict) : TwoCategoryData :=
  total (decodeBase C) (decodeAction C) hG.toIsStrict hA

/-! ## 2. Codes and pseudofunctor data -/

/-- **An integer read in `Z/m`** (supplied; ledger L.encoding): its remainder modulo `m > 0`, a
number below `m`. -/
def ofInt {m : Nat} (hm : 0 < m) (x : Int) : Fin m :=
  ⟨(x % (m : Int)).toNat, (Int.toNat_lt (Int.emod_nonneg x (by omega))).mpr
    (Int.emod_lt_of_pos x (by omega))⟩

/-- **The pseudofunctor data of a code** (supplied; ledger L.encoding; #58 record 7341828593,
H8-13c, ll. 36 and 38; the review of #556, item 6: "explicit encode/decode"): H8-13c's
reconstruction formulas (`CentralTwoCategories.uncurry`) with the code's values, read in `Z/m` by
#540's accessors at the decoded indices: `C((w,k),(u,h)) = c(k, A_w h) + b_w(h) + t_(w,u)(a)` and
`L(θ) = −z_θ(a) − c(k, (A_θ)_a)`, an accessor reading `0` at a normalised unknown. Defined on every
code; that it is a pseudofunctor is `centralComparison_equivalence`. -/
def decode (C : Checked) (hG : (decodeBase C).IsStrictTwoGroupoid)
    (hA : (decodeAction C).IsStrict) (hm : 0 < C.tables.modulus) (c : Code C.tables) :
    PseudofunctorData (decodedTotal C hG hA) C.tables.modulus :=
  uncurry (fun k h => ofInt hm (C.tables.c c.toRecord (Fin.val k) (Fin.val h)))
    (fun u h => ofInt hm (C.tables.b c.toRecord (Fin.val u) (Fin.val h)))
    (fun w u p => ofInt hm (C.tables.t c.toRecord (Fin.val w) (Fin.val u) (Fin.val p)))
    (fun θ p => ofInt hm (C.tables.z c.toRecord (Fin.val θ) (Fin.val p)))

/-- **The value of pseudofunctor data at an unknown** (supplied; ledger L.encoding; H8-13c, l. 31:
"c_x restriction of C_N", "b_u(h)=C_N(L_u(b),V_h)"; l. 33, "t=C_N(L_w,L_u)"; the review of #556,
item 6, via the brief, "c_x(k, h) = C(V_k, V_h)"): H8-13c's currying at the decoded indices,
`CentralTwoCategories.curryC`, `curryB`, `curryT` and `curryZ`, as a number below `m`; and `0` at
an unknown that is not well-typed, whose indices name no cells. -/
def valueAt (C : Checked) (hG : (decodeBase C).IsStrictTwoGroupoid)
    (hA : (decodeAction C).IsStrict) {m : Nat} (β : PseudofunctorData (decodedTotal C hG hA) m) :
    Unknown → Nat
  | .c k h =>
      if hk : k < C.tables.arrows then
        if hh : h < C.tables.arrows then
          if hkh : C.tables.src k = C.tables.tgt h then
            (curryC β ⟨k, hk⟩ ⟨h, hh⟩ (Fin.ext hkh)).val
          else 0
        else 0
      else 0
  | .b u h =>
      if hu : u < C.tables.cells1 then
        if hh : h < C.tables.arrows then
          if ho : C.tables.over (C.tables.src h) = C.tables.src1 u then
            (curryB β ⟨u, hu⟩ ⟨h, hh⟩ (Fin.ext ho)).val
          else 0
        else 0
      else 0
  | .t w u p =>
      if hw : w < C.tables.cells1 then
        if hu : u < C.tables.cells1 then
          if hp : p < C.tables.points then
            if hwu : C.tables.src1 w = C.tables.tgt1 u then
              if ho : C.tables.over p = C.tables.src1 u then
                (curryT β ⟨w, hw⟩ ⟨u, hu⟩ ⟨p, hp⟩ (Fin.ext hwu) (Fin.ext ho)).val
              else 0
            else 0
          else 0
        else 0
      else 0
  | .z θ p =>
      if hθ : θ < C.tables.cells2 then
        if hp : p < C.tables.points then
          if ho : C.tables.over p = C.tables.src1 (C.tables.src2 θ) then
            (curryZ β ⟨θ, hθ⟩ ⟨p, hp⟩ (Fin.ext ho)).val
          else 0
        else 0
      else 0

/-- **The code of pseudofunctor data** (supplied; ledger L.encoding; H8-13c, l. 39: "curry"; the
review of #556, item 6: "explicit encode/decode"): at each coordinate, `valueAt` of its unknown. -/
def encode (C : Checked) (hG : (decodeBase C).IsStrictTwoGroupoid)
    (hA : (decodeAction C).IsStrict) {m : Nat} (β : PseudofunctorData (decodedTotal C hG hA) m) :
    Code C.tables :=
  fun j => valueAt C hG hA β (C.tables.coordinates.get j)

/-- **A carrier, decoded** (supplied; ledger L.encoding; the review of #556, item 6: "strict base
change via induced total functors"): the carrier's four components, and on objects #549's
`CentralStrictMaps.objectMap`, the source of the image of the identity 1-cell, in range at checked
tables. That it is a strict map of the decoded data when the carrier commutes is part of
`centralComparison_baseChange`, proved in `CaseTyped.CentralComparisonGate`. -/
def decodeMap {Δ Γ : Checked} (φ : Carrier Δ.tables Γ.tables) :
    StrictMapData (decodeAction Δ) (decodeAction Γ) where
  obj x := ⟨CentralStrictMaps.objectMap φ.total Δ.tables Γ.tables (Fin.val x), by
    show Γ.tables.src1 (extendByZero φ.one (Δ.tables.ident1 (Fin.val x))) < objects Γ.tables
    unfold extendByZero
    rw [dite_eq_left (Δ.wellFormed.ident1_lt (Fin.isLt x))]
    exact Γ.wellFormed.src1_lt (Fin.isLt _)⟩
  cell1 := φ.one
  cell2 := φ.two
  point := φ.point
  arrow := φ.arrow

end CentralComparison

/-! ## The statements

Each is a `Prop`, stated here before any proof; `CaseTyped.CentralComparisonProofs` proves them,
each by its `_holds` theorem. Each says which data and which equality it states. -/

section Statements

open CentralLaws CentralTables CentralBundles CentralTwoCategories CentralComparison

/-- **(1a) The decoded operations are the tables' entries** (generated; ledger G1.rel, given
L.encoding; the review of #556, item 6: "Every operation of the decoded data equals the tables'
entry"): at checked tables, the decoded carriers are the declared ranges, *equalities of types*,
and each of the seventeen operations is the entry of its table at the indices, *equalities of
numbers*. No strict law is used.

*Proved* in `CaseTyped.CentralComparisonProofs`, by `centralComparison_decode_holds`. -/
def centralComparison_decode : Prop :=
  ∀ C : Checked,
    (decodeBase C).Obj = Fin (objects C.tables) ∧ (decodeBase C).Cell1 = Fin C.tables.cells1 ∧
    (decodeBase C).Cell2 = Fin C.tables.cells2 ∧ (decodeAction C).Point = Fin C.tables.points ∧
    (decodeAction C).Arrow = Fin C.tables.arrows ∧
    (∀ u : (decodeBase C).Cell1, Fin.val ((decodeBase C).src1 u) = C.tables.src1 (Fin.val u)) ∧
    (∀ u : (decodeBase C).Cell1, Fin.val ((decodeBase C).tgt1 u) = C.tables.tgt1 (Fin.val u)) ∧
    (∀ x : (decodeBase C).Obj, Fin.val ((decodeBase C).id1 x) = C.tables.ident1 (Fin.val x)) ∧
    (∀ w u : (decodeBase C).Cell1,
      Fin.val ((decodeBase C).comp1 w u) = C.tables.comp1 (Fin.val w) (Fin.val u)) ∧
    (∀ θ : (decodeBase C).Cell2, Fin.val ((decodeBase C).src2 θ) = C.tables.src2 (Fin.val θ)) ∧
    (∀ θ : (decodeBase C).Cell2, Fin.val ((decodeBase C).tgt2 θ) = C.tables.tgt2 (Fin.val θ)) ∧
    (∀ u : (decodeBase C).Cell1, Fin.val ((decodeBase C).id2 u) = C.tables.ident2 (Fin.val u)) ∧
    (∀ η θ : (decodeBase C).Cell2,
      Fin.val ((decodeBase C).vcomp η θ) = C.tables.vcomp (Fin.val η) (Fin.val θ)) ∧
    (∀ η θ : (decodeBase C).Cell2,
      Fin.val ((decodeBase C).hcomp η θ) = C.tables.hcomp (Fin.val η) (Fin.val θ)) ∧
    (∀ a : (decodeAction C).Point,
      Fin.val ((decodeAction C).over a) = C.tables.over (Fin.val a)) ∧
    (∀ h : (decodeAction C).Arrow, Fin.val ((decodeAction C).src h) = C.tables.src (Fin.val h)) ∧
    (∀ h : (decodeAction C).Arrow, Fin.val ((decodeAction C).tgt h) = C.tables.tgt (Fin.val h)) ∧
    (∀ a : (decodeAction C).Point,
      Fin.val ((decodeAction C).id a) = C.tables.ident (Fin.val a)) ∧
    (∀ k h : (decodeAction C).Arrow,
      Fin.val ((decodeAction C).comp k h) = C.tables.comp (Fin.val k) (Fin.val h)) ∧
    (∀ (u : (decodeBase C).Cell1) (a : (decodeAction C).Point),
      Fin.val ((decodeAction C).actPoint u a) = C.tables.actObj (Fin.val u) (Fin.val a)) ∧
    (∀ (u : (decodeBase C).Cell1) (h : (decodeAction C).Arrow),
      Fin.val ((decodeAction C).actArrow u h) = C.tables.actArr (Fin.val u) (Fin.val h)) ∧
    (∀ (θ : (decodeBase C).Cell2) (a : (decodeAction C).Point),
      Fin.val ((decodeAction C).component θ a) = C.tables.actCell (Fin.val θ) (Fin.val a))

/-- **(1b) The laws, against the independent definitions, both ways** (generated; ledger G1.rel,
given L.encoding; the review of #556, item 6: "verify the exact table/map laws against
independently defined categorical data"): at checked tables,
- the decoded base is a strict 2-groupoid (`TwoCategoryData.IsStrictTwoGroupoid`) iff the tables
  satisfy #544's `CellsStrict`, `VerticalStrict` and `HorizontalStrict`;
- the decoded action is a strict action on groupoids (`ActionData.IsStrict`) iff they satisfy
  `FibresStrict`, `ActionStrict` and `ComponentsStrict`;
- so the decoded data satisfies the independent laws iff the tables satisfy `StrictLaws`.

Both directions: the decoded data satisfies them when the tables satisfy `StrictLaws`, and
well-formed tables whose decoding satisfies them satisfy `StrictLaws`. The independent laws' typing
clauses, sources, targets and incidences, are well-formedness, which the bundle carries. Inverses
are asked to exist on both sides.

*Proved* in `CaseTyped.CentralComparisonProofs`, by `centralComparison_laws_holds`. -/
def centralComparison_laws : Prop :=
  ∀ C : Checked,
    ((decodeBase C).IsStrictTwoGroupoid ↔
      CellsStrict C.tables ∧ VerticalStrict C.tables ∧ HorizontalStrict C.tables) ∧
    ((decodeAction C).IsStrict ↔
      FibresStrict C.tables ∧ ActionStrict C.tables ∧ ComponentsStrict C.tables) ∧
    ((decodeBase C).IsStrictTwoGroupoid ∧ (decodeAction C).IsStrict ↔ StrictLaws C.tables)

/-- **(1c) The record's coordinates are the categorical indices** (generated; ledger G1.rel, given
L.encoding; H8-15b, l. 17: "Unknown record c_x(k,h), b_u(h), z_θ(a), t_(w,u)(a) with normalized
unit coordinates"): at checked tables, under the decoding, both ways,
- `c(k, h)` is a coordinate iff `k` and `h` are a composable pair of fibre arrows, neither an
  identity;
- `b_u(h)` iff `u` is a 1-cell and `h` a fibre arrow over its source, neither an identity;
- `t_(w,u)(a)` iff `w` and `u` are a composable pair of 1-cells, neither an identity, and `a` a
  point over the source of `u`;
- `z_θ(a)` iff `θ` is a 2-cell, no identity, and `a` a point over the source of its 1-cells.

An identity is `CentralTwoCategories`', the identity cell of its source. *Equalities of indices*:
the decoded cells are determined by their numbers. Only well-formedness is used.

*Proved* in `CaseTyped.CentralComparisonProofs`, by `centralComparison_coordinates_holds`. -/
def centralComparison_coordinates : Prop :=
  ∀ C : Checked,
    (∀ k h : Nat, Unknown.c k h ∈ C.tables.coordinates ↔
      ∃ k' h' : (decodeAction C).Arrow, Fin.val k' = k ∧ Fin.val h' = h ∧
        (decodeAction C).src k' = (decodeAction C).tgt h' ∧
        ¬ (decodeAction C).IsIdentity k' ∧ ¬ (decodeAction C).IsIdentity h') ∧
    (∀ u h : Nat, Unknown.b u h ∈ C.tables.coordinates ↔
      ∃ (u' : (decodeBase C).Cell1) (h' : (decodeAction C).Arrow), Fin.val u' = u ∧
        Fin.val h' = h ∧ (decodeAction C).over ((decodeAction C).src h') = (decodeBase C).src1 u' ∧
        ¬ (decodeBase C).IsIdentity1 u' ∧ ¬ (decodeAction C).IsIdentity h') ∧
    (∀ w u p : Nat, Unknown.t w u p ∈ C.tables.coordinates ↔
      ∃ (w' u' : (decodeBase C).Cell1) (p' : (decodeAction C).Point), Fin.val w' = w ∧
        Fin.val u' = u ∧ Fin.val p' = p ∧ (decodeBase C).src1 w' = (decodeBase C).tgt1 u' ∧
        (decodeAction C).over p' = (decodeBase C).src1 u' ∧
        ¬ (decodeBase C).IsIdentity1 w' ∧ ¬ (decodeBase C).IsIdentity1 u') ∧
    (∀ θ p : Nat, Unknown.z θ p ∈ C.tables.coordinates ↔
      ∃ (θ' : (decodeBase C).Cell2) (p' : (decodeAction C).Point), Fin.val θ' = θ ∧
        Fin.val p' = p ∧
        (decodeAction C).over p' = (decodeBase C).src1 ((decodeBase C).src2 θ') ∧
        ¬ (decodeBase C).IsIdentity2 θ')

/-- **(2) The total category is a strict 2-groupoid with groupoid fibres** (generated; ledger
G1.rel, given L.encoding; the review of #556, item 6: "Construct the total category"; H8-13b,
l. 19, "Identities and inverses inherited"):
- `B²(Z/m)` is a strict 2-groupoid, for `m > 0`;
- for a strict 2-groupoid `Γ` and a strict action `A` on groupoids, the independent definitions
  alone, `∫_Γ A` is a strict 2-groupoid;
- its projection to `Γ` is strict: the 1-cell of a composite is the composite of the 1-cells, of
  an identity the identity, and the base of each composite or identity 2-cell is the
  corresponding 2-cell of `Γ`;
- *its fibres are groupoids*: the vertical arrows `V_h` keep composites and identities, are
  determined by `h`, and are the arrows over identity 1-cells, so that the fibre over `x` is the
  groupoid `A(x)`;
- and at checked tables with `StrictLaws`, the decoded data has its laws, and its total category
  is a strict 2-groupoid.

*Equalities of cells* of the total category and of `Γ`.

*Proved* in `CaseTyped.CentralComparisonProofs`, by `centralComparison_total_holds`. -/
def centralComparison_total : Prop :=
  (∀ (m : Nat) (hm : 0 < m), (bTwo m hm).IsStrictTwoGroupoid) ∧
  (∀ (G : TwoCategoryData) (A : ActionData G) [DecidableEq A.Point] [DecidableEq G.Cell1]
      [DecidableEq A.Arrow] (hG : G.IsStrictTwoGroupoid) (hA : A.IsStrict),
    (total G A hG.toIsStrict hA).IsStrictTwoGroupoid ∧
    (∀ g f : TotalArrow G A, g.point = A.tgt f.arrow →
      ((total G A hG.toIsStrict hA).comp1 g f).cell = G.comp1 g.cell f.cell) ∧
    (∀ a : A.Point, ((total G A hG.toIsStrict hA).id1 a).cell = G.id1 (A.over a)) ∧
    (∀ f : TotalArrow G A, ((total G A hG.toIsStrict hA).id2 f).base = G.id2 f.cell) ∧
    (∀ η θ : TotalCell G A, η.source = θ.target →
      ((total G A hG.toIsStrict hA).vcomp η θ).base = G.vcomp η.base θ.base) ∧
    (∀ φ θ : TotalCell G A, φ.source.point = A.tgt θ.source.arrow →
      ((total G A hG.toIsStrict hA).hcomp φ θ).base = G.hcomp φ.base θ.base) ∧
    (∀ k h : A.Arrow, A.src k = A.tgt h →
      (total G A hG.toIsStrict hA).comp1 (TotalArrow.vertical hG.toIsStrict hA k)
          (TotalArrow.vertical hG.toIsStrict hA h) =
        TotalArrow.vertical hG.toIsStrict hA (A.comp k h)) ∧
    (∀ a : A.Point,
      TotalArrow.vertical hG.toIsStrict hA (A.id a) = (total G A hG.toIsStrict hA).id1 a) ∧
    (∀ h h' : A.Arrow,
      TotalArrow.vertical hG.toIsStrict hA h = TotalArrow.vertical hG.toIsStrict hA h' → h = h') ∧
    ∀ f : TotalArrow G A, G.IsIdentity1 f.cell → f = TotalArrow.vertical hG.toIsStrict hA f.arrow) ∧
  ∀ C : Checked, StrictLaws C.tables →
    ∃ (hG : (decodeBase C).IsStrictTwoGroupoid) (hA : (decodeAction C).IsStrict),
      (decodedTotal C hG hA).IsStrictTwoGroupoid

/-- **(2) The canonical factorisation and the lifting of 2-cells** (generated; ledger G1.rel,
given L.encoding; H8-13c, l. 29: "Each f=(u,h)=V_h L_u(a)"; H8-13b, l. 19: "for every base
2-cell and source lift there is UNIQUE target lift and cell"): for a strict 2-groupoid `Γ` and a
strict action `A` on groupoids,
- every arrow `(u, h)` of `∫_Γ A` is `V_h ∘ ℓ_u(a)`, *an equality of arrows*;
- uniquely: if `V_h ∘ ℓ_u(a)` is the arrow `f`, composable, then `h`, `u` and `a` are its arrow,
  1-cell and point;
- every 2-cell `θ` of `Γ` with an arrow over its source, its source lift, has one 2-cell of
  `∫_Γ A` over it from that arrow, *an equality of 2-cells* for any other;
- and with an arrow over its target, its target lift, one 2-cell over it to that arrow.

The first lifting uses the inverses of the fibres; the projection being locally faithful, a
2-cell is determined by its base, source and target.

*Proved* in `CaseTyped.CentralComparisonProofs`, by `centralComparison_factorisation_holds`. -/
def centralComparison_factorisation : Prop :=
  ∀ (G : TwoCategoryData) (A : ActionData G) [DecidableEq A.Point] [DecidableEq G.Cell1]
    [DecidableEq A.Arrow] (hG : G.IsStrictTwoGroupoid) (hA : A.IsStrict),
    (∀ f : TotalArrow G A,
      (total G A hG.toIsStrict hA).comp1 (TotalArrow.vertical hG.toIsStrict hA f.arrow)
        (TotalArrow.lift hA f.cell f.point f.over_point) = f) ∧
    (∀ (f : TotalArrow G A) (h : A.Arrow) (u : G.Cell1) (a : A.Point)
        (ha : A.over a = G.src1 u),
      A.src h = A.tgt (TotalArrow.lift hA u a ha).arrow →
      (total G A hG.toIsStrict hA).comp1 (TotalArrow.vertical hG.toIsStrict hA h)
          (TotalArrow.lift hA u a ha) = f →
        h = f.arrow ∧ u = f.cell ∧ a = f.point) ∧
    (∀ (θ : G.Cell2) (f : TotalArrow G A), f.cell = G.src2 θ →
      ∃ Θ : TotalCell G A, Θ.base = θ ∧ Θ.source = f ∧
        ∀ Θ' : TotalCell G A, Θ'.base = θ → Θ'.source = f → Θ' = Θ) ∧
    ∀ (θ : G.Cell2) (g : TotalArrow G A), g.cell = G.tgt2 θ →
      ∃ Θ : TotalCell G A, Θ.base = θ ∧ Θ.target = g ∧
        ∀ Θ' : TotalCell G A, Θ'.base = θ → Θ'.target = g → Θ' = Θ

/-- **(3) A factorisation-normal pseudofunctor is its reconstruction** (generated; ledger G1.rel,
given L.encoding; #58 record 7341828593, H8-13c, l. 39: "Hence curry/uncurry are inverse ON
factorization-normal record data"; ll. 36 and 38): for a strict 2-groupoid `Γ`, a strict action
`A` on groupoids, and a normal-unit, factorisation-normal pseudofunctor `β : ∫_Γ A → B²(Z/m)`,
- the compositor at `(w, k)` after `(u, h)` from `a` is `c(k, A_w h) + b_w(h) + t_(w,u)(a)`, with
  `c`, `b` and `t` its own curried values (`curryC`, `curryB`, `curryT`);
- and the 2-action at `θ : (u, h) ⇒ (u′, k)` from `a` is `−z_θ(a) − c(k, (A_θ)_a)`, with `z` its
  curried value at the canonical 2-cell (`curryZ`).

*Equalities in `Z/m`*, at every composable pair and every 2-cell: the independent laws alone,
with no table.

*Proved* in `CaseTyped.CentralComparisonProofs`, by `centralComparison_reconstruction_holds`. -/
def centralComparison_reconstruction : Prop :=
  ∀ (G : TwoCategoryData) (A : ActionData G) [DecidableEq A.Point] [DecidableEq G.Cell1]
    [DecidableEq A.Arrow] (hG : G.IsStrictTwoGroupoid) (hA : A.IsStrict) (m : Nat)
    (β : PseudofunctorData (total G A hG.toIsStrict hA) m),
    β.NormalUnit → β.FactorisationNormal →
      (∀ (g f : TotalArrow G A) (h : g.point = A.tgt f.arrow),
        β.compositor g f h =
          curryC β g.arrow (A.actArrow g.cell f.arrow) (TotalArrow.arrows_composable hA h) +
            curryB β g.cell f.arrow (TotalArrow.over_src_of_composable hA h) +
            curryT β g.cell f.cell f.point (TotalArrow.cells_composable hA h) f.over_point) ∧
      ∀ Θ : TotalCell G A,
        β.action Θ = -curryZ β Θ.base Θ.source.point Θ.over_point -
          curryC β Θ.target.arrow (A.component Θ.base Θ.source.point) (Θ.target_composable hA)

/-- **(3) Admitted codes and factorisation-normal pseudofunctors, by explicit encoding and
decoding** (generated; ledger G1.rel, given S0.* and L.encoding; the review of #556, item 6: "For
the fixed decoded data prove an equivalence of admitted codes and factorization-normal
pseudofunctor RECORDS by explicit encode/decode, both inverse laws, not by defining pseudofunctors
as the seven table equations"): at checked tables with the decoded laws (equivalently
`StrictLaws`, by `centralComparison_laws`) and `m > 0`,
- *the laws*: a code satisfies #540's seven laws iff its decoding is a normal-unit pseudofunctor
  in the independent sense; and its decoding is always factorisation-normal;
- *admission*: a code is admitted (#556's `Code.Admitted`, the seven laws of a record by
  `centralBundles_classes`) iff it is in range and its decoding is a normal-unit,
  factorisation-normal pseudofunctor;
- *encoding after decoding* is the identity on the codes in range, the admitted ones among them,
  *an equality of codes*;
- *decoding after encoding* is the identity on normal-unit, factorisation-normal pseudofunctor
  data, *an equality of pseudofunctor data*, and their codes are admitted.

So decoding and encoding are inverse bijections between the admitted codes and the normal-unit,
factorisation-normal pseudofunctors. The seven laws are compared with the independent laws, not
taken as their definition.

*Proved* in `CaseTyped.CentralComparisonProofs`, by `centralComparison_equivalence_holds`. -/
def centralComparison_equivalence : Prop :=
  ∀ (C : Checked) (hm : 0 < C.tables.modulus) (hG : (decodeBase C).IsStrictTwoGroupoid)
    (hA : (decodeAction C).IsStrict),
    (∀ c : Code C.tables, C.tables.Laws c.toRecord ↔ (decode C hG hA hm c).NormalUnit) ∧
    (∀ c : Code C.tables, (decode C hG hA hm c).FactorisationNormal) ∧
    (∀ c : Code C.tables, c.Admitted ↔
      C.tables.IsRecord c.toRecord ∧ (decode C hG hA hm c).NormalUnit ∧
        (decode C hG hA hm c).FactorisationNormal) ∧
    (∀ c : Code C.tables, C.tables.IsRecord c.toRecord →
      encode C hG hA (decode C hG hA hm c) = c) ∧
    ∀ β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus,
      β.NormalUnit → β.FactorisationNormal →
        (encode C hG hA β).Admitted ∧ decode C hG hA hm (encode C hG hA β) = β

/-- **(4) Normalisation by an invertible icon** (generated; ledger G1.rel, given L.encoding;
the review of #556, item 6: "arbitrary normal-unit pseudofunctors require
normalization with an invertible icon, not literal equality or automatic quotient by icons";
H8-13c, l. 29: "B is the invertible icon Nβ⇒β … N²=N"): for a strict 2-groupoid `Γ`, a strict
action `A` on groupoids, and a normal-unit pseudofunctor `β : ∫_Γ A → B²(Z/m)`,
- `N β` is normal-unit and factorisation-normal;
- `B` is an icon `N β ⇒ β`, and `−B` an icon `β ⇒ N β`: an invertible icon, Lack's;
- `N` is the identity on the factorisation-normal ones, and `N (N β) = N β`, *equalities of
  pseudofunctor data*;
- and at checked tables with the decoded laws and `m > 0`, decoding after encoding `N β` gives
  `N β`, *an equality of pseudofunctor data*, and not `β` in general
  (`CentralComparison.fixtureMixed`).

The normal units and the factorisation stay two predicates: `β` is compared with `N β` through the
icon, not by an equality, and no quotient by icons is formed.

*Proved* in `CaseTyped.CentralComparisonGate`, by `centralComparison_normalisation_holds`. -/
def centralComparison_normalisation : Prop :=
  (∀ (G : TwoCategoryData) (A : ActionData G) [DecidableEq A.Point] [DecidableEq G.Cell1]
      [DecidableEq A.Arrow] (hG : G.IsStrictTwoGroupoid) (hA : A.IsStrict) (m : Nat)
      (β : PseudofunctorData (total G A hG.toIsStrict hA) m),
    β.NormalUnit →
      (normalise β).NormalUnit ∧ (normalise β).FactorisationNormal ∧
      IsIcon (correction β) (normalise β) β ∧ IsIcon (fun f => -correction β f) β (normalise β) ∧
      (β.FactorisationNormal → normalise β = β) ∧ normalise (normalise β) = normalise β) ∧
  ∀ (C : Checked) (hm : 0 < C.tables.modulus) (hG : (decodeBase C).IsStrictTwoGroupoid)
    (hA : (decodeAction C).IsStrict)
    (β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus),
    β.NormalUnit → decode C hG hA hm (encode C hG hA (normalise β)) = normalise β

/-- **(4) Strict base change** (generated; ledger G1.rel, given L.encoding; the review of
#556, item 6: "Show naturality under strict base change via induced total functors, with explicit
pullback/action hypotheses"; H8-13c, l. 39: "curry(βσ⁺)=curry(β)σ and N(βσ⁺)=(Nβ)σ⁺"):
- *the induced functor*: for strict 2-groupoids `Δ` and `Γ` with strict actions, and a strict map
  `σ` (`StrictMapData.IsStrict`: a strict 2-functor, and a map of actions over it, no pullback),
  `σ⁺` keeps identities and composites of arrows, and identities and both composites of 2-cells,
  and the canonical cells `V_h`, `ℓ_u(a)` and `θ̂_a`: *equalities of cells*;
- *naturality*: for a normal-unit pseudofunctor `β` on `∫_Γ A_Γ`, `β ∘ σ⁺` is normal-unit, and
  factorisation-normal when `β` is, and `N (β ∘ σ⁺) = (N β) ∘ σ⁺`, *an equality of pseudofunctor
  data*;
- *at checked tables*, with their decoded laws: a carrier of #556 that commutes with the tables
  (`Carrier.Commutes`) decodes to a strict map; and along it, for a normal-unit `β`, encoding
  `β ∘ σ⁺` is restricting the encoding of `β` along the carrier (#556's `Carrier.restrict`, #543's
  reindexing), *an equality of codes*.

The hypotheses are explicit: on the map, the clauses of `StrictMapData.IsStrict`, or #549's
`Commutes` at checked tables; on the actions, their strict laws. No pullback is assumed, and no
modulus is compared: restriction of codes reads no modulus.

*Proved* in `CaseTyped.CentralComparisonGate`, by `centralComparison_baseChange_holds`. -/
def centralComparison_baseChange : Prop :=
  (∀ (Δ Γ : TwoCategoryData) (AΔ : ActionData Δ) (AΓ : ActionData Γ) [DecidableEq AΔ.Point]
      [DecidableEq Δ.Cell1] [DecidableEq AΔ.Arrow] [DecidableEq AΓ.Point] [DecidableEq Γ.Cell1]
      [DecidableEq AΓ.Arrow] (hΔ : Δ.IsStrictTwoGroupoid) (hAΔ : AΔ.IsStrict)
      (hΓ : Γ.IsStrictTwoGroupoid) (hAΓ : AΓ.IsStrict) (σ : StrictMapData AΔ AΓ)
      (hσ : σ.IsStrict),
    (∀ a : AΔ.Point, σ.totalArrow hσ ((total Δ AΔ hΔ.toIsStrict hAΔ).id1 a) =
      (total Γ AΓ hΓ.toIsStrict hAΓ).id1 (σ.point a)) ∧
    (∀ g f : TotalArrow Δ AΔ, g.point = AΔ.tgt f.arrow →
      σ.totalArrow hσ ((total Δ AΔ hΔ.toIsStrict hAΔ).comp1 g f) =
        (total Γ AΓ hΓ.toIsStrict hAΓ).comp1 (σ.totalArrow hσ g) (σ.totalArrow hσ f)) ∧
    (∀ f : TotalArrow Δ AΔ, σ.totalCell hσ hAΔ ((total Δ AΔ hΔ.toIsStrict hAΔ).id2 f) =
      (total Γ AΓ hΓ.toIsStrict hAΓ).id2 (σ.totalArrow hσ f)) ∧
    (∀ η θ : TotalCell Δ AΔ, η.source = θ.target →
      σ.totalCell hσ hAΔ ((total Δ AΔ hΔ.toIsStrict hAΔ).vcomp η θ) =
        (total Γ AΓ hΓ.toIsStrict hAΓ).vcomp (σ.totalCell hσ hAΔ η) (σ.totalCell hσ hAΔ θ)) ∧
    (∀ φ θ : TotalCell Δ AΔ, φ.source.point = AΔ.tgt θ.source.arrow →
      σ.totalCell hσ hAΔ ((total Δ AΔ hΔ.toIsStrict hAΔ).hcomp φ θ) =
        (total Γ AΓ hΓ.toIsStrict hAΓ).hcomp (σ.totalCell hσ hAΔ φ) (σ.totalCell hσ hAΔ θ)) ∧
    (∀ h : AΔ.Arrow, σ.totalArrow hσ (TotalArrow.vertical hΔ.toIsStrict hAΔ h) =
      TotalArrow.vertical hΓ.toIsStrict hAΓ (σ.arrow h)) ∧
    (∀ (u : Δ.Cell1) (a : AΔ.Point) (ha : AΔ.over a = Δ.src1 u),
      σ.totalArrow hσ (TotalArrow.lift hAΔ u a ha) =
        TotalArrow.lift hAΓ (σ.cell1 u) (σ.point a) (σ.totalArrow hσ ⟨a, u, AΔ.id (AΔ.actPoint u a),
          ha, hAΔ.src_id _⟩).over_point) ∧
    (∀ (θ : Δ.Cell2) (a : AΔ.Point) (ha : AΔ.over a = Δ.src1 (Δ.src2 θ)),
      σ.totalCell hσ hAΔ (TotalCell.canonical hΔ.toIsStrict hAΔ θ a ha) =
        TotalCell.canonical hΓ.toIsStrict hAΓ (σ.cell2 θ) (σ.point a)
          ((σ.totalCell hσ hAΔ (TotalCell.canonical hΔ.toIsStrict hAΔ θ a ha)).over_point)) ∧
    ∀ (m : Nat) (β : PseudofunctorData (total Γ AΓ hΓ.toIsStrict hAΓ) m), β.NormalUnit →
      (StrictMapData.precompose (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) β σ hσ).NormalUnit ∧
      (β.FactorisationNormal →
        (StrictMapData.precompose (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) β σ hσ).FactorisationNormal) ∧
      normalise (StrictMapData.precompose (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) β σ hσ) =
        StrictMapData.precompose (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) (normalise β) σ hσ) ∧
  (∀ (Δ Γ : Checked) (φ : Carrier Δ.tables Γ.tables), φ.Commutes → (decodeMap φ).IsStrict) ∧
  ∀ (Δ Γ : Checked) (φ : Carrier Δ.tables Γ.tables) (hΔ : (decodeBase Δ).IsStrictTwoGroupoid)
    (hAΔ : (decodeAction Δ).IsStrict) (hΓ : (decodeBase Γ).IsStrictTwoGroupoid)
    (hAΓ : (decodeAction Γ).IsStrict) (hσ : (decodeMap φ).IsStrict) (m : Nat)
    (β : PseudofunctorData (decodedTotal Γ hΓ hAΓ) m), β.NormalUnit →
      encode Δ hΔ hAΔ (StrictMapData.precompose (hΔ := hΔ.toIsStrict) (hAΔ := hAΔ) β
        (decodeMap φ) hσ) = φ.restrict (encode Γ hΓ hAΓ β)

end Statements

/-! ## The fixtures (calibration)

The tables and codes are data; each fixture is a `Prop`, stated here and proved in
`CaseTyped.CentralComparisonCalibration`, which nothing imports. -/

namespace CentralComparison

open CentralLaws CentralTables CentralBundles CentralTwoCategories CentralFixtures

/-- **H8-13d's splitting tables** (calibration; ledger L.encoding; #58 record 7341828593, H8-13d,
l. 43: "V=Γ=B²C_n, fibre BC_n, E(θ)=εθ (ε=0 or 1). W=B²C_n"): one object and its identity 1-cell;
the 2-cells the numbers below `n`, both compositions the addition of `C_n`; one point, whose
arrows are the numbers below `n`, composed by addition; the 1-cell acting as the identity; and the
component of the 2-cell `θ` the arrow `εθ`. The modulus is `n`. At `n = 3` and `ε = 1` these are
#540's `CentralLaws.fixtureTwo`. -/
def splitting (n ε : Nat) : Tables where
  modulus := n
  cells1 := 1
  cells2 := n
  points := 1
  arrows := n
  sources1 := [0]
  targets1 := [0]
  identities1 := [0]
  composites1 := [[0]]
  sources2 := List.replicate n 0
  targets2 := List.replicate n 0
  identities2 := [0]
  verticals := (List.range n).map fun η => (List.range n).map fun θ => (η + θ) % n
  horizontals := (List.range n).map fun η => (List.range n).map fun θ => (η + θ) % n
  bases := [0]
  sources := List.replicate n 0
  targets := List.replicate n 0
  identities := [0]
  composites := (List.range n).map fun k => (List.range n).map fun h => (k + h) % n
  pointImages := [[0]]
  arrowImages := [List.range n]
  components := (List.range n).map fun θ => [(ε * θ) % n]

/-- **The fibre class of pseudofunctor data** (calibration; ledger L.encoding; H8-13d, l. 43:
"Fibre cocycles c_a(k,h)=a floor((k+h)/n), a∈C_n (one per cohomology class)"): at decoded
tables whose arrows are the numbers below `n`, its fibre compositor `C(V_k, V_h)` is
`c_a(k, h)`. -/
def FibreClass {C : Checked} {hG : (decodeBase C).IsStrictTwoGroupoid}
    {hA : (decodeAction C).IsStrict} {m : Nat} (β : PseudofunctorData (decodedTotal C hG hA) m)
    (n a : Nat) : Prop :=
  ∀ (k h : (decodeAction C).Arrow) (hkh : (decodeAction C).src k = (decodeAction C).tgt h),
    (curryC β k h hkh).val = a * ((Fin.val k + Fin.val h) / n) % n

/-- **The splitting obstruction, counted through the comparison** (calibration; ledger G1.rel,
given S0.* and L.encoding): the tables `splitting n ε` are checked and satisfy the strict laws;
and at them, with the decoded laws, for each fibre class `a < n`, the normal-unit,
factorisation-normal pseudofunctors whose fibre compositor is `c_a` are the members of a list
without repetition, of the given length. They are counted as pseudofunctor data, objects, not
up to icons or cohomology (H8-13d: "counts are normalized functor OBJECTS, not homotopy
classes"). -/
def SplittingCounts (n ε : Nat) (counts : List Nat) : Prop :=
  (check (splitting n ε)).isSome = true ∧ StrictLaws (splitting n ε) ∧
  ∀ (C : Checked), C.tables = splitting n ε →
    ∀ (hG : (decodeBase C).IsStrictTwoGroupoid) (hA : (decodeAction C).IsStrict),
    ∀ a : Nat, a < n →
      ∃ L : List (PseudofunctorData (decodedTotal C hG hA) C.tables.modulus),
        L.Nodup ∧ L.length = counts.getD a 0 ∧
        ∀ β, (β.NormalUnit ∧ β.FactorisationNormal ∧ FibreClass β n a) ↔ β ∈ L

/-- **H8-13d's obstruction at `C2`** (calibration; ledger G1.rel, given S0.* and L.encoding;
H8-13d, l. 53: "counts [2,2], [2,0]"): `[2, 2]` at `ε = 0` and `[2, 0]` at `ε = 1`. [Lean]:
`CentralComparison.fixtureSplittingTwo_holds`, in `CaseTyped.CentralComparisonCalibration`. -/
def fixtureSplittingTwo : Prop :=
  SplittingCounts 2 0 [2, 2] ∧ SplittingCounts 2 1 [2, 0]

/-- **H8-13d's obstruction at `C3`** (calibration; ledger G1.rel, given S0.* and L.encoding;
H8-13d, l. 53: "[3,3,3], [3,0,0]"): `[3, 3, 3]` at `ε = 0` and `[3, 0, 0]` at `ε = 1`, where the
tables at `ε = 1` are #540's fixture 2. [Lean]:
`CentralComparison.fixtureSplittingThree_holds`, in `CaseTyped.CentralComparisonGateCalibration`. -/
def fixtureSplittingThree : Prop :=
  SplittingCounts 3 0 [3, 3, 3] ∧ SplittingCounts 3 1 [3, 0, 0] ∧ splitting 3 1 = fixtureTwo

/-- **H8-12e's mixed tables** (calibration; ledger L.encoding; #58 record 7341647813, H8-12e,
l. 23: "Γ=V=BC2, E constant BC2, W=B²C2, ρ=id. ∫A=B(C2×C2)"): one object; the 1-cells `e = 0` and
`s = 1`, composed as `C2`; only their identity 2-cells, numbered as they are; one point, whose
arrows `0` and `1` compose as `C2`; both 1-cells acting as the identity, with identity components.
The modulus is `2`. Entries at pairs that are not composable are `0`. -/
def mixed : Tables where
  modulus := 2
  cells1 := 2
  cells2 := 2
  points := 1
  arrows := 2
  sources1 := [0, 0]
  targets1 := [0, 0]
  identities1 := [0]
  composites1 := [[0, 1], [1, 0]]
  sources2 := [0, 1]
  targets2 := [0, 1]
  identities2 := [0, 1]
  verticals := [[0, 0], [0, 1]]
  horizontals := [[0, 1], [1, 0]]
  bases := [0]
  sources := [0, 0]
  targets := [0, 0]
  identities := [0]
  composites := [[0, 1], [1, 0]]
  pointImages := [[0], [0]]
  arrowImages := [[0, 1], [0, 1]]
  components := [[0], [0]]

/-- **H8-12e's mixed cocycle, through the comparison** (calibration; ledger G1.rel, given S0.* and
L.encoding; H8-12e, l. 31: "enumerated all 512 normal-unit 2-cochain candidates on C2² (nine
bits), 16 cocycles; normalization yields eight triples, each with two original tables"): `mixed`
is checked, satisfies the strict laws, and has the three coordinates `c(1, 1)`, `b_s(1)` and
`t_(s,s)`, H8-12e's `a`, `m` and `t`; and at it, with the decoded laws,
- *512 normal-unit cochains*: the compositors with normal units are the members of a list of 512
  without repetition;
- *16 cocycles*: the normal-unit pseudofunctors are the members of a list of 16 without
  repetition;
- *8 factorisation-normal forms*: the normal-unit, factorisation-normal ones, a list of 8;
- *two over each*: every factorisation-normal one is `N β` for exactly two normal-unit `β`;
- *the two normalisations apart*: some normal-unit `β` is not factorisation-normal, `N β ≠ β`,
  and decoding after encoding `N β` gives `N β`.

Counts of pseudofunctor data, *objects*, and *equalities of pseudofunctor data*. [Lean]:
`CentralComparison.fixtureMixed_holds`, in `CaseTyped.CentralComparisonMixedCalibration`. -/
def fixtureMixed : Prop :=
  (check mixed).isSome = true ∧ StrictLaws mixed ∧
  mixed.coordinates = [.c 1 1, .b 1 1, .t 1 1 0] ∧
  ∀ (C : Checked), C.tables = mixed → ∀ (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrictTwoGroupoid) (hA : (decodeAction C).IsStrict),
    (∃ L : List ((g f : (decodedTotal C hG hA).Cell1) →
        (decodedTotal C hG hA).src1 g = (decodedTotal C hG hA).tgt1 f → Fin C.tables.modulus),
      L.Nodup ∧ L.length = 512 ∧
      ∀ κ, ((∀ f h, (κ ((decodedTotal C hG hA).id1 ((decodedTotal C hG hA).tgt1 f)) f h).val = 0) ∧
          ∀ f h, (κ f ((decodedTotal C hG hA).id1 ((decodedTotal C hG hA).src1 f)) h).val = 0) ↔
        κ ∈ L) ∧
    (∃ L : List (PseudofunctorData (decodedTotal C hG hA) C.tables.modulus),
      L.Nodup ∧ L.length = 16 ∧ ∀ β, β.NormalUnit ↔ β ∈ L) ∧
    (∃ L : List (PseudofunctorData (decodedTotal C hG hA) C.tables.modulus),
      L.Nodup ∧ L.length = 8 ∧ ∀ β, (β.NormalUnit ∧ β.FactorisationNormal) ↔ β ∈ L) ∧
    (∀ F : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus,
      F.NormalUnit → F.FactorisationNormal →
        ∃ β₁ β₂, β₁ ≠ β₂ ∧ β₁.NormalUnit ∧ β₂.NormalUnit ∧ normalise β₁ = F ∧
          normalise β₂ = F ∧ ∀ β, β.NormalUnit → normalise β = F → β = β₁ ∨ β = β₂) ∧
    ∃ β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus,
      β.NormalUnit ∧ ¬ β.FactorisationNormal ∧ normalise β ≠ β ∧
        decode C hG hA hm (encode C hG hA (normalise β)) = normalise β

/-- **The value of a coboundary at an unknown** (calibration; ledger L.encoding; H8-13c, l. 29,
"B is the invertible icon"): for a cochain `β` on the arrows and `λ` on the 1-cells, `onArrows`
and `onCells`, both `0` at identities, the record of the pseudofunctor `δB` with
`B(u, h) = β(h) + λ(u)`: `c(k, h) = β(k) + β(h) − β(k h)`, `b_u(h) = β(h) − β(A_u h)`,
`t_(w,u) = λ(w) + λ(u) − λ(w u)` and `z_θ(a) = −(β((A_θ)_a) + λ(u) − λ(u′))`, in the integers. -/
def coboundaryValue (T : Tables) (onArrows onCells : List Int) : Unknown → Int
  | .c k h => onArrows.getD k 0 + onArrows.getD h 0 - onArrows.getD (T.comp k h) 0
  | .b u h => onArrows.getD h 0 - onArrows.getD (T.actArr u h) 0
  | .t w u _ => onCells.getD w 0 + onCells.getD u 0 - onCells.getD (T.comp1 w u) 0
  | .z θ p =>
      -(onArrows.getD (T.actCell θ p) 0 + onCells.getD (T.src2 θ) 0 - onCells.getD (T.tgt2 θ) 0)

/-- **The code of a coboundary** (calibration; ledger L.encoding): `coboundaryValue` at each
coordinate, read modulo `m`. -/
def coboundaryCode (T : Tables) (onArrows onCells : List Int) : Code T :=
  fun j => (coboundaryValue T onArrows onCells (T.coordinates.get j) % (T.modulus : Int)).toNat

/-- **An admitted code at one of #552's tables, decoded and encoded back** (calibration; ledger
G1.rel, given S0.* and L.encoding; the review of #556, item 6: "nontrivial base 2-action/
noncommuting order fixtures from #552"): the tables are checked and satisfy the strict laws, the
coboundary's code is admitted and not zero, and at them, with the decoded laws, its decoding is a
normal-unit, factorisation-normal pseudofunctor whose encoding is the code, *an equality of
codes*. -/
def SliceAt (T : Tables) (onArrows onCells : List Int) : Prop :=
  (check T).isSome = true ∧ StrictLaws T ∧ (coboundaryCode T onArrows onCells).Admitted ∧
  (∃ j, coboundaryCode T onArrows onCells j ≠ 0) ∧
  ∀ (C : Checked), C.tables = T → ∀ (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrictTwoGroupoid) (hA : (decodeAction C).IsStrict),
    (decode C hG hA hm (coboundaryCode C.tables onArrows onCells)).NormalUnit ∧
    (decode C hG hA hm (coboundaryCode C.tables onArrows onCells)).FactorisationNormal ∧
    encode C hG hA (decode C hG hA hm (coboundaryCode C.tables onArrows onCells)) =
      coboundaryCode C.tables onArrows onCells

/-- **#552's three tables, each with an admitted code decoded and encoded back** (calibration;
ledger G1.rel, given S0.* and L.encoding; the review of #556, item 6): at `translation 3`, a base
2-action that is not trivial, with `β` the indicator of the arrow `0 → 1` and `λ` that of `s`; at
`symmetric 3`, a base composite whose order matters, with `β` and `λ` the indicators of the arrow
and the 1-cell `1`; and at `semidirect 3`, a horizontal composite whose order matters, with `β`
and `λ` the indicators of `1`. [Lean]: `CentralComparison.fixtureSlices_holds`, in
`CaseTyped.CentralComparisonGateCalibration`. -/
def fixtureSlices : Prop :=
  SliceAt (translation 3) [0, 1, 0, 0, 0, 0, 0, 0, 0] [0, 1, 0] ∧
  SliceAt (symmetric 3) [0, 1, 0, 0] [0, 1, 0, 0, 0, 0] ∧
  SliceAt (semidirect 3) [0, 1, 0] [0, 1]

end CentralComparison

end TranscendentalSyntax.MLL.CaseTyped
