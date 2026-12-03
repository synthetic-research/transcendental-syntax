import Experiments.CaseTyped.CentralBundles
import Experiments.CaseTyped.CentralStrictMapProofs
import Experiments.LocalisedStellar.CategoryData

/-!
# R_c⁺: the bundled checked interface of the central tables, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the six statements of the statement-first
specification `CaseTyped.CentralBundles`, the bundled checked interface that the reviews of #549
(review 6174340533, item 6), of #553 (review 6175901374, item 5) and of #544 (review 6172458328,
item 7) set, each by its `_holds` theorem; and it packages the strict carriers between checked
tables as a category, `CentralBundles.strictCategory`, which the brief leaves optional. The
specification was committed before any of these proofs, and its code has not changed since. No
Gate 0 definition, base target, existing statement or checker changes, and no proof uses `HMGU`.
The fixtures are proved in `CaseTyped.CentralBundleCalibration`.

**Four things are kept apart,** as in the specification.
- *What is supplied*: the tables, the carriers, and the definitions of #540, #543, #544, #549 and
  the specification. Nothing here adds to them, but the category, a support definition read off
  two of the statements.
- *What is checked*: well-formedness, carried by the bundle; and a carrier's `Commutes` or
  `Strict`, #549's predicates. No proof takes `CentralTables.StrictLaws`.
- *What is derived*: sections 1 to 6. They are about tables, lists, finite functions and
  congruences: no value is tested and no pole enters, but in section 6.
- *What the pole gives*: the clause on members' classes reads #530's classification at #540's
  generated system, which reads #520's theorems. Nothing about `P_sh` is proved again.

**What it proves,** in the order of dependence.
1. *(1) Checked tables*, `centralBundles_checked_holds`: the constructor on either side of the
   validation (`check_of_validate`, `check_of_not_validate`), and a bundle determined by its tables
   (`Checked.ext`).
2. *(2) Typed lookup results*, `centralBundles_lookup_holds`: a result of a given unknown is unique
   (`LookupResult.unique`), its three cases being exclusive by the proofs that they carry and #544's
   `mem_coordinates_iff`; every clause then follows from those proofs, with #540's lemmas on slots
   and #544's `read_eq_zero_iff`, and the reads of the laws from #544's
   `WellFormed.readings_wellTyped`. The lookup's definition is never unfolded.
3. *Ranges and agreement*: the ranges that a sized table gives (`sized_comp1_lt` and eight
   companions), agreement as a symmetric relation (`Agree.symm`), the image of a typed unknown
   under two maps that agree (`onUnknown_of_agree`), and the reindexing, `Commutes` and `Strict`
   along two maps that agree (`reindex_of_agree`, `commutes_of_agree`, `strict_of_agree`).
4. *(3) Typed map carriers*, `centralBundles_carriers_holds`: a carrier's total components on the
   declared ranges (`Carrier.total_one` and its three companions), a carrier determined by its
   components (`Carrier.ext`), agreement as equality of carriers (`Carrier.eq_iff_agree`), and the
   carrier of a map that commutes (`Carrier.agree_ofCommutes`, `Carrier.ofCommutes_total`).
5. *Codes and (4) the identity*, `centralBundles_identity_holds`: the total assignment of a code
   below and beyond the coordinates (`Code.toRecord_of_lt`, `Code.toRecord_of_le`,
   `toRecord_codeOf_of_lt`); the identity carrier agreeing with #543's identity map of tables
   (`Carrier.agree_identity`), whose reindexing is #543's `TableMap.reindex_identity` below the
   coordinates and `TableMap.reindex_of_none` beyond; and the identity carrier strict at a sized
   table (`Carrier.strict_identity`), from #549's `CentralStrictMaps.strict_identity`.
6. *(5) The composition*, `centralBundles_comp_holds`: unit and associativity by definition; the
   composite agreeing with #543's composite (`Carrier.agree_comp`); and #549's (B3),
   `centralStrictMaps_comp_holds`, read on carriers (`Carrier.Commutes.comp`,
   `Carrier.reindex_comp`, `Carrier.restrict_comp`, `Carrier.Strict.comp`), with the restriction of
   a total assignment's code (`Carrier.restrict_codeOf`), from #543's `TableMap.readThrough_congr`.
7. *(6) Codes and admitted classes*, `centralBundles_classes_holds`: values of assignments that
   agree at the coordinates (`value_of_agree`); admission of a value as the seven laws of a record
   (`admitted_value_iff`), from #540's (T4) and (T1); members through #530's classification at
   #540's generated system; and strict restriction of admitted codes (`Carrier.Strict.admitted`)
   from #549's (R1), `centralStrictMaps_laws_holds`.
8. *The category* (`strictCategory`): the checked tables and the strict carriers, with the
   identity carriers and the composite; its laws are the carriers' unit and associativity.

**Source contract.** As in `CaseTyped.CentralBundles`: the reviews of #549 (item 6), #553
(item 5), #544 (items 1 and 7), #543 (items 5, 6 and 8) and #535 (item 5); H8-15 (#58 record
7342327667), §c, l. 31. And the theorems of #530, #540, #543, #544 and #549, used as stated:
`constraintCompiler_classification_holds`, `RecordShape.value_eq_iff`, `readThrough_coord`,
`readThrough_const`; `CentralLaws.position_eq_none_iff`, `CentralLaws.getElem?_of_position`,
`CentralLaws.Tables.read_of_slot_some`, `CentralLaws.Tables.value_of_slot_some`,
`CentralLaws.Tables.value_of_not_mem`, `CentralLaws.Tables.arity_shape`,
`CentralLaws.Tables.value_eq_iff`, `CentralLaws.Tables.satisfies_iff`,
`CentralLaws.Tables.satisfies_value_iff`, `CentralLaws.Tables.wellScoped`,
`centralLaws_wellScoped_holds`, `centralLaws_admitted_holds`;
`CentralRestriction.TableMap.reindex_identity`, `CentralRestriction.TableMap.reindex_of_none`,
`CentralRestriction.TableMap.readThrough_congr`; `CentralTables.validate_iff`,
`CentralTables.entry_lt`, `CentralTables.entry2_lt`, `CentralTables.Sized.src_lt`,
`CentralTables.Sized.src2_lt`, `CentralTables.wellTyped_c` and its three companions,
`CentralTables.mem_coordinates_iff`, `CentralTables.normalised_of_not_mem`,
`CentralTables.read_eq_zero_iff`, `CentralTables.WellFormed.readings_wellTyped`;
`CentralStrictMaps.strict_identity`, `centralStrictMaps_comp_holds` and
`centralStrictMaps_laws_holds`. The category is `LocalisedStellar.CategoryData`, the record of a
category's data that `CaseTyped.ArrowCategory` already uses.

**What is not claimed.**
- Anything about the pole beyond #530's and #540's theorems, which are used as stated.
- That the category is more than a category: its objects are checked tables and its arrows strict
  carriers, with the composite and the identities of carriers. It is not a 2-category, no strict
  2-functor is a functor of it, nothing compares it with pseudofunctors, with the total
  Grothendieck 2-groupoid or with H8-13, and no statement takes `CentralTables.StrictLaws`.
- A functor from the category to codes: the restriction's identity and composition are stated,
  as equalities of codes, and nothing is bundled from them.
- Anything about dependent or higher types, identity types or univalence.

**Choices made here.**
- *The lookup's agreement is read off its result's proofs*: a result of an unknown is unique, so
  each clause is proved of every result, the lookup's among them.
- *The ranges of a sized table are read directly*, nine lemmas beside #544's three
  (`CentralTables.Sized.src_lt` and its companions), since the agreement lemmas take `Sized` and
  #544's other lookups take `WellFormed`. They are candidates to move beside #544's three.
- *#549's (B3) is used as stated*, at the composite's agreement class: no clause of `Commutes` is
  proved again for carriers, but through agreement.
- *Admission is read through #540's (T4)*, at the family that #535's checked compiler returns,
  which (T1) shows is `RecordShape.compile`'s.

**Choice.** One theorem uses `Classical.choice`: `centralBundles_classes_holds`, in its clause
on members, through #530's classification. Every other declaration uses at most `propext` and
`Quot.sound`; `Decidable` instances decide typing, membership and the comparisons, so no case
split is classical.

**Ledger** (plan §4). Scope: base. Generated here: the six `_holds` theorems, each with its
statement's row, which is now proved (G1.rel, given L.encoding, or S0.* and L.encoding). Support,
proved: the lemmas on the constructor, the lookup results, ranges, agreement, carriers, codes,
identity, composition and admission, and the category (L.encoding). Supplied here: nothing.

**Imports.** `CaseTyped.CentralBundles`, for the statements and the supplied definitions;
`CaseTyped.CentralStrictMapProofs`, for #549's theorems, and through it #543's, #544's and #540's
proofs and #530's; `LocalisedStellar.CategoryData`, for the record of a category. No calibration
module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralBundles

open CentralLaws CentralRestriction CentralTables

/-! ## 1. Checked tables (1) -/

/-- **The checked constructor where the validation passes** (support; ledger L.encoding): the
bundle of the tables, with the proof that `CentralTables.validate_iff` reads off the validation. -/
theorem check_of_validate {T : Tables} (h : validate T = true) :
    check T = some ⟨T, (validate_iff T).mp h⟩ := by
  unfold check
  rw [dite_eq_left h]

/-- **The checked constructor where the validation fails** (support; ledger L.encoding). -/
theorem check_of_not_validate {T : Tables} (h : ¬ validate T = true) : check T = none := by
  unfold check
  rw [dite_eq_right h]

/-- **A bundle is determined by its tables** (support; ledger L.encoding): the bundle adds a proof
and no data, an equality of bundles. -/
theorem Checked.ext {C C' : Checked} (h : C.tables = C'.tables) : C = C' := by
  cases C
  cases C'
  cases h
  rfl

end CentralBundles

/-- **(1) Checked tables, proved** (generated; ledger G1.rel, given L.encoding; the review of
#549, review 6174340533, item 6; the review of #553, review 6175901374, item 5):
`centralBundles_checked`. The constructor returns the bundle of the supplied tables where #544's
validation passes (`CentralBundles.check_of_validate`) and none where it fails
(`CentralBundles.check_of_not_validate`); a bundle is determined by its tables
(`CentralBundles.Checked.ext`). No axiom of choice. -/
theorem centralBundles_checked_holds : centralBundles_checked := by
  have htables : ∀ (T : CentralLaws.Tables) (C : CentralBundles.Checked),
      CentralBundles.check T = some C → C.tables = T := by
    intro T C h
    by_cases hv : CentralTables.validate T = true
    · rw [CentralBundles.check_of_validate hv] at h
      obtain rfl := Option.some.inj h
      rfl
    · rw [CentralBundles.check_of_not_validate hv] at h
      cases h
  have hsome : ∀ T : CentralLaws.Tables,
      (∃ C, CentralBundles.check T = some C) ↔ CentralTables.validate T = true := fun T =>
    ⟨fun ⟨C, h⟩ => (CentralTables.validate_iff T).mpr (htables T C h ▸ C.wellFormed),
      fun hv => ⟨_, CentralBundles.check_of_validate hv⟩⟩
  refine ⟨fun T => ⟨htables T, (hsome T).trans (CentralTables.validate_iff T), hsome T⟩,
    fun C C' => ⟨fun h => h ▸ rfl, CentralBundles.Checked.ext⟩, fun C => ?_⟩
  rw [CentralBundles.check_of_validate ((CentralTables.validate_iff _).mpr C.wellFormed)]

namespace CentralBundles

open CentralLaws CentralRestriction CentralTables

/-! ## 2. Typed lookup results (2) -/

namespace LookupResult

variable {T : Tables} {x : Unknown}

/-- **An unknown with a slot is a coordinate** (support; ledger L.encoding): the unknown at its
place in #540's list (`CentralLaws.getElem?_of_position`). -/
theorem mem_of_slot {i : Nat} (h : T.slot x = some i) : x ∈ T.coordinates :=
  List.mem_of_getElem? (getElem?_of_position h)

/-- **A lookup result is unique** (support; ledger L.encoding; the review of #544, item 7): any two
results of one unknown are equal, *an equality of results*. A coordinate has a slot, so it is
well-typed and not normalised (#544's `mem_coordinates_iff`), which excludes the two other cases;
a legitimate zero is well-typed, which excludes invalid; and two coordinates have one slot. The
proofs are irrelevant. -/
theorem unique (l l' : LookupResult T x) : l = l' := by
  cases l with
  | coordinate i h =>
      cases l' with
      | coordinate j h' =>
          obtain rfl : i = j := Option.some.inj (h.symm.trans h')
          rfl
      | zero _ hn => exact absurd hn ((mem_coordinates_iff T x).mp (mem_of_slot h)).2
      | invalid hw => exact absurd ((mem_coordinates_iff T x).mp (mem_of_slot h)).1 hw
  | zero hw hn =>
      cases l' with
      | coordinate j h' => exact absurd hn ((mem_coordinates_iff T x).mp (mem_of_slot h')).2
      | zero => rfl
      | invalid hw' => exact absurd hw hw'
  | invalid hw =>
      cases l' with
      | coordinate j h' => exact absurd ((mem_coordinates_iff T x).mp (mem_of_slot h')).1 hw
      | zero hw' _ => exact absurd hw' hw
      | invalid => rfl

end LookupResult

end CentralBundles

/-- **(2) Typed lookup results, proved** (generated; ledger G1.rel, given L.encoding; the review of
#544, review 6172458328, item 7; the review of #549, item 6): `centralBundles_lookup`. A result is
unique (`CentralBundles.LookupResult.unique`), so each case holds iff the condition that its proof
states does; the raw reading is #540's at the slot (`CentralLaws.Tables.read_of_slot_some`,
`CentralLaws.Tables.value_of_slot_some`, `CentralLaws.Tables.value_of_not_mem`) and the zero form
off the coordinates (#544's `read_eq_zero_iff`); and at checked tables every read of the laws is
well-typed (#544's `WellFormed.readings_wellTyped`), so it is no invalid unknown. No axiom of
choice. -/
theorem centralBundles_lookup_holds : centralBundles_lookup := by
  intro C x
  have hsub : ∀ l l' : CentralBundles.LookupResult C.tables x, l = l' :=
    CentralBundles.LookupResult.unique
  have hcoord : ∀ i, (∃ h, C.lookup x = .coordinate i h) ↔ C.tables.slot x = some i :=
    fun i => ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, hsub _ _⟩⟩
  have hmem : (∃ i h, C.lookup x = .coordinate i h) ↔ x ∈ C.tables.coordinates := by
    refine ⟨fun ⟨_, h, _⟩ => CentralBundles.LookupResult.mem_of_slot h, fun hx => ?_⟩
    obtain ⟨i, hs⟩ := Option.ne_none_iff_exists'.mp
      fun hs => CentralLaws.position_eq_none_iff.mp hs hx
    exact ⟨i, (hcoord i).mpr hs⟩
  have hzero : (∃ h h', C.lookup x = .zero h h') ↔
      CentralTables.WellTyped C.tables x ∧ CentralTables.Normalised C.tables x :=
    ⟨fun ⟨h, h', _⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h', hsub _ _⟩⟩
  have hinvalid : (∃ h, C.lookup x = .invalid h) ↔ ¬ CentralTables.WellTyped C.tables x :=
    ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, hsub _ _⟩⟩
  have hnot : x ∉ C.tables.coordinates ↔
      (∃ h h', C.lookup x = .zero h h') ∨ ∃ h, C.lookup x = .invalid h := by
    rw [hzero, hinvalid]
    constructor
    · intro hx
      by_cases hw : CentralTables.WellTyped C.tables x
      · exact .inl ⟨hw, CentralTables.normalised_of_not_mem hw hx⟩
      · exact .inr hw
    · rintro (⟨-, hn⟩ | hw) hx
      · exact ((CentralTables.mem_coordinates_iff _ x).mp hx).2 hn
      · exact hw ((CentralTables.mem_coordinates_iff _ x).mp hx).1
  refine ⟨hsub, hcoord, hmem, hmem.trans (CentralTables.mem_coordinates_iff _ x), hzero,
    hinvalid,
    fun i h _ => ⟨C.tables.read_of_slot_some h, fun a => C.tables.value_of_slot_some a h⟩,
    (CentralTables.read_eq_zero_iff _ x).trans hnot,
    fun hz a => C.tables.value_of_not_mem a (hnot.mpr hz), fun ⟨r, hr, hx⟩ => ?_⟩
  have hw := C.wellFormed.readings_wellTyped r hr x hx
  by_cases hm : x ∈ C.tables.coordinates
  · exact .inl (hmem.mpr hm)
  · exact .inr (hzero.mpr ⟨hw, CentralTables.normalised_of_not_mem hw hm⟩)

namespace CentralBundles

open CentralLaws CentralRestriction CentralTables

/-! ## 3. Ranges and agreement -/

/-! The ranges that a sized table gives, beside #544's `Sized.src_lt`, `Sized.src2_lt` and
`Sized.src1_lt`: each reads one list of `CentralTables.Sized`. -/

variable {T : Tables}

/-- **A composite of two 1-cells of a sized table is a 1-cell** (support; ledger L.encoding). -/
theorem sized_comp1_lt (hT : Sized T) {w u : Nat} (hw : w < T.cells1) (hu : u < T.cells1) :
    T.comp1 w u < T.cells1 :=
  let ⟨_, _, _, h, _⟩ := hT
  entry2_lt h hw hu

/-- **The target of a 2-cell of a sized table is a 1-cell** (support; ledger L.encoding). -/
theorem sized_tgt2_lt (hT : Sized T) {θ : Nat} (hθ : θ < T.cells2) : T.tgt2 θ < T.cells1 :=
  let ⟨_, _, _, _, _, h, _⟩ := hT
  entry_lt h hθ

/-- **A vertical composite of a sized table is a 2-cell** (support; ledger L.encoding). -/
theorem sized_vcomp_lt (hT : Sized T) {η θ : Nat} (hη : η < T.cells2) (hθ : θ < T.cells2) :
    T.vcomp η θ < T.cells2 :=
  let ⟨_, _, _, _, _, _, _, h, _⟩ := hT
  entry2_lt h hη hθ

/-- **A horizontal composite of a sized table is a 2-cell** (support; ledger L.encoding). -/
theorem sized_hcomp_lt (hT : Sized T) {η θ : Nat} (hη : η < T.cells2) (hθ : θ < T.cells2) :
    T.hcomp η θ < T.cells2 :=
  let ⟨_, _, _, _, _, _, _, _, h, _⟩ := hT
  entry2_lt h hη hθ

/-- **The target of an arrow of a sized table is a point** (support; ledger L.encoding). -/
theorem sized_tgt_lt (hT : Sized T) {h : Nat} (hh : h < T.arrows) : T.tgt h < T.points :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, h', _⟩ := hT
  entry_lt h' hh

/-- **A composite of two arrows of a sized table is an arrow** (support; ledger L.encoding). -/
theorem sized_comp_lt (hT : Sized T) {k h : Nat} (hk : k < T.arrows) (hh : h < T.arrows) :
    T.comp k h < T.arrows :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h', _⟩ := hT
  entry2_lt h' hk hh

/-- **The image of a point of a sized table is a point** (support; ledger L.encoding). -/
theorem sized_actObj_lt (hT : Sized T) {u a : Nat} (hu : u < T.cells1) (ha : a < T.points) :
    T.actObj u a < T.points :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hT
  entry2_lt h hu ha

/-- **The image of an arrow of a sized table is an arrow** (support; ledger L.encoding). -/
theorem sized_actArr_lt (hT : Sized T) {u h : Nat} (hu : u < T.cells1) (hh : h < T.arrows) :
    T.actArr u h < T.arrows :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h', _⟩ := hT
  entry2_lt h' hu hh

/-- **A component of a sized table is an arrow** (support; ledger L.encoding). -/
theorem sized_actCell_lt (hT : Sized T) {θ a : Nat} (hθ : θ < T.cells2) (ha : a < T.points) :
    T.actCell θ a < T.arrows :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hT
  entry2_lt h hθ ha

/-- **Agreement on the declared ranges is symmetric** (support; ledger L.encoding). -/
theorem Agree.symm {Δ : Tables} {σ σ' : TableMap} (h : Agree Δ σ σ') : Agree Δ σ' σ :=
  ⟨fun u hu => (h.1 u hu).symm, fun θ hθ => (h.2.1 θ hθ).symm,
    fun p hp => (h.2.2.1 p hp).symm, fun a ha => (h.2.2.2 a ha).symm⟩

/-- **Two maps that agree send a typed unknown to one unknown** (support; ledger L.encoding): a
typed unknown's indices are declared cells. -/
theorem onUnknown_of_agree {Δ : Tables} {σ σ' : TableMap} (hag : Agree Δ σ σ') {x : Unknown}
    (hx : WellTyped Δ x) : σ.onUnknown x = σ'.onUnknown x := by
  obtain ⟨h1, h2, h3, h4⟩ := hag
  cases x with
  | c k h =>
      obtain ⟨hk, hh, -⟩ := wellTyped_c.mp hx
      show Unknown.c (σ.arrow k) (σ.arrow h) = Unknown.c (σ'.arrow k) (σ'.arrow h)
      rw [h4 k hk, h4 h hh]
  | b u h =>
      obtain ⟨hu, hh, -⟩ := wellTyped_b.mp hx
      show Unknown.b (σ.one u) (σ.arrow h) = Unknown.b (σ'.one u) (σ'.arrow h)
      rw [h1 u hu, h4 h hh]
  | t w u a =>
      obtain ⟨hw, hu, ha, -⟩ := wellTyped_t.mp hx
      show Unknown.t (σ.one w) (σ.one u) (σ.point a) =
        Unknown.t (σ'.one w) (σ'.one u) (σ'.point a)
      rw [h1 w hw, h1 u hu, h3 a ha]
  | z θ a =>
      obtain ⟨hθ, ha, -⟩ := wellTyped_z.mp hx
      show Unknown.z (σ.two θ) (σ.point a) = Unknown.z (σ'.two θ) (σ'.point a)
      rw [h2 θ hθ, h3 a ha]

/-- **The reindexing depends only on agreement on the declared ranges** (support; ledger
L.encoding; the review of #549, item 6): *an equality of functions*, along any two maps that agree,
at any tables. The reindexing reads the map at the coordinates of `Δ`, which are typed
(#544's `mem_coordinates_iff`). -/
theorem reindex_of_agree {Δ Γ : Tables} {σ σ' : TableMap} (hag : Agree Δ σ σ') :
    σ.reindex Δ Γ = σ'.reindex Δ Γ := by
  have himages : σ.images Δ Γ = σ'.images Δ Γ :=
    List.map_congr_left fun x hx => by
      rw [onUnknown_of_agree hag ((mem_coordinates_iff Δ x).mp hx).1]
  unfold TableMap.reindex
  rw [himages]

/-- **`Commutes` depends only on agreement, at a sized source** (support; ledger L.encoding; the
review of #549, item 6): each clause reads the map at declared cells and at the results of the
source's operations there, which are declared at a sized source. Clause by clause, each value of
`σ'` is rewritten to `σ`'s. -/
theorem commutes_of_agree {Δ Γ : Tables} {σ σ' : TableMap} (hΔ : Sized Δ) (hag : Agree Δ σ σ')
    (hσ : CentralStrictMaps.Commutes σ Δ Γ) : CentralStrictMaps.Commutes σ' Δ Γ := by
  obtain ⟨a1, a2, a3, a4⟩ := hag
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hσ
  refine ⟨fun u hu => ?_, fun θ hθ => ?_, fun p hp => ?_, fun h hh => ?_, fun k hk h hh hc => ?_,
    fun w hw u hu hc => ?_, fun η hη θ hθ hc => ?_, fun η hη θ hθ hc => ?_, fun h hh => ?_,
    fun u hu hi => ?_, fun θ hθ => ?_, fun u hu p hp ho => ?_, fun u hu h hh ho => ?_,
    fun θ hθ p hp ho => ?_⟩
  · rw [← a1 u hu]
    exact c1 u hu
  · rw [← a2 θ hθ]
    exact c2 θ hθ
  · rw [← a3 p hp]
    exact c3 p hp
  · rw [← a4 h hh]
    exact c4 h hh
  · rw [← a4 k hk, ← a4 h hh, ← a4 _ (sized_comp_lt hΔ hk hh)]
    exact c5 k hk h hh hc
  · rw [← a1 w hw, ← a1 u hu, ← a1 _ (sized_comp1_lt hΔ hw hu)]
    exact c6 w hw u hu hc
  · rw [← a2 η hη, ← a2 θ hθ, ← a2 _ (sized_vcomp_lt hΔ hη hθ)]
    exact c7 η hη θ hθ hc
  · rw [← a2 η hη, ← a2 θ hθ, ← a2 _ (sized_hcomp_lt hΔ hη hθ)]
    exact c8 η hη θ hθ hc
  · rw [← a4 h hh, ← a3 _ (hΔ.src_lt hh), ← a3 _ (sized_tgt_lt hΔ hh)]
    exact c9 h hh
  · rw [← a1 u hu]
    exact c10 u hu hi
  · rw [← a2 θ hθ, ← a1 _ (hΔ.src2_lt hθ), ← a1 _ (sized_tgt2_lt hΔ hθ)]
    exact c11 θ hθ
  · rw [← a1 u hu, ← a3 p hp, ← a3 _ (sized_actObj_lt hΔ hu hp)]
    exact c12 u hu p hp ho
  · rw [← a1 u hu, ← a4 h hh, ← a4 _ (sized_actArr_lt hΔ hu hh)]
    exact c13 u hu h hh ho
  · rw [← a2 θ hθ, ← a3 p hp, ← a4 _ (sized_actCell_lt hΔ hθ hp)]
    exact c14 θ hθ p hp ho

/-- **`Strict` depends only on agreement, at a sized source** (support; ledger L.encoding): the
moduli are the tables', and `Commutes` is `commutes_of_agree`. -/
theorem strict_of_agree {Δ Γ : Tables} {σ σ' : TableMap} (hΔ : Sized Δ) (hag : Agree Δ σ σ')
    (hσ : CentralStrictMaps.Strict σ Δ Γ) : CentralStrictMaps.Strict σ' Δ Γ :=
  ⟨hσ.1, commutes_of_agree hΔ hag hσ.2⟩

/-! ## 4. Typed map carriers (3) -/

namespace Carrier

variable {Ε Δ Γ : Tables}

/-- **A carrier's total component on 1-cells, at a declared 1-cell** (support; ledger
L.encoding). -/
theorem total_one (φ : Carrier Δ Γ) {u : Nat} (hu : u < Δ.cells1) :
    φ.total.one u = (φ.one ⟨u, hu⟩).val := dite_eq_left hu

/-- **A carrier's total component on 2-cells, at a declared 2-cell** (support; ledger
L.encoding). -/
theorem total_two (φ : Carrier Δ Γ) {θ : Nat} (hθ : θ < Δ.cells2) :
    φ.total.two θ = (φ.two ⟨θ, hθ⟩).val := dite_eq_left hθ

/-- **A carrier's total component on points, at a declared point** (support; ledger
L.encoding). -/
theorem total_point (φ : Carrier Δ Γ) {p : Nat} (hp : p < Δ.points) :
    φ.total.point p = (φ.point ⟨p, hp⟩).val := dite_eq_left hp

/-- **A carrier's total component on arrows, at a declared arrow** (support; ledger
L.encoding). -/
theorem total_arrow (φ : Carrier Δ Γ) {h : Nat} (hh : h < Δ.arrows) :
    φ.total.arrow h = (φ.arrow ⟨h, hh⟩).val := dite_eq_left hh

/-- **A carrier is determined by its four components** (support; ledger L.encoding), *an equality
of carriers*. -/
theorem ext {φ φ' : Carrier Δ Γ} (h1 : φ.one = φ'.one) (h2 : φ.two = φ'.two)
    (h3 : φ.point = φ'.point) (h4 : φ.arrow = φ'.arrow) : φ = φ' := by
  obtain ⟨one, two, point, arrow⟩ := φ
  obtain ⟨one', two', point', arrow'⟩ := φ'
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

/-- **Two carriers are equal iff their total components agree on the declared ranges** (support;
ledger L.encoding; the review of #549, item 6): the carriers are the classes of their total
components under agreement. -/
theorem eq_iff_agree (φ φ' : Carrier Δ Γ) : φ = φ' ↔ Agree Δ φ.total φ'.total := by
  constructor
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro ⟨h1, h2, h3, h4⟩
    exact ext
      (funext fun u => Fin.ext ((total_one φ u.isLt).symm.trans
        ((h1 u u.isLt).trans (total_one φ' u.isLt))))
      (funext fun θ => Fin.ext ((total_two φ θ.isLt).symm.trans
        ((h2 θ θ.isLt).trans (total_two φ' θ.isLt))))
      (funext fun p => Fin.ext ((total_point φ p.isLt).symm.trans
        ((h3 p p.isLt).trans (total_point φ' p.isLt))))
      (funext fun a => Fin.ext ((total_arrow φ a.isLt).symm.trans
        ((h4 a a.isLt).trans (total_arrow φ' a.isLt))))

/-- **The carrier of a map that commutes agrees with it** (support; ledger L.encoding): on the
declared ranges, the carrier's total components are the map's values. -/
theorem agree_ofCommutes (σ : TableMap) (h : CentralStrictMaps.Commutes σ Δ Γ) :
    Agree Δ (ofCommutes σ h).total σ :=
  ⟨fun _ hu => total_one _ hu, fun _ hθ => total_two _ hθ, fun _ hp => total_point _ hp,
    fun _ ha => total_arrow _ ha⟩

/-- **A carrier that commutes is the carrier of its total components** (support; ledger
L.encoding), *an equality of carriers*. -/
theorem ofCommutes_total (φ : Carrier Δ Γ) (h : φ.Commutes) : ofCommutes φ.total h = φ :=
  ext (funext fun u => Fin.ext (total_one φ u.isLt))
    (funext fun θ => Fin.ext (total_two φ θ.isLt))
    (funext fun p => Fin.ext (total_point φ p.isLt))
    (funext fun a => Fin.ext (total_arrow φ a.isLt))

end Carrier

end CentralBundles

/-- **(3) Typed map carriers, proved** (generated; ledger G1.rel, given L.encoding; the review of
#549, review 6174340533, item 6; the review of #553, review 6175901374, item 5):
`centralBundles_carriers`. The ranges are the finite components'
(`CentralBundles.Carrier.total_one` and its companions); equality of carriers is agreement of the
total components (`CentralBundles.Carrier.eq_iff_agree`); the reindexing, `Commutes` and `Strict`
depend only on agreement (`CentralBundles.reindex_of_agree`, at any tables;
`CentralBundles.commutes_of_agree` and `CentralBundles.strict_of_agree`, at a sized source); and a
map that commutes is its carrier's class (`CentralBundles.Carrier.agree_ofCommutes`,
`CentralBundles.Carrier.ofCommutes_total`). No axiom of choice. -/
theorem centralBundles_carriers_holds : centralBundles_carriers := by
  intro Δ Γ
  refine ⟨fun φ => ⟨fun u hu => ?_, fun θ hθ => ?_, fun p hp => ?_, fun h hh => ?_⟩,
    CentralBundles.Carrier.eq_iff_agree, fun σ σ' hag => CentralBundles.reindex_of_agree hag,
    fun hΔ σ σ' hag => ⟨⟨CentralBundles.commutes_of_agree hΔ hag,
        CentralBundles.commutes_of_agree hΔ hag.symm⟩,
      ⟨CentralBundles.strict_of_agree hΔ hag, CentralBundles.strict_of_agree hΔ hag.symm⟩⟩,
    fun σ h => ⟨CentralBundles.Carrier.agree_ofCommutes σ h, fun hΔ =>
      ⟨CentralBundles.commutes_of_agree hΔ (CentralBundles.Carrier.agree_ofCommutes σ h).symm h,
        fun hs => CentralBundles.strict_of_agree hΔ
          (CentralBundles.Carrier.agree_ofCommutes σ h).symm hs⟩⟩,
    CentralBundles.Carrier.ofCommutes_total⟩
  · rw [CentralBundles.Carrier.total_one φ hu]
    exact (φ.one _).isLt
  · rw [CentralBundles.Carrier.total_two φ hθ]
    exact (φ.two _).isLt
  · rw [CentralBundles.Carrier.total_point φ hp]
    exact (φ.point _).isLt
  · rw [CentralBundles.Carrier.total_arrow φ hh]
    exact (φ.arrow _).isLt

namespace CentralBundles

open CentralLaws CentralRestriction CentralTables

/-! ## 5. Codes, and the identity (4) -/

/-- **The total assignment of a code below the coordinates** (support; ledger L.encoding). -/
theorem Code.toRecord_of_lt {T : Tables} (c : Code T) {i : Nat}
    (hi : i < T.coordinates.length) : c.toRecord i = c ⟨i, hi⟩ := dite_eq_left hi

/-- **The total assignment of a code beyond the coordinates** (support; ledger L.encoding): `0`. -/
theorem Code.toRecord_of_le {T : Tables} (c : Code T) {i : Nat}
    (hi : T.coordinates.length ≤ i) : c.toRecord i = 0 := dite_eq_right (Nat.not_lt_of_le hi)

/-- **The code of a total assignment, below the coordinates** (support; ledger L.encoding). -/
theorem toRecord_codeOf_of_lt {T : Tables} (a : Nat → Nat) {i : Nat}
    (hi : i < T.coordinates.length) : (codeOf T a).toRecord i = a i := dite_eq_left hi

/-- **The identity carrier agrees with #543's identity map of tables** (support; ledger
L.encoding): on the declared ranges, each cell goes to itself in both. -/
theorem Carrier.agree_identity (T : Tables) :
    Agree T (Carrier.identity T).total TableMap.identity :=
  ⟨fun _ hu => Carrier.total_one _ hu, fun _ hθ => Carrier.total_two _ hθ,
    fun _ hp => Carrier.total_point _ hp, fun _ ha => Carrier.total_arrow _ ha⟩

/-- **The identity carrier of a sized table is strict** (support; ledger L.encoding): #549's
identity map of tables is strict (`CentralStrictMaps.strict_identity`), and agrees with it. -/
theorem Carrier.strict_identity {T : Tables} (hT : Sized T) : (Carrier.identity T).Strict :=
  strict_of_agree hT (Carrier.agree_identity T).symm (CentralStrictMaps.strict_identity T)

/-- **#543's identity's reindexing, on total assignments** (support; ledger L.encoding; the review
of #549, item 6: "beyond arity it is constant zero"): a total assignment read through it is its
code's total assignment, *an equality of functions on `Nat`*: below the coordinates #543's
`TableMap.reindex_identity`, and beyond them `TableMap.reindex_of_none`. -/
theorem readThrough_identity (T : Tables) (a : Nat → Nat) :
    readThrough (TableMap.identity.reindex T T) a = (codeOf T a).toRecord := by
  funext j
  by_cases hj : j < T.coordinates.length
  · rw [readThrough_coord a (TableMap.reindex_identity T hj), toRecord_codeOf_of_lt a hj]
  · have hle := Nat.le_of_not_lt hj
    rw [readThrough_const a (TableMap.reindex_of_none _ (List.getElem?_eq_none_iff.mpr hle)),
      Code.toRecord_of_le _ hle]

/-- **The code of a code's total assignment is the code** (support; ledger L.encoding), *an
equality of codes*. -/
theorem codeOf_toRecord {T : Tables} (c : Code T) : codeOf T c.toRecord = c :=
  funext fun j => c.toRecord_of_lt j.isLt

/-- **The identity carrier restricts each code to itself** (support; ledger L.encoding; the review
of #549, item 6: "Identity reindexing is identity on declared coordinates"), at any tables, *an
equality of codes*. -/
theorem Carrier.restrict_identity (T : Tables) (c : Code T) :
    (Carrier.identity T).restrict c = c := by
  show codeOf T (readThrough ((Carrier.identity T).total.reindex T T) c.toRecord) = c
  rw [reindex_of_agree (Carrier.agree_identity T), readThrough_identity, codeOf_toRecord,
    codeOf_toRecord]

end CentralBundles

/-- **(4) The identity, on codes, proved** (generated; ledger G1.rel, given L.encoding; the review
of #549, review 6174340533, item 6): `centralBundles_identity`. The identity carrier agrees with
#543's identity map of tables (`CentralBundles.Carrier.agree_identity`), so the two have one
reindexing (`CentralBundles.reindex_of_agree`); a total assignment read through it is its code's
total assignment (`CentralBundles.readThrough_identity`); so the restriction is the identity on
codes (`CentralBundles.Carrier.restrict_identity`), and at checked tables the identity carrier is
strict (`CentralBundles.Carrier.strict_identity`). No axiom of choice. -/
theorem centralBundles_identity_holds : centralBundles_identity := by
  refine ⟨fun T => ⟨CentralBundles.Carrier.restrict_identity T,
    CentralBundles.reindex_of_agree (CentralBundles.Carrier.agree_identity T),
    fun j hj => CentralRestriction.TableMap.reindex_of_none _ (List.getElem?_eq_none_iff.mpr hj),
    CentralBundles.readThrough_identity T, fun a => ?_⟩,
    fun C => CentralBundles.Carrier.strict_identity C.wellFormed.1⟩
  rw [CentralBundles.readThrough_identity]
  constructor
  · intro h j hj
    rw [← congrFun h j, CentralBundles.Code.toRecord_of_le _ hj]
  · intro h
    funext j
    by_cases hj : j < T.coordinates.length
    · exact CentralBundles.toRecord_codeOf_of_lt a hj
    · have hle := Nat.le_of_not_lt hj
      rw [CentralBundles.Code.toRecord_of_le _ hle, h j hle]

namespace CentralBundles

open CentralLaws CentralRestriction CentralTables

/-! ## 6. The composition (5) -/

namespace Carrier

variable {Ε Δ Γ : Tables}

/-- **The composite's total components are #543's composite, on the declared ranges** (support;
ledger L.encoding): the first carrier lands in the declared ranges of the middle tables, where the
second carrier's total components are its components. -/
theorem agree_comp (φ : Carrier Ε Δ) (ψ : Carrier Δ Γ) :
    Agree Ε (ψ.comp φ).total (ψ.total.comp φ.total) := by
  refine ⟨fun u hu => ?_, fun θ hθ => ?_, fun p hp => ?_, fun a ha => ?_⟩
  · show (ψ.comp φ).total.one u = ψ.total.one (φ.total.one u)
    rw [total_one (ψ.comp φ) hu, total_one φ hu, total_one ψ (φ.one ⟨u, hu⟩).isLt]
    rfl
  · show (ψ.comp φ).total.two θ = ψ.total.two (φ.total.two θ)
    rw [total_two (ψ.comp φ) hθ, total_two φ hθ, total_two ψ (φ.two ⟨θ, hθ⟩).isLt]
    rfl
  · show (ψ.comp φ).total.point p = ψ.total.point (φ.total.point p)
    rw [total_point (ψ.comp φ) hp, total_point φ hp, total_point ψ (φ.point ⟨p, hp⟩).isLt]
    rfl
  · show (ψ.comp φ).total.arrow a = ψ.total.arrow (φ.total.arrow a)
    rw [total_arrow (ψ.comp φ) ha, total_arrow φ ha, total_arrow ψ (φ.arrow ⟨a, ha⟩).isLt]
    rfl

/-- **The restriction of a total assignment has the restriction of its code for its code**
(support; ledger L.encoding; the review of #543, item 5, "coordinatewise equality of in-range
codes"): *an equality of codes*, along any carrier, by #543's `TableMap.readThrough_congr`. -/
theorem restrict_codeOf (φ : Carrier Δ Γ) (a : Nat → Nat) :
    codeOf Δ (readThrough (φ.total.reindex Δ Γ) a) = φ.restrict (codeOf Γ a) :=
  funext fun j =>
    TableMap.readThrough_congr φ.total (fun _ hi => (toRecord_codeOf_of_lt a hi).symm) j.isLt

/-- **Carriers that commute compose, at a sized first source** (support; ledger L.encoding): #549's
`Commutes.compose`, through (B3), at #543's composite, which agrees with the composite carrier. -/
theorem Commutes.comp {φ : Carrier Ε Δ} {ψ : Carrier Δ Γ} (hΕ : Sized Ε) (hφ : φ.Commutes)
    (hψ : ψ.Commutes) : (ψ.comp φ).Commutes :=
  commutes_of_agree hΕ (agree_comp φ ψ).symm
    ((centralStrictMaps_comp_holds.2 Ε Δ Γ φ.total ψ.total hΕ).1 hφ hψ).1

/-- **The reindexing of a composite of carriers that commute** (support; ledger L.encoding; #549's
(B3)): #530's `composeSources` of the two, *an equality of functions*, at a sized first source. -/
theorem reindex_comp {φ : Carrier Ε Δ} {ψ : Carrier Δ Γ} (hΕ : Sized Ε) (hφ : φ.Commutes)
    (hψ : ψ.Commutes) :
    (ψ.comp φ).total.reindex Ε Γ = composeSources (φ.total.reindex Ε Δ) (ψ.total.reindex Δ Γ) :=
  (reindex_of_agree (agree_comp φ ψ)).trans
    ((centralStrictMaps_comp_holds.2 Ε Δ Γ φ.total ψ.total hΕ).1 hφ hψ).2.1

/-- **The restriction of codes along a composite of carriers that commute** (support; ledger
L.encoding): along `ψ`, then along `φ`, *an equality of codes*, at a sized first source. #549's
(B3) reads a record through the composite as through `ψ`, then `φ`, and the code of the middle
record is `ψ`'s restriction (`Carrier.restrict_codeOf`). -/
theorem restrict_comp {φ : Carrier Ε Δ} {ψ : Carrier Δ Γ} (hΕ : Sized Ε) (hφ : φ.Commutes)
    (hψ : ψ.Commutes) (c : Code Γ) : (ψ.comp φ).restrict c = φ.restrict (ψ.restrict c) := by
  show codeOf Ε (readThrough ((ψ.comp φ).total.reindex Ε Γ) c.toRecord) = _
  rw [reindex_of_agree (agree_comp φ ψ),
    ((centralStrictMaps_comp_holds.2 Ε Δ Γ φ.total ψ.total hΕ).1 hφ hψ).2.2 c.toRecord,
    restrict_codeOf]
  rfl

/-- **Strict carriers compose, at a sized first source** (support; ledger L.encoding): the moduli
compose, and `Carrier.Commutes.comp`. -/
theorem Strict.comp {φ : Carrier Ε Δ} {ψ : Carrier Δ Γ} (hΕ : Sized Ε) (hφ : φ.Strict)
    (hψ : ψ.Strict) : (ψ.comp φ).Strict :=
  ⟨hφ.1.trans hψ.1, Commutes.comp hΕ hφ.2 hψ.2⟩

end Carrier

end CentralBundles

/-- **(5) The composition, on carriers and on codes, proved** (generated; ledger G1.rel, given
L.encoding; H8-15c, l. 31; the review of #549, review 6174340533, item 6):
`centralBundles_comp`. Unit and associativity hold by definition, the composite of functions;
the composite agrees with #543's (`CentralBundles.Carrier.agree_comp`); and #549's (B3),
`centralStrictMaps_comp_holds`, at the checked first source's ranges, gives the composite's
`Commutes`, its reindexing and the restriction of codes (`CentralBundles.Carrier.Commutes.comp`,
`CentralBundles.Carrier.reindex_comp`, `CentralBundles.Carrier.restrict_comp`) and strictness
(`CentralBundles.Carrier.Strict.comp`). No axiom of choice. -/
theorem centralBundles_comp_holds : centralBundles_comp :=
  ⟨fun _ _ _ _ φ ψ _ => ⟨rfl, rfl, rfl, CentralBundles.Carrier.agree_comp φ ψ⟩,
    fun Ε _ _ _ _ => ⟨fun hφ hψ => ⟨CentralBundles.Carrier.Commutes.comp Ε.wellFormed.1 hφ hψ,
        CentralBundles.Carrier.reindex_comp Ε.wellFormed.1 hφ hψ,
        CentralBundles.Carrier.restrict_comp Ε.wellFormed.1 hφ hψ⟩,
      fun hφ hψ => CentralBundles.Carrier.Strict.comp Ε.wellFormed.1 hφ hψ⟩⟩

namespace CentralBundles

open CentralLaws CentralRestriction CentralTables

/-! ## 7. Codes and admitted classes (6) -/

/-- **Two assignments that agree at the coordinates have one value** (support; ledger
L.encoding): #530's `RecordShape.value_eq_iff`, read at the record's shape. -/
theorem value_of_agree (T : Tables) {a b : Nat → Nat}
    (h : ∀ i, i < T.coordinates.length → a i = b i) : T.shape.value a = T.shape.value b :=
  (RecordShape.value_eq_iff T.shape a b).mpr fun i hi => by
    rw [h i (T.arity_shape ▸ hi)]

/-- **The value of a total assignment's code is its value** (support; ledger L.encoding). -/
theorem value_toRecord_codeOf (T : Tables) (a : Nat → Nat) :
    T.shape.value (codeOf T a).toRecord = T.shape.value a :=
  value_of_agree T fun _ hi => toRecord_codeOf_of_lt a hi

/-- **A value is admitted iff it is the value of a record of which the seven laws hold**
(support; ledger L.encoding): #540's (T4), `centralLaws_admitted_holds`, at the family that #535's
checked compiler returns, which #540's (T1) shows is `RecordShape.compile`'s, whose guards are
`RecordShape.guards`. No axiom of choice. -/
theorem admitted_value_iff (T : Tables) (a : Nat → Nat) :
    GuardAdmitted T.shape.sort (T.shape.guards T.constraints) (T.shape.value a) ↔
      T.IsRecord a ∧ T.Laws a := by
  obtain ⟨F, hF, -, hval⟩ := centralLaws_admitted_holds T
  rw [(centralLaws_wellScoped_holds T).2.2.2.2.2.2] at hF
  cases hF
  exact hval a

/-- **Strict carriers restrict admitted codes to admitted codes** (support; ledger L.encoding;
the review of #553, item 5: "admitted classes"): at a well-formed source with a positive modulus,
by #549's (R1), `centralStrictMaps_laws_holds`, and `admitted_value_iff` at both ends. -/
theorem Carrier.Strict.admitted {Δ Γ : Tables} {φ : Carrier Δ Γ} (hΔ : WellFormed Δ)
    (hφ : φ.Strict) (hpos : 0 < Δ.modulus) {c : Code Γ} (hc : c.Admitted) :
    (φ.restrict c).Admitted := by
  obtain ⟨hr, hl⟩ := (admitted_value_iff Γ c.toRecord).mp hc
  have hR := (centralStrictMaps_laws_holds Δ Γ φ.total c.toRecord hΔ hφ).2.2.2.2.2.2.2.2
    hpos hr hl
  show GuardAdmitted _ _ (Δ.shape.value
    (codeOf Δ (readThrough (φ.total.reindex Δ Γ) c.toRecord)).toRecord)
  rw [value_toRecord_codeOf]
  exact (admitted_value_iff Δ _).mpr hR

end CentralBundles

/-- **(6) Codes and admitted classes, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; the review of #553, review 6175901374, item 5; the review of #543, review 6172297401,
item 5): `centralBundles_classes`. Codes compare coordinatewise, and restrict as their total
assignments (`CentralBundles.Carrier.restrict_codeOf`); admission is the seven laws of a record
(`CentralBundles.admitted_value_iff`), codes in range compare by their values (#540's
`Tables.value_eq_iff`), and an admitted value is the value of its record's code
(`CentralBundles.value_toRecord_codeOf`, with #540's `Tables.satisfies_iff`); each member's class
has one admitted code by #530's classification at #540's generated system, as in #549's (R3); and
strict carriers restrict admitted codes (`CentralBundles.Carrier.Strict.admitted`), along a
composite with the composition of (5). The clause on members uses `Classical.choice`, through
#530's classification; the others use none. -/
theorem centralBundles_classes_holds : centralBundles_classes := by
  refine ⟨fun T a a' => ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun j => h j j.isLt⟩,
    fun _ _ φ a => CentralBundles.Carrier.restrict_codeOf φ a,
    fun T c => CentralBundles.admitted_value_iff T c.toRecord,
    fun T c c' hc hc' => ⟨fun h => funext fun j => ?_, fun h => h ▸ rfl⟩,
    fun T v => ⟨fun hv => ?_, fun ⟨c, hc, hcv⟩ => by rw [← hcv]; exact hc⟩, fun T o Φ hΦ => ?_,
    fun Δ _ φ hφ hpos _ hc => CentralBundles.Carrier.Strict.admitted Δ.wellFormed hφ hpos hc,
    fun Ε Δ _ φ ψ hφ hψ hpos c hc => ?_⟩
  · have h' := (T.value_eq_iff hc hc').mp h j j.isLt
    rw [CentralBundles.Code.toRecord_of_lt c j.isLt,
      CentralBundles.Code.toRecord_of_lt c' j.isLt] at h'
    exact h'
  · obtain ⟨a, rfl, -, -⟩ := (T.admitted_iff v).mp hv
    refine ⟨CentralBundles.codeOf T a, ?_, CentralBundles.value_toRecord_codeOf T a⟩
    show GuardAdmitted _ _ (T.shape.value (CentralBundles.codeOf T a).toRecord)
    rw [CentralBundles.value_toRecord_codeOf]
    exact hv
  · have hcl := constraintCompiler_classification_holds T.shape T.constraints T.wellScoped o
    obtain ⟨v, hv, he⟩ := hcl.2.1 Φ hΦ
    obtain ⟨a, rfl, ha, hl⟩ := (T.satisfies_iff v).mp hv
    refine ⟨CentralBundles.codeOf T a, ?_, ?_, fun c' hc' he' => funext fun j => ?_⟩
    · show GuardAdmitted _ _ (T.shape.value (CentralBundles.codeOf T a).toRecord)
      rw [CentralBundles.value_toRecord_codeOf]
      exact (CentralBundles.admitted_value_iff T a).mpr ⟨ha, hl⟩
    · rw [CentralBundles.value_toRecord_codeOf]
      exact he
    · obtain ⟨hr', hl'⟩ := (CentralBundles.admitted_value_iff T c'.toRecord).mp hc'
      have hval : T.shape.value c'.toRecord = T.shape.value a :=
        (hcl.2.2.1 _ _ ((T.satisfies_value_iff _).mpr ⟨hr', hl'⟩) hv).mp (he'.symm.trans he)
      have h' := (T.value_eq_iff hr' ha).mp hval j j.isLt
      rw [CentralBundles.Code.toRecord_of_lt c' j.isLt] at h'
      exact h'
  · have hcomp := CentralBundles.Carrier.restrict_comp Ε.wellFormed.1 hφ.2 hψ.2 c
    have hψc := CentralBundles.Carrier.Strict.admitted Δ.wellFormed hψ (hφ.1 ▸ hpos) hc
    refine ⟨?_, hcomp⟩
    rw [hcomp]
    exact CentralBundles.Carrier.Strict.admitted Ε.wellFormed hφ hpos hψc

namespace CentralBundles

/-! ## 8. The category of checked tables and strict carriers -/

/-- **The category of checked tables and strict carriers** (support; ledger L.encoding; the brief
of this step, item 4: "A bundled category of checked tables and strict typed maps is optional. If
you build it, state it as exactly that, and no more"): as `LocalisedStellar.CategoryData`, its
objects are the checked tables, its arrows from `Δ` to `Γ` the carriers that are strict, its
composite the composite of carriers, strict at a checked first source
(`Carrier.Strict.comp`), and its identities the identity carriers, strict at checked tables
(`Carrier.strict_identity`). Its three laws are the carriers' unit and associativity, which hold by
definition. Exactly a category: not a 2-category, no strict 2-functor, no comparison with
pseudofunctors or with H8-13, and no strict law of #544. -/
def strictCategory : LocalisedStellar.CategoryData where
  Obj := Checked
  Hom Δ Γ := {φ : Carrier Δ.tables Γ.tables // φ.Strict}
  comp := @fun X _ _ ψ φ => ⟨ψ.1.comp φ.1, Carrier.Strict.comp X.wellFormed.1 φ.2 ψ.2⟩
  id C := ⟨Carrier.identity C.tables, Carrier.strict_identity C.wellFormed.1⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end CentralBundles

end TranscendentalSyntax.MLL.CaseTyped
