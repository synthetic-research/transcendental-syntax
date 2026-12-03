import Experiments.CaseTyped.CentralRestriction
import Experiments.CaseTyped.CentralLawProofs

/-!
# R_c⁺: restriction of the central laws along a map of bases, proved (H8-15c)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the three statements of the
statement-first specification `CaseTyped.CentralRestriction`, the second half of H8-15c (#58
record 7342327667, l. 31), each by its `_holds` theorem. The specification was committed before
any of these proofs, and its statements' code has not changed since. No Gate 0 definition, base
target, existing statement or checker changes, and no proof uses `HMGU`. The fixtures are proved
in `CaseTyped.SelectorCalibration`.

**Three things are kept apart,** as in the specification.
- *What is supplied*: the tables, the map of tables with its equations, the reindexing and #530's
  maps of records. Nothing here adds to them.
- *What is derived here*: sections 1 to 3 and 5. They are about lists, integers and
  congruences: no value is tested, no pole enters, and no axiom of choice is used.
- *What the pole gives*: the clauses on members of `centralRestriction_admitted_holds` are
  #530's `constraintCompiler_classification_holds` at the two generated systems, which reads
  #520's theorems. Nothing about `P_sh` is proved again.

**What it proves,** in the order of dependence.
1. *The reindexing* (`TableMap.images_getElem?`, `TableMap.reindex_coord`,
   `TableMap.reindex_const`, `TableMap.reindex_of_none`, `TableMap.value_reindex`): at a
   coordinate of `Δ` it is the coordinate of the image unknown in `Γ`, or the constant `0`; so
   the record read through it has, at an unknown whose image keeps the literal zero, the value
   of the image in `Γ`'s record. It reads coordinates in range, so two assignments that agree at
   every coordinate of `Γ` restrict to records that agree at every coordinate of `Δ`, and two
   records of `Γ` with one value to records with one value (`TableMap.readThrough_congr`,
   `TableMap.value_restrict_congr`): moved here from #549's `CaseTyped.CentralStrictMapProofs` at
   the consolidation after #549 (the review of #549, review 6174340533, item 8), whose names for
   them are their thin wrappers.
2. *Each law, on the values it reads* (`cocycleEquation`, …, `horizontalEquation`,
   `cocycleLaw_iff`, …, `horizontalLaw_iff`): #540's law holds iff, at every listed index, the
   law's equation holds of the values of the unknowns that the instance reads.
3. *(R1)* `centralRestriction_laws_holds`: one lemma for all seven families
   (`TableMap.RespectsFamily.keeps`): the values that `Δ`'s instance reads in the record read
   through the reindexing are those that `Γ`'s instance reads at the image index. With
   `TableMap.isRecord_reindex` for the records.
4. *(R2)* `centralRestriction_admitted_holds`: the reindexing is a map of records
   (`TableMap.readsFrom_reindex`); #530's `constraintCompiler_substitution_holds` then reads the
   pulled-back constraints on the record read through it, where (R1) applies
   (`TableMap.Respects.restrict`, `TableMap.Respects.admitted`, which is the clauses on admitted
   values with no axiom of choice); the members by #530's classification at the two systems.
5. *(R4)* `centralRestriction_identity_comp_holds`: the identity (`TableMap.onUnknown_identity`,
   `TableMap.RespectsFamily.identity`, `TableMap.reindex_identity`) and the composition
   (`TableMap.onUnknown_comp`, `TableMap.RespectsFamily.comp`, `TableMap.reindex_comp`).
6. *The equations, written out* (`TableMap.cocycleReads_map_iff` and its six companions): for
   each family, the unknowns read go to the unknowns read at the image index iff `σ` commutes
   with the table entries that the instance reads, an explicit list of equations between table
   entries. These are the strict-map conditions that the theorem uses, at the arguments where
   it uses them. Each read list is #544's reading's unknowns, which the proofs compute.

**Source contract.** As in `CaseTyped.CentralRestriction`: H8-15 (#58 record 7342327667), §c,
l. 31, and §b, ll. 17–24; the review of #530 (review 6164795280), items 6 and 10; the review of
#535 (review 6166690965), item 5; the review of #540 (review 6170157907), items 1, 3 and 8 (b).
And #530's and #540's theorems, used as stated: `readThrough_coord`, `readThrough_const`,
`composeSources_coord`, `composeSources_const`, `readThrough_composeSources`,
`LocalConstraint.pull_holds_iff`, `LocalConstraint.pull_wellScoped`,
`constraintCompiler_substitution_holds`, `constraintCompiler_classification_holds`,
`WellScopedSystem.admitted_iff`, `CentralLaws.position_lt`, `CentralLaws.position_eq_none_iff`,
`CentralLaws.getElem?_of_position`, `CentralLaws.position_of_getElem?`,
`CentralLaws.Tables.value_of_slot_some`, `CentralLaws.Tables.value_of_slot_none`,
`CentralLaws.Tables.nodup_coordinates`, the seven `CentralLaws.Tables.forall_…Indices`,
`CentralLaws.Tables.arity_shape`, `CentralLaws.Tables.size_shape`,
`CentralLaws.Tables.constraints_hold_iff`, `CentralLaws.Tables.satisfies_value_iff`,
`CentralLaws.Tables.satisfies_iff`, `CentralLaws.Tables.wellScoped`,
`CentralLaws.Tables.system`, `CentralLaws.Tables.value_eq_iff` and #530's
`RecordShape.value_eq_iff`. #544's definitions of what an instance reads, through
`CaseTyped.CentralRestriction`: `CentralTables.Reading.unknowns` and the seven readings,
`CentralTables.cocycleReading` to `CentralTables.horizontalReading`.

**What is not claimed.**
- Anything about the pole beyond #530's theorems, which are used as stated.
- That any tables are a strict 2-groupoid with a strict action, or any map of tables a strict
  2-functor: every theorem is about any tables and any map that satisfy the equations named, and
  the tables' entries are not validated.
- That a literal zero is a normalisation: the theorems are about #540's device, which reads an
  unknown that is no coordinate as zero, whatever the reason.
- The converse of (R1); a category of tables or of record maps; any comparison with
  pseudofunctors, the table category or the restricted category; anything about dependent or
  higher types.
- An equality of guard lists under restriction.

**Choices made here.**
- *One lemma serves the seven families*: each law is read as an equation on the list of the
  values of its unknowns, so that keeping a law is keeping that list.
- *The law's equation on a list of values is a definition by cases on the list*, true on a list
  of another length; the lists of unknowns have the right length by definition.
- *No `omega`*: the proofs are by named lemmas and by definitional unfolding, so that they use
  no axiom of choice; `simp only` is used in section 6 alone, with the injectivity of the
  constructors, where it uses `propext` and no more. Since a read list is its reading's unknowns,
  each of those `simp only` also unfolds the reading, `Reading.unknowns`, the class projections
  of the reading's sums and differences (`HAdd.hAdd`, `Add.add`, `HSub.hSub`, `Sub.sub`), and the
  appends of lists.

**Choice.** One theorem uses `Classical.choice`: `centralRestriction_admitted_holds`, in its
clauses on members, through #530's classification, which uses it through #520's theorems on the
pole. Every other declaration uses at most `propext` and `Quot.sound`:
`centralRestriction_laws_holds`, `centralRestriction_identity_comp_holds`,
`TableMap.Respects.admitted`, the clauses of (R2) on admitted values, and
`TableMap.readThrough_congr` and `TableMap.value_restrict_congr` among them.

**Ledger** (plan §4). Scope: base. Generated here: the three `_holds` theorems, each with its
statement's row, which is now proved (G1.rel, given S0.* and L.encoding). Support, proved: the
lemmas on the reindexing, the two moved from #549's proofs among them, on the laws and on the
equations, with the seven that write the equations out (L.encoding); and the seven definitions of
a law's equation on a list of values (L.encoding). Supplied here: nothing.

**Imports.** `CaseTyped.CentralRestriction`, for the statements and the supplied definitions, and
through it `CaseTyped.CentralTables`, for #544's readings, whose unknowns the read lists are;
`CaseTyped.CentralLawProofs`, for #540's lemmas on the coordinates and on the generated system,
and through it the checked layer and `CaseTyped.ConstraintCompilerProofs`, for #530's
substitution theorem. No calibration module is imported, and nothing of the restricted category
or of the arrow category.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralRestriction

open CentralLaws

namespace TableMap

/-! ## 1. The reindexing -/

/-- **Where the `j`-th coordinate of `Δ` is read** (support; ledger L.encoding): the place in `Γ`
of the image of the `j`-th unknown. -/
theorem images_getElem? (σ : TableMap) (Δ Γ : Tables) (j : Nat) :
    (σ.images Δ Γ)[j]? = (Δ.coordinates[j]?).map fun x => Γ.slot (σ.onUnknown x) :=
  List.getElem?_map

/-- **The reindexing at a coordinate whose image is a coordinate** (support; ledger
L.encoding). -/
theorem reindex_coord (σ : TableMap) {Δ Γ : Tables} {j i : Nat} {x : Unknown}
    (hx : Δ.coordinates[j]? = some x) (hi : Γ.slot (σ.onUnknown x) = some i) :
    σ.reindex Δ Γ j = .coord i := by
  show (match (σ.images Δ Γ)[j]? with
    | some (some i) => FieldSource.coord i
    | _ => .const 0) = _
  rw [σ.images_getElem? Δ Γ j, hx]
  show (match some (Γ.slot (σ.onUnknown x)) with
    | some (some i) => FieldSource.coord i
    | _ => .const 0) = _
  rw [hi]

/-- **The reindexing at a coordinate whose image is no coordinate** (support; ledger L.encoding;
H8-15c, l. 31, "Identity-normal fields may be literal zeros"): the constant `0`, as `Γ`'s device
reads the image. -/
theorem reindex_const (σ : TableMap) {Δ Γ : Tables} {j : Nat} {x : Unknown}
    (hx : Δ.coordinates[j]? = some x) (hi : Γ.slot (σ.onUnknown x) = none) :
    σ.reindex Δ Γ j = .const 0 := by
  show (match (σ.images Δ Γ)[j]? with
    | some (some i) => FieldSource.coord i
    | _ => .const 0) = _
  rw [σ.images_getElem? Δ Γ j, hx]
  show (match some (Γ.slot (σ.onUnknown x)) with
    | some (some i) => FieldSource.coord i
    | _ => .const 0) = _
  rw [hi]

/-- **The reindexing beyond `Δ`'s coordinates** (support; ledger L.encoding): the constant
`0`. -/
theorem reindex_of_none (σ : TableMap) {Δ Γ : Tables} {j : Nat}
    (hx : Δ.coordinates[j]? = none) : σ.reindex Δ Γ j = .const 0 := by
  show (match (σ.images Δ Γ)[j]? with
    | some (some i) => FieldSource.coord i
    | _ => .const 0) = _
  rw [σ.images_getElem? Δ Γ j, hx]
  rfl

/-- **The record read through the reindexing reads each unknown at its image** (support; ledger
L.encoding; #58 record 7342327667, H8-15c, l. 31: "pulls back c,b,z,t by coordinate reindexing"):
for an unknown whose image keeps the literal zero, its value in the record read through the
reindexing, as `Δ`'s device reads it, is the value of its image in the record, as `Γ`'s device
reads it. An equality of integers. A coordinate of `Δ` reads the coordinate of its image, or
zero when the image is no coordinate; an unknown that is no coordinate of `Δ` reads zero, and so
does its image by hypothesis. -/
theorem value_reindex (σ : TableMap) (Δ Γ : Tables) (a : Nat → Nat) {x : Unknown}
    (hx : x ∉ Δ.coordinates → σ.onUnknown x ∉ Γ.coordinates) :
    Δ.value (readThrough (σ.reindex Δ Γ) a) x = Γ.value a (σ.onUnknown x) := by
  cases h : Δ.slot x with
  | none =>
      rw [Δ.value_of_slot_none _ h,
        Γ.value_of_slot_none a (position_eq_none_iff.mpr (hx (position_eq_none_iff.mp h)))]
  | some j =>
      rw [Δ.value_of_slot_some _ h]
      have hget : Δ.coordinates[j]? = some x := getElem?_of_position h
      cases hΓ : Γ.slot (σ.onUnknown x) with
      | none =>
          rw [readThrough_const a (σ.reindex_const hget hΓ), Γ.value_of_slot_none a hΓ]
          rfl
      | some i =>
          rw [readThrough_coord a (σ.reindex_coord hget hΓ), Γ.value_of_slot_some a hΓ]

/-- **A record of `Γ` is read to a record of `Δ`** (support; ledger L.encoding), for tables with
one positive modulus: a coordinate of `Δ` reads a coordinate of `Γ`, with a value below the
modulus, or the constant `0`. -/
theorem isRecord_reindex (σ : TableMap) {Δ Γ : Tables} (hm : Δ.modulus = Γ.modulus)
    (hpos : 0 < Δ.modulus) {a : Nat → Nat} (ha : Γ.IsRecord a) :
    Δ.IsRecord (readThrough (σ.reindex Δ Γ) a) := by
  intro j hj
  cases hx : Δ.coordinates[j]? with
  | none => exact absurd hj (Nat.not_lt_of_le (List.getElem?_eq_none_iff.mp hx))
  | some x =>
      cases hΓ : Γ.slot (σ.onUnknown x) with
      | none =>
          rw [readThrough_const a (σ.reindex_const hx hΓ)]
          exact hpos
      | some i =>
          rw [readThrough_coord a (σ.reindex_coord hx hΓ), hm]
          exact ha i (position_lt hΓ)

/-- **The reindexing is a map of records** (support; ledger L.encoding; H8-15c, l. 31; the review
of #530, item 6, "ReadsFrom is specifically coordinate selection and constants with compatible
index ranges"), from `Γ`'s shape to `Δ`'s, for tables with one positive modulus: each coordinate
of `Δ` reads a coordinate of `Γ` with as many allowed values, or the constant `0`, an allowed
value. -/
theorem readsFrom_reindex (σ : TableMap) {Δ Γ : Tables} (hm : Δ.modulus = Γ.modulus)
    (hpos : 0 < Δ.modulus) : Δ.shape.ReadsFrom Γ.shape (σ.reindex Δ Γ) := by
  intro j hj
  rw [Δ.arity_shape] at hj
  cases hx : Δ.coordinates[j]? with
  | none => exact absurd hj (Nat.not_lt_of_le (List.getElem?_eq_none_iff.mp hx))
  | some x =>
      cases hΓ : Γ.slot (σ.onUnknown x) with
      | none =>
          rw [σ.reindex_const hx hΓ]
          show 0 < Δ.shape.size j
          rw [Δ.size_shape hj]
          exact hpos
      | some i =>
          rw [σ.reindex_coord hx hΓ]
          show i < Γ.shape.arity ∧ Γ.shape.size i ≤ Δ.shape.size j
          rw [Γ.arity_shape, Γ.size_shape (position_lt hΓ), Δ.size_shape hj, hm]
          exact ⟨position_lt hΓ, Nat.le_refl _⟩

/-- **The reindexing reads coordinates in range** (support; ledger L.encoding; the review of
#543, review 6172297401, item 5, "coordinatewise equality of in-range codes"): two assignments
that agree at every coordinate of `Γ` read through the reindexing to records that agree at every
coordinate of `Δ`. A coordinate of `Δ` reads a coordinate of `Γ` or the constant `0`. Along any
map. Moved here from #549's `CaseTyped.CentralStrictMapProofs`, where
`CentralStrictMaps.readThrough_congr` is its thin wrapper. -/
theorem readThrough_congr (σ : TableMap) {Δ Γ : Tables} {a a' : Nat → Nat}
    (h : ∀ i, i < Γ.coordinates.length → a i = a' i) {j : Nat}
    (hj : j < Δ.coordinates.length) :
    readThrough (σ.reindex Δ Γ) a j = readThrough (σ.reindex Δ Γ) a' j := by
  cases hx : Δ.coordinates[j]? with
  | none => exact absurd hj (Nat.not_lt_of_le (List.getElem?_eq_none_iff.mp hx))
  | some x =>
      cases hΓ : Γ.slot (σ.onUnknown x) with
      | none =>
          rw [readThrough_const a (σ.reindex_const hx hΓ),
            readThrough_const a' (σ.reindex_const hx hΓ)]
      | some i =>
          rw [readThrough_coord a (σ.reindex_coord hx hΓ),
            readThrough_coord a' (σ.reindex_coord hx hΓ)]
          exact h i (position_lt hΓ)

/-- **Records with one value restrict to records with one value** (support; ledger L.encoding;
the review of #543, item 5): two records of `Γ` with one value agree at every coordinate (#540's
`Tables.value_eq_iff`), so their restrictions agree at every coordinate of `Δ`
(`TableMap.readThrough_congr`), and have one value (#530's `RecordShape.value_eq_iff`). Along any
map. Moved here from #549's `CaseTyped.CentralStrictMapProofs`, where
`CentralStrictMaps.value_restrict_congr` is its thin wrapper. -/
theorem value_restrict_congr (σ : TableMap) {Δ Γ : Tables} {a a' : Nat → Nat}
    (ha : Γ.IsRecord a) (ha' : Γ.IsRecord a') (hv : Γ.shape.value a = Γ.shape.value a') :
    Δ.shape.value (readThrough (σ.reindex Δ Γ) a) =
      Δ.shape.value (readThrough (σ.reindex Δ Γ) a') := by
  have hagree := (Γ.value_eq_iff ha ha').mp hv
  refine (RecordShape.value_eq_iff Δ.shape _ _).mpr fun j hj => ?_
  rw [Δ.arity_shape] at hj
  rw [readThrough_congr σ hagree hj]

end TableMap

/-! ## 2. Each law, on the values it reads

A law of #540 is an equation in the cyclic `Z/m` between the values of the unknowns that its
instance reads. Read on the list of those values, in the order of `cocycleReads` and its six
companions, the law holds iff the equation holds of the list at every listed index. -/

/-- **The cocycle equation, on the values read** (support; ledger L.encoding; H8-15b, l. 18):
`x₁ + x₂ = x₃ + x₄`, in `Z/m`. -/
def cocycleEquation (m : Nat) : List Int → Prop
  | [x₁, x₂, x₃, x₄] => EqMod m (x₁ + x₂) (x₃ + x₄)
  | _ => True

/-- **The functor equation, on the values read** (support; ledger L.encoding; H8-15b, l. 19):
`x₁ + x₂ − x₃ = x₄ − x₅`, in `Z/m`. -/
def functorEquation (m : Nat) : List Int → Prop
  | [x₁, x₂, x₃, x₄, x₅] => EqMod m (x₁ + x₂ - x₃) (x₄ - x₅)
  | _ => True

/-- **The naturality equation, on the values read** (support; ledger L.encoding; H8-15b, l. 20):
`x₁ − x₂ = x₃ − x₄ + x₅ − x₆`, in `Z/m`. -/
def naturalityEquation (m : Nat) : List Int → Prop
  | [x₁, x₂, x₃, x₄, x₅, x₆] => EqMod m (x₁ - x₂) (x₃ - x₄ + x₅ - x₆)
  | _ => True

/-- **The vertical equation, on the values read** (support; ledger L.encoding; H8-15b, l. 21):
`x₁ = x₂ + x₃ + x₄`, in `Z/m`. -/
def verticalEquation (m : Nat) : List Int → Prop
  | [x₁, x₂, x₃, x₄] => EqMod m x₁ (x₂ + x₃ + x₄)
  | _ => True

/-- **The compositor naturality equation, on the values read** (support; ledger L.encoding;
H8-15b, l. 22): `x₁ − x₂ − x₃ = x₄ − x₅`, in `Z/m`. -/
def compositorEquation (m : Nat) : List Int → Prop
  | [x₁, x₂, x₃, x₄, x₅] => EqMod m (x₁ - x₂ - x₃) (x₄ - x₅)
  | _ => True

/-- **The associativity equation, on the values read** (support; ledger L.encoding; H8-15b,
l. 23): `x₁ + x₂ = x₃ + x₄`, in `Z/m`. -/
def associativityEquation (m : Nat) : List Int → Prop
  | [x₁, x₂, x₃, x₄] => EqMod m (x₁ + x₂) (x₃ + x₄)
  | _ => True

/-- **The horizontal equation, on the values read** (support; ledger L.encoding; H8-15b, l. 24):
`x₁ + x₂ + x₃ + x₄ − x₅ = x₆ − x₇`, in `Z/m`. -/
def horizontalEquation (m : Nat) : List Int → Prop
  | [x₁, x₂, x₃, x₄, x₅, x₆, x₇] => EqMod m (x₁ + x₂ + x₃ + x₄ - x₅) (x₆ - x₇)
  | _ => True

/-- **The cocycle law, on the values read** (support; ledger L.encoding; H8-15b, l. 18): the law
holds iff the equation holds of the values of `cocycleReads` at every listed index. -/
theorem cocycleLaw_iff (T : Tables) (a : Nat → Nat) :
    T.CocycleLaw a ↔ ∀ i ∈ T.cocycleIndices,
      cocycleEquation T.modulus ((cocycleReads T i).map (T.value a)) :=
  (T.forall_cocycleIndices fun h k l =>
    cocycleEquation T.modulus ((cocycleReads T (h, k, l)).map (T.value a))).symm

/-- **The functor law, on the values read** (support; ledger L.encoding; H8-15b, l. 19). -/
theorem functorLaw_iff (T : Tables) (a : Nat → Nat) :
    T.FunctorLaw a ↔ ∀ i ∈ T.functorIndices,
      functorEquation T.modulus ((functorReads T i).map (T.value a)) :=
  (T.forall_functorIndices fun u h k =>
    functorEquation T.modulus ((functorReads T (u, h, k)).map (T.value a))).symm

/-- **The naturality law, on the values read** (support; ledger L.encoding; H8-15b, l. 20). -/
theorem naturalityLaw_iff (T : Tables) (a : Nat → Nat) :
    T.NaturalityLaw a ↔ ∀ i ∈ T.naturalityIndices,
      naturalityEquation T.modulus ((naturalityReads T i).map (T.value a)) :=
  (T.forall_naturalityIndices fun θ h =>
    naturalityEquation T.modulus ((naturalityReads T (θ, h)).map (T.value a))).symm

/-- **The vertical law, on the values read** (support; ledger L.encoding; H8-15b, l. 21). -/
theorem verticalLaw_iff (T : Tables) (a : Nat → Nat) :
    T.VerticalLaw a ↔ ∀ i ∈ T.verticalIndices,
      verticalEquation T.modulus ((verticalReads T i).map (T.value a)) :=
  (T.forall_verticalIndices fun θ η p =>
    verticalEquation T.modulus ((verticalReads T (θ, η, p)).map (T.value a))).symm

/-- **The compositor naturality law, on the values read** (support; ledger L.encoding; H8-15b,
l. 22). -/
theorem compositorLaw_iff (T : Tables) (a : Nat → Nat) :
    T.CompositorLaw a ↔ ∀ i ∈ T.compositorIndices,
      compositorEquation T.modulus ((compositorReads T i).map (T.value a)) :=
  (T.forall_compositorIndices fun w u h =>
    compositorEquation T.modulus ((compositorReads T (w, u, h)).map (T.value a))).symm

/-- **The associativity law, on the values read** (support; ledger L.encoding; H8-15b,
l. 23). -/
theorem associativityLaw_iff (T : Tables) (a : Nat → Nat) :
    T.AssociativityLaw a ↔ ∀ i ∈ T.associativityIndices,
      associativityEquation T.modulus ((associativityReads T i).map (T.value a)) :=
  (T.forall_associativityIndices fun v w u p =>
    associativityEquation T.modulus ((associativityReads T (v, w, u, p)).map (T.value a))).symm

/-- **The horizontal law, on the values read** (support; ledger L.encoding; H8-15b, l. 24). -/
theorem horizontalLaw_iff (T : Tables) (a : Nat → Nat) :
    T.HorizontalLaw a ↔ ∀ i ∈ T.horizontalIndices,
      horizontalEquation T.modulus ((horizontalReads T i).map (T.value a)) :=
  (T.forall_horizontalIndices fun η θ p =>
    horizontalEquation T.modulus ((horizontalReads T (η, θ, p)).map (T.value a))).symm

namespace TableMap

/-! ## 3. Restriction keeps the laws (R1) -/

/-- **A map that respects a family keeps the family's law** (support; ledger L.encoding; #58
record 7342327667, H8-15c, l. 31: "Source validity implies restricted validity"): for tables with
one modulus and any equation on lists of values, if the equation holds of the values that `Γ`'s
instances read in a record, at every listed index of `Γ`, then it holds of the values that `Δ`'s
instances read in the record read through the reindexing, at every listed index of `Δ`. The
image index is listed (i); the unknowns read go to those read at the image (ii); and each has
the value of its image, the literal zeros being kept (iii, `TableMap.value_reindex`). So the two
lists of values are equal. -/
theorem RespectsFamily.keeps {ι : Type} {σ : TableMap} {Δ Γ : Tables}
    {indices : Tables → List ι} {image : ι → ι} {reads : Tables → ι → List Unknown}
    (hσ : σ.RespectsFamily Δ Γ indices image reads) (E : Nat → List Int → Prop)
    (hm : Δ.modulus = Γ.modulus) (a : Nat → Nat)
    (H : ∀ i ∈ indices Γ, E Γ.modulus ((reads Γ i).map (Γ.value a))) :
    ∀ i ∈ indices Δ,
      E Δ.modulus ((reads Δ i).map (Δ.value (readThrough (σ.reindex Δ Γ) a))) := by
  intro i hi
  obtain ⟨hidx, hreads, hzeros⟩ := hσ i hi
  have h := H (image i) hidx
  rw [← hreads, List.map_map, ← hm] at h
  have hvals : (reads Δ i).map (Δ.value (readThrough (σ.reindex Δ Γ) a)) =
      (reads Δ i).map (Γ.value a ∘ σ.onUnknown) :=
    List.map_congr_left fun x hx => σ.value_reindex Δ Γ a (hzeros x hx)
  rw [hvals]
  exact h

end TableMap

end CentralRestriction

/-- **(R1) Restriction keeps the laws, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; H8-15c, l. 31; the review of #540, item 8 (b)): `centralRestriction_laws`. The record
read through the reindexing reads each unknown at its image
(`CentralRestriction.TableMap.value_reindex`); each of the seven laws is its equation on the
values read (`CentralRestriction.cocycleLaw_iff` and its six companions), which a map that
respects the family keeps (`CentralRestriction.TableMap.RespectsFamily.keeps`); and a record is
read to a record (`CentralRestriction.TableMap.isRecord_reindex`). No validity of the tables is
used, and no axiom of choice. -/
theorem centralRestriction_laws_holds : centralRestriction_laws := by
  intro Δ Γ σ a
  refine ⟨fun x hx => σ.value_reindex Δ Γ a hx, fun hm => ?_⟩
  have h₁ : σ.RespectsCocycle Δ Γ → Γ.CocycleLaw a →
      Δ.CocycleLaw (readThrough (σ.reindex Δ Γ) a) := fun hσ h =>
    (CentralRestriction.cocycleLaw_iff Δ _).mpr (CentralRestriction.TableMap.RespectsFamily.keeps
      hσ CentralRestriction.cocycleEquation hm a ((CentralRestriction.cocycleLaw_iff Γ a).mp h))
  have h₂ : σ.RespectsFunctor Δ Γ → Γ.FunctorLaw a →
      Δ.FunctorLaw (readThrough (σ.reindex Δ Γ) a) := fun hσ h =>
    (CentralRestriction.functorLaw_iff Δ _).mpr (CentralRestriction.TableMap.RespectsFamily.keeps
      hσ CentralRestriction.functorEquation hm a ((CentralRestriction.functorLaw_iff Γ a).mp h))
  have h₃ : σ.RespectsNaturality Δ Γ → Γ.NaturalityLaw a →
      Δ.NaturalityLaw (readThrough (σ.reindex Δ Γ) a) := fun hσ h =>
    (CentralRestriction.naturalityLaw_iff Δ _).mpr
      (CentralRestriction.TableMap.RespectsFamily.keeps hσ CentralRestriction.naturalityEquation
        hm a ((CentralRestriction.naturalityLaw_iff Γ a).mp h))
  have h₄ : σ.RespectsVertical Δ Γ → Γ.VerticalLaw a →
      Δ.VerticalLaw (readThrough (σ.reindex Δ Γ) a) := fun hσ h =>
    (CentralRestriction.verticalLaw_iff Δ _).mpr
      (CentralRestriction.TableMap.RespectsFamily.keeps hσ CentralRestriction.verticalEquation
        hm a ((CentralRestriction.verticalLaw_iff Γ a).mp h))
  have h₅ : σ.RespectsCompositor Δ Γ → Γ.CompositorLaw a →
      Δ.CompositorLaw (readThrough (σ.reindex Δ Γ) a) := fun hσ h =>
    (CentralRestriction.compositorLaw_iff Δ _).mpr
      (CentralRestriction.TableMap.RespectsFamily.keeps hσ CentralRestriction.compositorEquation
        hm a ((CentralRestriction.compositorLaw_iff Γ a).mp h))
  have h₆ : σ.RespectsAssociativity Δ Γ → Γ.AssociativityLaw a →
      Δ.AssociativityLaw (readThrough (σ.reindex Δ Γ) a) := fun hσ h =>
    (CentralRestriction.associativityLaw_iff Δ _).mpr
      (CentralRestriction.TableMap.RespectsFamily.keeps hσ
        CentralRestriction.associativityEquation hm a
        ((CentralRestriction.associativityLaw_iff Γ a).mp h))
  have h₇ : σ.RespectsHorizontal Δ Γ → Γ.HorizontalLaw a →
      Δ.HorizontalLaw (readThrough (σ.reindex Δ Γ) a) := fun hσ h =>
    (CentralRestriction.horizontalLaw_iff Δ _).mpr
      (CentralRestriction.TableMap.RespectsFamily.keeps hσ CentralRestriction.horizontalEquation
        hm a ((CentralRestriction.horizontalLaw_iff Γ a).mp h))
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    fun hσ hl => ⟨h₁ hσ.2.1 hl.1, h₂ hσ.2.2.1 hl.2.1, h₃ hσ.2.2.2.1 hl.2.2.1,
      h₄ hσ.2.2.2.2.1 hl.2.2.2.1, h₅ hσ.2.2.2.2.2.1 hl.2.2.2.2.1,
      h₆ hσ.2.2.2.2.2.2.1 hl.2.2.2.2.2.1, h₇ hσ.2.2.2.2.2.2.2 hl.2.2.2.2.2.2⟩,
    fun hpos ha => σ.isRecord_reindex hm hpos ha⟩

namespace CentralRestriction

open CentralLaws

namespace TableMap

/-! ## 4. Restriction on admitted values and on members (R2) -/

/-- **A map that satisfies the equations sends a record that satisfies `Γ`'s laws to a record
that satisfies `Δ`'s** (support; ledger L.encoding; H8-15c, l. 31), for a positive modulus:
(R1), in the form that (R2) uses. -/
theorem Respects.restrict {σ : TableMap} {Δ Γ : Tables} (hσ : σ.Respects Δ Γ)
    (hpos : 0 < Δ.modulus) {a : Nat → Nat} (ha : Γ.IsRecord a) (hl : Γ.Laws a) :
    Δ.IsRecord (readThrough (σ.reindex Δ Γ) a) ∧ Δ.Laws (readThrough (σ.reindex Δ Γ) a) :=
  have h := (centralRestriction_laws_holds Δ Γ σ a).2 hσ.1
  ⟨h.2.2.2.2.2.2.2.2 hpos ha, h.2.2.2.2.2.2.2.1 hσ hl⟩

/-- **Restriction on admitted values** (support; ledger L.encoding; #58 record 7342327667,
H8-15c, l. 31: "exact preimage at the level of closed codes"): the clauses of
`centralRestriction_admitted` that do not concern members, with no axiom of choice. For a map
that satisfies the equations and a positive modulus: the reindexing is a map of records; `Γ`'s
laws imply the pull-back of `Δ`'s constraints; a value that `Γ`'s family admits is admitted by
the pulled-back family (#530's `constraintCompiler_substitution_holds`); and the value of an
assignment that `Γ`'s family admits is read to a value that `Δ`'s family admits. -/
theorem Respects.admitted {σ : TableMap} {Δ Γ : Tables} (hσ : σ.Respects Δ Γ)
    (hpos : 0 < Δ.modulus) :
    Δ.shape.ReadsFrom Γ.shape (σ.reindex Δ Γ) ∧
      (∀ a : Nat → Nat, Γ.IsRecord a → Γ.Laws a →
        ∀ d ∈ Δ.constraints, (d.pull (σ.reindex Δ Γ)).Holds a) ∧
      (∀ v, GuardAdmitted Γ.shape.sort (Γ.shape.guards Γ.constraints) v →
        GuardAdmitted Γ.shape.sort
          (Γ.shape.guards (Δ.constraints.map (LocalConstraint.pull (σ.reindex Δ Γ)))) v) ∧
      ∀ a : Nat → Nat,
        GuardAdmitted Γ.shape.sort (Γ.shape.guards Γ.constraints) (Γ.shape.value a) →
          GuardAdmitted Δ.shape.sort (Δ.shape.guards Δ.constraints)
            (Δ.shape.value (readThrough (σ.reindex Δ Γ) a)) := by
  have hρ := σ.readsFrom_reindex hσ.1 hpos
  have hadmΓ : ∀ a : Nat → Nat,
      GuardAdmitted Γ.shape.sort (Γ.shape.guards Γ.constraints) (Γ.shape.value a) ↔
        Γ.IsRecord a ∧ Γ.Laws a := fun a =>
    (WellScopedSystem.admitted_iff Γ.system _).trans (Γ.satisfies_value_iff a)
  have hadmΔ : ∀ b : Nat → Nat, Δ.IsRecord b → Δ.Laws b →
      GuardAdmitted Δ.shape.sort (Δ.shape.guards Δ.constraints) (Δ.shape.value b) :=
    fun b hb hl => ((WellScopedSystem.admitted_iff Δ.system _).trans
      (Δ.satisfies_value_iff b)).mpr ⟨hb, hl⟩
  have hsub := (constraintCompiler_substitution_holds Γ.shape Δ.shape (σ.reindex Δ Γ)
    Δ.constraints hρ Δ.wellScoped).2
  refine ⟨hρ, fun a ha hl d hd => ?_, fun v hv => ?_, fun a hv => ?_⟩
  · have hr := hσ.restrict hpos ha hl
    exact (d.pull_holds_iff (σ.reindex Δ Γ) a).mpr ((Δ.constraints_hold_iff hr.1).mpr hr.2 d hd)
  · obtain ⟨a, rfl, ha, hl⟩ := (Γ.satisfies_iff v).mp
      ((WellScopedSystem.admitted_iff Γ.system v).mp hv)
    have hr := hσ.restrict hpos ha hl
    exact (hsub a).mpr ⟨(Γ.isRecord_iff a).mp ha, hadmΔ _ hr.1 hr.2⟩
  · obtain ⟨ha, hl⟩ := (hadmΓ a).mp hv
    have hr := hσ.restrict hpos ha hl
    exact hadmΔ _ hr.1 hr.2

end TableMap

end CentralRestriction

/-- **(R2) Restriction on admitted values and on members, through #530's substitution, proved**
(generated; ledger G1.rel, given S0.* and L.encoding; H8-15c, l. 31):
`centralRestriction_admitted`. The reindexing is a map of records
(`CentralRestriction.TableMap.readsFrom_reindex`). A constraint pulled back along it holds of a
record iff the constraint holds of the record read through it (#530's
`LocalConstraint.pull_holds_iff`), which satisfies `Δ`'s laws by (R1)
(`CentralRestriction.TableMap.Respects.restrict`), hence `Δ`'s constraints (#540's
`Tables.constraints_hold_iff`). On admitted values, #530's
`constraintCompiler_substitution_holds` gives the pulled-back family's admission from `Δ`'s, at
the record read through. These clauses are `CentralRestriction.TableMap.Respects.admitted`,
with no axiom of choice. On members, #530's `constraintCompiler_classification_holds` at the two
generated systems: *what the pole gives is #520's*, and nothing about it is proved here. It uses
`Classical.choice`, as they do. -/
theorem centralRestriction_admitted_holds : centralRestriction_admitted := by
  intro Δ Γ σ hσ hpos
  obtain ⟨hρ, hpull, hadm, hvalue⟩ := hσ.admitted hpos
  have hmember : ∀ (o' : StableSite) (a : Nat → Nat), Γ.IsRecord a → Γ.Laws a →
      guardedBehaviour Δ.shape.sort o' (Δ.shape.guards Δ.constraints)
        (point o' (Δ.shape.value (readThrough (σ.reindex Δ Γ) a))) := fun o' a ha hl =>
    have hr := hσ.restrict hpos ha hl
    (constraintCompiler_classification_holds Δ.shape Δ.constraints Δ.wellScoped o').1 _
      ((Δ.satisfies_value_iff _).mpr hr)
  refine ⟨hρ, hpull, hadm, hvalue, fun o o' => ⟨hmember o', fun Φ hΦ => ?_⟩⟩
  · obtain ⟨v, hv, he⟩ :=
      (constraintCompiler_classification_holds Γ.shape Γ.constraints Γ.wellScoped o).2.1 Φ hΦ
    obtain ⟨a, rfl, ha, hl⟩ := (Γ.satisfies_iff v).mp hv
    exact ⟨a, ha, hl, he, hmember o' a ha hl⟩

namespace CentralRestriction

open CentralLaws

namespace TableMap

/-! ## 5. The identity and the composition of reindexings (R4) -/

/-- **The identity map sends each unknown to itself** (support; ledger L.encoding). -/
theorem onUnknown_identity (x : Unknown) : identity.onUnknown x = x := by
  cases x <;> rfl

/-- **The image of an unknown under a composite** (support; ledger L.encoding). -/
theorem onUnknown_comp (σ τ : TableMap) (x : Unknown) :
    (σ.comp τ).onUnknown x = σ.onUnknown (τ.onUnknown x) := by
  cases x <;> rfl

/-- **The identity map respects every family** (support; ledger L.encoding; the review of #530,
item 10, "typed reindexing identities/composition"): for a family whose image of an index is the
index. -/
theorem RespectsFamily.identity {ι : Type} (T : Tables) (indices : Tables → List ι)
    {image : ι → ι} (himage : ∀ i, image i = i) (reads : Tables → ι → List Unknown) :
    TableMap.identity.RespectsFamily T T indices image reads := by
  intro i hi
  rw [himage i]
  exact ⟨hi, (List.map_congr_left fun x _ => onUnknown_identity x).trans (List.map_id _),
    fun x _ hx => by rw [onUnknown_identity]; exact hx⟩

/-- **Maps that respect a family compose** (support; ledger L.encoding; H8-15c, l. 31, "strict
composition of restrictions"): for a family whose image of an index under the composite is the
image of the image. The unknowns read go through the middle tables, and so do the literal
zeros. -/
theorem RespectsFamily.comp {ι : Type} {σ τ : TableMap} {Ε Δ Γ : Tables}
    {indices : Tables → List ι} {imageτ imageσ imageστ : ι → ι}
    {reads : Tables → ι → List Unknown} (hτ : τ.RespectsFamily Ε Δ indices imageτ reads)
    (hσ : σ.RespectsFamily Δ Γ indices imageσ reads)
    (himage : ∀ i, imageστ i = imageσ (imageτ i)) :
    (σ.comp τ).RespectsFamily Ε Γ indices imageστ reads := by
  intro i hi
  obtain ⟨h₁, h₂, h₃⟩ := hτ i hi
  obtain ⟨k₁, k₂, k₃⟩ := hσ (imageτ i) h₁
  rw [himage i]
  refine ⟨k₁, ?_, fun x hx hnot => ?_⟩
  · rw [← k₂, ← h₂, List.map_map]
    exact List.map_congr_left fun x _ => onUnknown_comp σ τ x
  · rw [onUnknown_comp]
    exact k₃ (τ.onUnknown x) (h₂ ▸ List.mem_map.mpr ⟨x, hx, rfl⟩) (h₃ x hx hnot)

/-- **The identity map satisfies the equations** (support; ledger L.encoding; the review of #530,
item 10). -/
theorem respects_identity (T : Tables) : TableMap.identity.Respects T T :=
  ⟨rfl, RespectsFamily.identity T _ (fun _ => rfl) _, RespectsFamily.identity T _ (fun _ => rfl) _,
    RespectsFamily.identity T _ (fun _ => rfl) _, RespectsFamily.identity T _ (fun _ => rfl) _,
    RespectsFamily.identity T _ (fun _ => rfl) _, RespectsFamily.identity T _ (fun _ => rfl) _,
    RespectsFamily.identity T _ (fun _ => rfl) _⟩

/-- **Maps that satisfy the equations compose** (support; ledger L.encoding; H8-15c, l. 31). -/
theorem Respects.comp {σ τ : TableMap} {Ε Δ Γ : Tables} (hτ : τ.Respects Ε Δ)
    (hσ : σ.Respects Δ Γ) : (σ.comp τ).Respects Ε Γ :=
  ⟨hτ.1.trans hσ.1, RespectsFamily.comp hτ.2.1 hσ.2.1 fun _ => rfl,
    RespectsFamily.comp hτ.2.2.1 hσ.2.2.1 fun _ => rfl,
    RespectsFamily.comp hτ.2.2.2.1 hσ.2.2.2.1 fun _ => rfl,
    RespectsFamily.comp hτ.2.2.2.2.1 hσ.2.2.2.2.1 fun _ => rfl,
    RespectsFamily.comp hτ.2.2.2.2.2.1 hσ.2.2.2.2.2.1 fun _ => rfl,
    RespectsFamily.comp hτ.2.2.2.2.2.2.1 hσ.2.2.2.2.2.2.1 fun _ => rfl,
    RespectsFamily.comp hτ.2.2.2.2.2.2.2 hσ.2.2.2.2.2.2.2 fun _ => rfl⟩

/-- **The identity map's reindexing reads each coordinate as itself** (support; ledger
L.encoding; the review of #530, item 10; the review of #535, item 5): `FieldSource.coord` on the
coordinates of the tables, no unknown being a coordinate twice. -/
theorem reindex_identity (T : Tables) {j : Nat} (hj : j < T.coordinates.length) :
    TableMap.identity.reindex T T j = .coord j := by
  cases hx : T.coordinates[j]? with
  | none => exact absurd hj (Nat.not_lt_of_le (List.getElem?_eq_none_iff.mp hx))
  | some x =>
      refine TableMap.identity.reindex_coord hx ?_
      rw [onUnknown_identity]
      exact position_of_getElem? T.nodup_coordinates hx

/-- **The reindexing of a composite is the composite of the reindexings** (support; ledger
L.encoding; #58 record 7342327667, H8-15c, l. 31: "gives strict composition of restrictions on
record values"; the review of #530, item 10): #530's `composeSources`, *an equality of
functions*, when `σ` keeps the literal zeros among `τ`'s images of the coordinates of `Ε`. A
coordinate of `Ε` reads the coordinate of `Δ` at which its image stands, which reads the
coordinate of `Γ` at which the image of the image stands; when the image in `Δ` is no
coordinate, both sides are the constant `0`, by the hypothesis. -/
theorem reindex_comp (σ τ : TableMap) (Ε Δ Γ : Tables)
    (hzero : ∀ x ∈ Ε.coordinates, τ.onUnknown x ∉ Δ.coordinates →
      σ.onUnknown (τ.onUnknown x) ∉ Γ.coordinates) :
    (σ.comp τ).reindex Ε Γ = composeSources (τ.reindex Ε Δ) (σ.reindex Δ Γ) := by
  funext j
  cases hx : Ε.coordinates[j]? with
  | none =>
      rw [(σ.comp τ).reindex_of_none hx, composeSources_const (τ.reindex_of_none hx)]
  | some x =>
      cases hΔ : Δ.slot (τ.onUnknown x) with
      | none =>
          rw [composeSources_const (τ.reindex_const hx hΔ)]
          refine (σ.comp τ).reindex_const hx ?_
          rw [onUnknown_comp]
          exact position_eq_none_iff.mpr
            (hzero x (List.mem_of_getElem? hx) (position_eq_none_iff.mp hΔ))
      | some i' =>
          rw [composeSources_coord (τ.reindex_coord hx hΔ)]
          have hget : Δ.coordinates[i']? = some (τ.onUnknown x) := getElem?_of_position hΔ
          cases hΓ : Γ.slot (σ.onUnknown (τ.onUnknown x)) with
          | none =>
              rw [σ.reindex_const hget hΓ]
              refine (σ.comp τ).reindex_const hx ?_
              rw [onUnknown_comp]
              exact hΓ
          | some i =>
              rw [σ.reindex_coord hget hΓ]
              refine (σ.comp τ).reindex_coord hx ?_
              rw [onUnknown_comp]
              exact hΓ

/-! ## 6. The equations, written out

Clause (ii) of `TableMap.RespectsFamily`, that the unknowns read go to the unknowns read at the
image index, is an equality of two lists of unknowns. Written out, family by family, it is `σ`
commuting with the table entries that the instance reads: compositions, sources and targets, and
the action. These are the equations that the specification's header lists. -/

/-- **The cocycle family's equations, written out** (support; ledger L.encoding; H8-15c, l. 31,
"respects compositions"): at `(h, k, l)`, `σ(kh) = σk·σh` and `σ(lk) = σl·σk`. -/
theorem cocycleReads_map_iff (σ : TableMap) (Δ Γ : Tables) (h k l : Nat) :
    (cocycleReads Δ (h, k, l)).map σ.onUnknown =
        cocycleReads Γ (σ.arrow h, σ.arrow k, σ.arrow l) ↔
      σ.arrow (Δ.comp k h) = Γ.comp (σ.arrow k) (σ.arrow h) ∧
        σ.arrow (Δ.comp l k) = Γ.comp (σ.arrow l) (σ.arrow k) := by
  simp only [cocycleReads, CentralTables.cocycleReading, CentralTables.Reading.unknowns,
    HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, List.cons_append, List.nil_append, List.map,
    onUnknown, List.cons.injEq, Unknown.c.injEq, true_and, and_true]

/-- **The functor family's equations, written out** (support; ledger L.encoding; H8-15c, l. 31,
"compositions … and 2-actions"): at `(u, h, k)`, `σ(kh) = σk·σh`, `σ(A_u k) = A_σu(σk)` and
`σ(A_u h) = A_σu(σh)`. -/
theorem functorReads_map_iff (σ : TableMap) (Δ Γ : Tables) (u h k : Nat) :
    (functorReads Δ (u, h, k)).map σ.onUnknown =
        functorReads Γ (σ.one u, σ.arrow h, σ.arrow k) ↔
      σ.arrow (Δ.comp k h) = Γ.comp (σ.arrow k) (σ.arrow h) ∧
        σ.arrow (Δ.actArr u k) = Γ.actArr (σ.one u) (σ.arrow k) ∧
        σ.arrow (Δ.actArr u h) = Γ.actArr (σ.one u) (σ.arrow h) := by
  simp only [functorReads, CentralTables.functorReading, CentralTables.Reading.unknowns,
    HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, List.cons_append, List.nil_append, List.map,
    onUnknown, List.cons.injEq, Unknown.c.injEq, Unknown.b.injEq, true_and, and_true]

/-- **The naturality family's equations, written out** (support; ledger L.encoding; H8-15c,
l. 31, "endpoints … and 2-actions"): at `(θ, h)`, `σ` commutes with the target and the source of
`θ` and of `h`, with the components of `θ` at the target and at the source of `h`, and with the
action of the source and of the target of `θ` on `h`. -/
theorem naturalityReads_map_iff (σ : TableMap) (Δ Γ : Tables) (θ h : Nat) :
    (naturalityReads Δ (θ, h)).map σ.onUnknown = naturalityReads Γ (σ.two θ, σ.arrow h) ↔
      σ.one (Δ.tgt2 θ) = Γ.tgt2 (σ.two θ) ∧ σ.one (Δ.src2 θ) = Γ.src2 (σ.two θ) ∧
        σ.point (Δ.tgt h) = Γ.tgt (σ.arrow h) ∧ σ.point (Δ.src h) = Γ.src (σ.arrow h) ∧
        σ.arrow (Δ.actCell θ (Δ.tgt h)) = Γ.actCell (σ.two θ) (Γ.tgt (σ.arrow h)) ∧
        σ.arrow (Δ.actArr (Δ.src2 θ) h) = Γ.actArr (Γ.src2 (σ.two θ)) (σ.arrow h) ∧
        σ.arrow (Δ.actArr (Δ.tgt2 θ) h) = Γ.actArr (Γ.tgt2 (σ.two θ)) (σ.arrow h) ∧
        σ.arrow (Δ.actCell θ (Δ.src h)) = Γ.actCell (σ.two θ) (Γ.src (σ.arrow h)) := by
  simp only [naturalityReads, CentralTables.naturalityReading, CentralTables.Reading.unknowns,
    HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, List.cons_append, List.nil_append, List.map,
    onUnknown, List.cons.injEq, Unknown.c.injEq, Unknown.b.injEq, Unknown.z.injEq, true_and,
    and_true, and_assoc]

/-- **The vertical family's equations, written out** (support; ledger L.encoding; H8-15c, l. 31,
"compositions … and 2-actions"): at `(θ, η, p)`, `σ(η∘θ) = ση∘σθ`, and `σ` commutes with the
components of `η` and of `θ` at `p`. -/
theorem verticalReads_map_iff (σ : TableMap) (Δ Γ : Tables) (θ η p : Nat) :
    (verticalReads Δ (θ, η, p)).map σ.onUnknown =
        verticalReads Γ (σ.two θ, σ.two η, σ.point p) ↔
      σ.two (Δ.vcomp η θ) = Γ.vcomp (σ.two η) (σ.two θ) ∧
        σ.arrow (Δ.actCell η p) = Γ.actCell (σ.two η) (σ.point p) ∧
        σ.arrow (Δ.actCell θ p) = Γ.actCell (σ.two θ) (σ.point p) := by
  simp only [verticalReads, CentralTables.verticalReading, CentralTables.Reading.unknowns,
    HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, List.cons_append, List.nil_append, List.map,
    onUnknown, List.cons.injEq, Unknown.c.injEq, Unknown.z.injEq, true_and, and_true]

/-- **The compositor naturality family's equations, written out** (support; ledger L.encoding;
H8-15c, l. 31): at `(w, u, h)`, `σ(wu) = σw·σu`, `σ(A_u h) = A_σu(σh)`, and `σ` commutes with
the source and the target of `h`. -/
theorem compositorReads_map_iff (σ : TableMap) (Δ Γ : Tables) (w u h : Nat) :
    (compositorReads Δ (w, u, h)).map σ.onUnknown =
        compositorReads Γ (σ.one w, σ.one u, σ.arrow h) ↔
      σ.one (Δ.comp1 w u) = Γ.comp1 (σ.one w) (σ.one u) ∧
        σ.arrow (Δ.actArr u h) = Γ.actArr (σ.one u) (σ.arrow h) ∧
        σ.point (Δ.src h) = Γ.src (σ.arrow h) ∧ σ.point (Δ.tgt h) = Γ.tgt (σ.arrow h) := by
  simp only [compositorReads, CentralTables.compositorReading, CentralTables.Reading.unknowns,
    HSub.hSub, Sub.sub, List.cons_append, List.nil_append, List.map, onUnknown, List.cons.injEq,
    Unknown.b.injEq, Unknown.t.injEq, true_and, and_true]

/-- **The associativity family's equations, written out** (support; ledger L.encoding; H8-15c,
l. 31): at `(v, w, u, p)`, `σ(wu) = σw·σu`, `σ(A_u p) = A_σu(σp)` and `σ(vw) = σv·σw`. -/
theorem associativityReads_map_iff (σ : TableMap) (Δ Γ : Tables) (v w u p : Nat) :
    (associativityReads Δ (v, w, u, p)).map σ.onUnknown =
        associativityReads Γ (σ.one v, σ.one w, σ.one u, σ.point p) ↔
      σ.one (Δ.comp1 w u) = Γ.comp1 (σ.one w) (σ.one u) ∧
        σ.point (Δ.actObj u p) = Γ.actObj (σ.one u) (σ.point p) ∧
        σ.one (Δ.comp1 v w) = Γ.comp1 (σ.one v) (σ.one w) := by
  simp only [associativityReads, CentralTables.associativityReading,
    CentralTables.Reading.unknowns, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, List.cons_append,
    List.nil_append, List.map, onUnknown, List.cons.injEq, Unknown.t.injEq, true_and, and_true]

/-- **The horizontal family's equations, written out** (support; ledger L.encoding; H8-15c,
l. 31): at `(η, θ, p)`, `σ` commutes with the action of the target of `θ` on `p`, with the
sources and the targets of `η` and of `θ`, with the component of `θ` at `p`, with the component
of `η` at `A_u′ p`, with the action of the source of `η` on the component of `θ`, and with
`η*θ`. -/
theorem horizontalReads_map_iff (σ : TableMap) (Δ Γ : Tables) (η θ p : Nat) :
    (horizontalReads Δ (η, θ, p)).map σ.onUnknown =
        horizontalReads Γ (σ.two η, σ.two θ, σ.point p) ↔
      σ.point (Δ.actObj (Δ.tgt2 θ) p) = Γ.actObj (Γ.tgt2 (σ.two θ)) (σ.point p) ∧
        σ.one (Δ.src2 η) = Γ.src2 (σ.two η) ∧
        σ.arrow (Δ.actCell θ p) = Γ.actCell (σ.two θ) (σ.point p) ∧
        σ.arrow (Δ.actCell η (Δ.actObj (Δ.tgt2 θ) p)) =
          Γ.actCell (σ.two η) (Γ.actObj (Γ.tgt2 (σ.two θ)) (σ.point p)) ∧
        σ.arrow (Δ.actArr (Δ.src2 η) (Δ.actCell θ p)) =
          Γ.actArr (Γ.src2 (σ.two η)) (Γ.actCell (σ.two θ) (σ.point p)) ∧
        σ.one (Δ.tgt2 η) = Γ.tgt2 (σ.two η) ∧ σ.one (Δ.tgt2 θ) = Γ.tgt2 (σ.two θ) ∧
        σ.two (Δ.hcomp η θ) = Γ.hcomp (σ.two η) (σ.two θ) ∧
        σ.one (Δ.src2 θ) = Γ.src2 (σ.two θ) := by
  simp only [horizontalReads, CentralTables.horizontalReading, CentralTables.Reading.unknowns,
    HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, List.cons_append, List.nil_append, List.map,
    onUnknown, List.cons.injEq, Unknown.c.injEq, Unknown.b.injEq, Unknown.z.injEq,
    Unknown.t.injEq, true_and, and_true, and_assoc]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, _, h₉⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₂, h₉⟩⟩

end TableMap

end CentralRestriction

/-- **(R4) The identity and the composition of reindexings, proved** (generated; ledger G1.rel,
given S0.* and L.encoding; the review of #530, item 10; H8-15c, l. 31):
`centralRestriction_identity_comp`. The identity map satisfies the equations
(`CentralRestriction.TableMap.respects_identity`) and its reindexing is `FieldSource.coord` on
the coordinates (`CentralRestriction.TableMap.reindex_identity`), so a record read through it is
unchanged there (#530's `readThrough_coord`). Maps that satisfy the equations compose
(`CentralRestriction.TableMap.Respects.comp`), and the reindexing of a composite is
`composeSources` of the two (`CentralRestriction.TableMap.reindex_comp`), so reading through it
is reading twice (#530's `readThrough_composeSources`). No axiom of choice. -/
theorem centralRestriction_identity_comp_holds : centralRestriction_identity_comp :=
  ⟨fun T => ⟨CentralRestriction.TableMap.respects_identity T,
      fun _ hj => CentralRestriction.TableMap.reindex_identity T hj,
      fun a _ hj => readThrough_coord a (CentralRestriction.TableMap.reindex_identity T hj)⟩,
    fun Ε Δ Γ τ σ => ⟨fun hτ hσ => hτ.comp hσ, fun hzero =>
      have h := CentralRestriction.TableMap.reindex_comp σ τ Ε Δ Γ hzero
      ⟨h, fun a => by rw [h, readThrough_composeSources]⟩⟩⟩

end TranscendentalSyntax.MLL.CaseTyped
