import Experiments.CaseTyped.CentralStrictMaps
import Experiments.CaseTyped.CentralRestrictionProofs
import Experiments.CaseTyped.CentralTableProofs

/-!
# R_c⁺: strict maps between validated tables, and restriction along them, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the thirteen statements of the
statement-first specification `CaseTyped.CentralStrictMaps`, the bridge that the reviews of #543
and #544 set (review 6172297401, items 6, 8 and 9; review 6172458328, items 7 and 8), each by its
`_holds` theorem. The specification was committed before any of these proofs, and its code has
not changed since. No Gate 0 definition, base target, existing statement or checker changes, and
no proof uses `HMGU`. The fixtures are proved in `CaseTyped.CentralStrictMapCalibration`.

**Four things are kept apart,** as in the specification.
- *What is supplied*: the tables, the maps, and #540's, #543's and #544's definitions. Nothing here
  adds to them.
- *What is checked*: well-formedness, #544's, and strictness, decided here by (S1).
- *What is derived*: sections 1 to 8. They are about tables, lists and congruences: no value is
  tested and no pole enters.
- *What the pole gives*: the clauses on members of (R2) and (R3) are #543's
  `centralRestriction_admitted_holds` and #530's `constraintCompiler_classification_holds`, which
  read #520's theorems. Nothing about `P_sh` is proved again.

**What it proves,** in the order of dependence.
1. *(D1)* `centralStrictMaps_reads_holds`: each of #543's seven read lists is the list of unknowns
   of #544's reading at the same index, by `rfl`: the orders agree, family by family. Since the
   consolidation after #549, each list is defined as its reading's unknowns, and the `rfl` is
   unchanged.
2. *(S1)* `centralStrictMaps_strict_iff_holds`, by `CentralStrictMaps.commutes_iff` and
   `CentralStrictMaps.strict_iff`: the tests are unfolded clause by clause with #544's lemmas on
   bounded quantifiers and guarded clauses.
3. *The clauses of a map that commutes*, one lemma each (`Commutes.one_lt`, …, `Commutes.actCell`),
   and two that a source's ranges give: arrows over a 1-cell go to arrows over its image
   (`Commutes.arrowOver`), and points over a 2-cell's source 1-cell to points over its image's
   (`Commutes.pointOver_src2`). With the ranges of a sized table (`src_lt_of_sized`,
   `src2_lt_of_sized`, `src1_lt_of_sized`) and the identity test of a 1-cell as equations
   (`isIdent1_iff`): since the consolidation after #549 (the review of #549, review 6174340533,
   item 8), thin wrappers of `CentralTables.Sized.src_lt`, `Sized.src2_lt`, `Sized.src1_lt` and
   `CentralTables.isIdent1_iff`, in `CaseTyped.CentralTableProofs`.
4. *(O)* `centralStrictMaps_objects_holds`: an object's identity 1-cell is composable with every
   1-cell that starts or ends there, and is an identity; its image is composable with the images
   and is an identity, so the source of the image is the source, and the target, of the images.
5. *(K1) to (K3)*, `centralStrictMaps_typed_holds`, `centralStrictMaps_normalised_holds` and
   `centralStrictMaps_zeros_holds`, unknown by unknown (`Commutes.wellTyped`,
   `Commutes.normalised`, `Commutes.not_mem_coordinates`): a typed unknown that is no coordinate
   is normalised (`normalised_of_not_mem`, from #544's `mem_coordinates_iff`; since the
   consolidation, a thin wrapper of `CentralTables.normalised_of_not_mem`, in
   `CaseTyped.CentralTableProofs`), and the map keeps that.
6. *(K4)* `centralStrictMaps_instances_holds`, family by family (`Commutes.cocycle_at`, …,
   `Commutes.horizontal_at`): the image index is listed (`mem_cocycleIndices` and its six
   companions; since the consolidation, thin wrappers of `CentralLaws.Tables.mem_cocycleIndices`
   and its six companions, in `CaseTyped.CentralLawProofs`), and #543's
   `TableMap.cocycleReads_map_iff` and its six companions turn the equality of read lists into
   the equations that the clauses of `Commutes` give, the source's incidence carrying the typing
   tests where a law reads another argument.
7. *(B1)* `centralStrictMaps_respects_holds`: (K4), with (K3) at the unknowns read, which #544's
   `WellFormed.cocycle_wellTyped` and its six companions type (`Commutes.respectsCocycle`, …,
   `Strict.respects`). *(B2)* `centralStrictMaps_compositeZeros_holds`
   (`compositeZeros`): (K1), then (K3). *(B3)* `centralStrictMaps_comp_holds`: the identity is
   strict (`strict_identity`), maps that commute compose (`Commutes.compose`), and #543's
   `centralRestriction_identity_comp_holds` with (B2) as its premise.
8. *(R1) to (R3)*: `centralStrictMaps_laws_holds` and `centralStrictMaps_admitted_holds`, #543's
   `centralRestriction_laws_holds` and `centralRestriction_admitted_holds` with (B1) in place of
   the supplied equations; `centralStrictMaps_classes_holds`, the reindexing reading coordinates
   in range (`readThrough_congr`, `value_restrict_congr`; since the consolidation, thin wrappers
   of `CentralRestriction.TableMap.readThrough_congr` and `TableMap.value_restrict_congr`, in
   `CaseTyped.CentralRestrictionProofs`), with #530's classification on classes and (R2) on
   members.

**Source contract.** As in `CaseTyped.CentralStrictMaps`: the review of #543 (review 6172297401),
items 5, 6, 8 and 9; the review of #544 (review 6172458328), items 1, 2, 7 and 8; H8-15 (#58
record 7342327667), §c, l. 31. And the theorems of #530, #540, #543 and #544, used as stated:
`constraintCompiler_classification_holds`, `CentralLaws.mem_loop₂`, `CentralLaws.mem_loop₃`,
`CentralLaws.mem_loop₄`, the seven `CentralLaws.Tables.mem_…Indices`,
`CentralLaws.Tables.satisfies_value_iff`, `CentralLaws.Tables.wellScoped`, the seven
`CentralRestriction.TableMap.…Reads_map_iff`, `CentralRestriction.TableMap.Respects.restrict`,
`CentralRestriction.TableMap.readThrough_congr`, `CentralRestriction.TableMap.value_restrict_congr`,
`centralRestriction_laws_holds`, `centralRestriction_admitted_holds`,
`centralRestriction_identity_comp_holds`, `CentralTables.allBelow_eq_true`,
`CentralTables.imp_eq_true`, the typing tests as equations (`CentralTables.composable_iff`, …,
`CentralTables.isIdent1_iff`), the lookups `CentralTables.WellFormed.…` and
`CentralTables.Sized.src_lt` with its two companions, `CentralTables.wellTyped_c` and its three
companions, `CentralTables.mem_coordinates_iff`, `CentralTables.normalised_of_not_mem`, and
`CentralTables.WellFormed.cocycle_wellTyped` and its six companions. Fourteen of these are the
moved versions of this module's helpers, since the consolidation after #549; the lemmas that
their proofs read, #530's `readThrough_coord`, `readThrough_const` and
`RecordShape.value_eq_iff`, #540's `position_lt`, `Tables.forall_…Indices`, `Tables.arity_shape`
and `Tables.value_eq_iff`, #543's `TableMap.reindex_coord` and `TableMap.reindex_const`, and
#544's `entry_lt`, are read by them in their owners.

**What is not claimed.**
- Anything about the pole beyond #530's and #543's theorems, which are used as stated.
- That `Strict` is a strict 2-functor or the tables a strict 2-groupoid: no theorem here takes
  `CentralTables.StrictLaws`, and none compares `Strict` with a formal definition.
- Anything of an ill-typed unknown: (K1) to (K3) are proved on typed unknowns, and the fixtures of
  `CaseTyped.CentralStrictMapCalibration` show that they fail at ill-typed ones.
- A category of tables, a bundled structure of validated tables, a quotient type, any comparison
  with total pseudofunctors or with H8-13, or anything about dependent or higher types, identity
  types or univalence.

**Choices made here.**
- *(D1) is `rfl`*: #543's lists and #544's readings were written in one order, so no
  rearrangement is needed, and (K4) and (B1) pass between the two by definitional unfolding.
  Since the consolidation, each list is defined as its reading's unknowns, so (D1) holds by
  definition: a check of compatibility, not independent evidence.
- *Each clause of `Commutes` has its lemma*, so that the proofs name what they use, as #544's
  `WellFormed.…` lookups do; and *each family has one lemma* (`Commutes.…_at`) that gives its two
  equations of (K4) from the index's typing tests, which (K4) and (B1) both read.
- *The ranges of a sized table are read directly*, with #544's `entry_lt`, where only `Sized` is
  assumed; #544's lookups take `WellFormed`. Since the consolidation, the three are #544's own,
  `CentralTables.Sized.src_lt` and its two companions, beside the lookups.
- *No `omega` and no `Classical`*: the proofs are by named lemmas, definitional unfolding and
  `simp only` with the lemmas of #544's section 1, and a normalised unknown is found by
  `Decidable.byContradiction`, with #544's instance.

**Choice.** Two theorems use `Classical.choice`: `centralStrictMaps_admitted_holds`, in its
clauses on members, through #543's `centralRestriction_admitted_holds`; and
`centralStrictMaps_classes_holds`, in its last two clauses, through #530's classification and
(R2). Every other declaration uses at most `propext` and `Quot.sound`: the two clauses of (R3) on
codes among them, as `readThrough_congr` and `value_restrict_congr`.

**Ledger** (plan §4). Scope: base. Generated here: the thirteen `_holds` theorems, each with its
statement's row, which is now proved (G1.rel, given L.encoding, or S0.* and L.encoding). Support,
proved: the lemmas on the tests, on the clauses of a map that commutes, on the kinds of unknown,
on the instances, on the families' equations, on composition and on the restriction of codes
(L.encoding); fourteen of them, since the consolidation, thin wrappers that keep their rows, their
moved versions having rows of their own in their owners. Supplied here: nothing.

**Imports.** `CaseTyped.CentralStrictMaps`, for the statements and the supplied definitions;
`CaseTyped.CentralRestrictionProofs`, for #543's lemmas on the reindexing, the equations written
out and its three theorems, and through it `CaseTyped.CentralLawProofs` and #530's proofs;
`CaseTyped.CentralTableProofs`, for #544's lemmas on the tests, the lookups, the kinds of unknown
and the readings. The moved versions of this module's helpers are in those three owners. No
calibration module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## 1. #543's read lists are #544's readings' unknowns (D1) -/

/-- **(D1) #543's read lists are #544's readings' unknowns, proved** (generated; ledger G1.rel,
given L.encoding; the review of #544, review 6172458328, item 7): `centralStrictMaps_reads`. Each
of the fourteen definitions lists the unknowns of its law in the order in which the note writes
the law, so each equality is `rfl`: no rearrangement. Since the consolidation after #549, each
read list is defined as its reading's unknowns, and the proof is unchanged: the equality is now
definitional, and no independent evidence that the two descriptions agree. #549's head, where
they were written apart, gave that evidence. No axiom. -/
theorem centralStrictMaps_reads_holds : centralStrictMaps_reads := fun _ =>
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

namespace CentralStrictMaps

open CentralLaws CentralRestriction CentralTables

/-! ## 2. The tests decide the predicates (S1) -/

/-- **The test of `Commutes` decides it** (support; ledger L.encoding): clause by clause, the
bounded quantifiers by #544's `allBelow_eq_true` and the clauses under a typing test by
`imp_eq_true`. -/
theorem commutes_iff (σ : TableMap) (Δ Γ : Tables) : commutes σ Δ Γ = true ↔ Commutes σ Δ Γ := by
  unfold commutes Commutes
  simp only [Bool.and_eq_true, allBelow_eq_true, imp_eq_true, beq_iff_eq, decide_eq_true_eq,
    and_assoc]

/-- **The test of `Strict` decides it** (support; ledger L.encoding). -/
theorem strict_iff (σ : TableMap) (Δ Γ : Tables) : strict σ Δ Γ = true ↔ Strict σ Δ Γ := by
  unfold strict Strict
  rw [Bool.and_eq_true, beq_iff_eq, commutes_iff]

end CentralStrictMaps

/-- **(S1) The test decides the predicate, proved** (generated; ledger G1.rel, given L.encoding;
the review of #543, item 6): `centralStrictMaps_strict_iff`, by
`CentralStrictMaps.commutes_iff` and `CentralStrictMaps.strict_iff`. No axiom of choice. -/
theorem centralStrictMaps_strict_iff_holds : centralStrictMaps_strict_iff := fun σ Δ Γ =>
  ⟨CentralStrictMaps.commutes_iff σ Δ Γ, CentralStrictMaps.strict_iff σ Δ Γ⟩

namespace CentralStrictMaps

open CentralLaws CentralRestriction CentralTables

/-! ## 3. The clauses of a map that commutes, and the ranges of a sized table -/

/-- **The source of an arrow of a sized table is a point** (support; ledger L.encoding): #544's
`WellFormed.src_lt`, from the ranges alone. A thin wrapper, at its exact type, of
`CentralTables.Sized.src_lt`, now in `CaseTyped.CentralTableProofs`. -/
theorem src_lt_of_sized {T : Tables} (hT : Sized T) {h : Nat} (hh : h < T.arrows) :
    T.src h < T.points :=
  hT.src_lt hh

/-- **The source of a 2-cell of a sized table is a 1-cell** (support; ledger L.encoding): #544's
`WellFormed.src2_lt`, from the ranges alone. A thin wrapper, at its exact type, of
`CentralTables.Sized.src2_lt`, now in `CaseTyped.CentralTableProofs`. -/
theorem src2_lt_of_sized {T : Tables} (hT : Sized T) {θ : Nat} (hθ : θ < T.cells2) :
    T.src2 θ < T.cells1 :=
  hT.src2_lt hθ

/-- **The source of a 1-cell of a sized table is an object** (support; ledger L.encoding):
#544's `WellFormed.src1_lt`, from the ranges alone. A thin wrapper, at its exact type, of
`CentralTables.Sized.src1_lt`, now in `CaseTyped.CentralTableProofs`. -/
theorem src1_lt_of_sized {T : Tables} (hT : Sized T) {u : Nat} (hu : u < T.cells1) :
    T.src1 u < objects T :=
  hT.src1_lt hu

/-- **A 1-cell is an identity iff it is a loop at an object and that object's identity**
(support; ledger L.encoding): #540's test, as equations. A thin wrapper, at its exact type, of
`CentralTables.isIdent1_iff`, now in `CaseTyped.CentralTableProofs`. -/
theorem isIdent1_iff {T : Tables} {u : Nat} :
    T.isIdent1 u = true ↔ T.src1 u = T.tgt1 u ∧ u = T.ident1 (T.src1 u) :=
  CentralTables.isIdent1_iff

/-- **A typed unknown that is no coordinate is normalised** (support; ledger L.encoding; the
review of #540, item 3): #544's `mem_coordinates_iff`, read at a typed unknown. A thin wrapper,
at its exact type, of `CentralTables.normalised_of_not_mem`, now in
`CaseTyped.CentralTableProofs`. No axiom of choice. -/
theorem normalised_of_not_mem {T : Tables} {x : Unknown} (hx : WellTyped T x)
    (hnot : x ∉ T.coordinates) : Normalised T x :=
  CentralTables.normalised_of_not_mem hx hnot

namespace Commutes

variable {σ : TableMap} {Δ Γ : Tables}

/-- **The map on 1-cells keeps the range** (support; ledger L.encoding): `Commutes`' first
clause. -/
theorem one_lt (hσ : Commutes σ Δ Γ) {u : Nat} (hu : u < Δ.cells1) : σ.one u < Γ.cells1 :=
  hσ.1 u hu

/-- **The map on 2-cells keeps the range** (support; ledger L.encoding). -/
theorem two_lt (hσ : Commutes σ Δ Γ) {θ : Nat} (hθ : θ < Δ.cells2) : σ.two θ < Γ.cells2 :=
  let ⟨_, h, _⟩ := hσ
  h θ hθ

/-- **The map on points keeps the range** (support; ledger L.encoding). -/
theorem point_lt (hσ : Commutes σ Δ Γ) {p : Nat} (hp : p < Δ.points) : σ.point p < Γ.points :=
  let ⟨_, _, h, _⟩ := hσ
  h p hp

/-- **The map on arrows keeps the range** (support; ledger L.encoding). -/
theorem arrow_lt (hσ : Commutes σ Δ Γ) {h : Nat} (hh : h < Δ.arrows) : σ.arrow h < Γ.arrows :=
  let ⟨_, _, _, h', _⟩ := hσ
  h' h hh

/-- **Composable arrows go to composable arrows** (support; ledger L.encoding). -/
theorem composable (hσ : Commutes σ Δ Γ) {k h : Nat} (hk : k < Δ.arrows) (hh : h < Δ.arrows)
    (hc : Δ.composable k h = true) : Γ.composable (σ.arrow k) (σ.arrow h) = true :=
  let ⟨_, _, _, _, h', _⟩ := hσ
  (h' k hk h hh hc).1

/-- **The map commutes with the composite of composable arrows** (support; ledger
L.encoding). -/
theorem comp (hσ : Commutes σ Δ Γ) {k h : Nat} (hk : k < Δ.arrows) (hh : h < Δ.arrows)
    (hc : Δ.composable k h = true) : σ.arrow (Δ.comp k h) = Γ.comp (σ.arrow k) (σ.arrow h) :=
  let ⟨_, _, _, _, h', _⟩ := hσ
  (h' k hk h hh hc).2

/-- **Composable 1-cells go to composable 1-cells** (support; ledger L.encoding). -/
theorem composable1 (hσ : Commutes σ Δ Γ) {w u : Nat} (hw : w < Δ.cells1) (hu : u < Δ.cells1)
    (hc : Δ.composable1 w u = true) : Γ.composable1 (σ.one w) (σ.one u) = true :=
  let ⟨_, _, _, _, _, h', _⟩ := hσ
  (h' w hw u hu hc).1

/-- **The map commutes with the composite of composable 1-cells** (support; ledger
L.encoding). -/
theorem comp1 (hσ : Commutes σ Δ Γ) {w u : Nat} (hw : w < Δ.cells1) (hu : u < Δ.cells1)
    (hc : Δ.composable1 w u = true) : σ.one (Δ.comp1 w u) = Γ.comp1 (σ.one w) (σ.one u) :=
  let ⟨_, _, _, _, _, h', _⟩ := hσ
  (h' w hw u hu hc).2

/-- **Vertically composable 2-cells go to vertically composable 2-cells** (support; ledger
L.encoding). -/
theorem composable2 (hσ : Commutes σ Δ Γ) {η θ : Nat} (hη : η < Δ.cells2) (hθ : θ < Δ.cells2)
    (hc : Δ.composable2 η θ = true) : Γ.composable2 (σ.two η) (σ.two θ) = true :=
  let ⟨_, _, _, _, _, _, h', _⟩ := hσ
  (h' η hη θ hθ hc).1

/-- **The map commutes with the vertical composite** (support; ledger L.encoding). -/
theorem vcomp (hσ : Commutes σ Δ Γ) {η θ : Nat} (hη : η < Δ.cells2) (hθ : θ < Δ.cells2)
    (hc : Δ.composable2 η θ = true) : σ.two (Δ.vcomp η θ) = Γ.vcomp (σ.two η) (σ.two θ) :=
  let ⟨_, _, _, _, _, _, h', _⟩ := hσ
  (h' η hη θ hθ hc).2

/-- **The map commutes with the horizontal composite** (support; ledger L.encoding). -/
theorem hcomp (hσ : Commutes σ Δ Γ) {η θ : Nat} (hη : η < Δ.cells2) (hθ : θ < Δ.cells2)
    (hc : Δ.composable1 (Δ.src2 η) (Δ.src2 θ) = true) :
    σ.two (Δ.hcomp η θ) = Γ.hcomp (σ.two η) (σ.two θ) :=
  let ⟨_, _, _, _, _, _, _, h', _⟩ := hσ
  h' η hη θ hθ hc

/-- **The map commutes with the source of an arrow** (support; ledger L.encoding). -/
theorem src (hσ : Commutes σ Δ Γ) {h : Nat} (hh : h < Δ.arrows) :
    σ.point (Δ.src h) = Γ.src (σ.arrow h) :=
  let ⟨_, _, _, _, _, _, _, _, h', _⟩ := hσ
  (h' h hh).1

/-- **The map commutes with the target of an arrow** (support; ledger L.encoding). -/
theorem tgt (hσ : Commutes σ Δ Γ) {h : Nat} (hh : h < Δ.arrows) :
    σ.point (Δ.tgt h) = Γ.tgt (σ.arrow h) :=
  let ⟨_, _, _, _, _, _, _, _, h', _⟩ := hσ
  (h' h hh).2.1

/-- **Identity arrows go to identity arrows** (support; ledger L.encoding). -/
theorem isIdent (hσ : Commutes σ Δ Γ) {h : Nat} (hh : h < Δ.arrows)
    (hi : Δ.isIdent h = true) : Γ.isIdent (σ.arrow h) = true :=
  let ⟨_, _, _, _, _, _, _, _, h', _⟩ := hσ
  (h' h hh).2.2 hi

/-- **Identity 1-cells go to identity 1-cells** (support; ledger L.encoding). -/
theorem isIdent1 (hσ : Commutes σ Δ Γ) {u : Nat} (hu : u < Δ.cells1)
    (hi : Δ.isIdent1 u = true) : Γ.isIdent1 (σ.one u) = true :=
  let ⟨_, _, _, _, _, _, _, _, _, h', _⟩ := hσ
  h' u hu hi

/-- **The map commutes with the source 1-cell of a 2-cell** (support; ledger L.encoding). -/
theorem src2 (hσ : Commutes σ Δ Γ) {θ : Nat} (hθ : θ < Δ.cells2) :
    σ.one (Δ.src2 θ) = Γ.src2 (σ.two θ) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, h', _⟩ := hσ
  (h' θ hθ).1

/-- **The map commutes with the target 1-cell of a 2-cell** (support; ledger L.encoding). -/
theorem tgt2 (hσ : Commutes σ Δ Γ) {θ : Nat} (hθ : θ < Δ.cells2) :
    σ.one (Δ.tgt2 θ) = Γ.tgt2 (σ.two θ) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, h', _⟩ := hσ
  (h' θ hθ).2.1

/-- **Identity 2-cells go to identity 2-cells** (support; ledger L.encoding). -/
theorem isIdent2 (hσ : Commutes σ Δ Γ) {θ : Nat} (hθ : θ < Δ.cells2)
    (hi : Δ.isIdent2 θ = true) : Γ.isIdent2 (σ.two θ) = true :=
  let ⟨_, _, _, _, _, _, _, _, _, _, h', _⟩ := hσ
  (h' θ hθ).2.2 hi

/-- **A point over the source of a 1-cell goes to a point over the source of its image**
(support; ledger L.encoding; the review of #543, item 6, "fibre/action membership"). -/
theorem pointOver (hσ : Commutes σ Δ Γ) {u p : Nat} (hu : u < Δ.cells1) (hp : p < Δ.points)
    (ho : Δ.pointOver u p = true) : Γ.pointOver (σ.one u) (σ.point p) = true :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, h', _⟩ := hσ
  (h' u hu p hp ho).1

/-- **The map commutes with the action on points** (support; ledger L.encoding). -/
theorem actObj (hσ : Commutes σ Δ Γ) {u p : Nat} (hu : u < Δ.cells1) (hp : p < Δ.points)
    (ho : Δ.pointOver u p = true) : σ.point (Δ.actObj u p) = Γ.actObj (σ.one u) (σ.point p) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, h', _⟩ := hσ
  (h' u hu p hp ho).2

/-- **The map commutes with the action on arrows** (support; ledger L.encoding). -/
theorem actArr (hσ : Commutes σ Δ Γ) {u h : Nat} (hu : u < Δ.cells1) (hh : h < Δ.arrows)
    (ho : Δ.arrowOver u h = true) : σ.arrow (Δ.actArr u h) = Γ.actArr (σ.one u) (σ.arrow h) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, h', _⟩ := hσ
  h' u hu h hh ho

/-- **The map commutes with the components** (support; ledger L.encoding). -/
theorem actCell (hσ : Commutes σ Δ Γ) {θ p : Nat} (hθ : θ < Δ.cells2) (hp : p < Δ.points)
    (ho : Δ.pointOver (Δ.src2 θ) p = true) :
    σ.arrow (Δ.actCell θ p) = Γ.actCell (σ.two θ) (σ.point p) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h'⟩ := hσ
  h' θ hθ p hp ho

/-- **An arrow over the source of a 1-cell goes to an arrow over the source of its image**
(support; ledger L.encoding; the review of #543, item 6, "fibre/action membership"), at a source
whose lists have their ranges: #540's `arrowOver u h` is `pointOver u (src h)`, and the source of
`h` is a point there. Derived from `Commutes.pointOver` and `Commutes.src`, not asked. -/
theorem arrowOver (hσ : Commutes σ Δ Γ) (hΔ : Sized Δ) {u h : Nat} (hu : u < Δ.cells1)
    (hh : h < Δ.arrows) (ho : Δ.arrowOver u h = true) :
    Γ.arrowOver (σ.one u) (σ.arrow h) = true := by
  have hp := hσ.pointOver hu (src_lt_of_sized hΔ hh) ho
  rw [hσ.src hh] at hp
  exact hp

/-- **A point over a 2-cell's source 1-cell goes to a point over its image's** (support; ledger
L.encoding), at a source whose lists have their ranges: `Commutes.pointOver` at the 2-cell's
source 1-cell, which is a 1-cell there, and `Commutes.src2`. -/
theorem pointOver_src2 (hσ : Commutes σ Δ Γ) (hΔ : Sized Δ) {θ p : Nat} (hθ : θ < Δ.cells2)
    (hp : p < Δ.points) (ho : Δ.pointOver (Δ.src2 θ) p = true) :
    Γ.pointOver (Γ.src2 (σ.two θ)) (σ.point p) = true := by
  have h := hσ.pointOver (src2_lt_of_sized hΔ hθ) hp ho
  rw [hσ.src2 hθ] at h
  exact h

end Commutes

end CentralStrictMaps

/-! ## 4. The map on objects (O) -/

/-- **(O) A map on objects, induced, proved** (generated; ledger G1.rel, given L.encoding; the
review of #544, item 7): `centralStrictMaps_objects`. At a well-formed source the identity 1-cell
`i` of an object `x` goes from `x` to `x`, so it is an identity, and composable after every 1-cell
that ends at `x` and before every 1-cell that starts there; its image is an identity
(`Commutes.isIdent1`), whose source is its target, and is composable with their images
(`Commutes.composable1`). So the source of the image of `i` is the source of the image of every
1-cell from `x` and the target of the image of every 1-cell to `x`; a point over `x` is over `i`'s
source, so its image is over the image's (`Commutes.pointOver`). Uniqueness: every object is the
source of its identity 1-cell. The last clause reads the target's ranges. No axiom of choice. -/
theorem centralStrictMaps_objects_holds : centralStrictMaps_objects := by
  intro Δ Γ σ hΔ hσ
  have hid : ∀ x, x < CentralTables.objects Δ →
      Δ.src1 (Δ.ident1 x) = x ∧ Δ.tgt1 (Δ.ident1 x) = x := hΔ.2.1
  have hσid : ∀ x, x < CentralTables.objects Δ →
      Γ.src1 (σ.one (Δ.ident1 x)) = Γ.tgt1 (σ.one (Δ.ident1 x)) ∧
        σ.one (Δ.ident1 x) = Γ.ident1 (Γ.src1 (σ.one (Δ.ident1 x))) := fun x hx =>
    CentralStrictMaps.isIdent1_iff.mp (hσ.isIdent1 (hΔ.ident1_lt hx)
      (CentralStrictMaps.isIdent1_iff.mpr ⟨(hid x hx).1.trans (hid x hx).2.symm,
        congrArg Δ.ident1 (hid x hx).1.symm⟩))
  refine ⟨fun u hu => ⟨?_, ?_⟩, fun a ha => ?_, fun x hx => (hσid x hx).2,
    fun f hf x hx => ?_, fun hΓ x hx => ?_⟩
  · have hx := hΔ.src1_lt hu
    have hc : Δ.composable1 u (Δ.ident1 (Δ.src1 u)) = true :=
      CentralTables.composable1_iff.mpr (hid _ hx).2.symm
    exact (hσid _ hx).1.trans
      (CentralTables.composable1_iff.mp (hσ.composable1 hu (hΔ.ident1_lt hx) hc)).symm
  · have hy := hΔ.tgt1_lt hu
    have hc : Δ.composable1 (Δ.ident1 (Δ.tgt1 u)) u = true :=
      CentralTables.composable1_iff.mpr (hid _ hy).1
    exact CentralTables.composable1_iff.mp (hσ.composable1 (hΔ.ident1_lt hy) hu hc)
  · have hx := hΔ.over_lt ha
    have ho : Δ.pointOver (Δ.ident1 (Δ.over a)) a = true :=
      CentralTables.pointOver_iff.mpr (hid _ hx).1.symm
    exact (CentralTables.pointOver_iff.mp (hσ.pointOver (hΔ.ident1_lt hx) ha ho)).symm
  · have h := hf (Δ.ident1 x) (hΔ.ident1_lt hx)
    rw [(hid x hx).1] at h
    exact h
  · exact CentralStrictMaps.src1_lt_of_sized hΓ (hσ.one_lt (hΔ.ident1_lt hx))

namespace CentralStrictMaps

open CentralLaws CentralRestriction CentralTables

/-! ## 5. Typed unknowns, normalised ones and legitimate zeros (K1 to K3) -/

namespace Commutes

variable {σ : TableMap} {Δ Γ : Tables}

/-- **Typed unknowns go to typed unknowns** (support; ledger L.encoding; the review of #543,
item 6): unknown by unknown, at a source whose lists have their ranges. `c` by the arrows'
composites, `b` by the fibres of arrows, `t` by the composites of 1-cells and the fibres of
points, `z` by the fibres of points at the 2-cell's source 1-cell. -/
theorem wellTyped (hσ : Commutes σ Δ Γ) (hΔ : Sized Δ) {x : Unknown} (hx : WellTyped Δ x) :
    WellTyped Γ (σ.onUnknown x) := by
  cases x with
  | c k h =>
      obtain ⟨hk, hh, hc⟩ := wellTyped_c.mp hx
      exact wellTyped_c.mpr ⟨hσ.arrow_lt hk, hσ.arrow_lt hh, hσ.composable hk hh hc⟩
  | b u h =>
      obtain ⟨hu, hh, ho⟩ := wellTyped_b.mp hx
      exact wellTyped_b.mpr ⟨hσ.one_lt hu, hσ.arrow_lt hh, hσ.arrowOver hΔ hu hh ho⟩
  | t w u a =>
      obtain ⟨hw, hu, ha, hc, ho⟩ := wellTyped_t.mp hx
      exact wellTyped_t.mpr ⟨hσ.one_lt hw, hσ.one_lt hu, hσ.point_lt ha,
        hσ.composable1 hw hu hc, hσ.pointOver hu ha ho⟩
  | z θ a =>
      obtain ⟨hθ, ha, ho⟩ := wellTyped_z.mp hx
      exact wellTyped_z.mpr ⟨hσ.two_lt hθ, hσ.point_lt ha, hσ.pointOver_src2 hΔ hθ ha ho⟩

/-- **Normalised typed unknowns go to normalised unknowns** (support; ledger L.encoding; the
review of #544, item 7): a typed unknown's indices are declared cells, and the map sends
identities there to identities. No hypothesis on the tables. -/
theorem normalised (hσ : Commutes σ Δ Γ) {x : Unknown} (hx : WellTyped Δ x)
    (hn : Normalised Δ x) : Normalised Γ (σ.onUnknown x) := by
  cases x with
  | c k h =>
      obtain ⟨hk, hh, -⟩ := wellTyped_c.mp hx
      exact Or.imp (hσ.isIdent hk) (hσ.isIdent hh) hn
  | b u h =>
      obtain ⟨hu, hh, -⟩ := wellTyped_b.mp hx
      exact Or.imp (hσ.isIdent1 hu) (hσ.isIdent hh) hn
  | t w u a =>
      obtain ⟨hw, hu, -⟩ := wellTyped_t.mp hx
      exact Or.imp (hσ.isIdent1 hw) (hσ.isIdent1 hu) hn
  | z θ a =>
      obtain ⟨hθ, -⟩ := wellTyped_z.mp hx
      exact hσ.isIdent2 hθ hn

/-- **A typed unknown that is no coordinate goes to one that is no coordinate** (support; ledger
L.encoding; the review of #543, item 6, "normalized zeros"): it is normalised
(`normalised_of_not_mem`), so is its image (`Commutes.normalised`), and a normalised unknown is
no coordinate (#544's `mem_coordinates_iff`). No hypothesis on the tables. -/
theorem not_mem_coordinates (hσ : Commutes σ Δ Γ) {x : Unknown} (hx : WellTyped Δ x)
    (hnot : x ∉ Δ.coordinates) : σ.onUnknown x ∉ Γ.coordinates := fun hmem =>
  ((mem_coordinates_iff Γ _).mp hmem).2 (hσ.normalised hx (normalised_of_not_mem hx hnot))

end Commutes

end CentralStrictMaps

/-- **(K1) Typed unknowns go to typed unknowns, proved** (generated; ledger G1.rel, given
L.encoding; the review of #543, item 6; the review of #544, item 7): `centralStrictMaps_typed`, by
`CentralStrictMaps.Commutes.wellTyped`. It uses the source's ranges, and no incidence. No axiom of
choice. -/
theorem centralStrictMaps_typed_holds : centralStrictMaps_typed := fun _ _ _ hΔ hσ _ hx =>
  hσ.wellTyped hΔ hx

/-- **(K2) Normalised typed unknowns stay normalised, proved** (generated; ledger G1.rel, given
L.encoding; the review of #544, item 7): `centralStrictMaps_normalised`, by
`CentralStrictMaps.Commutes.normalised`. No hypothesis on the tables, and no axiom of choice. -/
theorem centralStrictMaps_normalised_holds : centralStrictMaps_normalised :=
  fun _ _ _ hσ _ hx hn => hσ.normalised hx hn

/-- **(K3) Legitimate zeros are kept, proved** (generated; ledger G1.rel, given L.encoding; the
review of #543, item 6): `centralStrictMaps_zeros`, by
`CentralStrictMaps.Commutes.not_mem_coordinates`; and at a sized source the image is typed (K1)
and normalised (K2). No axiom of choice. -/
theorem centralStrictMaps_zeros_holds : centralStrictMaps_zeros := fun _ _ _ hσ =>
  ⟨fun _ hx hnot => hσ.not_mem_coordinates hx hnot, fun hΔ _ hx hnot =>
    ⟨hσ.wellTyped hΔ hx, hσ.normalised hx (CentralStrictMaps.normalised_of_not_mem hx hnot)⟩⟩

namespace CentralStrictMaps

open CentralLaws CentralRestriction CentralTables

/-! ## 6. The instances and their ordered reads (K4) -/

/-- **A composable triple of arrows is a cocycle index** (support; ledger L.encoding): #540's
`Tables.forall_cocycleIndices`, read at membership. A thin wrapper, at its exact type, of
`CentralLaws.Tables.mem_cocycleIndices`, now in `CaseTyped.CentralLawProofs`. -/
theorem mem_cocycleIndices {T : Tables} {h k l : Nat} (hh : h < T.arrows) (hk : k < T.arrows)
    (hl : l < T.arrows) (h₁ : T.composable k h = true) (h₂ : T.composable l k = true) :
    (h, k, l) ∈ T.cocycleIndices :=
  CentralLaws.Tables.mem_cocycleIndices hh hk hl h₁ h₂

/-- **A functor index, from its typing tests** (support; ledger L.encoding). A thin wrapper, at
its exact type, of `CentralLaws.Tables.mem_functorIndices`, now in
`CaseTyped.CentralLawProofs`. -/
theorem mem_functorIndices {T : Tables} {u h k : Nat} (hu : u < T.cells1) (hh : h < T.arrows)
    (hk : k < T.arrows) (h₁ : T.arrowOver u h = true) (h₂ : T.composable k h = true) :
    (u, h, k) ∈ T.functorIndices :=
  CentralLaws.Tables.mem_functorIndices hu hh hk h₁ h₂

/-- **A naturality index, from its typing test** (support; ledger L.encoding). A thin wrapper,
at its exact type, of `CentralLaws.Tables.mem_naturalityIndices`, now in
`CaseTyped.CentralLawProofs`. -/
theorem mem_naturalityIndices {T : Tables} {θ h : Nat} (hθ : θ < T.cells2) (hh : h < T.arrows)
    (h₁ : T.arrowOver (T.src2 θ) h = true) : (θ, h) ∈ T.naturalityIndices :=
  CentralLaws.Tables.mem_naturalityIndices hθ hh h₁

/-- **A vertical index, from its typing tests** (support; ledger L.encoding). A thin wrapper, at
its exact type, of `CentralLaws.Tables.mem_verticalIndices`, now in
`CaseTyped.CentralLawProofs`. -/
theorem mem_verticalIndices {T : Tables} {θ η p : Nat} (hθ : θ < T.cells2) (hη : η < T.cells2)
    (hp : p < T.points) (h₁ : T.composable2 η θ = true)
    (h₂ : T.pointOver (T.src2 θ) p = true) : (θ, η, p) ∈ T.verticalIndices :=
  CentralLaws.Tables.mem_verticalIndices hθ hη hp h₁ h₂

/-- **A compositor naturality index, from its typing tests** (support; ledger L.encoding). A thin
wrapper, at its exact type, of `CentralLaws.Tables.mem_compositorIndices`, now in
`CaseTyped.CentralLawProofs`. -/
theorem mem_compositorIndices {T : Tables} {w u h : Nat} (hw : w < T.cells1) (hu : u < T.cells1)
    (hh : h < T.arrows) (h₁ : T.composable1 w u = true) (h₂ : T.arrowOver u h = true) :
    (w, u, h) ∈ T.compositorIndices :=
  CentralLaws.Tables.mem_compositorIndices hw hu hh h₁ h₂

/-- **An associativity index, from its typing tests** (support; ledger L.encoding). A thin
wrapper, at its exact type, of `CentralLaws.Tables.mem_associativityIndices`, now in
`CaseTyped.CentralLawProofs`. -/
theorem mem_associativityIndices {T : Tables} {v w u p : Nat} (hv : v < T.cells1)
    (hw : w < T.cells1) (hu : u < T.cells1) (hp : p < T.points) (h₁ : T.composable1 v w = true)
    (h₂ : T.composable1 w u = true) (h₃ : T.pointOver u p = true) :
    (v, w, u, p) ∈ T.associativityIndices :=
  CentralLaws.Tables.mem_associativityIndices hv hw hu hp h₁ h₂ h₃

/-- **A horizontal index, from its typing tests** (support; ledger L.encoding). A thin wrapper,
at its exact type, of `CentralLaws.Tables.mem_horizontalIndices`, now in
`CaseTyped.CentralLawProofs`. -/
theorem mem_horizontalIndices {T : Tables} {η θ p : Nat} (hη : η < T.cells2) (hθ : θ < T.cells2)
    (hp : p < T.points) (h₁ : T.composable1 (T.src2 η) (T.src2 θ) = true)
    (h₂ : T.pointOver (T.src2 θ) p = true) : (η, θ, p) ∈ T.horizontalIndices :=
  CentralLaws.Tables.mem_horizontalIndices hη hθ hp h₁ h₂

namespace Commutes

variable {σ : TableMap} {Δ Γ : Tables}

/-- **A cocycle instance is kept** (support; ledger L.encoding; H8-15b, l. 18): the images are a
composable triple, and `σ(kh) = σk·σh`, `σ(lk) = σl·σk` (#543's `cocycleReads_map_iff`). No
hypothesis on the tables. -/
theorem cocycle_at (hσ : Commutes σ Δ Γ) {h k l : Nat} (hh : h < Δ.arrows) (hk : k < Δ.arrows)
    (hl : l < Δ.arrows) (hkh : Δ.composable k h = true) (hlk : Δ.composable l k = true) :
    (σ.arrow h, σ.arrow k, σ.arrow l) ∈ Γ.cocycleIndices ∧
      (cocycleReads Δ (h, k, l)).map σ.onUnknown =
        cocycleReads Γ (σ.arrow h, σ.arrow k, σ.arrow l) :=
  ⟨mem_cocycleIndices (hσ.arrow_lt hh) (hσ.arrow_lt hk) (hσ.arrow_lt hl)
      (hσ.composable hk hh hkh) (hσ.composable hl hk hlk),
    (TableMap.cocycleReads_map_iff σ Δ Γ h k l).mpr ⟨hσ.comp hk hh hkh, hσ.comp hl hk hlk⟩⟩

/-- **A functor instance is kept** (support; ledger L.encoding; H8-15b, l. 19): at a well-formed
source the second arrow is over the 1-cell's source too, its two ends lying over one object, so
the map commutes with the 1-cell's action on both arrows. -/
theorem functor_at (hσ : Commutes σ Δ Γ) (hΔ : WellFormed Δ) {u h k : Nat} (hu : u < Δ.cells1)
    (hh : h < Δ.arrows) (hk : k < Δ.arrows) (huh : Δ.arrowOver u h = true)
    (hkh : Δ.composable k h = true) :
    (σ.one u, σ.arrow h, σ.arrow k) ∈ Γ.functorIndices ∧
      (functorReads Δ (u, h, k)).map σ.onUnknown =
        functorReads Γ (σ.one u, σ.arrow h, σ.arrow k) := by
  have huk : Δ.arrowOver u k = true := arrowOver_iff.mpr (by
    rw [composable_iff.mp hkh, hΔ.over_tgt hh]
    exact arrowOver_iff.mp huh)
  exact ⟨mem_functorIndices (hσ.one_lt hu) (hσ.arrow_lt hh) (hσ.arrow_lt hk)
      (hσ.arrowOver hΔ.1 hu hh huh) (hσ.composable hk hh hkh),
    (TableMap.functorReads_map_iff σ Δ Γ u h k).mpr
      ⟨hσ.comp hk hh hkh, hσ.actArr hu hk huk, hσ.actArr hu hh huh⟩⟩

/-- **A naturality instance is kept** (support; ledger L.encoding; H8-15b, l. 20): at a
well-formed source the arrow is over the target 1-cell's source too, the two 1-cells of a 2-cell
being parallel, and both its ends are over the source 1-cell's source; so the map commutes with
both actions on the arrow and with both components. -/
theorem naturality_at (hσ : Commutes σ Δ Γ) (hΔ : WellFormed Δ) {θ h : Nat}
    (hθ : θ < Δ.cells2) (hh : h < Δ.arrows) (hθh : Δ.arrowOver (Δ.src2 θ) h = true) :
    (σ.two θ, σ.arrow h) ∈ Γ.naturalityIndices ∧
      (naturalityReads Δ (θ, h)).map σ.onUnknown = naturalityReads Γ (σ.two θ, σ.arrow h) := by
  have hu := hΔ.src2_lt hθ
  have hu' := hΔ.tgt2_lt hθ
  have hu'h : Δ.arrowOver (Δ.tgt2 θ) h = true :=
    arrowOver_iff.mpr ((arrowOver_iff.mp hθh).trans (hΔ.parallel_src hθ))
  have hps : Δ.pointOver (Δ.src2 θ) (Δ.src h) = true := pointOver_iff.mpr (arrowOver_iff.mp hθh)
  have hpt : Δ.pointOver (Δ.src2 θ) (Δ.tgt h) = true :=
    pointOver_iff.mpr ((hΔ.over_tgt hh).trans (arrowOver_iff.mp hθh))
  have hover : Γ.arrowOver (Γ.src2 (σ.two θ)) (σ.arrow h) = true := by
    have h' := hσ.arrowOver hΔ.1 hu hh hθh
    rw [hσ.src2 hθ] at h'
    exact h'
  refine ⟨mem_naturalityIndices (hσ.two_lt hθ) (hσ.arrow_lt hh) hover,
    (TableMap.naturalityReads_map_iff σ Δ Γ θ h).mpr
      ⟨hσ.tgt2 hθ, hσ.src2 hθ, hσ.tgt hh, hσ.src hh, ?_, ?_, ?_, ?_⟩⟩
  · rw [hσ.actCell hθ (hΔ.tgt_lt hh) hpt, hσ.tgt hh]
  · rw [hσ.actArr hu hh hθh, hσ.src2 hθ]
  · rw [hσ.actArr hu' hh hu'h, hσ.tgt2 hθ]
  · rw [hσ.actCell hθ (hΔ.src_lt hh) hps, hσ.src hh]

/-- **A vertical instance is kept** (support; ledger L.encoding; H8-15b, l. 21): at a
well-formed source the point is over the second 2-cell's source 1-cell too, so the map commutes
with both components. -/
theorem vertical_at (hσ : Commutes σ Δ Γ) (hΔ : WellFormed Δ) {θ η p : Nat}
    (hθ : θ < Δ.cells2) (hη : η < Δ.cells2) (hp : p < Δ.points)
    (hηθ : Δ.composable2 η θ = true) (hθp : Δ.pointOver (Δ.src2 θ) p = true) :
    (σ.two θ, σ.two η, σ.point p) ∈ Γ.verticalIndices ∧
      (verticalReads Δ (θ, η, p)).map σ.onUnknown =
        verticalReads Γ (σ.two θ, σ.two η, σ.point p) := by
  have hηp : Δ.pointOver (Δ.src2 η) p = true := pointOver_iff.mpr (by
    rw [composable2_iff.mp hηθ, ← hΔ.parallel_src hθ]
    exact pointOver_iff.mp hθp)
  exact ⟨mem_verticalIndices (hσ.two_lt hθ) (hσ.two_lt hη) (hσ.point_lt hp)
      (hσ.composable2 hη hθ hηθ) (hσ.pointOver_src2 hΔ.1 hθ hp hθp),
    (TableMap.verticalReads_map_iff σ Δ Γ θ η p).mpr
      ⟨hσ.vcomp hη hθ hηθ, hσ.actCell hη hp hηp, hσ.actCell hθ hp hθp⟩⟩

/-- **A compositor naturality instance is kept** (support; ledger L.encoding; H8-15b, l. 22): at
a source whose lists have their ranges. -/
theorem compositor_at (hσ : Commutes σ Δ Γ) (hΔ : Sized Δ) {w u h : Nat} (hw : w < Δ.cells1)
    (hu : u < Δ.cells1) (hh : h < Δ.arrows) (hwu : Δ.composable1 w u = true)
    (huh : Δ.arrowOver u h = true) :
    (σ.one w, σ.one u, σ.arrow h) ∈ Γ.compositorIndices ∧
      (compositorReads Δ (w, u, h)).map σ.onUnknown =
        compositorReads Γ (σ.one w, σ.one u, σ.arrow h) :=
  ⟨mem_compositorIndices (hσ.one_lt hw) (hσ.one_lt hu) (hσ.arrow_lt hh)
      (hσ.composable1 hw hu hwu) (hσ.arrowOver hΔ hu hh huh),
    (TableMap.compositorReads_map_iff σ Δ Γ w u h).mpr
      ⟨hσ.comp1 hw hu hwu, hσ.actArr hu hh huh, hσ.src hh, hσ.tgt hh⟩⟩

/-- **An associativity instance is kept** (support; ledger L.encoding; H8-15b, l. 23). No
hypothesis on the tables. -/
theorem associativity_at (hσ : Commutes σ Δ Γ) {v w u p : Nat} (hv : v < Δ.cells1)
    (hw : w < Δ.cells1) (hu : u < Δ.cells1) (hp : p < Δ.points)
    (hvw : Δ.composable1 v w = true) (hwu : Δ.composable1 w u = true)
    (hup : Δ.pointOver u p = true) :
    (σ.one v, σ.one w, σ.one u, σ.point p) ∈ Γ.associativityIndices ∧
      (associativityReads Δ (v, w, u, p)).map σ.onUnknown =
        associativityReads Γ (σ.one v, σ.one w, σ.one u, σ.point p) :=
  ⟨mem_associativityIndices (hσ.one_lt hv) (hσ.one_lt hw) (hσ.one_lt hu) (hσ.point_lt hp)
      (hσ.composable1 hv hw hvw) (hσ.composable1 hw hu hwu) (hσ.pointOver hu hp hup),
    (TableMap.associativityReads_map_iff σ Δ Γ v w u p).mpr
      ⟨hσ.comp1 hw hu hwu, hσ.actObj hu hp hup, hσ.comp1 hv hw hvw⟩⟩

/-- **A horizontal instance is kept** (support; ledger L.encoding; H8-15b, l. 24): at a
well-formed source, for `η : w ⇒ w′` and `θ : u ⇒ u′`, the point is over the source of `u′`;
`A_u′ a` is over the source of `w`, and so is `α_a`; so the map commutes with `A_u′` at the
point, with the component of `η` there and with `A_w` at `α_a`. -/
theorem horizontal_at (hσ : Commutes σ Δ Γ) (hΔ : WellFormed Δ) {η θ p : Nat}
    (hη : η < Δ.cells2) (hθ : θ < Δ.cells2) (hp : p < Δ.points)
    (hc : Δ.composable1 (Δ.src2 η) (Δ.src2 θ) = true)
    (hθp : Δ.pointOver (Δ.src2 θ) p = true) :
    (σ.two η, σ.two θ, σ.point p) ∈ Γ.horizontalIndices ∧
      (horizontalReads Δ (η, θ, p)).map σ.onUnknown =
        horizontalReads Γ (σ.two η, σ.two θ, σ.point p) := by
  have hw := hΔ.src2_lt hη
  have hu := hΔ.src2_lt hθ
  have hu' := hΔ.tgt2_lt hθ
  have hu'p : Δ.pointOver (Δ.tgt2 θ) p = true :=
    pointOver_iff.mpr ((pointOver_iff.mp hθp).trans (hΔ.parallel_src hθ))
  have hq := hΔ.actObj_lt hu' hp
  have hwq : Δ.pointOver (Δ.src2 η) (Δ.actObj (Δ.tgt2 θ) p) = true := pointOver_iff.mpr (by
    rw [hΔ.over_actObj hu' hp hu'p, ← hΔ.parallel_tgt hθ]
    exact (composable1_iff.mp hc).symm)
  have hα := hΔ.actCell_lt hθ hp
  have hwα : Δ.arrowOver (Δ.src2 η) (Δ.actCell θ p) = true := arrowOver_iff.mpr (by
    rw [hΔ.src_actCell hθ hp hθp, hΔ.over_actObj hu hp hθp]
    exact (composable1_iff.mp hc).symm)
  have hc' : Γ.composable1 (Γ.src2 (σ.two η)) (Γ.src2 (σ.two θ)) = true := by
    have h' := hσ.composable1 hw hu hc
    rw [hσ.src2 hη, hσ.src2 hθ] at h'
    exact h'
  have hobj : σ.point (Δ.actObj (Δ.tgt2 θ) p) = Γ.actObj (Γ.tgt2 (σ.two θ)) (σ.point p) := by
    rw [hσ.actObj hu' hp hu'p, hσ.tgt2 hθ]
  have hcell : σ.arrow (Δ.actCell θ p) = Γ.actCell (σ.two θ) (σ.point p) :=
    hσ.actCell hθ hp hθp
  refine ⟨mem_horizontalIndices (hσ.two_lt hη) (hσ.two_lt hθ) (hσ.point_lt hp) hc'
      (hσ.pointOver_src2 hΔ.1 hθ hp hθp),
    (TableMap.horizontalReads_map_iff σ Δ Γ η θ p).mpr
      ⟨hobj, hσ.src2 hη, hcell, ?_, ?_, hσ.tgt2 hη, hσ.tgt2 hθ, hσ.hcomp hη hθ hc,
        hσ.src2 hθ⟩⟩
  · rw [hσ.actCell hη hq hwq, hobj]
  · rw [hσ.actArr hw hα hwα, hσ.src2 hη, hcell]

end Commutes

end CentralStrictMaps

/-- **(K4) The instances and their ordered reads are kept, proved** (generated; ledger G1.rel,
given L.encoding; the review of #544, item 7): `centralStrictMaps_instances`. Family by family,
an index of the source is an index with its typing tests (#540's `mem_loop₂`, `mem_loop₃` and
`mem_loop₄`), and `CentralStrictMaps.Commutes.cocycle_at` and its six companions give the two
clauses, read through (D1) by definitional unfolding. It uses the source's well-formedness: its
ranges, and the incidence of its arrows, of its 2-cells' 1-cells and of the action. No axiom of
choice. -/
theorem centralStrictMaps_instances_holds : centralStrictMaps_instances := by
  intro Δ Γ σ hΔ hσ
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨h, k, l, hh, hk, hl, hp, rfl⟩ := CentralLaws.mem_loop₃.mp hi
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    exact hσ.cocycle_at hh hk hl h₁ h₂
  · obtain ⟨u, h, k, hu, hh, hk, hp, rfl⟩ := CentralLaws.mem_loop₃.mp hi
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    exact hσ.functor_at hΔ hu hh hk h₁ h₂
  · obtain ⟨θ, h, hθ, hh, hp, rfl⟩ := CentralLaws.mem_loop₂.mp hi
    exact hσ.naturality_at hΔ hθ hh hp
  · obtain ⟨θ, η, p, hθ, hη, hp, hq, rfl⟩ := CentralLaws.mem_loop₃.mp hi
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hq
    exact hσ.vertical_at hΔ hθ hη hp h₁ h₂
  · obtain ⟨w, u, h, hw, hu, hh, hp, rfl⟩ := CentralLaws.mem_loop₃.mp hi
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    exact hσ.compositor_at hΔ.1 hw hu hh h₁ h₂
  · obtain ⟨v, w, u, p, hv, hw, hu, hp, hq, rfl⟩ := CentralLaws.mem_loop₄.mp hi
    obtain ⟨h₁₂, h₃⟩ := Bool.and_eq_true_iff.mp hq
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h₁₂
    exact hσ.associativity_at hv hw hu hp h₁ h₂ h₃
  · obtain ⟨η, θ, p, hη, hθ, hp, hq, rfl⟩ := CentralLaws.mem_loop₃.mp hi
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hq
    exact hσ.horizontal_at hΔ hη hθ hp h₁ h₂

namespace CentralStrictMaps

open CentralLaws CentralRestriction CentralTables

/-! ## 7. The bridge (B1 to B3) -/

namespace Commutes

variable {σ : TableMap} {Δ Γ : Tables}

/-- **A map that commutes respects the cocycle family** (support; ledger L.encoding; the review
of #543, item 6, "derive both per-family Respects"): at a well-formed source, #543's three
clauses, the third by (K3) at the unknowns read, which #544's `WellFormed.cocycle_wellTyped`
types. -/
theorem respectsCocycle (hσ : Commutes σ Δ Γ) (hΔ : WellFormed Δ) : σ.RespectsCocycle Δ Γ := by
  intro i hi
  obtain ⟨h, k, l, hh, hk, hl, hp, rfl⟩ := mem_loop₃.mp hi
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
  exact ⟨(hσ.cocycle_at hh hk hl h₁ h₂).1, (hσ.cocycle_at hh hk hl h₁ h₂).2, fun x hx =>
    hσ.not_mem_coordinates (hΔ.cocycle_wellTyped hh hk hl h₁ h₂ x hx)⟩

/-- **A map that commutes respects the functor family** (support; ledger L.encoding). -/
theorem respectsFunctor (hσ : Commutes σ Δ Γ) (hΔ : WellFormed Δ) : σ.RespectsFunctor Δ Γ := by
  intro i hi
  obtain ⟨u, h, k, hu, hh, hk, hp, rfl⟩ := mem_loop₃.mp hi
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
  exact ⟨(hσ.functor_at hΔ hu hh hk h₁ h₂).1, (hσ.functor_at hΔ hu hh hk h₁ h₂).2, fun x hx =>
    hσ.not_mem_coordinates (hΔ.functor_wellTyped hu hh hk h₁ h₂ x hx)⟩

/-- **A map that commutes respects the naturality family** (support; ledger L.encoding). -/
theorem respectsNaturality (hσ : Commutes σ Δ Γ) (hΔ : WellFormed Δ) :
    σ.RespectsNaturality Δ Γ := by
  intro i hi
  obtain ⟨θ, h, hθ, hh, hp, rfl⟩ := mem_loop₂.mp hi
  exact ⟨(hσ.naturality_at hΔ hθ hh hp).1, (hσ.naturality_at hΔ hθ hh hp).2, fun x hx =>
    hσ.not_mem_coordinates (hΔ.naturality_wellTyped hθ hh hp x hx)⟩

/-- **A map that commutes respects the vertical family** (support; ledger L.encoding). -/
theorem respectsVertical (hσ : Commutes σ Δ Γ) (hΔ : WellFormed Δ) :
    σ.RespectsVertical Δ Γ := by
  intro i hi
  obtain ⟨θ, η, p, hθ, hη, hp, hq, rfl⟩ := mem_loop₃.mp hi
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hq
  exact ⟨(hσ.vertical_at hΔ hθ hη hp h₁ h₂).1, (hσ.vertical_at hΔ hθ hη hp h₁ h₂).2,
    fun x hx => hσ.not_mem_coordinates (hΔ.vertical_wellTyped hθ hη hp h₁ h₂ x hx)⟩

/-- **A map that commutes respects the compositor naturality family** (support; ledger
L.encoding). -/
theorem respectsCompositor (hσ : Commutes σ Δ Γ) (hΔ : WellFormed Δ) :
    σ.RespectsCompositor Δ Γ := by
  intro i hi
  obtain ⟨w, u, h, hw, hu, hh, hp, rfl⟩ := mem_loop₃.mp hi
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
  exact ⟨(hσ.compositor_at hΔ.1 hw hu hh h₁ h₂).1, (hσ.compositor_at hΔ.1 hw hu hh h₁ h₂).2,
    fun x hx => hσ.not_mem_coordinates (hΔ.compositor_wellTyped hw hu hh h₁ h₂ x hx)⟩

/-- **A map that commutes respects the associativity family** (support; ledger L.encoding). -/
theorem respectsAssociativity (hσ : Commutes σ Δ Γ) (hΔ : WellFormed Δ) :
    σ.RespectsAssociativity Δ Γ := by
  intro i hi
  obtain ⟨v, w, u, p, hv, hw, hu, hp, hq, rfl⟩ := mem_loop₄.mp hi
  obtain ⟨h₁₂, h₃⟩ := Bool.and_eq_true_iff.mp hq
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h₁₂
  exact ⟨(hσ.associativity_at hv hw hu hp h₁ h₂ h₃).1,
    (hσ.associativity_at hv hw hu hp h₁ h₂ h₃).2,
    fun x hx => hσ.not_mem_coordinates (hΔ.associativity_wellTyped hv hw hu hp h₁ h₂ h₃ x hx)⟩

/-- **A map that commutes respects the horizontal family** (support; ledger L.encoding). -/
theorem respectsHorizontal (hσ : Commutes σ Δ Γ) (hΔ : WellFormed Δ) :
    σ.RespectsHorizontal Δ Γ := by
  intro i hi
  obtain ⟨η, θ, p, hη, hθ, hp, hq, rfl⟩ := mem_loop₃.mp hi
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hq
  exact ⟨(hσ.horizontal_at hΔ hη hθ hp h₁ h₂).1, (hσ.horizontal_at hΔ hη hθ hp h₁ h₂).2,
    fun x hx => hσ.not_mem_coordinates (hΔ.horizontal_wellTyped hη hθ hp h₁ h₂ x hx)⟩

end Commutes

/-- **A strict map between validated tables satisfies `Respects`** (support; ledger L.encoding;
the review of #544, item 7, "derive Respects"): the moduli are equal, and the map respects the
seven families, at a well-formed source. -/
theorem Strict.respects {σ : TableMap} {Δ Γ : Tables} (hσ : Strict σ Δ Γ) (hΔ : WellFormed Δ) :
    σ.Respects Δ Γ :=
  ⟨hσ.1, hσ.2.respectsCocycle hΔ, hσ.2.respectsFunctor hΔ, hσ.2.respectsNaturality hΔ,
    hσ.2.respectsVertical hΔ, hσ.2.respectsCompositor hΔ, hσ.2.respectsAssociativity hΔ,
    hσ.2.respectsHorizontal hΔ⟩

/-- **The extra equation of #543's composition** (support; ledger L.encoding; the review of
#543, item 6, "derive … hzero"): at a sized first source, a coordinate is typed (#544's
`mem_coordinates_iff`), so is its image under `τ` (`Commutes.wellTyped`), and `σ` keeps it no
coordinate if it is none (`Commutes.not_mem_coordinates`). -/
theorem compositeZeros {Ε Δ Γ : Tables} {τ σ : TableMap} (hΕ : Sized Ε)
    (hτ : Commutes τ Ε Δ) (hσ : Commutes σ Δ Γ) :
    ∀ x ∈ Ε.coordinates, τ.onUnknown x ∉ Δ.coordinates →
      σ.onUnknown (τ.onUnknown x) ∉ Γ.coordinates := fun x hx hnot =>
  hσ.not_mem_coordinates (hτ.wellTyped hΕ ((mem_coordinates_iff Ε x).mp hx).1) hnot

/-- **The identity map is strict** (support; ledger L.encoding; the review of #530, item 10,
"typed reindexing identities/composition"): every clause holds as written, of any tables. -/
theorem strict_identity (T : Tables) : Strict TableMap.identity T T :=
  ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ _ hc => ⟨hc, rfl⟩,
    fun _ _ _ _ hc => ⟨hc, rfl⟩, fun _ _ _ _ hc => ⟨hc, rfl⟩, fun _ _ _ _ _ => rfl,
    fun _ _ => ⟨rfl, rfl, id⟩, fun _ _ => id, fun _ _ => ⟨rfl, rfl, id⟩,
    fun _ _ _ _ ho => ⟨ho, rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- **Maps that commute compose** (support; ledger L.encoding; H8-15c, l. 31, "strict
composition"): at a sized first source `Ε`, for `τ : Ε → Δ` and `σ : Δ → Γ`, each clause of the
composite is `τ`'s, then `σ`'s at the images. Where `σ`'s clause asks a typing test at `Δ` that
`Ε`'s clause does not state, at the horizontal composites, the images of arrows and the
components, `τ` carries it from `Ε`, at the declared 1-cells and points that `Ε`'s ranges give. -/
theorem Commutes.compose {Ε Δ Γ : Tables} {τ σ : TableMap} (hτ : Commutes τ Ε Δ)
    (hΕ : Sized Ε) (hσ : Commutes σ Δ Γ) : Commutes (σ.comp τ) Ε Γ := by
  have c₅ : ∀ k, k < Ε.arrows → ∀ h, h < Ε.arrows → Ε.composable k h = true →
      Γ.composable (σ.arrow (τ.arrow k)) (σ.arrow (τ.arrow h)) = true ∧
        σ.arrow (τ.arrow (Ε.comp k h)) = Γ.comp (σ.arrow (τ.arrow k)) (σ.arrow (τ.arrow h)) :=
    fun k hk h hh hc => ⟨hσ.composable (hτ.arrow_lt hk) (hτ.arrow_lt hh) (hτ.composable hk hh hc),
      (congrArg σ.arrow (hτ.comp hk hh hc)).trans
        (hσ.comp (hτ.arrow_lt hk) (hτ.arrow_lt hh) (hτ.composable hk hh hc))⟩
  have c₆ : ∀ w, w < Ε.cells1 → ∀ u, u < Ε.cells1 → Ε.composable1 w u = true →
      Γ.composable1 (σ.one (τ.one w)) (σ.one (τ.one u)) = true ∧
        σ.one (τ.one (Ε.comp1 w u)) = Γ.comp1 (σ.one (τ.one w)) (σ.one (τ.one u)) :=
    fun w hw u hu hc => ⟨hσ.composable1 (hτ.one_lt hw) (hτ.one_lt hu) (hτ.composable1 hw hu hc),
      (congrArg σ.one (hτ.comp1 hw hu hc)).trans
        (hσ.comp1 (hτ.one_lt hw) (hτ.one_lt hu) (hτ.composable1 hw hu hc))⟩
  have c₇ : ∀ η, η < Ε.cells2 → ∀ θ, θ < Ε.cells2 → Ε.composable2 η θ = true →
      Γ.composable2 (σ.two (τ.two η)) (σ.two (τ.two θ)) = true ∧
        σ.two (τ.two (Ε.vcomp η θ)) = Γ.vcomp (σ.two (τ.two η)) (σ.two (τ.two θ)) :=
    fun η hη θ hθ hc => ⟨hσ.composable2 (hτ.two_lt hη) (hτ.two_lt hθ) (hτ.composable2 hη hθ hc),
      (congrArg σ.two (hτ.vcomp hη hθ hc)).trans
        (hσ.vcomp (hτ.two_lt hη) (hτ.two_lt hθ) (hτ.composable2 hη hθ hc))⟩
  have c₈ : ∀ η, η < Ε.cells2 → ∀ θ, θ < Ε.cells2 →
      Ε.composable1 (Ε.src2 η) (Ε.src2 θ) = true →
        σ.two (τ.two (Ε.hcomp η θ)) = Γ.hcomp (σ.two (τ.two η)) (σ.two (τ.two θ)) := by
    intro η hη θ hθ hc
    have hc' : Δ.composable1 (Δ.src2 (τ.two η)) (Δ.src2 (τ.two θ)) = true := by
      have h' := hτ.composable1 (src2_lt_of_sized hΕ hη) (src2_lt_of_sized hΕ hθ) hc
      rw [hτ.src2 hη, hτ.src2 hθ] at h'
      exact h'
    rw [hτ.hcomp hη hθ hc]
    exact hσ.hcomp (hτ.two_lt hη) (hτ.two_lt hθ) hc'
  have c₉ : ∀ h, h < Ε.arrows →
      σ.point (τ.point (Ε.src h)) = Γ.src (σ.arrow (τ.arrow h)) ∧
        σ.point (τ.point (Ε.tgt h)) = Γ.tgt (σ.arrow (τ.arrow h)) ∧
        (Ε.isIdent h = true → Γ.isIdent (σ.arrow (τ.arrow h)) = true) := fun h hh =>
    ⟨(congrArg σ.point (hτ.src hh)).trans (hσ.src (hτ.arrow_lt hh)),
      (congrArg σ.point (hτ.tgt hh)).trans (hσ.tgt (hτ.arrow_lt hh)),
      fun hi => hσ.isIdent (hτ.arrow_lt hh) (hτ.isIdent hh hi)⟩
  have c₁₁ : ∀ θ, θ < Ε.cells2 →
      σ.one (τ.one (Ε.src2 θ)) = Γ.src2 (σ.two (τ.two θ)) ∧
        σ.one (τ.one (Ε.tgt2 θ)) = Γ.tgt2 (σ.two (τ.two θ)) ∧
        (Ε.isIdent2 θ = true → Γ.isIdent2 (σ.two (τ.two θ)) = true) := fun θ hθ =>
    ⟨(congrArg σ.one (hτ.src2 hθ)).trans (hσ.src2 (hτ.two_lt hθ)),
      (congrArg σ.one (hτ.tgt2 hθ)).trans (hσ.tgt2 (hτ.two_lt hθ)),
      fun hi => hσ.isIdent2 (hτ.two_lt hθ) (hτ.isIdent2 hθ hi)⟩
  have c₁₂ : ∀ u, u < Ε.cells1 → ∀ p, p < Ε.points → Ε.pointOver u p = true →
      Γ.pointOver (σ.one (τ.one u)) (σ.point (τ.point p)) = true ∧
        σ.point (τ.point (Ε.actObj u p)) = Γ.actObj (σ.one (τ.one u)) (σ.point (τ.point p)) :=
    fun u hu p hp ho =>
      ⟨hσ.pointOver (hτ.one_lt hu) (hτ.point_lt hp) (hτ.pointOver hu hp ho),
        (congrArg σ.point (hτ.actObj hu hp ho)).trans
          (hσ.actObj (hτ.one_lt hu) (hτ.point_lt hp) (hτ.pointOver hu hp ho))⟩
  have c₁₃ : ∀ u, u < Ε.cells1 → ∀ h, h < Ε.arrows → Ε.arrowOver u h = true →
      σ.arrow (τ.arrow (Ε.actArr u h)) = Γ.actArr (σ.one (τ.one u)) (σ.arrow (τ.arrow h)) := by
    intro u hu h hh ho
    rw [hτ.actArr hu hh ho]
    exact hσ.actArr (hτ.one_lt hu) (hτ.arrow_lt hh) (hτ.arrowOver hΕ hu hh ho)
  have c₁₄ : ∀ θ, θ < Ε.cells2 → ∀ p, p < Ε.points → Ε.pointOver (Ε.src2 θ) p = true →
      σ.arrow (τ.arrow (Ε.actCell θ p)) = Γ.actCell (σ.two (τ.two θ)) (σ.point (τ.point p)) := by
    intro θ hθ p hp ho
    rw [hτ.actCell hθ hp ho]
    exact hσ.actCell (hτ.two_lt hθ) (hτ.point_lt hp) (hτ.pointOver_src2 hΕ hθ hp ho)
  exact ⟨fun u hu => hσ.one_lt (hτ.one_lt hu), fun θ hθ => hσ.two_lt (hτ.two_lt hθ),
    fun p hp => hσ.point_lt (hτ.point_lt hp), fun h hh => hσ.arrow_lt (hτ.arrow_lt hh), c₅, c₆,
    c₇, c₈, c₉, fun u hu hi => hσ.isIdent1 (hτ.one_lt hu) (hτ.isIdent1 hu hi), c₁₁, c₁₂, c₁₃,
    c₁₄⟩

/-! ## 8. The restriction of codes (R3) -/

/-- **The reindexing reads coordinates in range** (support; ledger L.encoding; the review of
#543, item 5, "coordinatewise equality of in-range codes"): two assignments that agree at every
coordinate of `Γ` read through the reindexing to records that agree at every coordinate of `Δ`.
Along any map. A thin wrapper, at its exact type, of
`CentralRestriction.TableMap.readThrough_congr`, now in `CaseTyped.CentralRestrictionProofs`. -/
theorem readThrough_congr (σ : TableMap) {Δ Γ : Tables} {a a' : Nat → Nat}
    (h : ∀ i, i < Γ.coordinates.length → a i = a' i) {j : Nat}
    (hj : j < Δ.coordinates.length) :
    readThrough (σ.reindex Δ Γ) a j = readThrough (σ.reindex Δ Γ) a' j :=
  CentralRestriction.TableMap.readThrough_congr σ h hj

/-- **Records with one value restrict to records with one value** (support; ledger L.encoding;
the review of #543, item 5): two records of `Γ` with one value restrict to records with one value
of `Δ`'s shape. Along any map. A thin wrapper, at its exact type, of
`CentralRestriction.TableMap.value_restrict_congr`, now in `CaseTyped.CentralRestrictionProofs`. -/
theorem value_restrict_congr (σ : TableMap) {Δ Γ : Tables} {a a' : Nat → Nat}
    (ha : Γ.IsRecord a) (ha' : Γ.IsRecord a') (hv : Γ.shape.value a = Γ.shape.value a') :
    Δ.shape.value (readThrough (σ.reindex Δ Γ) a) =
      Δ.shape.value (readThrough (σ.reindex Δ Γ) a') :=
  CentralRestriction.TableMap.value_restrict_congr σ ha ha' hv

end CentralStrictMaps

/-- **(B1) A strict map between validated tables satisfies `Respects`, proved** (generated;
ledger G1.rel, given L.encoding; the review of #543, item 6; the review of #544, item 7):
`centralStrictMaps_respects`, by `CentralStrictMaps.Commutes.respectsCocycle` and its six
companions, and `CentralStrictMaps.Strict.respects`. It uses the source's well-formedness, and
not the target's. No axiom of choice. -/
theorem centralStrictMaps_respects_holds : centralStrictMaps_respects := fun _ _ _ hΔ =>
  ⟨fun hσ => ⟨hσ.respectsCocycle hΔ, hσ.respectsFunctor hΔ, hσ.respectsNaturality hΔ,
      hσ.respectsVertical hΔ, hσ.respectsCompositor hΔ, hσ.respectsAssociativity hΔ,
      hσ.respectsHorizontal hΔ⟩,
    fun hσ => hσ.respects hΔ⟩

/-- **(B2) The extra equation of #543's composition, proved** (generated; ledger G1.rel, given
L.encoding; the review of #543, item 6; the review of #544, item 7):
`centralStrictMaps_compositeZeros`, by `CentralStrictMaps.compositeZeros`. It uses the first
source's ranges. No axiom of choice. -/
theorem centralStrictMaps_compositeZeros_holds : centralStrictMaps_compositeZeros :=
  fun _ _ _ _ _ hΕ hτ hσ => CentralStrictMaps.compositeZeros hΕ hτ hσ

/-- **(B3) Strict maps compose, and the identity is strict, proved** (generated; ledger G1.rel,
given L.encoding; H8-15c, l. 31; the review of #543, item 6): `centralStrictMaps_comp`. The
identity is strict (`CentralStrictMaps.strict_identity`); maps that commute compose
(`CentralStrictMaps.Commutes.compose`); and #543's `centralRestriction_identity_comp_holds`
gives the reindexing of the composite, with (B2) as its premise. No axiom of choice. -/
theorem centralStrictMaps_comp_holds : centralStrictMaps_comp :=
  ⟨CentralStrictMaps.strict_identity, fun Ε Δ Γ τ σ hΕ =>
    ⟨fun hτ hσ =>
      have h := (centralRestriction_identity_comp_holds.2 Ε Δ Γ τ σ).2
        (CentralStrictMaps.compositeZeros hΕ hτ hσ)
      ⟨hτ.compose hΕ hσ, h.1, h.2⟩,
    fun hτ hσ => ⟨hτ.1.trans hσ.1, hτ.2.compose hΕ hσ.2⟩⟩⟩

/-- **(R1) Strict restriction keeps the laws, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; H8-15c, l. 31): `centralStrictMaps_laws`. #543's `centralRestriction_laws_holds` at
equal moduli, with `Respects` from (B1) (`CentralStrictMaps.Strict.respects`) in place of the
supplied equations, family by family; and #543's `TableMap.Respects.restrict` for the records.
No strict law of #544, and no axiom of choice. -/
theorem centralStrictMaps_laws_holds : centralStrictMaps_laws := by
  intro Δ Γ σ a hΔ hσ
  have hR := hσ.respects hΔ
  have h := (centralRestriction_laws_holds Δ Γ σ a).2 hσ.1
  exact ⟨h.1 hR.2.1, h.2.1 hR.2.2.1, h.2.2.1 hR.2.2.2.1, h.2.2.2.1 hR.2.2.2.2.1,
    h.2.2.2.2.1 hR.2.2.2.2.2.1, h.2.2.2.2.2.1 hR.2.2.2.2.2.2.1, h.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2,
    h.2.2.2.2.2.2.2.1 hR, fun hpos ha hl => hR.restrict hpos ha hl⟩

/-- **(R2) Strict restriction on admitted values and on members, proved** (generated; ledger
G1.rel, given S0.* and L.encoding; the review of #544, item 7): `centralStrictMaps_admitted`.
#543's `centralRestriction_admitted_holds`, with `Respects` from (B1). It uses
`Classical.choice` in its clauses on members, as #543's theorem does, through #530's
classification. No strict law of #544, and no `HMGU`. -/
theorem centralStrictMaps_admitted_holds : centralStrictMaps_admitted :=
  fun Δ Γ σ hΔ hσ hpos => centralRestriction_admitted_holds Δ Γ σ (hσ.respects hΔ) hpos

/-- **(R3) Restriction on classes, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; the review of #543, item 5): `centralStrictMaps_classes`. Coordinatewise and on codes
in range, along any map, by `CentralStrictMaps.readThrough_congr` and
`CentralStrictMaps.value_restrict_congr`, with no axiom of choice. On classes, two closed points
`≃_c` to one constellation are `≃_c` to each other, so their values are equal (#530's
`constraintCompiler_classification_holds` at `Γ`'s generated system), and the codes' clause
applies. On members, (R2) gives a representative whose restriction's closed point is a member,
and the classes' clause gives the restriction of every other. These two clauses use
`Classical.choice`, through #530's classification. -/
theorem centralStrictMaps_classes_holds : centralStrictMaps_classes := by
  intro Δ Γ σ
  have h₃ : ∀ (o : StableSite) (Φ : RawConstellation signature) (a a' : Nat → Nat),
      Γ.IsRecord a → Γ.Laws a → Γ.IsRecord a' → Γ.Laws a' →
      EquivC (Location.single o Γ.shape.sort) Φ (point o (Γ.shape.value a)) →
      EquivC (Location.single o Γ.shape.sort) Φ (point o (Γ.shape.value a')) →
        Δ.shape.value (readThrough (σ.reindex Δ Γ) a) =
          Δ.shape.value (readThrough (σ.reindex Δ Γ) a') := by
    intro o Φ a a' ha hl ha' hl' he he'
    have hcl := constraintCompiler_classification_holds Γ.shape Γ.constraints Γ.wellScoped o
    have hv : Γ.shape.value a = Γ.shape.value a' :=
      (hcl.2.2.1 _ _ ((Γ.satisfies_value_iff a).mpr ⟨ha, hl⟩)
        ((Γ.satisfies_value_iff a').mpr ⟨ha', hl'⟩)).mp (he.symm.trans he')
    exact CentralStrictMaps.value_restrict_congr σ ha ha' hv
  refine ⟨fun a a' h j hj => CentralStrictMaps.readThrough_congr σ h hj,
    fun a a' ha ha' hv => CentralStrictMaps.value_restrict_congr σ ha ha' hv, h₃,
    fun hΔ hσ hpos o o' Φ hΦ => ?_⟩
  obtain ⟨a₀, ha₀, hl₀, he₀, hmem⟩ :=
    ((centralStrictMaps_admitted_holds Δ Γ σ hΔ hσ hpos).2.2.2.2 o o').2 Φ hΦ
  exact ⟨_, hmem, ⟨a₀, ha₀, hl₀, he₀⟩, fun a ha hl he => h₃ o Φ a a₀ ha hl ha₀ hl₀ he he₀⟩

end TranscendentalSyntax.MLL.CaseTyped
