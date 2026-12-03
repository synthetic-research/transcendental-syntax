import Experiments.CaseTyped.CentralLaws

/-!
# R_c⁺: the central laws' tables, validated, and a regression at different 1-cells, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the statement-first specification of the step
that the review of #540 sets next (review 6170157907, item 8 (a), with its item 3): a regression
of H8-15b's central laws at tables with 2-cells between different 1-cells and an action that is
not trivial, and a validated interface for the supplied tables. It is specified as
`CaseTyped.CentralLaws` was: every target and every fixture is a `def … : Prop`, stated here
before any proof, and since **proved**, each by its `_holds` theorem: the targets in
`CaseTyped.CentralTableProofs`, and the fixtures in `CaseTyped.CentralTableCalibration`. None was
found false. Nothing is proved in this module, and no existing module or statement changes: the
theorems of `CaseTyped.CentralLaws` about any tables stay as they are, and usable. The interface
adds a guarantee and replaces nothing.

**Four things are kept apart.**
- *What is supplied*: the tables, the cyclic coefficients `Z/m`, the record's coordinates, the
  normalisation, the seven generators, and #530's encoding and compiler. They are #540's and
  #530's, unchanged. This module adds data only: the tables `CentralTables.indiscrete` and
  `CentralTables.defective`, and the hand forms of two law families.
- *What the new interface checks*: the tables' well-formedness (`CentralTables.validate`,
  `CentralTables.WellFormed`) and, apart from it, their strict laws
  (`CentralTables.validateStrict`, `CentralTables.StrictLaws`). Both are about the supplied lists
  alone: no record, no scope and no law of the record enters. They are apart from #535's
  validation of the record's scopes (`RecordShape.validate`) and from the seven laws.
- *What #540 derived*: that each generated constraint means its equation, and the generated
  system the seven laws. That is stated of any tables, and stays so. `centralTables_noSilentZero`
  adds what well-formedness gives it: at well-formed tables, no law reads an ill-typed unknown.
- *What the pole gives*: the classification of the members of the guarded behaviour, which is
  #520's, through #530 and #535. Nothing about `P_sh` is stated again; the one fixture that reads
  it, `CentralTables.fixtureIndiscreteAdmitted`, is an instance of #540's.

**What it defines.** All in the namespace `CentralTables`.
- *The validation of the tables* (the review of #540, item 3): `objects`, the number of objects,
  read on the list of the identity 1-cells; `Sized` and its test `sized`, every list has its
  declared length and every entry is in its range; `Incident` and its test `incident`, the
  sources, targets, identities, composites, images and components are where they should be;
  `WellFormed`, both, and its test `validate`, a `Bool`.
- *The strict laws*, a second predicate, apart: `CellsStrict`, `VerticalStrict`,
  `HorizontalStrict`, `FibresStrict`, `ActionStrict` and `ComponentsStrict`, each with its test,
  and `StrictLaws`, all six, with its test `validateStrict`. They are what H8-15b's sentence asks
  of the tables, "finite strict 2-groupoid Γ, strict A=Eρ:Γ→FinGpd". *No theorem of this track
  uses any of them*: they are stated so that whoever supplies tables can certify them, and they
  are checked at the fixtures.
- *The kinds of unknown*: `WellTyped`, an unknown whose indices are cells of the tables that pass
  its family's typing tests; `Normalised`, an unknown with an identity among its indices, which
  H8-15b's normalisation makes zero. A coordinate is a well-typed unknown that is not normalised.
- *What an instance reads*: `Reading`, an expression in the unknowns with sums and differences;
  its form (`Reading.form`) and its unknowns (`Reading.unknowns`); the reading of each of the
  seven generators at an index (`cocycleReading`, …, `horizontalReading`), whose form is the
  generated form by definition; and `readings`, the readings of all the instances, in the order
  of `Tables.forms`.
- *The fixtures' data*: the tables `indiscrete m`, the review's example at the modulus `m`; the
  hand forms `indiscreteNaturality` and `indiscreteHorizontal`; the solved form
  `indiscreteFree` and `indiscreteSolution`; and the tables `defective`.

**What it states.** Each is a `Prop`; none is proved here. All three are proved, each by its
`_holds` theorem, in `CaseTyped.CentralTableProofs`.
- (V1) `centralTables_validate_iff`: the validation decides well-formedness; and
  `centralTables_validateStrict_iff`: the strict test decides the strict laws.
- (V2) `centralTables_noSilentZero`: the generated forms are the forms of the readings; an
  unknown is a coordinate iff it is well-typed and not normalised; and *at well-formed tables*
  every unknown that an instance reads at a well-typed index is well-typed, so that it reads as
  the literal zero iff the normalisation makes it zero. It assumes well-formedness, and no strict
  law.

**The fixtures,** each a `Prop`, proved in `CaseTyped.CentralTableCalibration`, which also
states and proves fixtures of its own: the regressions for the affine device that the review's
item 2 asks for, a count of the defective tables' reads, and the example's solved form at every
modulus.
- (F1) `CentralTables.fixtureIndiscreteTables`: the tables are what the example says.
- (F2) `CentralTables.fixtureIndiscreteCounts`: the coordinates and the counts.
- (F3) `CentralTables.fixtureIndiscreteNaturality` and
  `CentralTables.fixtureIndiscreteHorizontal`: the naturality and the horizontal instances at
  2-cells between different 1-cells read the unknowns that H8-15b's equations name there, and
  have the forms that those equations give when written out by hand.
- (F4) `CentralTables.fixtureIndiscreteSolved` and `CentralTables.fixtureIndiscreteAdmitted`: the
  solved form, and the admitted values.
- (V3) `CentralTables.fixturesValid`: `CentralLaws.fixtureOne`, `CentralLaws.fixtureTwo` and
  `indiscrete m` are well-formed and satisfy the strict laws. #540's tables at two objects are
  defined in its calibration, which this module cannot import; their clause is stated and proved
  in `CaseTyped.CentralTableCalibration`.
- (V4) `CentralTables.fixtureDefective`: tables with one malformed entry of the action on arrows,
  which the validation rejects and #535's validation of the scopes accepts, and at which a law
  reads an ill-typed unknown as the literal zero.

**The numbers, and their standing.** [hand] is a hand analysis; a number is [Lean] once its
fixture's `_holds` theorem is proved, and every number below now is. The blind reproduction
(`reproduce.out`) covers a `Γ` with one object whose 2-cells are automorphisms, so *it has no
reference for this fixture*, and no number here is [computed].
- The example is the review's, as the brief spells it out; its 10 coordinates were the brief's,
  [hand], and are [Lean].
- The hand forms of (F3), and the lists of unknowns beside them, were written by hand from
  H8-15b's two equations and the example's description, [hand]. They were then compared with the
  generators by evaluating this module's definitions before the module was committed: every row
  agreed, and none was changed.
- The counts of (F2), 16, 16, 16, 16, 16, 16 and 32 instances, in all 128, of which 2, 2, 4, 4, 2,
  2 and 16 have a form that is not zero; largest scope 4; 32 distinct forms that are not zero; a
  compiled family of 1042 cylinders. The instances by family and those that are not zero were
  first counted by
  hand, [hand], and all were found by evaluating this module's definitions before they were
  stated. They are new numbers, and are [Lean].
- The solved form of (F4), three free coordinates and 27 admitted values at `m = 3`: found by
  hand, [hand], and checked by evaluating these definitions on the `3^10` assignments before it
  was stated. Both are [Lean].

**Source contract.**
- The review of #540 (review 6170157907), item 8, l. 19: "(a) Add a regression with actual
  2-cells between distinct 1-cells and nontrivial action: e.g. one object, C2 1-cells with a
  unique 2-cell between any parallel pair (indiscrete hom groupoid), acting on the two-point pair
  groupoid by identity/swap with the unique natural transformations; verify naturality and
  horizontal forms using genuinely different source/target 1-cells, especially b_w and
  t(w',u',a). Existing two-object fixture does not exercise these branches. Add a validated table
  boundary as above, keeping the all-tables compiler theorem usable."
- The same review, item 3, l. 9: "This is checked construction of record scopes, not checked
  interpretation of table entries. The total entry/getD 0 and read-of-absent-slot=0 convention is
  safe for the stated theorem over supplied arithmetic tables, but can silently erase a malformed
  composition/action lookup. Before selector compilation is advertised as valid coherence of
  user-supplied mathematical structures, require a separate valid-table interface: declared
  sizes/ranges, valid sources/targets, parallel 2-cell endpoints, in-fibre arrows and identities,
  typed composition/action/component incidence, then strict category/groupoid/functor laws as
  the intended interpretation demands. Keep these structural predicates separate from
  record-scope validation and from the seven lifted laws. Do not equate absent/ill-typed unknowns
  with legitimately normalized zeros in that validated interface."
- The same review, item 1, l. 5: "The theorem covers tables with the relevant indices, not a
  certified strict 2-groupoid or strict action."
- H8-15 (#58 record 7342327667), §b. The setting, l. 17: "Fix finite strict 2-groupoid Γ, strict
  A=Eρ:Γ→FinGpd, finite abelian M; all incidence/composition/transport tables supplied. … θ:u⇒u',
  α=Aθ; η:w⇒w', β=Aη. … Normalization constraints c(id,h)=c(k,id)=0, b_id=0,b_u(id)=0,z_id=0,
  t(id,u)=t(w,id)=0." The naturality law, l. 20:
  "b_u'(h)−b_u(h)=zθ(b)−zθ(a)+c_y(α_b,Au h)−c_y(Au' h,α_a), h:a→b". The horizontal law, l. 24:
  "For horizontal η,θ let H=zη(Au' a)+zθ(a)+b_w(α_a)+c_z(β_(Au' a),Aw α_a). Then
  H−t(w',u',a)=z_(η*θ)(a)−t(w,u,a)." They are hand statements, and are taken as written. The
  correction (7343109274) stands: H8-15a–c are hand arguments, and none of H8-15d's numbers is
  used.
- `CaseTyped.CentralLaws` (#540): `CentralLaws.Tables` with its readers and typing tests,
  `CentralLaws.Unknown`, `Tables.coordinates`, `Tables.read`, the seven generators and their
  index lists, `Tables.forms`, `Tables.constraints`, `Tables.Laws`, the counts, and the fixtures
  `CentralLaws.fixtureOne` and `CentralLaws.fixtureTwo`. Its sentence on what is not validated,
  ll. 172–174: "The record's scopes are checked; the tables' entries are not, and an absent or
  ill-typed read is the literal zero, as a normalised unknown is. A validated table interface,
  which would keep the two apart, is a later step."
- `CaseTyped.ConstraintCompilerChecked` (#535): `RecordShape.validate` and
  `RecordShape.compileChecked`, the validation of the record's scopes, which is another thing.

**What is not claimed.**
- Any proof in this module.
- That well-formed tables are a strict 2-groupoid with a strict action. Well-formedness is about
  lengths, ranges and incidence. The validated interface makes the compiler's theorems relative
  to well-formed tables; the tables are still "not a certified strict 2-groupoid or strict
  action" unless `StrictLaws` is also assumed, and no theorem here assumes it. What each
  statement assumes: #540's theorems, nothing; (V2), `WellFormed`; (V3) and (V4) are about given
  tables.
- That the seven laws are the right ones, or any comparison with pseudofunctors, with the
  reproduction's total system or with H8-13. (F3) compares the generators with H8-15b's two
  equations as the note writes them, on one example; it is a regression of #540's reading of
  the note, not a proof of the note.
- Anything of H8-15c: no selector, no variable endpoint, no restriction along a map of bases, and
  no map of tables.
- An arbitrary finite abelian `M`: the coefficients are the cyclic `Z/m`, as in #540. `Z/m` is
  treated as no field, and no rank or nullity argument is used: the admitted values of (F4) are
  counted through a solved form whose every pivot is `1` or `−1`. The reading as records over the
  group `Z/m` is for `m > 0`.
- That `WellFormed` with `StrictLaws` is the usual definition of a finite strict 2-groupoid with
  a strict 2-functor to finite groupoids. The list is this module's reading of H8-15b's sentence,
  [hand], and no formal definition is compared with.
- Minimality of anything: of the validation's clauses, of the strict laws as a presentation, of
  the compiled family, or of the solved form. A normal form is no least defining equation.
- Anything about dependent or higher types, identity types or univalence. The carriers, the laws
  and the encoding are supplied; interaction supplies admission and the classification.

**Choices made here,** where the sources leave something open.
- *The objects are counted on the identities*: `Tables` has no number of objects, its objects
  being "compared and never listed"; `objects` is the length of `identities1`, one identity
  1-cell for each object. So that list's length is right by definition.
- *Every entry is in its range*, at ill-typed positions too: a composite of two cells that are
  not composable must still be a cell. A filler `0` is in range whenever the table has an entry.
  What an entry at an ill-typed position is, beyond that, is not asked. This is a policy of the
  encoding by total tables, and no law of a groupoid.
- *The typing tests are #540's*, unchanged: two cells are composable when the source of one is
  the target of the other, a point is over the source of a 1-cell, an arrow is over it when its
  source point is. Well-formedness adds that an arrow's two ends lie over one object.
- *A validation and a proposition, twice*: each test is a `Bool`, a computation on the lists, and
  each proposition is written with bounded quantifiers as the mathematics has it; that the one
  decides the other is a target, as #535 has it for scopes.
- *The strict laws are stated on the tables as they are*: inverses are not among the tables, so
  they are asked to exist; horizontal composition is asked associativity, units, identities and
  interchange. The list is one presentation of H8-15b's sentence, and is not claimed minimal.
- *"Normalised" is read on the indices alone*, as H8-15b's six equations are; "a normalised
  unknown" in the prose is a well-typed one. The three kinds are: a coordinate; a well-typed
  normalised unknown, a legitimate zero; and an ill-typed unknown, which no law reads at
  well-formed tables. The device gives the last two the same form, the zero form; this module
  does not equate them.
- *What an instance reads is an expression*, `Reading`, whose form is the generated form by
  definition. So "the unknowns that an instance reads" is a list, with repetitions, in the order
  of the note's equation, and not something recovered from the form, which forgets it.
- *The fixture's modulus is `3`*, where `2` and `3` differ: at `m = 2` a sign cannot be seen, and
  the coefficient `2` of `z_(s⇒e)` in the horizontal instance at `(s⇒e, s⇒e)` leaves the scope;
  `3` is the least modulus at which the signs and that coefficient are both visible. It is also
  the modulus of #540's fixtures. The tables are given at every modulus, `indiscrete m`.
- *A 2-cell `u ⇒ u′` is the number `2u + u′`*, and an arrow `x → y` the number `2x + y`, as in
  `CentralLaws.fixtureOne`. The composite tables hold the same formula at the pairs that are
  not composable, where no law reads them.

**Choice.** No declaration of this module uses `Classical.choice`: the definitions are
computations on lists and numbers, and the statements are `Prop`s.

**Ledger** (plan §4). Scope: base. Supplied here: the validation's and the strict laws' tests
and propositions, the kinds of unknown, the readings (L.encoding). Generated here, each stated
here and proved in `CaseTyped.CentralTableProofs` (lean proved), none a target row, since in the
base scope target rows stand only in `CaseTyped.Targets`: the three statements (G1.rel, given
L.encoding). Calibration: the tables `indiscrete` and `defective`, the hand forms and the solved
form (L.encoding; lean target, as #540's fixture data), and the eight fixtures (G1.rel, given
S0.* and L.encoding, the fixtures' validity given L.encoding alone; lean proved), proved in
`CaseTyped.CentralTableCalibration`.

**Imports.** `CaseTyped.CentralLaws`, for the tables, the unknowns, the generators and #540's two
fixtures; through it `CaseTyped.ConstraintCompilerChecked`, for `RecordShape.validate` and
`RecordShape.compileChecked`, and `CaseTyped.NegativeGuards`, for `GuardAdmitted` and
`guardedBehaviour`. No proof module and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralTables

open CentralLaws

/-! ## The validation of the tables (the review of #540, item 3) -/

/-- **The number of objects of `Γ`** (supplied; ledger L.encoding; the review of #540, item 3,
"declared sizes/ranges"): the length of the list of the identity 1-cells, one for each object.
`CentralLaws.Tables` has no number of objects, its objects being "compared and never listed";
this is where one is declared. -/
def objects (T : Tables) : Nat := T.identities1.length

/-- **Every number below `n` passes a test** (supplied; ledger L.encoding): the bounded
quantifier of the validations, a computation. -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

/-- **Some number below `n` passes a test** (supplied; ledger L.encoding): the bounded
existential of the strict laws' test, for the inverses. -/
def anyBelow (n : Nat) (p : Nat → Bool) : Bool := (List.range n).any p

/-- **A list of `n` numbers below `r`** (supplied; ledger L.encoding; the review of #540, item 3,
"declared sizes/ranges"): the list has its declared length, and every entry is in its range. -/
def IsRow (n r : Nat) (l : List Nat) : Prop := l.length = n ∧ ∀ x ∈ l, x < r

/-- **The test of `IsRow`** (supplied; ledger L.encoding). -/
def isRow (n r : Nat) (l : List Nat) : Bool := l.length == n && l.all fun x => decide (x < r)

/-- **A table of `n` rows of `k` numbers below `r`** (supplied; ledger L.encoding; the review of
#540, item 3, "declared sizes/ranges"). -/
def IsTable (n k r : Nat) (t : List (List Nat)) : Prop := t.length = n ∧ ∀ l ∈ t, IsRow k r l

/-- **The test of `IsTable`** (supplied; ledger L.encoding). -/
def isTable (n k r : Nat) (t : List (List Nat)) : Bool := t.length == n && t.all (isRow k r)

/-- **The tables have their declared lengths, and their entries are in range** (supplied; ledger
L.encoding; the review of #540, item 3: "declared sizes/ranges, valid sources/targets"): in the
order of the fields of `CentralLaws.Tables`,
- a source and a target object for each 1-cell, an identity 1-cell for each object, and a 1-cell
  for each pair of 1-cells;
- a source and a target 1-cell for each 2-cell, an identity 2-cell for each 1-cell, and a 2-cell
  for each pair of 2-cells, vertically and horizontally;
- an object for each point, a source and a target point for each arrow, an identity arrow for
  each point, and an arrow for each pair of arrows;
- a point for each 1-cell and point, an arrow for each 1-cell and arrow, and an arrow for each
  2-cell and point.

Every entry is asked its range, at ill-typed positions too. The length of `identities1` is right
by the definition of `objects`. -/
def Sized (T : Tables) : Prop :=
  IsRow T.cells1 (objects T) T.sources1 ∧ IsRow T.cells1 (objects T) T.targets1 ∧
  IsRow (objects T) T.cells1 T.identities1 ∧ IsTable T.cells1 T.cells1 T.cells1 T.composites1 ∧
  IsRow T.cells2 T.cells1 T.sources2 ∧ IsRow T.cells2 T.cells1 T.targets2 ∧
  IsRow T.cells1 T.cells2 T.identities2 ∧ IsTable T.cells2 T.cells2 T.cells2 T.verticals ∧
  IsTable T.cells2 T.cells2 T.cells2 T.horizontals ∧
  IsRow T.points (objects T) T.bases ∧ IsRow T.arrows T.points T.sources ∧
  IsRow T.arrows T.points T.targets ∧ IsRow T.points T.arrows T.identities ∧
  IsTable T.arrows T.arrows T.arrows T.composites ∧
  IsTable T.cells1 T.points T.points T.pointImages ∧
  IsTable T.cells1 T.arrows T.arrows T.arrowImages ∧
  IsTable T.cells2 T.points T.arrows T.components

/-- **The test of `Sized`** (supplied; ledger L.encoding). -/
def sized (T : Tables) : Bool :=
  isRow T.cells1 (objects T) T.sources1 && isRow T.cells1 (objects T) T.targets1 &&
  isRow (objects T) T.cells1 T.identities1 && isTable T.cells1 T.cells1 T.cells1 T.composites1 &&
  isRow T.cells2 T.cells1 T.sources2 && isRow T.cells2 T.cells1 T.targets2 &&
  isRow T.cells1 T.cells2 T.identities2 && isTable T.cells2 T.cells2 T.cells2 T.verticals &&
  isTable T.cells2 T.cells2 T.cells2 T.horizontals &&
  isRow T.points (objects T) T.bases && isRow T.arrows T.points T.sources &&
  isRow T.arrows T.points T.targets && isRow T.points T.arrows T.identities &&
  isTable T.arrows T.arrows T.arrows T.composites &&
  isTable T.cells1 T.points T.points T.pointImages &&
  isTable T.cells1 T.arrows T.arrows T.arrowImages &&
  isTable T.cells2 T.points T.arrows T.components

/-- **The tables' entries are where they should be** (supplied; ledger L.encoding; the review of
#540, item 3: "valid sources/targets, parallel 2-cell endpoints, in-fibre arrows and identities,
typed composition/action/component incidence"): twelve clauses, in this order.
1. The identity 1-cell of an object goes from it to it.
2. The composite of two composable 1-cells goes from the source of the first to the target of the
   second: `wu` from the source of `u` to the target of `w`.
3. The source and the target of a 2-cell are parallel 1-cells.
4. The identity 2-cell of a 1-cell goes from it to it.
5. The vertical composite of `θ : u ⇒ u′` and `η : u′ ⇒ u″` goes from `u` to `u″`.
6. The horizontal composite of `η : w ⇒ w′` and `θ : u ⇒ u′`, `w` after `u` composable, goes from
   `wu` to `w′u′`.
7. The two ends of an arrow lie over one object: each arrow is in one fibre.
8. The identity arrow of a point goes from it to it; so it is in the point's fibre.
9. The composite of two composable arrows goes from the source of the first to the target of the
   second.
10. A 1-cell sends a point over its source to a point over its target.
11. A 1-cell sends an arrow over its source to an arrow between the images of its ends.
12. The component of `θ : u ⇒ u′` at a point `a` over the source of `u` goes from `A_u a` to
    `A_u′ a`.

Each is asked at the cells that the tables declare and that pass #540's typing tests; nothing is
asked of an entry at an ill-typed position, beyond its range (`Sized`). -/
def Incident (T : Tables) : Prop :=
  (∀ x, x < objects T → T.src1 (T.ident1 x) = x ∧ T.tgt1 (T.ident1 x) = x) ∧
  (∀ w, w < T.cells1 → ∀ u, u < T.cells1 → T.composable1 w u = true →
    T.src1 (T.comp1 w u) = T.src1 u ∧ T.tgt1 (T.comp1 w u) = T.tgt1 w) ∧
  (∀ θ, θ < T.cells2 →
    T.src1 (T.src2 θ) = T.src1 (T.tgt2 θ) ∧ T.tgt1 (T.src2 θ) = T.tgt1 (T.tgt2 θ)) ∧
  (∀ u, u < T.cells1 → T.src2 (T.ident2 u) = u ∧ T.tgt2 (T.ident2 u) = u) ∧
  (∀ η, η < T.cells2 → ∀ θ, θ < T.cells2 → T.composable2 η θ = true →
    T.src2 (T.vcomp η θ) = T.src2 θ ∧ T.tgt2 (T.vcomp η θ) = T.tgt2 η) ∧
  (∀ η, η < T.cells2 → ∀ θ, θ < T.cells2 → T.composable1 (T.src2 η) (T.src2 θ) = true →
    T.src2 (T.hcomp η θ) = T.comp1 (T.src2 η) (T.src2 θ) ∧
      T.tgt2 (T.hcomp η θ) = T.comp1 (T.tgt2 η) (T.tgt2 θ)) ∧
  (∀ h, h < T.arrows → T.over (T.src h) = T.over (T.tgt h)) ∧
  (∀ a, a < T.points → T.src (T.ident a) = a ∧ T.tgt (T.ident a) = a) ∧
  (∀ k, k < T.arrows → ∀ h, h < T.arrows → T.composable k h = true →
    T.src (T.comp k h) = T.src h ∧ T.tgt (T.comp k h) = T.tgt k) ∧
  (∀ u, u < T.cells1 → ∀ a, a < T.points → T.pointOver u a = true →
    T.over (T.actObj u a) = T.tgt1 u) ∧
  (∀ u, u < T.cells1 → ∀ h, h < T.arrows → T.arrowOver u h = true →
    T.src (T.actArr u h) = T.actObj u (T.src h) ∧
      T.tgt (T.actArr u h) = T.actObj u (T.tgt h)) ∧
  (∀ θ, θ < T.cells2 → ∀ a, a < T.points → T.pointOver (T.src2 θ) a = true →
    T.src (T.actCell θ a) = T.actObj (T.src2 θ) a ∧
      T.tgt (T.actCell θ a) = T.actObj (T.tgt2 θ) a)

/-- **The test of `Incident`** (supplied; ledger L.encoding): its twelve clauses, each computed
over the declared cells. -/
def incident (T : Tables) : Bool :=
  (allBelow (objects T) fun x => T.src1 (T.ident1 x) == x && T.tgt1 (T.ident1 x) == x) &&
  (allBelow T.cells1 fun w => allBelow T.cells1 fun u => !T.composable1 w u ||
    (T.src1 (T.comp1 w u) == T.src1 u && T.tgt1 (T.comp1 w u) == T.tgt1 w)) &&
  (allBelow T.cells2 fun θ =>
    T.src1 (T.src2 θ) == T.src1 (T.tgt2 θ) && T.tgt1 (T.src2 θ) == T.tgt1 (T.tgt2 θ)) &&
  (allBelow T.cells1 fun u => T.src2 (T.ident2 u) == u && T.tgt2 (T.ident2 u) == u) &&
  (allBelow T.cells2 fun η => allBelow T.cells2 fun θ => !T.composable2 η θ ||
    (T.src2 (T.vcomp η θ) == T.src2 θ && T.tgt2 (T.vcomp η θ) == T.tgt2 η)) &&
  (allBelow T.cells2 fun η => allBelow T.cells2 fun θ =>
    !T.composable1 (T.src2 η) (T.src2 θ) ||
      (T.src2 (T.hcomp η θ) == T.comp1 (T.src2 η) (T.src2 θ) &&
        T.tgt2 (T.hcomp η θ) == T.comp1 (T.tgt2 η) (T.tgt2 θ))) &&
  (allBelow T.arrows fun h => T.over (T.src h) == T.over (T.tgt h)) &&
  (allBelow T.points fun a => T.src (T.ident a) == a && T.tgt (T.ident a) == a) &&
  (allBelow T.arrows fun k => allBelow T.arrows fun h => !T.composable k h ||
    (T.src (T.comp k h) == T.src h && T.tgt (T.comp k h) == T.tgt k)) &&
  (allBelow T.cells1 fun u => allBelow T.points fun a => !T.pointOver u a ||
    T.over (T.actObj u a) == T.tgt1 u) &&
  (allBelow T.cells1 fun u => allBelow T.arrows fun h => !T.arrowOver u h ||
    (T.src (T.actArr u h) == T.actObj u (T.src h) &&
      T.tgt (T.actArr u h) == T.actObj u (T.tgt h))) &&
  (allBelow T.cells2 fun θ => allBelow T.points fun a => !T.pointOver (T.src2 θ) a ||
    (T.src (T.actCell θ a) == T.actObj (T.src2 θ) a &&
      T.tgt (T.actCell θ a) == T.actObj (T.tgt2 θ) a))

/-- **Well-formed tables** (supplied; ledger L.encoding; the review of #540, review 6170157907,
item 3: "require a separate valid-table interface: declared sizes/ranges, valid sources/targets,
parallel 2-cell endpoints, in-fibre arrows and identities, typed composition/action/component
incidence"): the lists have their declared lengths and ranges (`Sized`), and their entries are
where they should be (`Incident`). It is about the supplied lists alone, apart from the validation
of the record's scopes and from the seven laws. *It does not say that the tables are a strict
2-groupoid with a strict action*: that is `StrictLaws`, apart. -/
def WellFormed (T : Tables) : Prop := Sized T ∧ Incident T

/-- **The validation of the tables** (supplied; ledger L.encoding; the review of #540, item 3):
a `Bool`, the tests of `Sized` and of `Incident`. That it is `true` iff the tables are well-formed
is `centralTables_validate_iff`. It reads the tables only: not the modulus, no record, and no
constraint. -/
def validate (T : Tables) : Bool := sized T && incident T

/-! ## The strict laws (H8-15b, l. 17), a second predicate, apart

"Fix finite strict 2-groupoid Γ, strict A=Eρ:Γ→FinGpd". Six groups; each is a proposition with
bounded quantifiers and a test that computes it. *No theorem of this track uses any of them.* -/

/-- **`Γ`'s 1-cells are a category with inverses** (supplied; ledger L.encoding; H8-15b, l. 17,
"strict 2-groupoid Γ"): composition is associative at composable triples; the identity 1-cells
are units on both sides; and every 1-cell has an inverse, a 1-cell the other way whose two
composites with it are identities. Inverses are not among the tables, so one is asked to exist.
Used by no theorem of this track. -/
def CellsStrict (T : Tables) : Prop :=
  (∀ v, v < T.cells1 → ∀ w, w < T.cells1 → ∀ u, u < T.cells1 →
    T.composable1 v w = true → T.composable1 w u = true →
      T.comp1 v (T.comp1 w u) = T.comp1 (T.comp1 v w) u) ∧
  (∀ u, u < T.cells1 →
    T.comp1 u (T.ident1 (T.src1 u)) = u ∧ T.comp1 (T.ident1 (T.tgt1 u)) u = u) ∧
  (∀ u, u < T.cells1 → ∃ v, v < T.cells1 ∧ T.src1 v = T.tgt1 u ∧ T.tgt1 v = T.src1 u ∧
    T.comp1 v u = T.ident1 (T.src1 u) ∧ T.comp1 u v = T.ident1 (T.tgt1 u))

/-- **The test of `CellsStrict`** (supplied; ledger L.encoding). -/
def cellsStrict (T : Tables) : Bool :=
  (allBelow T.cells1 fun v => allBelow T.cells1 fun w => allBelow T.cells1 fun u =>
    !T.composable1 v w || !T.composable1 w u ||
      T.comp1 v (T.comp1 w u) == T.comp1 (T.comp1 v w) u) &&
  (allBelow T.cells1 fun u =>
    T.comp1 u (T.ident1 (T.src1 u)) == u && T.comp1 (T.ident1 (T.tgt1 u)) u == u) &&
  (allBelow T.cells1 fun u => anyBelow T.cells1 fun v =>
    T.src1 v == T.tgt1 u && T.tgt1 v == T.src1 u && T.comp1 v u == T.ident1 (T.src1 u) &&
      T.comp1 u v == T.ident1 (T.tgt1 u))

/-- **`Γ`'s 2-cells are, vertically, a category with inverses** (supplied; ledger L.encoding;
H8-15b, l. 17, "strict 2-groupoid Γ"): vertical composition is associative at composable triples;
the identity 2-cells are units on both sides; and every 2-cell has a vertical inverse. Used by no
theorem of this track. -/
def VerticalStrict (T : Tables) : Prop :=
  (∀ ζ, ζ < T.cells2 → ∀ η, η < T.cells2 → ∀ θ, θ < T.cells2 →
    T.composable2 ζ η = true → T.composable2 η θ = true →
      T.vcomp ζ (T.vcomp η θ) = T.vcomp (T.vcomp ζ η) θ) ∧
  (∀ θ, θ < T.cells2 →
    T.vcomp θ (T.ident2 (T.src2 θ)) = θ ∧ T.vcomp (T.ident2 (T.tgt2 θ)) θ = θ) ∧
  (∀ θ, θ < T.cells2 → ∃ η, η < T.cells2 ∧ T.src2 η = T.tgt2 θ ∧ T.tgt2 η = T.src2 θ ∧
    T.vcomp η θ = T.ident2 (T.src2 θ) ∧ T.vcomp θ η = T.ident2 (T.tgt2 θ))

/-- **The test of `VerticalStrict`** (supplied; ledger L.encoding). -/
def verticalStrict (T : Tables) : Bool :=
  (allBelow T.cells2 fun ζ => allBelow T.cells2 fun η => allBelow T.cells2 fun θ =>
    !T.composable2 ζ η || !T.composable2 η θ ||
      T.vcomp ζ (T.vcomp η θ) == T.vcomp (T.vcomp ζ η) θ) &&
  (allBelow T.cells2 fun θ =>
    T.vcomp θ (T.ident2 (T.src2 θ)) == θ && T.vcomp (T.ident2 (T.tgt2 θ)) θ == θ) &&
  (allBelow T.cells2 fun θ => anyBelow T.cells2 fun η =>
    T.src2 η == T.tgt2 θ && T.tgt2 η == T.src2 θ && T.vcomp η θ == T.ident2 (T.src2 θ) &&
      T.vcomp θ η == T.ident2 (T.tgt2 θ))

/-- **`Γ`'s horizontal composition is associative and unital, keeps identities, and satisfies
the interchange law** (supplied; ledger L.encoding; H8-15b, l. 17, "strict 2-groupoid Γ"): at
horizontally composable 2-cells, those whose source 1-cells are composable,
- `ζ * (η * θ) = (ζ * η) * θ`;
- the identity 2-cells of the identity 1-cells are units on both sides;
- the horizontal composite of two identity 2-cells is the identity 2-cell of the composite;
- and `(η′ ∘ η) * (θ′ ∘ θ) = (η′ * θ′) ∘ (η * θ)`.

Used by no theorem of this track. -/
def HorizontalStrict (T : Tables) : Prop :=
  (∀ ζ, ζ < T.cells2 → ∀ η, η < T.cells2 → ∀ θ, θ < T.cells2 →
    T.composable1 (T.src2 ζ) (T.src2 η) = true → T.composable1 (T.src2 η) (T.src2 θ) = true →
      T.hcomp ζ (T.hcomp η θ) = T.hcomp (T.hcomp ζ η) θ) ∧
  (∀ θ, θ < T.cells2 →
    T.hcomp θ (T.ident2 (T.ident1 (T.src1 (T.src2 θ)))) = θ ∧
      T.hcomp (T.ident2 (T.ident1 (T.tgt1 (T.src2 θ)))) θ = θ) ∧
  (∀ w, w < T.cells1 → ∀ u, u < T.cells1 → T.composable1 w u = true →
    T.hcomp (T.ident2 w) (T.ident2 u) = T.ident2 (T.comp1 w u)) ∧
  (∀ η', η' < T.cells2 → ∀ η, η < T.cells2 → ∀ θ', θ' < T.cells2 → ∀ θ, θ < T.cells2 →
    T.composable2 η' η = true → T.composable2 θ' θ = true →
      T.composable1 (T.src2 η) (T.src2 θ) = true →
        T.hcomp (T.vcomp η' η) (T.vcomp θ' θ) = T.vcomp (T.hcomp η' θ') (T.hcomp η θ))

/-- **The test of `HorizontalStrict`** (supplied; ledger L.encoding). -/
def horizontalStrict (T : Tables) : Bool :=
  (allBelow T.cells2 fun ζ => allBelow T.cells2 fun η => allBelow T.cells2 fun θ =>
    !T.composable1 (T.src2 ζ) (T.src2 η) || !T.composable1 (T.src2 η) (T.src2 θ) ||
      T.hcomp ζ (T.hcomp η θ) == T.hcomp (T.hcomp ζ η) θ) &&
  (allBelow T.cells2 fun θ =>
    T.hcomp θ (T.ident2 (T.ident1 (T.src1 (T.src2 θ)))) == θ &&
      T.hcomp (T.ident2 (T.ident1 (T.tgt1 (T.src2 θ)))) θ == θ) &&
  (allBelow T.cells1 fun w => allBelow T.cells1 fun u => !T.composable1 w u ||
    T.hcomp (T.ident2 w) (T.ident2 u) == T.ident2 (T.comp1 w u)) &&
  (allBelow T.cells2 fun η' => allBelow T.cells2 fun η => allBelow T.cells2 fun θ' =>
    allBelow T.cells2 fun θ =>
      !T.composable2 η' η || !T.composable2 θ' θ ||
        !T.composable1 (T.src2 η) (T.src2 θ) ||
          T.hcomp (T.vcomp η' η) (T.vcomp θ' θ) == T.vcomp (T.hcomp η' θ') (T.hcomp η θ))

/-- **The fibres are categories with inverses** (supplied; ledger L.encoding; H8-15b, l. 17,
"A=Eρ:Γ→FinGpd"): composition of arrows is associative at composable triples; the identity
arrows are units on both sides; and every arrow has an inverse. Used by no theorem of this
track. -/
def FibresStrict (T : Tables) : Prop :=
  (∀ l, l < T.arrows → ∀ k, k < T.arrows → ∀ h, h < T.arrows →
    T.composable l k = true → T.composable k h = true →
      T.comp l (T.comp k h) = T.comp (T.comp l k) h) ∧
  (∀ h, h < T.arrows →
    T.comp h (T.ident (T.src h)) = h ∧ T.comp (T.ident (T.tgt h)) h = h) ∧
  (∀ h, h < T.arrows → ∃ k, k < T.arrows ∧ T.src k = T.tgt h ∧ T.tgt k = T.src h ∧
    T.comp k h = T.ident (T.src h) ∧ T.comp h k = T.ident (T.tgt h))

/-- **The test of `FibresStrict`** (supplied; ledger L.encoding). -/
def fibresStrict (T : Tables) : Bool :=
  (allBelow T.arrows fun l => allBelow T.arrows fun k => allBelow T.arrows fun h =>
    !T.composable l k || !T.composable k h ||
      T.comp l (T.comp k h) == T.comp (T.comp l k) h) &&
  (allBelow T.arrows fun h =>
    T.comp h (T.ident (T.src h)) == h && T.comp (T.ident (T.tgt h)) h == h) &&
  (allBelow T.arrows fun h => anyBelow T.arrows fun k =>
    T.src k == T.tgt h && T.tgt k == T.src h && T.comp k h == T.ident (T.src h) &&
      T.comp h k == T.ident (T.tgt h))

/-- **The action is a strict functor on each fibre, and respects the identities and the
composition of 1-cells** (supplied; ledger L.encoding; H8-15b, l. 17, "strict A=Eρ:Γ→FinGpd"):
- `A_u` sends the identity arrow of a point over the source of `u` to the identity arrow of its
  image, and the composite of two arrows over that source to the composite of their images;
- the identity 1-cell of an object acts as the identity on the points and on the arrows of its
  fibre;
- and `A_(wu) = A_w A_u`, on points and on arrows.

Used by no theorem of this track. -/
def ActionStrict (T : Tables) : Prop :=
  (∀ u, u < T.cells1 → ∀ a, a < T.points → T.pointOver u a = true →
    T.actArr u (T.ident a) = T.ident (T.actObj u a)) ∧
  (∀ u, u < T.cells1 → ∀ k, k < T.arrows → ∀ h, h < T.arrows →
    T.arrowOver u h = true → T.composable k h = true →
      T.actArr u (T.comp k h) = T.comp (T.actArr u k) (T.actArr u h)) ∧
  (∀ a, a < T.points → T.actObj (T.ident1 (T.over a)) a = a) ∧
  (∀ h, h < T.arrows → T.actArr (T.ident1 (T.over (T.src h))) h = h) ∧
  (∀ w, w < T.cells1 → ∀ u, u < T.cells1 → ∀ a, a < T.points →
    T.composable1 w u = true → T.pointOver u a = true →
      T.actObj (T.comp1 w u) a = T.actObj w (T.actObj u a)) ∧
  (∀ w, w < T.cells1 → ∀ u, u < T.cells1 → ∀ h, h < T.arrows →
    T.composable1 w u = true → T.arrowOver u h = true →
      T.actArr (T.comp1 w u) h = T.actArr w (T.actArr u h))

/-- **The test of `ActionStrict`** (supplied; ledger L.encoding). -/
def actionStrict (T : Tables) : Bool :=
  (allBelow T.cells1 fun u => allBelow T.points fun a => !T.pointOver u a ||
    T.actArr u (T.ident a) == T.ident (T.actObj u a)) &&
  (allBelow T.cells1 fun u => allBelow T.arrows fun k => allBelow T.arrows fun h =>
    !T.arrowOver u h || !T.composable k h ||
      T.actArr u (T.comp k h) == T.comp (T.actArr u k) (T.actArr u h)) &&
  (allBelow T.points fun a => T.actObj (T.ident1 (T.over a)) a == a) &&
  (allBelow T.arrows fun h => T.actArr (T.ident1 (T.over (T.src h))) h == h) &&
  (allBelow T.cells1 fun w => allBelow T.cells1 fun u => allBelow T.points fun a =>
    !T.composable1 w u || !T.pointOver u a ||
      T.actObj (T.comp1 w u) a == T.actObj w (T.actObj u a)) &&
  (allBelow T.cells1 fun w => allBelow T.cells1 fun u => allBelow T.arrows fun h =>
    !T.composable1 w u || !T.arrowOver u h ||
      T.actArr (T.comp1 w u) h == T.actArr w (T.actArr u h))

/-- **The components are natural, and respect the identities and the two compositions of
2-cells** (supplied; ledger L.encoding; H8-15b, l. 17, "strict A=Eρ:Γ→FinGpd"; "θ:u⇒u', α=Aθ;
η:w⇒w', β=Aη"): for `θ : u ⇒ u′` with components `α`, and `η` with components `β`,
- `α_b ∘ A_u h = A_u′ h ∘ α_a`, for `h : a → b` over the source of `u`;
- the components of an identity 2-cell are identity arrows;
- the component of a vertical composite is the composite of the components;
- and the component of the horizontal composite of `η : w ⇒ w′` and `θ` at `a` is
  `β_(A_u′ a) ∘ A_w α_a`, the order of H8-15b's horizontal law (l. 24).

Used by no theorem of this track. -/
def ComponentsStrict (T : Tables) : Prop :=
  (∀ θ, θ < T.cells2 → ∀ h, h < T.arrows → T.arrowOver (T.src2 θ) h = true →
    T.comp (T.actCell θ (T.tgt h)) (T.actArr (T.src2 θ) h) =
      T.comp (T.actArr (T.tgt2 θ) h) (T.actCell θ (T.src h))) ∧
  (∀ u, u < T.cells1 → ∀ a, a < T.points → T.pointOver u a = true →
    T.actCell (T.ident2 u) a = T.ident (T.actObj u a)) ∧
  (∀ η, η < T.cells2 → ∀ θ, θ < T.cells2 → ∀ a, a < T.points →
    T.composable2 η θ = true → T.pointOver (T.src2 θ) a = true →
      T.actCell (T.vcomp η θ) a = T.comp (T.actCell η a) (T.actCell θ a)) ∧
  (∀ η, η < T.cells2 → ∀ θ, θ < T.cells2 → ∀ a, a < T.points →
    T.composable1 (T.src2 η) (T.src2 θ) = true → T.pointOver (T.src2 θ) a = true →
      T.actCell (T.hcomp η θ) a =
        T.comp (T.actCell η (T.actObj (T.tgt2 θ) a)) (T.actArr (T.src2 η) (T.actCell θ a)))

/-- **The test of `ComponentsStrict`** (supplied; ledger L.encoding). -/
def componentsStrict (T : Tables) : Bool :=
  (allBelow T.cells2 fun θ => allBelow T.arrows fun h => !T.arrowOver (T.src2 θ) h ||
    T.comp (T.actCell θ (T.tgt h)) (T.actArr (T.src2 θ) h) ==
      T.comp (T.actArr (T.tgt2 θ) h) (T.actCell θ (T.src h))) &&
  (allBelow T.cells1 fun u => allBelow T.points fun a => !T.pointOver u a ||
    T.actCell (T.ident2 u) a == T.ident (T.actObj u a)) &&
  (allBelow T.cells2 fun η => allBelow T.cells2 fun θ => allBelow T.points fun a =>
    !T.composable2 η θ || !T.pointOver (T.src2 θ) a ||
      T.actCell (T.vcomp η θ) a == T.comp (T.actCell η a) (T.actCell θ a)) &&
  (allBelow T.cells2 fun η => allBelow T.cells2 fun θ => allBelow T.points fun a =>
    !T.composable1 (T.src2 η) (T.src2 θ) || !T.pointOver (T.src2 θ) a ||
      T.actCell (T.hcomp η θ) a ==
        T.comp (T.actCell η (T.actObj (T.tgt2 θ) a)) (T.actArr (T.src2 η) (T.actCell θ a)))

/-- **The strict laws of the tables** (supplied; ledger L.encoding; #58 record 7342327667,
H8-15b, l. 17: "Fix finite strict 2-groupoid Γ, strict A=Eρ:Γ→FinGpd"; the review of #540, item
3: "then strict category/groupoid/functor laws as the intended interpretation demands"): the six
groups, `CellsStrict`, `VerticalStrict`, `HorizontalStrict`, `FibresStrict`, `ActionStrict` and
`ComponentsStrict`. With `WellFormed` they are this module's reading of what it is for the
tables to present a finite strict 2-groupoid and a strict action on finite groupoids [hand]: a
presentation that is not claimed minimal, and that is compared with no formal definition. *A
second predicate, apart from well-formedness, and used by no theorem of this track*:
#540's theorems are about any tables, and `centralTables_noSilentZero` assumes `WellFormed`
alone. -/
def StrictLaws (T : Tables) : Prop :=
  CellsStrict T ∧ VerticalStrict T ∧ HorizontalStrict T ∧ FibresStrict T ∧ ActionStrict T ∧
    ComponentsStrict T

/-- **The test of the strict laws** (supplied; ledger L.encoding): a `Bool`, the six groups'
tests. That it is `true` iff the strict laws hold is `centralTables_validateStrict_iff`. -/
def validateStrict (T : Tables) : Bool :=
  cellsStrict T && verticalStrict T && horizontalStrict T && fibresStrict T && actionStrict T &&
    componentsStrict T

/-! ## The kinds of unknown, and what an instance reads -/

/-- **A well-typed unknown** (supplied; ledger L.encoding; #58 record 7342327667, H8-15b, l. 17:
"Unknown record c_x(k,h), b_u(h), z_θ(a), t_(w,u)(a)"; "Enumerate all well-typed indices"): its
indices are cells of the tables, and pass the typing tests of its family, which are those of
#540's `centralLaws_normalisation`.
- `c(k, h)`: two arrows, `k` after `h` composable.
- `b_u(h)`: a 1-cell and an arrow of the fibre over its source.
- `t_(w,u)(a)`: two 1-cells, `w` after `u` composable, and a point of the fibre over the source
  of `u`.
- `z_θ(a)`: a 2-cell and a point of the fibre over the source of its 1-cells.

A well-typed unknown is a coordinate or is made zero by the normalisation (`Normalised`). An
unknown that is not well-typed is neither; the device reads it as the zero form all the same. -/
def WellTyped (T : Tables) : Unknown → Prop
  | .c k h => k < T.arrows ∧ h < T.arrows ∧ T.composable k h = true
  | .b u h => u < T.cells1 ∧ h < T.arrows ∧ T.arrowOver u h = true
  | .t w u a => w < T.cells1 ∧ u < T.cells1 ∧ a < T.points ∧ T.composable1 w u = true ∧
      T.pointOver u a = true
  | .z θ a => θ < T.cells2 ∧ a < T.points ∧ T.pointOver (T.src2 θ) a = true

/-- **An unknown that H8-15b's normalisation makes zero** (supplied; ledger L.encoding; #58
record 7342327667, H8-15b, l. 17: "Normalization constraints c(id,h)=c(k,id)=0,
b_id=0,b_u(id)=0,z_id=0,t(id,u)=t(w,id)=0"): one of its indices is an identity, as the six
equations name them. It is read on the indices alone; a *normalised unknown*, in the prose of
this module, is a well-typed one. -/
def Normalised (T : Tables) : Unknown → Prop
  | .c k h => T.isIdent k = true ∨ T.isIdent h = true
  | .b u h => T.isIdent1 u = true ∨ T.isIdent h = true
  | .t w u _ => T.isIdent1 w = true ∨ T.isIdent1 u = true
  | .z θ _ => T.isIdent2 θ = true

/-- **What an instance of a law reads** (supplied; ledger L.encoding): an expression in the
record's unknowns, with sums and differences. The affine form of a generator forgets which
unknowns it read, an unknown that is no coordinate leaving no term; a reading keeps them, each
occurrence in its place. -/
inductive Reading where
  /-- One unknown. -/
  | read (x : Unknown)
  /-- A sum. -/
  | add (r s : Reading)
  /-- A difference. -/
  | sub (r s : Reading)
  deriving DecidableEq, Repr

instance : Add Reading := ⟨Reading.add⟩

instance : Sub Reading := ⟨Reading.sub⟩

namespace Reading

/-- **The affine form of a reading** (supplied; ledger L.encoding): each unknown as #540's
`Tables.read` gives it, the form of its coordinate or the zero form, with the sums and
differences of forms. -/
def form (T : Tables) : Reading → Form
  | .read x => T.read x
  | .add r s => r.form T + s.form T
  | .sub r s => r.form T - s.form T

/-- **The unknowns of a reading** (supplied; ledger L.encoding): every occurrence, from left to
right, with repetitions. -/
def unknowns : Reading → List Unknown
  | .read x => [x]
  | .add r s => r.unknowns ++ s.unknowns
  | .sub r s => r.unknowns ++ s.unknowns

end Reading

/-- **What the cocycle law reads at an index** (supplied; ledger L.encoding; H8-15b, l. 18:
"c(k,h)+c(l,kh)=c(l,k)+c(lk,h)"): the left side less the right side, as
`Tables.cocycleForm`. -/
def cocycleReading (T : Tables) (h k l : Nat) : Reading :=
  (.read (.c k h) + .read (.c l (T.comp k h))) - (.read (.c l k) + .read (.c (T.comp l k) h))

/-- **What the functor law reads at an index** (supplied; ledger L.encoding; H8-15b, l. 19:
"b_u(k)+b_u(h)−b_u(kh)=c_x(k,h)−c_y(Au k,Au h)"), as `Tables.functorForm`. -/
def functorReading (T : Tables) (u h k : Nat) : Reading :=
  (.read (.b u k) + .read (.b u h) - .read (.b u (T.comp k h))) -
    (.read (.c k h) - .read (.c (T.actArr u k) (T.actArr u h)))

/-- **What the naturality law reads at an index** (supplied; ledger L.encoding; H8-15b, l. 20:
"b_u'(h)−b_u(h)=zθ(b)−zθ(a)+c_y(α_b,Au h)−c_y(Au' h,α_a), h:a→b"), as `Tables.naturalityForm`:
in order, `b_u′(h)`, `b_u(h)`, `z_θ(b)`, `z_θ(a)`, `c(α_b, A_u h)` and `c(A_u′ h, α_a)`, with `u`
the source and `u′` the target of `θ`. -/
def naturalityReading (T : Tables) (θ h : Nat) : Reading :=
  (.read (.b (T.tgt2 θ) h) - .read (.b (T.src2 θ) h)) -
    (.read (.z θ (T.tgt h)) - .read (.z θ (T.src h)) +
        .read (.c (T.actCell θ (T.tgt h)) (T.actArr (T.src2 θ) h)) -
      .read (.c (T.actArr (T.tgt2 θ) h) (T.actCell θ (T.src h))))

/-- **What the vertical law reads at an index** (supplied; ledger L.encoding; H8-15b, l. 21:
"z_(η∘θ)(a)=zθ(a)+zη(a)+c_y((Aη)_a,α_a) for vertical η:u'⇒u''"), as `Tables.verticalForm`. -/
def verticalReading (T : Tables) (θ η p : Nat) : Reading :=
  .read (.z (T.vcomp η θ) p) -
    (.read (.z θ p) + .read (.z η p) + .read (.c (T.actCell η p) (T.actCell θ p)))

/-- **What the compositor naturality law reads at an index** (supplied; ledger L.encoding;
H8-15b, l. 22: "b_wu(h)−b_u(h)−b_w(Au h)=t(w,u,a)−t(w,u,b)"), as `Tables.compositorForm`. -/
def compositorReading (T : Tables) (w u h : Nat) : Reading :=
  (.read (.b (T.comp1 w u) h) - .read (.b u h) - .read (.b w (T.actArr u h))) -
    (.read (.t w u (T.src h)) - .read (.t w u (T.tgt h)))

/-- **What the associativity law reads at an index** (supplied; ledger L.encoding; H8-15b,
l. 23: "t(w,u,a)+t(v,wu,a)=t(v,w,Au a)+t(vw,u,a)"), as `Tables.associativityForm`. -/
def associativityReading (T : Tables) (v w u p : Nat) : Reading :=
  (.read (.t w u p) + .read (.t v (T.comp1 w u) p)) -
    (.read (.t v w (T.actObj u p)) + .read (.t (T.comp1 v w) u p))

/-- **What the horizontal law reads at an index** (supplied; ledger L.encoding; H8-15b, l. 24:
"let H=zη(Au' a)+zθ(a)+b_w(α_a)+c_z(β_(Au' a),Aw α_a). Then H−t(w',u',a)=z_(η*θ)(a)−t(w,u,a)"),
as `Tables.horizontalForm`: in order, `z_η(A_u′ a)`, `z_θ(a)`, `b_w(α_a)`,
`c(β_(A_u′ a), A_w α_a)`, `t(w′, u′, a)`, `z_(η*θ)(a)` and `t(w, u, a)`, for `η : w ⇒ w′` with
components `β` and `θ : u ⇒ u′` with components `α`. -/
def horizontalReading (T : Tables) (η θ p : Nat) : Reading :=
  (.read (.z η (T.actObj (T.tgt2 θ) p)) + .read (.z θ p) +
        .read (.b (T.src2 η) (T.actCell θ p)) +
        .read (.c (T.actCell η (T.actObj (T.tgt2 θ) p))
          (T.actArr (T.src2 η) (T.actCell θ p))) -
      .read (.t (T.tgt2 η) (T.tgt2 θ) p)) -
    (.read (.z (T.hcomp η θ) p) - .read (.t (T.src2 η) (T.src2 θ) p))

/-- **What the generated instances read** (supplied; ledger L.encoding; H8-15b, ll. 18–24): the
reading of each instance of the seven families, at the well-typed indices that #540's generators
list, in the order of `Tables.forms`. That their forms are the generated forms, as lists, is
part of `centralTables_noSilentZero`. -/
def readings (T : Tables) : List Reading :=
  (T.cocycleIndices.map fun i => cocycleReading T i.1 i.2.1 i.2.2) ++
    (T.functorIndices.map fun i => functorReading T i.1 i.2.1 i.2.2) ++
    (T.naturalityIndices.map fun i => naturalityReading T i.1 i.2) ++
    (T.verticalIndices.map fun i => verticalReading T i.1 i.2.1 i.2.2) ++
    (T.compositorIndices.map fun i => compositorReading T i.1 i.2.1 i.2.2) ++
    (T.associativityIndices.map fun i => associativityReading T i.1 i.2.1 i.2.2.1 i.2.2.2) ++
    (T.horizontalIndices.map fun i => horizontalReading T i.1 i.2.1 i.2.2)

end CentralTables

/-! ## The statements

Each is a `Prop`, stated here before any proof; `CaseTyped.CentralTableProofs` proves them, each
by its `_holds` theorem. -/

/-- **(V1) The validation decides well-formedness** (generated; ledger G1.rel, given L.encoding;
proved in `CaseTyped.CentralTableProofs`: `centralTables_validate_iff_holds`; the review of
#540, review 6170157907, item 3: "require a separate valid-table interface"): for every tables,
the validation is `true` iff the tables are well-formed, and so are its two halves. So
well-formedness of supplied tables is decided by a computation on their lists, as #535's
validation decides well-scopedness. About the supplied lists only: no record and no law. -/
def centralTables_validate_iff : Prop :=
  ∀ T : CentralLaws.Tables,
    (CentralTables.sized T = true ↔ CentralTables.Sized T) ∧
    (CentralTables.incident T = true ↔ CentralTables.Incident T) ∧
    (CentralTables.validate T = true ↔ CentralTables.WellFormed T)

/-- **The strict test decides the strict laws** (generated; ledger G1.rel, given L.encoding;
proved in `CaseTyped.CentralTableProofs`: `centralTables_validateStrict_iff_holds`; the review
of #540, item 3: "then strict category/groupoid/functor laws as the intended interpretation
demands"): for every tables, each group's test is `true` iff the group's laws hold, and
`validateStrict` is `true` iff all the strict laws hold. A second decision, apart from (V1): it
is what lets a fixture's strict laws be checked by the kernel's evaluation. -/
def centralTables_validateStrict_iff : Prop :=
  ∀ T : CentralLaws.Tables,
    (CentralTables.cellsStrict T = true ↔ CentralTables.CellsStrict T) ∧
    (CentralTables.verticalStrict T = true ↔ CentralTables.VerticalStrict T) ∧
    (CentralTables.horizontalStrict T = true ↔ CentralTables.HorizontalStrict T) ∧
    (CentralTables.fibresStrict T = true ↔ CentralTables.FibresStrict T) ∧
    (CentralTables.actionStrict T = true ↔ CentralTables.ActionStrict T) ∧
    (CentralTables.componentsStrict T = true ↔ CentralTables.ComponentsStrict T) ∧
    (CentralTables.validateStrict T = true ↔ CentralTables.StrictLaws T)

/-- **(V2) No silent zero at well-formed tables** (generated; ledger G1.rel, given L.encoding;
proved in `CaseTyped.CentralTableProofs`: `centralTables_noSilentZero_holds`; the review of
#540, item 3: "The total entry/getD 0 and read-of-absent-slot=0 convention … can silently erase a
malformed composition/action lookup. … Do not equate absent/ill-typed unknowns with legitimately
normalized zeros in that validated interface"): for every tables,
- *the readings are the generators'*: the form of each family's reading at an index is the
  generated form there, at every index, and the forms of `CentralTables.readings` are
  `Tables.forms`, an equality of lists;
- *the kinds of unknown*: an unknown is a coordinate iff it is well-typed and the normalisation
  does not make it zero; and it reads as the literal zero iff it is no coordinate. So the zero
  form is read at two kinds of unknown, the well-typed normalised ones and the ill-typed ones,
  and the device does not tell them apart;
- *and, when the tables are well-formed*, every unknown that an instance of the seven generators
  reads at a well-typed index is well-typed: it is a coordinate, or the normalisation makes it
  zero; and it reads as the literal zero iff the normalisation makes it zero.

So at well-formed tables #540's convention, that an unknown that is no coordinate reads as the
literal zero, covers the normalised unknowns and nothing else: no lookup of a composite, of an
image or of a component is erased. The first two clauses hold of any tables; the last assumes
`CentralTables.WellFormed`, and no strict law. At tables that are not well-formed it fails
(`CentralTables.fixtureDefective`). About the supplied lists and the readings; no pole. -/
def centralTables_noSilentZero : Prop :=
  ∀ T : CentralLaws.Tables,
    (∀ h k l, (CentralTables.cocycleReading T h k l).form T = T.cocycleForm h k l) ∧
    (∀ u h k, (CentralTables.functorReading T u h k).form T = T.functorForm u h k) ∧
    (∀ θ h, (CentralTables.naturalityReading T θ h).form T = T.naturalityForm θ h) ∧
    (∀ θ η p, (CentralTables.verticalReading T θ η p).form T = T.verticalForm θ η p) ∧
    (∀ w u h, (CentralTables.compositorReading T w u h).form T = T.compositorForm w u h) ∧
    (∀ v w u p,
      (CentralTables.associativityReading T v w u p).form T = T.associativityForm v w u p) ∧
    (∀ η θ p, (CentralTables.horizontalReading T η θ p).form T = T.horizontalForm η θ p) ∧
    (CentralTables.readings T).map (CentralTables.Reading.form T) = T.forms ∧
    (∀ x, x ∈ T.coordinates ↔ CentralTables.WellTyped T x ∧ ¬ CentralTables.Normalised T x) ∧
    (∀ x, T.read x = CentralLaws.Form.zero ↔ x ∉ T.coordinates) ∧
    (CentralTables.WellFormed T →
      ∀ r ∈ CentralTables.readings T, ∀ x ∈ r.unknowns,
        CentralTables.WellTyped T x ∧
        (x ∈ T.coordinates ∨ CentralTables.Normalised T x) ∧
        (T.read x = CentralLaws.Form.zero ↔ CentralTables.Normalised T x))

/-! ## The fixtures (calibration)

The tables are data; each fixture is a `Prop`, stated here and proved in
`CaseTyped.CentralTableCalibration`. The blind reproduction has no reference for them. -/

namespace CentralTables

open CentralLaws

/-- **The review's example, as tables, at the modulus `m`** (calibration; ledger L.encoding; the
review of #540, review 6170157907, item 8 (a): "one object, C2 1-cells with a unique 2-cell
between any parallel pair (indiscrete hom groupoid), acting on the two-point pair groupoid by
identity/swap with the unique natural transformations"): one object; the 1-cells `e = 0` and
`s = 1`, composed as `C2`; one 2-cell for each ordered pair of 1-cells, the 2-cell `u ⇒ u′` being
the number `2u + u′`, so `e ⇒ s` is `1` and `s ⇒ e` is `2`, and `0` and `3` are the identities;
the vertical composite of `u ⇒ u′` and `u′ ⇒ u″` is `u ⇒ u″`, and the horizontal composite of
`w ⇒ w′` and `u ⇒ u′` is `wu ⇒ w′u′`. The fibre is the pair groupoid on the points `a = 0` and
`b = 1`, the arrow `x → y` being the number `2x + y`, so `ab` is `1` and `ba` is `2`. `e` acts as
the identity and `s` swaps the two points; the component of `u ⇒ u′` at a point `x` is the one
arrow from `A_u x` to `A_u′ x`. The two composite tables of 2-cells and of arrows hold the same
formula at the pairs that are not composable; no law reads them there. -/
def indiscrete (m : Nat) : Tables where
  modulus := m
  cells1 := 2
  cells2 := 4
  points := 2
  arrows := 4
  sources1 := [0, 0]
  targets1 := [0, 0]
  identities1 := [0]
  composites1 := [[0, 1], [1, 0]]
  sources2 := [0, 0, 1, 1]
  targets2 := [0, 1, 0, 1]
  identities2 := [0, 3]
  verticals := [[0, 0, 2, 2], [1, 1, 3, 3], [0, 0, 2, 2], [1, 1, 3, 3]]
  horizontals := [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]
  bases := [0, 0]
  sources := [0, 0, 1, 1]
  targets := [0, 1, 0, 1]
  identities := [0, 3]
  composites := [[0, 0, 2, 2], [1, 1, 3, 3], [0, 0, 2, 2], [1, 1, 3, 3]]
  pointImages := [[0, 1], [1, 0]]
  arrowImages := [[0, 1, 2, 3], [3, 2, 1, 0]]
  components := [[0, 3], [1, 2], [2, 1], [3, 0]]

/-- **(F1) The example's tables are the described ones** (calibration; ledger G1.rel, given S0.*
and L.encoding; proved in `CaseTyped.CentralTableCalibration`:
`CentralTables.fixtureIndiscreteTables_holds`; the review of #540, item 8 (a)): at every modulus,
*equalities of numbers and of lists* between the tables as written and the formulas of the
description, entry by entry, as #540's `CentralLaws.fixtureTables`.
- One object: every 1-cell goes from `0` to `0`, and every point lies over `0`.
- `C2` composes the 1-cells; the 2-cell `2u + u′` goes from `u` to `u′`, and the identity of `u`
  is `3u`; `η` after `θ` goes from the source of `θ` to the target of `η`; and the horizontal
  composite adds the sources in `C2` and the targets in `C2`.
- The arrow `2x + y` goes from `x` to `y`, the identity of `x` is `3x`, and `k` after `h` goes
  from the source of `h` to the target of `k`.
- `u` sends the point `x` to `x + u` in `C2`, hence the arrow `x → y` to `x + u → y + u`; and the
  component of `2u + u′` at `x` is the arrow `x + u → x + u′`.

This says that the lists are those formulas, and no more; that they are well-formed and satisfy
the strict laws is `CentralTables.fixturesValid`. -/
def fixtureIndiscreteTables : Prop :=
  ∀ m : Nat,
    (indiscrete m).modulus = m ∧
    (indiscrete m).cells1 = 2 ∧ (indiscrete m).cells2 = 4 ∧ (indiscrete m).points = 2 ∧
    (indiscrete m).arrows = 4 ∧
    (indiscrete m).sources1 = (List.range 2).map (fun _ => 0) ∧
    (indiscrete m).targets1 = (indiscrete m).sources1 ∧
    (indiscrete m).identities1 = [0] ∧
    (indiscrete m).bases = (List.range 2).map (fun _ => 0) ∧
    (indiscrete m).composites1 =
      (List.range 2).map (fun w => (List.range 2).map fun u => (w + u) % 2) ∧
    (indiscrete m).sources2 = (List.range 4).map (fun θ => θ / 2) ∧
    (indiscrete m).targets2 = (List.range 4).map (fun θ => θ % 2) ∧
    (indiscrete m).identities2 = (List.range 2).map (fun u => 3 * u) ∧
    (indiscrete m).verticals =
      (List.range 4).map (fun η => (List.range 4).map fun θ => 2 * (θ / 2) + η % 2) ∧
    (indiscrete m).horizontals = (List.range 4).map (fun η => (List.range 4).map fun θ =>
      2 * ((η / 2 + θ / 2) % 2) + (η % 2 + θ % 2) % 2) ∧
    (indiscrete m).sources = (List.range 4).map (fun h => h / 2) ∧
    (indiscrete m).targets = (List.range 4).map (fun h => h % 2) ∧
    (indiscrete m).identities = (List.range 2).map (fun x => 3 * x) ∧
    (indiscrete m).composites =
      (List.range 4).map (fun k => (List.range 4).map fun h => 2 * (h / 2) + k % 2) ∧
    (indiscrete m).pointImages =
      (List.range 2).map (fun u => (List.range 2).map fun x => (x + u) % 2) ∧
    (indiscrete m).arrowImages = (List.range 2).map (fun u => (List.range 4).map fun h =>
      2 * ((h / 2 + u) % 2) + (h % 2 + u) % 2) ∧
    (indiscrete m).components = (List.range 4).map (fun θ => (List.range 2).map fun x =>
      2 * ((x + θ / 2) % 2) + (x + θ % 2) % 2)

/-- **(F2) The example, counted** (calibration; ledger G1.rel, given S0.* and L.encoding;
proved in `CaseTyped.CentralTableCalibration`: `CentralTables.fixtureIndiscreteCounts_holds`; the
review of #540, item 8 (a)): at `m = 3`, *equalities of lists and of numbers*, each to be
computed by the kernel. They are new numbers, with no reference: the reproduction has no table
with a 2-cell between different 1-cells.
- The coordinates, in order: `c(ab, ba)`, `c(ba, ab)`; `b_s(ab)`, `b_s(ba)`; `t_(s,s)(a)`,
  `t_(s,s)(b)`; `z_(e⇒s)(a)`, `z_(e⇒s)(b)`, `z_(s⇒e)(a)` and `z_(s⇒e)(b)`. They are 10 [Lean;
  by hand in the brief].
- The instances by family, 16, 16, 16, 16, 16, 16 and 32, in all 128 [Lean; first by hand].
- The instances whose form is not the zero form in `Z/3`, by family: 2, 2, 4, 4, 2, 2 and 16
  [Lean; first by hand].
- The largest scope: 4. The distinct forms that are not zero, a form and its negative counting
  as two: 32. The size of the compiled family, with nothing deduplicated: 1042, the 10 reserve
  cylinders and 1032 forbidden assignments. [Lean; found by evaluation] -/
def fixtureIndiscreteCounts : Prop :=
  (indiscrete 3).coordinates =
    [.c 1 2, .c 2 1, .b 1 1, .b 1 2, .t 1 1 0, .t 1 1 1, .z 1 0, .z 1 1, .z 2 0, .z 2 1] ∧
  (indiscrete 3).coordinates.length = 10 ∧
  (indiscrete 3).instanceCounts = [16, 16, 16, 16, 16, 16, 32] ∧
  (indiscrete 3).constraints.length = 128 ∧
  (indiscrete 3).nonzeroCounts = [2, 2, 4, 4, 2, 2, 16] ∧
  (indiscrete 3).largestScope = 4 ∧
  (indiscrete 3).distinctForms.length = 32 ∧
  ((indiscrete 3).shape.compile (indiscrete 3).constraints).length = 1042

/-- **The naturality law at `e ⇒ s` and at `s ⇒ e`, written out by hand** (calibration; ledger
L.encoding; H8-15b, l. 20: "b_u'(h)−b_u(h)=zθ(b)−zθ(a)+c_y(α_b,Au h)−c_y(Au' h,α_a), h:a→b"):
for each of the two 2-cells and each of the four arrows, the index `(θ, h)`; the six unknowns
that the equation names there, in its order, `b_u′(h)`, `b_u(h)`, `z_θ(b)`, `z_θ(a)`,
`c(α_b, A_u h)` and `c(A_u′ h, α_a)`; and the equation's left side less its right side on the
ten coordinates, the normalised unknowns left out and nothing else simplified. [hand]

At `θ = e ⇒ s`, `u = e` and `u′ = s`, with components `α_a = ab` and `α_b = ba`:
- `h = ab`: `b_s(ab) − b_e(ab) = z_θ(b) − z_θ(a) + c(ba, ab) − c(ba, ab)`, since `A_e(ab) = ab`
  and `A_s(ab) = ba`. The two `c` are one slot.
- `h = ba`: `b_s(ba) − b_e(ba) = z_θ(a) − z_θ(b) + c(ab, ba) − c(ab, ba)`.
- `h` an identity: every `b` and `c` is normalised, and the two `z` are one slot.

At `θ = s ⇒ e`, `u = s` and `u′ = e`, with components `α_a = ba` and `α_b = ab`:
- `h = ab`: `b_e(ab) − b_s(ab) = z_θ(b) − z_θ(a) + c(ab, ba) − c(ab, ba)`, since `A_s(ab) = ba`.
- `h = ba`: `b_e(ba) − b_s(ba) = z_θ(a) − z_θ(b) + c(ba, ab) − c(ba, ab)`.

So `b_s` enters with the sign `+` at `e ⇒ s`, where `s` is the target, and `−` at `s ⇒ e`, where
it is the source. -/
def indiscreteNaturality : List ((Nat × Nat) × List Unknown × Form) :=
  [((1, 0), [.b 1 0, .b 0 0, .z 1 0, .z 1 0, .c 1 0, .c 3 1], ⟨[(6, -1), (6, 1)], 0⟩),
    ((1, 1), [.b 1 1, .b 0 1, .z 1 1, .z 1 0, .c 2 1, .c 2 1],
      ⟨[(2, 1), (7, -1), (6, 1), (1, -1), (1, 1)], 0⟩),
    ((1, 2), [.b 1 2, .b 0 2, .z 1 0, .z 1 1, .c 1 2, .c 1 2],
      ⟨[(3, 1), (6, -1), (7, 1), (0, -1), (0, 1)], 0⟩),
    ((1, 3), [.b 1 3, .b 0 3, .z 1 1, .z 1 1, .c 2 3, .c 0 2], ⟨[(7, -1), (7, 1)], 0⟩),
    ((2, 0), [.b 0 0, .b 1 0, .z 2 0, .z 2 0, .c 2 3, .c 0 2], ⟨[(8, -1), (8, 1)], 0⟩),
    ((2, 1), [.b 0 1, .b 1 1, .z 2 1, .z 2 0, .c 1 2, .c 1 2],
      ⟨[(2, -1), (9, -1), (8, 1), (0, -1), (0, 1)], 0⟩),
    ((2, 2), [.b 0 2, .b 1 2, .z 2 0, .z 2 1, .c 2 1, .c 2 1],
      ⟨[(3, -1), (8, -1), (9, 1), (1, -1), (1, 1)], 0⟩),
    ((2, 3), [.b 0 3, .b 1 3, .z 2 1, .z 2 1, .c 1 0, .c 3 1], ⟨[(9, -1), (9, 1)], 0⟩)]

/-- **(F3) The naturality family at different 1-cells** (calibration; ledger G1.rel, given S0.*
and L.encoding; proved in `CaseTyped.CentralTableCalibration`:
`CentralTables.fixtureIndiscreteNaturality_holds`; the review of #540, item 8 (a): "verify
naturality and horizontal forms using genuinely different source/target 1-cells"; H8-15b, l. 20):
at the example, `m = 3`,
- the eight rows of `indiscreteNaturality` are the instances at the two 2-cells that go between
  different 1-cells, `e ⇒ s` and `s ⇒ e`, each a listed index;
- at each, *the generator reads the unknowns that the equation names by hand*, in order, an
  equality of lists of unknowns: so the roles of `u` and `u′` are the note's;
- at each, *the instance's form is the hand form*, an equality of normal forms in `Z/3`;
- the four rows at the arrows `ab` and `ba` are `b_s(ab) = z_θ(b) − z_θ(a)` and its three
  companions, each with a scope of three coordinates, the two `c` having left it by aliasing; the
  four at identity arrows are the zero form;
- and every other naturality instance, those at the two identity 2-cells, is the zero form.

If a generated form disagreed with the hand form, that would be a finding about #540's reading
of the note; none does. -/
def fixtureIndiscreteNaturality : Prop :=
  (indiscreteNaturality.map fun p => p.1) = [1, 2].flatMap (fun θ => (List.range 4).map fun h =>
    (θ, h)) ∧
  (indiscrete 3).src2 1 = 0 ∧ (indiscrete 3).tgt2 1 = 1 ∧ (indiscrete 3).src2 2 = 1 ∧
  (indiscrete 3).tgt2 2 = 0 ∧
  (∀ p ∈ indiscreteNaturality, p.1 ∈ (indiscrete 3).naturalityIndices ∧
    (naturalityReading (indiscrete 3) p.1.1 p.1.2).unknowns = p.2.1 ∧
    ((indiscrete 3).naturalityForm p.1.1 p.1.2).normal 3 = p.2.2.normal 3) ∧
  ((indiscrete 3).naturalityForm 1 1).normal 3 = ⟨[(2, 1), (6, 1), (7, 2)], 0⟩ ∧
  ((indiscrete 3).naturalityForm 1 2).normal 3 = ⟨[(3, 1), (6, 2), (7, 1)], 0⟩ ∧
  ((indiscrete 3).naturalityForm 2 1).normal 3 = ⟨[(2, 2), (8, 1), (9, 2)], 0⟩ ∧
  ((indiscrete 3).naturalityForm 2 2).normal 3 = ⟨[(3, 2), (8, 2), (9, 1)], 0⟩ ∧
  (∀ i ∈ (indiscrete 3).naturalityIndices, i.2 = 0 ∨ i.2 = 3 ∨ i.1 = 0 ∨ i.1 = 3 →
    ((indiscrete 3).naturalityForm i.1 i.2).isZero 3 = true)

/-- **The horizontal law at 2-cells between different 1-cells, written out by hand**
(calibration; ledger L.encoding; H8-15b, l. 24: "let H=zη(Au' a)+zθ(a)+b_w(α_a)+c_z(β_(Au' a),Aw
α_a). Then H−t(w',u',a)=z_(η*θ)(a)−t(w,u,a)"): for sixteen indices `(η, θ, a)`, the seven
unknowns that the equation names there, in its order, `z_η(A_u′ a)`, `z_θ(a)`, `b_w(α_a)`,
`c(β_(A_u′ a), A_w α_a)`, `t(w′, u′, a)`, `z_(η*θ)(a)` and `t(w, u, a)`; and the equation's left
side less its right side on the ten coordinates, the normalised unknowns left out and nothing
else simplified. [hand]

The first eight rows are the four pairs of 2-cells each of which goes between different 1-cells,
at the two points. With `σ = e ⇒ s` and `ρ = s ⇒ e`:
- `(σ, σ)`, `w = u = e` and `w′ = u′ = s`, `σ * σ` the identity of `e`:
  `z_σ(s·a) + z_σ(a) + b_e(σ_a) + c(σ_(s·a), σ_a) − t(s, s, a) = 0`. Here `t(w′, u′, a)` is
  `t(s, s, a)`, a coordinate, and `b_w` is `b_e`, normalised.
- `(σ, ρ)`, `w = e`, `w′ = s`, `u = s`, `u′ = e`, `σ * ρ` the identity of `s`:
  `z_σ(a) + z_ρ(a) + c(σ_a, ρ_a) = 0`; every `b` and `t` is normalised.
- `(ρ, σ)`, `w = s`, `w′ = e`, `u = e`, `u′ = s`, `ρ * σ` the identity of `s`:
  `z_ρ(s·a) + z_σ(a) + b_s(σ_a) + c(ρ_(s·a), A_s σ_a) = 0`. Here `b_w` is `b_s`, at the arrow
  `σ_a`, which is no identity.
- `(ρ, ρ)`, `w = u = s` and `w′ = u′ = e`, `ρ * ρ` the identity of `e`:
  `z_ρ(a) + z_ρ(a) + b_s(ρ_a) + c(ρ_a, A_s ρ_a) = −t(s, s, a)`. Here `t(w, u, a)` is `t(s, s, a)`,
  and `z_ρ(a)` is read twice: one slot with the coefficient `2`.

The last eight rows are the whiskerings whose form is not zero: the identity of `s` with `σ` and
with `ρ`, where `b_s(α_a)` and a `t(s, s, a)` both stay, and `σ` and `ρ` with the identity of
`s`. For instance, at the identity of `s` and `σ`:
`z_σ(a) + b_s(σ_a) − t(s, s, a) = z_ρ(a)`, the horizontal composite being `s·e ⇒ s·s`, that is
`ρ`. -/
def indiscreteHorizontal : List ((Nat × Nat × Nat) × List Unknown × Form) :=
  [((1, 1, 0), [.z 1 1, .z 1 0, .b 0 1, .c 2 1, .t 1 1 0, .z 0 0, .t 0 0 0],
      ⟨[(7, 1), (6, 1), (1, 1), (4, -1)], 0⟩),
    ((1, 1, 1), [.z 1 0, .z 1 1, .b 0 2, .c 1 2, .t 1 1 1, .z 0 1, .t 0 0 1],
      ⟨[(6, 1), (7, 1), (0, 1), (5, -1)], 0⟩),
    ((1, 2, 0), [.z 1 0, .z 2 0, .b 0 2, .c 1 2, .t 1 0 0, .z 3 0, .t 0 1 0],
      ⟨[(6, 1), (8, 1), (0, 1)], 0⟩),
    ((1, 2, 1), [.z 1 1, .z 2 1, .b 0 1, .c 2 1, .t 1 0 1, .z 3 1, .t 0 1 1],
      ⟨[(7, 1), (9, 1), (1, 1)], 0⟩),
    ((2, 1, 0), [.z 2 1, .z 1 0, .b 1 1, .c 1 2, .t 0 1 0, .z 3 0, .t 1 0 0],
      ⟨[(9, 1), (6, 1), (2, 1), (0, 1)], 0⟩),
    ((2, 1, 1), [.z 2 0, .z 1 1, .b 1 2, .c 2 1, .t 0 1 1, .z 3 1, .t 1 0 1],
      ⟨[(8, 1), (7, 1), (3, 1), (1, 1)], 0⟩),
    ((2, 2, 0), [.z 2 0, .z 2 0, .b 1 2, .c 2 1, .t 0 0 0, .z 0 0, .t 1 1 0],
      ⟨[(8, 1), (8, 1), (3, 1), (1, 1), (4, 1)], 0⟩),
    ((2, 2, 1), [.z 2 1, .z 2 1, .b 1 1, .c 1 2, .t 0 0 1, .z 0 1, .t 1 1 1],
      ⟨[(9, 1), (9, 1), (2, 1), (0, 1), (5, 1)], 0⟩),
    ((3, 1, 0), [.z 3 1, .z 1 0, .b 1 1, .c 0 2, .t 1 1 0, .z 2 0, .t 1 0 0],
      ⟨[(6, 1), (2, 1), (4, -1), (8, -1)], 0⟩),
    ((3, 1, 1), [.z 3 0, .z 1 1, .b 1 2, .c 3 1, .t 1 1 1, .z 2 1, .t 1 0 1],
      ⟨[(7, 1), (3, 1), (5, -1), (9, -1)], 0⟩),
    ((3, 2, 0), [.z 3 0, .z 2 0, .b 1 2, .c 3 1, .t 1 0 0, .z 1 0, .t 1 1 0],
      ⟨[(8, 1), (3, 1), (6, -1), (4, 1)], 0⟩),
    ((3, 2, 1), [.z 3 1, .z 2 1, .b 1 1, .c 0 2, .t 1 0 1, .z 1 1, .t 1 1 1],
      ⟨[(9, 1), (2, 1), (7, -1), (5, 1)], 0⟩),
    ((1, 3, 0), [.z 1 1, .z 3 0, .b 0 3, .c 2 3, .t 1 1 0, .z 2 0, .t 0 1 0],
      ⟨[(7, 1), (4, -1), (8, -1)], 0⟩),
    ((1, 3, 1), [.z 1 0, .z 3 1, .b 0 0, .c 1 0, .t 1 1 1, .z 2 1, .t 0 1 1],
      ⟨[(6, 1), (5, -1), (9, -1)], 0⟩),
    ((2, 3, 0), [.z 2 1, .z 3 0, .b 1 3, .c 1 0, .t 0 1 0, .z 1 0, .t 1 1 0],
      ⟨[(9, 1), (6, -1), (4, 1)], 0⟩),
    ((2, 3, 1), [.z 2 0, .z 3 1, .b 1 0, .c 2 3, .t 0 1 1, .z 1 1, .t 1 1 1],
      ⟨[(8, 1), (7, -1), (5, 1)], 0⟩)]

/-- **(F3) The horizontal family at different 1-cells** (calibration; ledger G1.rel, given S0.*
and L.encoding; proved in `CaseTyped.CentralTableCalibration`:
`CentralTables.fixtureIndiscreteHorizontal_holds`; the review of #540, item 8 (a): "verify
naturality and horizontal forms using genuinely different source/target 1-cells, especially b_w
and t(w',u',a)"; H8-15b, l. 24): at the example, `m = 3`,
- the first eight rows of `indiscreteHorizontal` are the instances at the pairs of 2-cells each
  of which goes between different 1-cells, at the two points; all sixteen are listed indices;
- at each row, *the generator reads the unknowns that the equation names by hand*, in order, an
  equality of lists of unknowns: so the roles of `u`, `u′`, `w` and `w′` are the note's, `b_w`
  and `t(w′, u′, a)` among them;
- at each row, *the instance's form is the hand form*, an equality of normal forms in `Z/3`;
- `b_w(α_a)` is a coordinate at eight rows, those where `w = s` and `θ` is no identity, and
  `t(w′, u′, a)` at six, those where `w′ = u′ = s`; both are at the two rows of the identity of
  `s` with `e ⇒ s`;
- every horizontal instance that is no row, sixteen of the thirty-two, is the zero form;
- and at the instance `(s ⇒ e, s ⇒ e, a)` the slot of `z_(s⇒e)(a)`, read twice, has the
  coefficient `2`: it is in the scope at `m = 3`, and leaves it at `m = 2`.

If a generated form disagreed with the hand form, that would be a finding about #540's reading
of the note; none does. -/
def fixtureIndiscreteHorizontal : Prop :=
  ((indiscreteHorizontal.take 8).map fun p => p.1) =
    [1, 2].flatMap (fun η => [1, 2].flatMap fun θ => (List.range 2).map fun a => (η, θ, a)) ∧
  (∀ p ∈ indiscreteHorizontal, p.1 ∈ (indiscrete 3).horizontalIndices ∧
    (horizontalReading (indiscrete 3) p.1.1 p.1.2.1 p.1.2.2).unknowns = p.2.1 ∧
    ((indiscrete 3).horizontalForm p.1.1 p.1.2.1 p.1.2.2).normal 3 = p.2.2.normal 3) ∧
  (indiscreteHorizontal.filter fun p =>
    decide (p.2.1.getD 2 (.c 0 0) ∈ (indiscrete 3).coordinates)).map (fun p => p.1) =
      [(2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (3, 1, 0), (3, 1, 1), (3, 2, 0), (3, 2, 1)] ∧
  (indiscreteHorizontal.filter fun p =>
    decide (p.2.1.getD 4 (.c 0 0) ∈ (indiscrete 3).coordinates)).map (fun p => p.1) =
      [(1, 1, 0), (1, 1, 1), (3, 1, 0), (3, 1, 1), (1, 3, 0), (1, 3, 1)] ∧
  (∀ i ∈ (indiscrete 3).horizontalIndices, i ∉ indiscreteHorizontal.map (fun p => p.1) →
    ((indiscrete 3).horizontalForm i.1 i.2.1 i.2.2).isZero 3 = true) ∧
  (indiscrete 3).horizontalIndices.length = 32 ∧ indiscreteHorizontal.length = 16 ∧
  (((indiscrete 3).horizontalForm 2 2 0).normal 3) = ⟨[(1, 1), (3, 1), (4, 1), (8, 2)], 0⟩ ∧
  (((indiscrete 3).horizontalForm 2 2 0).constraint 3).scope = [1, 3, 4, 8] ∧
  (((indiscrete 2).horizontalForm 2 2 0).constraint 2).scope = [1, 3, 4]

/-- **The example's free coordinates** (calibration; ledger L.encoding): `b_s(ab)`, `z_(e⇒s)(a)`
and `z_(s⇒e)(a)`. -/
def indiscreteFree : List Nat := [2, 6, 8]

/-- **The example's solved form** (calibration; ledger L.encoding): each other coordinate, with
the affine form of the free coordinates that it equals in `Z/3`. With `β = b_s(ab)`,
`ζ = z_(e⇒s)(a)` and `ξ = z_(s⇒e)(a)`: `c(ab, ba) = c(ba, ab) = −ζ − ξ`; `b_s(ba) = −β`;
`t_(s,s)(a) = t_(s,s)(b) = β + ζ − ξ`; `z_(e⇒s)(b) = β + ζ`; and `z_(s⇒e)(b) = ξ − β`. The
coefficient `2` is `−1` in `Z/3`. [hand] Every pivot is `1` or `−1`, so no division is made. -/
def indiscreteSolution : List (Nat × Form) :=
  [(0, ⟨[(6, 2), (8, 2)], 0⟩), (1, ⟨[(6, 2), (8, 2)], 0⟩), (3, ⟨[(2, 2)], 0⟩),
    (4, ⟨[(2, 1), (6, 1), (8, 2)], 0⟩), (5, ⟨[(2, 1), (6, 1), (8, 2)], 0⟩),
    (7, ⟨[(2, 1), (6, 1)], 0⟩), (9, ⟨[(2, 2), (8, 1)], 0⟩)]

/-- **(F4) The example, solved** (calibration; ledger G1.rel, given S0.* and L.encoding;
proved in `CaseTyped.CentralTableCalibration`: `CentralTables.fixtureIndiscreteSolved_holds`): the
seven laws at the example, `m = 3`, are the solved form [Lean; found by hand, and checked by
evaluating these definitions on the `3^10` assignments before it was stated], as #540's
`CentralLaws.fixtureOneSolved`.
- The solved form reads the three free coordinates only, and the free and the solved coordinates
  are the ten, each once.
- At every assignment, the seven laws hold iff each solved coordinate equals its affine form of
  the free ones, in `Z/3`: *equations in `Z/3`* on both sides.
- Of every record, the seven laws hold iff the seven equations hold as written, between numbers
  below 3.

So a record of which the laws hold is a choice of the three free coordinates. -/
def fixtureIndiscreteSolved : Prop :=
  (∀ p ∈ indiscreteSolution, ∀ q ∈ p.2.terms, q.1 ∈ indiscreteFree) ∧
  (indiscreteFree ++ indiscreteSolution.map fun p => p.1).Nodup ∧
  (∀ i, i < 10 → i ∈ indiscreteFree ++ indiscreteSolution.map fun p => p.1) ∧
  (∀ a : Nat → Nat,
    (indiscrete 3).Laws a ↔ ∀ p ∈ indiscreteSolution, EqMod 3 (a p.1) (p.2.eval a)) ∧
  ∀ a : Nat → Nat, (indiscrete 3).IsRecord a →
    ((indiscrete 3).Laws a ↔
      a 0 = (2 * a 6 + 2 * a 8) % 3 ∧ a 1 = (2 * a 6 + 2 * a 8) % 3 ∧ a 3 = (2 * a 2) % 3 ∧
        a 4 = (a 2 + a 6 + 2 * a 8) % 3 ∧ a 5 = (a 2 + a 6 + 2 * a 8) % 3 ∧
        a 7 = (a 2 + a 6) % 3 ∧ a 9 = (2 * a 2 + a 8) % 3)

/-- **(F4) The example's admitted records** (calibration; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.CentralTableCalibration`:
`CentralTables.fixtureIndiscreteAdmitted_holds`): the compiled family of the example at `m = 3`
admits exactly 27 closed values [Lean; `3^3` by hand], listed without repetition; and at
every site the members of the guarded behaviour are, up to `≃_c`, the closed points of those 27
values, one class each. *Admission* in the first clause; *`≃_c`-classes* in the second, which is
#520's classification through #530, #535 and #540, and nothing new about the pole. -/
def fixtureIndiscreteAdmitted : Prop :=
  ∃ L : List (Term signature), L.Nodup ∧ L.length = 27 ∧
    (∀ v, GuardAdmitted (indiscrete 3).shape.sort
      ((indiscrete 3).shape.guards (indiscrete 3).constraints) v ↔ v ∈ L) ∧
    ∀ o : StableSite,
      (∀ v ∈ L, guardedBehaviour (indiscrete 3).shape.sort o
        ((indiscrete 3).shape.guards (indiscrete 3).constraints) (point o v)) ∧
      (∀ Φ, guardedBehaviour (indiscrete 3).shape.sort o
          ((indiscrete 3).shape.guards (indiscrete 3).constraints) Φ →
        ∃ v ∈ L, EquivC (Location.single o (indiscrete 3).shape.sort) Φ (point o v)) ∧
      ∀ v ∈ L, ∀ v' ∈ L,
        (EquivC (Location.single o (indiscrete 3).shape.sort) (point o v) (point o v') ↔ v = v')

/-- **(V3) The fixtures are well-formed and satisfy the strict laws** (calibration; ledger
G1.rel, given L.encoding; proved in `CaseTyped.CentralTableCalibration`:
`CentralTables.fixturesValid_holds`; the review of #540, item 3): #540's two fixtures,
`CentralLaws.fixtureOne` and `CentralLaws.fixtureTwo`, and the example at every modulus, by the
kernel's evaluation of the two tests. So these three are tables of a finite strict 2-groupoid
with a strict action on finite groupoids, as `WellFormed` and `StrictLaws` read those words.
#540's tables at two objects are its calibration's; their clause is
`CentralTables.fixtureTwoObjectsValid`, stated in `CaseTyped.CentralTableCalibration`. -/
def fixturesValid : Prop :=
  (WellFormed fixtureOne ∧ StrictLaws fixtureOne) ∧
  (WellFormed fixtureTwo ∧ StrictLaws fixtureTwo) ∧
  ∀ m : Nat, WellFormed (indiscrete m) ∧ StrictLaws (indiscrete m)

/-- **Defective tables** (calibration; ledger L.encoding; the review of #540, item 3: "can
silently erase a malformed composition/action lookup"): the example at `m = 3` with one entry of
the action on arrows changed. The image of the arrow `ab` under `s` is written `ab`, where it is
`ba`: an arrow that does not go between the images of the two ends. -/
def defective : Tables := { indiscrete 3 with arrowImages := [[0, 1, 2, 3], [3, 1, 1, 0]] }

/-- **(V4) A defective table is rejected, and what it would erase** (calibration; ledger G1.rel,
given S0.* and L.encoding; proved in `CaseTyped.CentralTableCalibration`:
`CentralTables.fixtureDefective_holds`; the review of #540, item 3): at `defective`,
- the tables are the example's but for one entry of the action on arrows;
- the lists have their lengths and ranges, the incidence test fails, *the validation rejects the
  tables*, and they are not well-formed: the image of `ab` under `s` does not start at the image
  of the source of `ab`;
- *#535's validation of the record's scopes accepts the generated system all the same*, and its
  checked compiler returns a family: the scopes are checked, the tables' entries are not;
- the functor instance at `(s, ab, ba)` is a listed index, and reads `c(A_s ba, A_s ab)` as
  `c(ab, ab)`, two arrows that are not composable: an unknown that is not well-typed, that the
  normalisation does not make zero and that is no coordinate, *read as the literal zero*;
- at the example the same instance reads `c(ab, ba)` there, a coordinate;
- so the instance's form loses a term: `b_s(ba) + b_s(ab) − c(ba, ab)` at `defective`, against
  `b_s(ba) + b_s(ab) − c(ba, ab) + c(ab, ba)` at the example, in `Z/3`.

This is the silent zero that `centralTables_noSilentZero` excludes at well-formed tables, and
that the validation prevents. Equalities of lists, of forms and of normal forms, to be computed
by the kernel; nothing about the pole. -/
def fixtureDefective : Prop :=
  (indiscrete 3).arrowImages = [[0, 1, 2, 3], [3, 2, 1, 0]] ∧
  defective.arrowImages = [[0, 1, 2, 3], [3, 1, 1, 0]] ∧
  { defective with arrowImages := (indiscrete 3).arrowImages } = indiscrete 3 ∧
  sized defective = true ∧ incident defective = false ∧ validate defective = false ∧
  ¬ WellFormed defective ∧
  defective.arrowOver 1 1 = true ∧
  defective.src (defective.actArr 1 1) ≠ defective.actObj 1 (defective.src 1) ∧
  defective.shape.validate defective.constraints = true ∧
  defective.shape.compileChecked defective.constraints =
    .ok (defective.shape.compile defective.constraints) ∧
  (1, 1, 2) ∈ defective.functorIndices ∧
  (functorReading defective 1 1 2).unknowns = [.b 1 2, .b 1 1, .b 1 0, .c 2 1, .c 1 1] ∧
  ¬ WellTyped defective (.c 1 1) ∧ ¬ Normalised defective (.c 1 1) ∧
  Unknown.c 1 1 ∉ defective.coordinates ∧ defective.read (.c 1 1) = Form.zero ∧
  (functorReading (indiscrete 3) 1 1 2).unknowns = [.b 1 2, .b 1 1, .b 1 0, .c 2 1, .c 1 2] ∧
  (indiscrete 3).read (.c 1 2) = Form.coord 0 ∧
  (defective.functorForm 1 1 2).normal 3 =
    (⟨[(3, 1), (2, 1), (1, -1)], 0⟩ : Form).normal 3 ∧
  ((indiscrete 3).functorForm 1 1 2).normal 3 =
    (⟨[(3, 1), (2, 1), (1, -1), (0, 1)], 0⟩ : Form).normal 3

end CentralTables

end TranscendentalSyntax.MLL.CaseTyped
