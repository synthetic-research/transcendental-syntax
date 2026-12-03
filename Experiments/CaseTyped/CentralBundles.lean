import Experiments.CaseTyped.CentralStrictMaps
import Experiments.CaseTyped.CentralTableProofs

/-!
# R_c⁺: the bundled checked interface of the central tables, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the statement-first specification of the
bundled checked interface that three reviews set: the review of #549 (review 6174340533, item 6),
the review of #553 (review 6175901374, item 5) and the review of #544 (review 6172458328, item 7).
Checked tables are a bundle with the proof of their well-formedness; a lookup of an unknown at
checked tables returns a typed result with its proof; maps between tables are typed carriers,
finite components on the declared ranges, with #549's `Commutes` and `Strict` as predicates on
them; and the reindexing along a carrier acts on finite codes and on admitted classes, with its
identity and its composition. Every target and every fixture is a `def … : Prop`, stated here
before any proof, and since **proved**, each by its `_holds` theorem: the targets in
`CaseTyped.CentralBundleProofs`, and the fixtures in `CaseTyped.CentralBundleCalibration`, which
nothing imports. None was found false, and the module's code is that of the commit that stated
it. No existing module or statement changes: the raw functions, #540's compiler, #544's
validation and readings and #543's restriction, stay as they are, usable on any tables. The
bundles add proofs; no raw definition changes.

**Four things are kept apart.**
- *What is supplied*: the tables, the maps and the coefficients `Z/m`; #540's, #543's, #544's and
  #549's definitions, used unchanged; and this module's bundle, lookup results, carriers and
  codes, supplied rows of the ledger.
- *What is checked*, each apart and each with its own decision: the tables' well-formedness,
  #544's `CentralTables.WellFormed`, decided by `CentralTables.validate`, which the bundle
  `Checked` carries and nothing else; #544's `CentralTables.StrictLaws`, decided by
  `CentralTables.validateStrict`, a hypothesis apart that no statement of this step takes; a
  positive modulus, a hypothesis apart that the statements on admitted classes take; and a
  carrier's `Commutes` and `Strict`, #549's predicates read on its components, decided by #549's
  tests.
- *What is derived*: the typed results' agreement with the raw reading; the carriers as the
  classes of #543's maps under agreement on the declared ranges; the reindexing on codes, its
  identity, its composition and the carriers' unit and associativity; and its action on admitted
  classes. About tables, lists and congruences.
- *What the pole gives*: the clause on members' classes, through #540's classification, which
  reads #520's theorems. Nothing about `P_sh` is stated again.

**What it defines.** All in the namespace `CentralBundles`.
- *Checked tables* (`Checked`): tables with the proof of `CentralTables.WellFormed`, and nothing
  more; the checked constructor `check`, from tables to a bundle when #544's validation passes.
  `StrictLaws` and a positive modulus are not in the bundle: no statement that takes the bundle
  needs them (the review of #553, item 5: "Keep WellFormed, StrictLaws and positive modulus
  separate").
- *Typed lookup results* (`LookupResult`): a coordinate `i`, with the proof that the unknown's slot
  is `i`; a legitimate zero, with the proofs that the unknown is well-typed and normalised; or
  invalid, with the proof that it is not well-typed. The lookup at checked tables
  (`Checked.lookup`) reads the raw slot, and where there is none decides the unknown's typing, so
  that each result carries its proof. It is not a Boolean check run before the raw zero
  convention: the raw reading gives the zero form at the legitimate zeros and at the invalid
  unknowns alike, and the lookup gives them different results.
- *Typed map carriers* (`Carrier`): four finite components, from the declared 1-cells, 2-cells,
  points and arrows of the source to those of the target; their total components
  (`Carrier.total`, by `extendByZero`), #543's map of tables that is `0` beyond the declared
  ranges; the identity carrier and the composite (`Carrier.identity`, `Carrier.comp`); #549's
  predicates read on the total components (`Carrier.Commutes`, `Carrier.Strict`); agreement of two
  maps of tables on the declared ranges (`Agree`); and the carrier of a map of tables that commutes
  (`Carrier.ofCommutes`).
- *Finite codes* (`Code`): the values of a record at the coordinates of the tables, the
  coordinates `j < n` with `n` their number; the code of a total assignment (`codeOf`); the total
  assignment of a code, `0` beyond the coordinates (`Code.toRecord`); an admitted code, whose value
  the compiled family admits (`Code.Admitted`); and the restriction of codes along a carrier
  (`Carrier.restrict`), #543's reindexing read on codes.

**Why finite components, and not the quotient.** The review of #549 offers two carriers: typed
finite components, or #543's four total `Nat → Nat` components "explicitly" quotiented by
agreement on the declared ranges. The finite components are chosen.
- The composite of two total maps is determined by their classes only when the first keeps the
  declared ranges; so the quotient would be taken of the maps that keep them, and its classes
  are exactly the finite components (`centralBundles_carriers`, its second and fifth clauses).
- On finite components the identity and the composite are those of functions, so that the unit
  and associativity laws are equalities of carriers that hold by definition, and no quotient type,
  no `Quot.sound` and no choice of representative enters.
- #549's predicates, stated on total maps, are read on the total components, which are `0` beyond
  the declared ranges; their dependence on agreement alone is a statement here
  (`centralBundles_carriers`, its fourth clause), at a source whose lists have their ranges.

**What it states.** Each is a `Prop`; none is proved here. All six are proved, each by its
`_holds` theorem, in `CaseTyped.CentralBundleProofs`, which also packages the strict carriers
between checked tables as a category (`CentralBundles.strictCategory`), from statements 4 and 5.
1. `centralBundles_checked` (item 1): the checked constructor succeeds iff the tables are
   well-formed, iff #544's validation passes, and keeps the tables; two bundles are equal iff
   their tables are; and every bundle is the constructor's result at its tables.
2. `centralBundles_lookup` (item 2): the lookup result is unique; it is a coordinate iff the raw
   slot is, iff the unknown is a coordinate, iff it is well-typed and not normalised; a legitimate
   zero iff it is well-typed and normalised; invalid iff it is not well-typed; the coordinate and
   zero cases read what the raw reading reads, the raw zero form standing at the legitimate zeros
   and the invalid unknowns alike; and at checked tables every unknown that an instance of the
   seven laws reads is a coordinate or a legitimate zero, never invalid.
3. `centralBundles_carriers` (item 3): a carrier's total components keep the declared ranges; two
   carriers are equal iff their total components agree on the declared ranges; #543's reindexing
   depends only on that agreement; at a source whose lists have their ranges, so do #549's
   `Commutes` and `Strict`; and the maps of tables that commute are, on the declared ranges, the
   total components of carriers that commute, one carrier each.
4. `centralBundles_identity` (item 4, the identity): the identity carrier's restriction is the
   identity on codes, at any tables; its reindexing is #543's identity's; on total assignments that
   reindexing is the identity on the declared coordinates and the constant `0` beyond, so it fixes
   exactly the assignments that vanish beyond the coordinates; and at checked tables the identity
   carrier is strict.
5. `centralBundles_comp` (item 4, the composition): the carriers' unit and associativity, as
   equalities of carriers; the composite carrier's total components are #543's composite on the
   declared ranges; and at a checked first source, carriers that commute compose, the reindexing of
   the composite is #530's `composeSources` of the two, through #549's (B3), and the restriction of
   codes along the composite is the composite of the restrictions; strict carriers compose.
6. `centralBundles_classes` (item 4, the classes): codes are the classes of total assignments
   under agreement on the coordinates, and the restriction of a total assignment has the
   restriction of its code for its code; the admitted codes are the codes of the records of which
   the seven laws hold, codes in range are determined by their values, and the admitted values are
   the values of the admitted codes; at every site, each member of the guarded behaviour is `≃_c`
   to the closed point of the value of one admitted code and of no other; and along strict
   carriers from checked tables with a positive modulus, admitted codes restrict to admitted codes,
   with the identity and the composition of the codes.

**The fixtures,** each a `Prop`, proved in `CaseTyped.CentralBundleCalibration`.
- `CentralBundles.fixtureIndependent` (item 1): the three conditions are independent, at three
  small tables, each checked apart.
- `CentralBundles.fixtureLookups` (item 2): at the review's example `CentralTables.indiscrete 3`, a
  coordinate, a legitimate zero and an invalid unknown, two of them read as the zero form; and the
  defective tables, which the checked constructor rejects.
- `CentralBundles.fixtureOutOfRange` (item 3): tables with a composite beyond the declared arrows,
  where #543's identity is strict and the identity carrier is not, though the two agree on the
  declared ranges; so the fourth clause of `centralBundles_carriers` needs the ranges.
- `CentralBundles.fixtureCodes` (item 4): #549's two tables `pathTables` and `parallelTables`,
  where the restriction along the composite of two identity carriers that do not commute is not
  the composite of the restrictions; and the identity's reindexing on a total assignment beyond
  the coordinates of `CentralTables.indiscrete 3`.

**The numbers, and their standing.** A number is [Lean] once its fixture's `_holds` theorem is
proved, and every number below now is. The fixtures' numbers are small and new, chosen by this
module's author: the coordinate `0` of `c(ab, ba)` at the review's example, its ten coordinates,
and the codes `1` and `0`. None is a reproduction's.

**Source contract.**
- The review of #549 (review 6174340533), item 6, l. 8: "Next bundle validated tables and typed
  map carriers (or explicitly quotient the four total Nat→Nat components by agreement on the
  declared ranges). Identity reindexing is identity on declared coordinates, not on arbitrary
  total Nat→Nat assignments; beyond arity it is constant zero. State functoriality on finite
  codes/classes, with identity and composition there. Use typed lookup results distinguishing a
  coordinate, normalized zero and invalid arguments; do not conflate well-formedness with strict
  category/groupoid/action laws. For actual H8-13 categorical interpretation require both, plus a
  positive modulus. Keep the map predicate distinct from the seven laws on coefficient records."
- The review of #553 (review 6175901374), item 5, l. 7: "proceed to the already planned bundled
  checked tables and finite typed maps (or range-agreement quotient), with typed lookup
  distinguishing coordinate, normalized zero and invalid input; identity/composition on finite
  codes and admitted classes. Keep WellFormed, StrictLaws and positive modulus separate."
- The review of #544 (review 6172458328), item 7, l. 17: "A checked table bundle should expose
  typed lookup results (coordinate, legitimate normalized zero, invalid) or proof-backed reads,
  not merely rerun Boolean checks before returning the same unchecked zero convention. Keep raw
  all-table compiler results usable." Its item 1, l. 5: "StrictLaws alone is not a certificate
  of well-formedness … For a canonical checked constructor require both checks (and positive
  modulus for the intended finite cyclic coefficient interpretation, separately from structural
  validity)." The later reviews keep the three apart, and so does this module.
- The review of #543 (review 6172297401), item 6, l. 15: "Identity is extensional on actual
  coordinates, not the identity Nat→FieldSource off shape. Do not call Respects alone a category
  with strictly functorial reindexing"; item 8, l. 19: "do not add more unvalidated endpoint APIs
  before it", so the lookup is the bundle's. The review of #535 (review 6166690965), item 5, as
  `CaseTyped.CentralRestriction` quotes it: "For a future category of typed record maps use
  finite-coordinate extensional equality (ρ is currently Nat→FieldSource and off-shape readings
  are irrelevant), and distinguish syntactic maps from their action on allowed records".
- H8-15 (#58 record 7342327667), §c, l. 31: "Strict σ:Δ→Γ pulls back c,b,z,t by coordinate
  reindexing … gives strict composition of restrictions on record values." A hand statement,
  taken as written.
- `CaseTyped.CentralLaws` (#540): `Tables` (ll. 424–469), `Tables.coordinates` (ll. 629–630),
  `Tables.slot` (l. 634), `Tables.read` (ll. 639–642), `Tables.value` (ll. 646–649),
  `Tables.IsRecord` (ll. 677–678), `Tables.shape` (l. 682), `Tables.Laws` (ll. 933–935).
- `CaseTyped.CentralTables` (#544): `Sized` (ll. 278–289), `WellFormed` (l. 387), `validate`
  (l. 393), `StrictLaws` (ll. 601–603), `validateStrict` (ll. 607–609), `WellTyped`
  (ll. 625–630), `Normalised` (ll. 637–641), `Reading` and its unknowns (ll. 647–675), `readings`
  (ll. 736–743), `centralTables_noSilentZero` (ll. 801–818), `indiscrete` (ll. 841–863) and
  `defective` (l. 1177). `CaseTyped.CentralTableProofs`: `validate_iff`, the decidability of
  `WellTyped` and `normalised_of_not_mem`, read by two definitions here.
- `CaseTyped.CentralRestriction` (#543): `TableMap` (ll. 242–250), `TableMap.identity` and
  `TableMap.comp` (ll. 256–262), `TableMap.onUnknown` (ll. 266–270), `TableMap.images` and
  `TableMap.reindex` (ll. 276–288).
- `CaseTyped.CentralStrictMaps` (#549): `Commutes` (ll. 298–325), `Strict` (l. 369),
  `centralStrictMaps_comp`, its (B3) (ll. 612–620), `centralStrictMaps_laws`, its (R1)
  (ll. 636–647), `centralStrictMaps_classes`, its (R3) (ll. 709–732), and the fixtures' tables
  `pathTables` (ll. 772–794), `parallelTables` (l. 798) and `oneLoop` (ll. 871–893), and
  `noCells` (ll. 938–960).
- `CaseTyped.ConstraintCompiler` (#530): `FieldSource` (ll. 483–487), `readThrough` (ll. 492–495)
  and `composeSources` (ll. 550–553).

**What is not claimed.**
- Any proof of a target here. Two definitions read lemmas of #544's proofs, as #535's checked
  constructor reads its own: see the imports.
- That checked tables are a strict 2-groupoid with a strict action, or that a strict carrier is a
  strict 2-functor. `WellFormed` is no strict law, and `StrictLaws` certifies no well-formedness;
  `Strict` is #549's decidable predicate on a map, compared with no formal definition; and
  `Respects` alone is no category. *H8-13's reading needs both checks and a positive modulus, and
  this step gives no such reading*: no statement here takes `StrictLaws`.
- Any comparison with pseudofunctors, with the total Grothendieck 2-groupoid or with H8-13, which
  is the next step; anything about icons, whose equivalence is a comparison apart from `EquivC`;
  and a selector builder, or anything new about selectors.
- That the reindexing is the identity on total assignments: it is the identity on codes, and on
  total assignments the identity on the declared coordinates and the constant `0` beyond.
- That the composite of any two carriers restricts codes as the composite of the restrictions:
  the composition takes carriers that commute and a checked first source, and fails without them
  (`CentralBundles.fixtureCodes`).
- A quotient type, a category of records or of record maps, or a functor: codes are a type of
  functions on the coordinates, and their classes are stated, not formed.
- The converse of the restriction of admitted classes: a code admitted at the source need not be
  the restriction of one admitted at the target (#543's `CentralRestriction.fixtureNotConverse`).
- The coefficients are the cyclic `Z/m`, which is called no field; the reading as records over the
  group `Z/m` is for `m > 0`.
- Nothing about dependent or higher types, identity types or univalence.

**Choices made here,** where the sources leave something open.
- *Finite components* for the carriers, for the reasons above.
- *The bundle carries `WellFormed` alone*, and `StrictLaws` and a positive modulus are hypotheses
  apart: "no bundle should require more than the statements that use it need". A statement that
  needs only the ranges, `Sized`, takes a checked bundle where its subject is a checked table, and
  says which part it reads.
- *The lookup is the bundle's* (`Checked.lookup`), as the review of #543 asks that no unvalidated
  API be added; its result type is indexed by the raw tables, so that it can state its proofs.
- *A coordinate carries its slot*, the raw reading's own index, so that the agreement with the raw
  reading is read off the proof; that the unknown is well-typed and not normalised is derived.
- *Codes have values in `Nat`*, and a code in range is the code of a record, `Tables.IsRecord`;
  the codes of records are the codes "in range" of #549's (R3).
- *Admission of a code is the compiled family's*, `GuardAdmitted` of its value, as #540's (T4)
  reads admission; that it is the seven laws of a record is a statement.
- *The carriers' total components are `0` beyond the declared ranges*, as an entry beyond a table
  is `0` in #540's tables. So the identity carrier's total components are not #543's identity map
  of tables, which is the identity on all numbers; the two agree on the declared ranges.
- *(B3) is #549's*, read on carriers: the composite carrier's total components agree with #543's
  composite on the declared ranges, and the reindexing depends on nothing else.

**Choice.** No declaration of this module uses `Classical.choice`: the definitions are
computations on lists, numbers and finite functions, and the statements are `Prop`s.

**Ledger** (plan §4). Scope: base. Supplied here: the bundle and its constructor, the lookup
results and the lookup, the carriers with their total components, identity, composite,
predicates and the carrier of a map that commutes, agreement on the declared ranges, and the
codes with their restriction and admission (L.encoding). Generated here, each stated here and
proved in `CaseTyped.CentralBundleProofs` (lean proved), none a target row, since in the base
scope target rows stand only in `CaseTyped.Targets`: the six statements (G1.rel, given
L.encoding; given S0.* and L.encoding for the classes, on admission and members). Calibration:
the fixtures' tables and carriers (L.encoding; lean target, as #540's fixture data), and the four
fixtures (G1.rel, given L.encoding; lean proved, in `CaseTyped.CentralBundleCalibration`).

**Imports.** `CaseTyped.CentralStrictMaps`, #549's specification, for `Commutes` and `Strict`,
and through it #543's maps of tables and reindexing, #544's validation, kinds of unknown and
readings, #540's tables and #530's maps of records. `CaseTyped.CentralTableProofs`, #544's proofs,
for what two definitions need and nothing else, as #535's specification reads its proofs for its
checked constructor: `check` turns the validation into the proof of `WellFormed` by
`CentralTables.validate_iff`, and `Checked.lookup` decides `WellTyped` and gives a legitimate
zero its proof of `Normalised` by `CentralTables.normalised_of_not_mem`. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralBundles

open CentralLaws CentralRestriction CentralTables

/-! ## 1. Checked tables -/

/-- **Checked tables** (supplied; ledger L.encoding; the review of #549, review 6174340533, item 6:
"Next bundle validated tables"; the review of #553, review 6175901374, item 5: "Keep WellFormed,
StrictLaws and positive modulus separate"): supplied tables with the proof of #544's
`CentralTables.WellFormed`, their lengths, ranges and incidence. Nothing more: the strict laws
and a positive modulus are hypotheses apart. The tables are the raw ones, and every raw function
reads them as before. -/
structure Checked where
  /-- The supplied tables. -/
  tables : Tables
  /-- Their well-formedness, #544's. -/
  wellFormed : WellFormed tables

/-- **The checked constructor** (supplied; ledger L.encoding; the review of #544, review
6172458328, item 1: "For a canonical checked constructor require both checks …", which the later
reviews keep apart): the bundle of the tables when #544's validation `CentralTables.validate`
passes, its proof read off the validation by `CentralTables.validate_iff`; and none otherwise. It
reads the tables only: not the strict laws, not the modulus. -/
def check (T : Tables) : Option Checked :=
  if h : validate T = true then some ⟨T, (validate_iff T).mp h⟩ else none

/-! ## 2. Typed lookup results -/

/-- **A typed lookup result** (supplied; ledger L.encoding; the review of #544, item 7: "typed
lookup results (coordinate, legitimate normalized zero, invalid)"; the review of #549, item 6):
one of three, each with its proof.
- *A coordinate*, the `i`-th, with the proof that the unknown's slot is `i`: it is what the raw
  reading reads, the form of the coordinate `i`.
- *A legitimate zero*, with the proofs that the unknown is well-typed and that H8-15b's
  normalisation makes it zero.
- *Invalid*, with the proof that the unknown is not well-typed.

The raw reading gives the zero form at the last two alike; a result tells them apart. -/
inductive LookupResult (T : Tables) (x : Unknown) : Type where
  /-- The coordinate `i`: the unknown's slot is `i`. -/
  | coordinate (i : Nat) (slot : T.slot x = some i)
  /-- A legitimate zero: a well-typed unknown that the normalisation makes zero. -/
  | zero (typed : WellTyped T x) (normalised : Normalised T x)
  /-- Invalid: an unknown that is not well-typed. -/
  | invalid (illTyped : ¬ WellTyped T x)

/-- **The typed lookup at checked tables** (supplied; ledger L.encoding; the review of #544, item 7:
"A checked table bundle should expose typed lookup results … not merely rerun Boolean checks
before returning the same unchecked zero convention"): the raw slot, as a coordinate with its
proof; and, where the unknown has none, a legitimate zero when it is well-typed, with the proof
that it is normalised (`CentralTables.normalised_of_not_mem`), and invalid otherwise. The bundle's,
as the review of #543 asks that no unvalidated API be added. -/
def Checked.lookup (C : Checked) (x : Unknown) : LookupResult C.tables x :=
  match h : C.tables.slot x with
  | some i => .coordinate i h
  | none =>
      if hx : WellTyped C.tables x then
        .zero hx (normalised_of_not_mem hx (position_eq_none_iff.mp h))
      else .invalid hx

/-! ## 3. Typed map carriers -/

/-- **A typed map carrier** (supplied; ledger L.encoding; the review of #549, item 6: "typed map
carriers"; the review of #553, item 5: "finite typed maps"): where each declared 1-cell, 2-cell,
point and arrow of `Δ` goes among those of `Γ`, four finite components. It is supplied data: that
it commutes with the tables, or is strict, is a predicate on it (`Carrier.Commutes`,
`Carrier.Strict`), apart from the seven laws on records. -/
structure Carrier (Δ Γ : Tables) where
  /-- The image of each declared 1-cell. -/
  one : Fin Δ.cells1 → Fin Γ.cells1
  /-- The image of each declared 2-cell. -/
  two : Fin Δ.cells2 → Fin Γ.cells2
  /-- The image of each declared point. -/
  point : Fin Δ.points → Fin Γ.points
  /-- The image of each declared arrow. -/
  arrow : Fin Δ.arrows → Fin Γ.arrows

/-- **A finite component, extended by `0`** (supplied; ledger L.encoding): the component at the
numbers below `n`, and `0` beyond, as an entry beyond a table is `0` in #540's tables. -/
def extendByZero {n m : Nat} (f : Fin n → Fin m) (u : Nat) : Nat :=
  if h : u < n then (f ⟨u, h⟩).val else 0

/-- **Two maps of tables agree on the declared ranges** (supplied; ledger L.encoding; the review of
#549, item 6: "explicitly quotient the four total Nat→Nat components by agreement on the
declared ranges"): at every declared 1-cell, 2-cell, point and arrow of `Δ`. -/
def Agree (Δ : Tables) (σ σ' : TableMap) : Prop :=
  (∀ u, u < Δ.cells1 → σ.one u = σ'.one u) ∧ (∀ θ, θ < Δ.cells2 → σ.two θ = σ'.two θ) ∧
    (∀ p, p < Δ.points → σ.point p = σ'.point p) ∧ ∀ h, h < Δ.arrows → σ.arrow h = σ'.arrow h

namespace Carrier

variable {Ε Δ Γ : Tables}

/-- **The total components of a carrier** (supplied; ledger L.encoding): #543's map of tables
whose four functions are the carrier's components, extended by `0` beyond the declared
ranges. -/
def total (φ : Carrier Δ Γ) : TableMap :=
  ⟨extendByZero φ.one, extendByZero φ.two, extendByZero φ.point, extendByZero φ.arrow⟩

/-- **The identity carrier** (supplied; ledger L.encoding; the review of #549, item 6: "Identity
reindexing is identity on declared coordinates"): every declared cell to itself. -/
def identity (T : Tables) : Carrier T T :=
  ⟨fun u => u, fun θ => θ, fun p => p, fun h => h⟩

/-- **The composite of two carriers** (supplied; ledger L.encoding; H8-15c, l. 31, "strict
composition"): `ψ` after `φ`, component by component, as #543's `TableMap.comp`. -/
def comp (ψ : Carrier Δ Γ) (φ : Carrier Ε Δ) : Carrier Ε Γ :=
  ⟨fun u => ψ.one (φ.one u), fun θ => ψ.two (φ.two θ), fun p => ψ.point (φ.point p),
    fun h => ψ.arrow (φ.arrow h)⟩

/-- **A carrier commutes with the tables** (supplied; ledger L.encoding; the review of #549,
item 6: "Keep the map predicate distinct from the seven laws on coefficient records"): #549's
`CentralStrictMaps.Commutes` of its total components. A predicate on the carrier, about the
tables and the map; it reads no record. -/
def Commutes (φ : Carrier Δ Γ) : Prop := CentralStrictMaps.Commutes φ.total Δ Γ

/-- **A strict carrier** (supplied; ledger L.encoding; the review of #549, item 6): #549's
`CentralStrictMaps.Strict` of its total components, `Commutes` with one modulus. A predicate on the
carrier, apart from the seven laws on records; it is no strict 2-functor. -/
def Strict (φ : Carrier Δ Γ) : Prop := CentralStrictMaps.Strict φ.total Δ Γ

/-- **The carrier of a map of tables that commutes** (supplied; ledger L.encoding): the map's
values at the declared cells, which the first four clauses of `CentralStrictMaps.Commutes` put in
the declared ranges of the target. -/
def ofCommutes (σ : TableMap) (h : CentralStrictMaps.Commutes σ Δ Γ) : Carrier Δ Γ :=
  ⟨fun u => ⟨σ.one u, h.1 u u.2⟩, fun θ => ⟨σ.two θ, h.2.1 θ θ.2⟩,
    fun p => ⟨σ.point p, h.2.2.1 p p.2⟩, fun a => ⟨σ.arrow a, h.2.2.2.1 a a.2⟩⟩

end Carrier

/-! ## 4. Finite codes, and the restriction along a carrier -/

/-- **A finite code** (supplied; ledger L.encoding; the review of #549, item 6: "State
functoriality on finite codes/classes"): the values of a record at the coordinates of the tables,
the coordinates `j < n` with `n` their number. A code in range is the code of a record
(`Tables.IsRecord`). -/
def Code (T : Tables) : Type := Fin T.coordinates.length → Nat

/-- **The code of a total assignment** (supplied; ledger L.encoding): its values at the
coordinates. -/
def codeOf (T : Tables) (a : Nat → Nat) : Code T := fun j => a j.val

/-- **The total assignment of a code** (supplied; ledger L.encoding): the code at the coordinates,
and `0` beyond them. -/
def Code.toRecord {T : Tables} (c : Code T) : Nat → Nat := fun i =>
  if h : i < T.coordinates.length then c ⟨i, h⟩ else 0

/-- **An admitted code** (supplied; ledger L.encoding; the review of #553, item 5: "admitted
classes"): the compiled family admits its value, as #540's (T4) reads admission. -/
def Code.Admitted {T : Tables} (c : Code T) : Prop :=
  GuardAdmitted T.shape.sort (T.shape.guards T.constraints) (T.shape.value c.toRecord)

/-- **The restriction of a code along a carrier** (supplied; ledger L.encoding; H8-15c, l. 31:
"pulls back c,b,z,t by coordinate reindexing"; the review of #549, item 6): the code of the total
assignment of a code of `Γ`, read through #543's reindexing of the carrier's total components. -/
def Carrier.restrict {Δ Γ : Tables} (φ : Carrier Δ Γ) (c : Code Γ) : Code Δ :=
  codeOf Δ (readThrough (φ.total.reindex Δ Γ) c.toRecord)

end CentralBundles

/-! ## The statements

Each is a `Prop`, stated here before any proof; `CaseTyped.CentralBundleProofs` proves them, each
by its `_holds` theorem. Each says which equality it proves. -/

section Statements

open CentralLaws CentralRestriction CentralTables CentralStrictMaps CentralBundles

/-- **(1) Checked tables** (generated; ledger G1.rel, given L.encoding; proved in
`CaseTyped.CentralBundleProofs`: `centralBundles_checked_holds`; the review of #549, review
6174340533, item 6; the review of #553, review 6175901374, item 5):
- for every tables, the checked constructor returns a bundle whose tables are the supplied ones,
  *an equality of tables*; it returns one iff the tables are well-formed, iff #544's validation
  passes;
- two bundles are equal iff their tables are, *an equality of bundles*: the bundle adds a proof
  and no data;
- and every bundle is the constructor's result at its tables.

About the supplied lists only. `StrictLaws` and a positive modulus enter nowhere: they are decided
apart, by #544's `validateStrict` and by comparing the modulus with `0`. -/
def centralBundles_checked : Prop :=
  (∀ T : Tables,
    (∀ C : Checked, check T = some C → C.tables = T) ∧
    ((∃ C, check T = some C) ↔ WellFormed T) ∧
    ((∃ C, check T = some C) ↔ validate T = true)) ∧
  (∀ C C' : Checked, C = C' ↔ C.tables = C'.tables) ∧
  ∀ C : Checked, check C.tables = some C

/-- **(2) Typed lookup results** (generated; ledger G1.rel, given L.encoding; proved in
`CaseTyped.CentralBundleProofs`: `centralBundles_lookup_holds`; the review of #544, review
6172458328, item 7; the review of #549, item 6): for every checked tables and every unknown,
- *the result is unique*: any two lookup results of the unknown are equal, *an equality of
  results*;
- *a coordinate*: the lookup is the coordinate `i` iff the raw slot is `i`; it is a coordinate iff
  the unknown is one of the coordinates (#540's list), iff it is well-typed and not normalised
  (#544's `mem_coordinates_iff`);
- *a legitimate zero*: iff the unknown is well-typed and normalised;
- *invalid*: iff the unknown is not well-typed, exactly the ill-typed case;
- *what the raw reading reads*: at the coordinate `i`, the form of the coordinate `i` and the value
  at `i`; and the raw reading is the zero form iff the lookup is a legitimate zero or invalid, the
  two cases that the raw reading does not tell apart (#544's no silent zero), where every value
  is `0`;
- *and the reads of the laws*: an unknown that an instance of the seven laws reads, in #544's
  readings, looks up to a coordinate or a legitimate zero, never to invalid: the reads of checked
  tables carry their proofs.

Equalities of forms, of integers and of results. The last clause reads the bundle's
well-formedness; the others hold by the result's proofs. -/
def centralBundles_lookup : Prop :=
  ∀ (C : Checked) (x : Unknown),
    (∀ l l' : LookupResult C.tables x, l = l') ∧
    (∀ i, (∃ h, C.lookup x = .coordinate i h) ↔ C.tables.slot x = some i) ∧
    ((∃ i h, C.lookup x = .coordinate i h) ↔ x ∈ C.tables.coordinates) ∧
    ((∃ i h, C.lookup x = .coordinate i h) ↔ WellTyped C.tables x ∧ ¬ Normalised C.tables x) ∧
    ((∃ h h', C.lookup x = .zero h h') ↔ WellTyped C.tables x ∧ Normalised C.tables x) ∧
    ((∃ h, C.lookup x = .invalid h) ↔ ¬ WellTyped C.tables x) ∧
    (∀ i h, C.lookup x = .coordinate i h →
      C.tables.read x = Form.coord i ∧ ∀ a : Nat → Nat, C.tables.value a x = (a i : Int)) ∧
    (C.tables.read x = Form.zero ↔
      (∃ h h', C.lookup x = .zero h h') ∨ ∃ h, C.lookup x = .invalid h) ∧
    (((∃ h h', C.lookup x = .zero h h') ∨ ∃ h, C.lookup x = .invalid h) →
      ∀ a : Nat → Nat, C.tables.value a x = 0) ∧
    ((∃ r ∈ readings C.tables, x ∈ r.unknowns) →
      (∃ i h, C.lookup x = .coordinate i h) ∨ ∃ h h', C.lookup x = .zero h h')

/-- **(3) Typed map carriers** (generated; ledger G1.rel, given L.encoding; proved in
`CaseTyped.CentralBundleProofs`: `centralBundles_carriers_holds`; the review of #549, item 6:
"typed map carriers (or explicitly quotient the four total Nat→Nat components by agreement on the
declared ranges)"; the review of #553, item 5): for every two tables `Δ` and `Γ`,
- a carrier's total components keep the declared ranges, the first four clauses of #549's
  `Commutes`;
- two carriers are equal iff their total components agree on the declared ranges, *an equality of
  carriers*;
- #543's reindexing depends only on agreement on the declared ranges, *an equality of functions*:
  it reads the map at the coordinates' indices, which are declared;
- at a source whose lists have their ranges, #549's `Commutes` and `Strict` depend only on that
  agreement: the map is read at declared cells and at the results of the source's operations
  there, which are declared;
- a map of tables that commutes agrees on the declared ranges with the total components of its
  carrier, which commutes, and is strict when the map is, at such a source;
- and a carrier that commutes is the carrier of its total components, *an equality of carriers*.

So the carriers that commute are the classes, under agreement on the declared ranges, of #549's
maps that commute, one carrier each, and `Commutes` and `Strict` are predicates on the classes:
the quotient that the review offers, without a quotient type. No record enters: the map
predicates are apart from the seven laws on records. -/
def centralBundles_carriers : Prop :=
  ∀ Δ Γ : Tables,
    (∀ φ : Carrier Δ Γ,
      (∀ u, u < Δ.cells1 → φ.total.one u < Γ.cells1) ∧
      (∀ θ, θ < Δ.cells2 → φ.total.two θ < Γ.cells2) ∧
      (∀ p, p < Δ.points → φ.total.point p < Γ.points) ∧
      ∀ h, h < Δ.arrows → φ.total.arrow h < Γ.arrows) ∧
    (∀ φ φ' : Carrier Δ Γ, φ = φ' ↔ Agree Δ φ.total φ'.total) ∧
    (∀ σ σ' : TableMap, Agree Δ σ σ' → σ.reindex Δ Γ = σ'.reindex Δ Γ) ∧
    (Sized Δ → ∀ σ σ' : TableMap, Agree Δ σ σ' →
      (Commutes σ Δ Γ ↔ Commutes σ' Δ Γ) ∧ (Strict σ Δ Γ ↔ Strict σ' Δ Γ)) ∧
    (∀ (σ : TableMap) (h : Commutes σ Δ Γ), Agree Δ (Carrier.ofCommutes σ h).total σ ∧
      (Sized Δ → (Carrier.ofCommutes σ h).Commutes ∧
        (Strict σ Δ Γ → (Carrier.ofCommutes σ h).Strict))) ∧
    ∀ (φ : Carrier Δ Γ) (h : φ.Commutes), Carrier.ofCommutes φ.total h = φ

/-- **(4) The identity, on codes** (generated; ledger G1.rel, given L.encoding; proved in
`CaseTyped.CentralBundleProofs`: `centralBundles_identity_holds`; the review of #549, item 6:
"Identity reindexing is identity on declared coordinates, not on arbitrary total Nat→Nat
assignments; beyond arity it is constant zero"):
- for every tables, the restriction along the identity carrier is the identity on codes, *an
  equality of codes*, with no hypothesis: a coordinate's indices are declared cells;
- the identity carrier's reindexing is #543's identity's, *an equality of functions*;
- beyond the coordinates #543's identity's reindexing is the constant `0`, and a total assignment
  read through it is its own code's total assignment, the assignment on the declared coordinates
  and `0` beyond, *an equality of functions on `Nat`*; so it is fixed iff it vanishes beyond the
  coordinates;
- and the identity carrier of checked tables is strict. Only the ranges are read: the identity
  carrier is `0` beyond them, and at tables without them it need not be strict
  (`CentralBundles.fixtureOutOfRange`), where #543's identity is.

The identity on admitted classes is the identity on codes. -/
def centralBundles_identity : Prop :=
  (∀ T : Tables,
    (∀ c : Code T, (Carrier.identity T).restrict c = c) ∧
    (Carrier.identity T).total.reindex T T = TableMap.identity.reindex T T ∧
    (∀ j, T.coordinates.length ≤ j → TableMap.identity.reindex T T j = .const 0) ∧
    (∀ a : Nat → Nat, readThrough (TableMap.identity.reindex T T) a = (codeOf T a).toRecord) ∧
    ∀ a : Nat → Nat, readThrough (TableMap.identity.reindex T T) a = a ↔
      ∀ j, T.coordinates.length ≤ j → a j = 0) ∧
  ∀ C : Checked, (Carrier.identity C.tables).Strict

/-- **(5) The composition, on carriers and on codes** (generated; ledger G1.rel, given
L.encoding; proved in `CaseTyped.CentralBundleProofs`: `centralBundles_comp_holds`; H8-15c, l. 31:
"gives strict composition of restrictions on record values"; the review of #549, item 6: "State
functoriality on finite codes/classes, with identity and composition there"):
- for carriers `φ : Ε → Δ`, `ψ : Δ → Γ` and `χ : Γ → Λ` between any tables, the identity carriers
  are units of the composition and the composition is associative, *equalities of carriers*, by
  definition; and the composite's total components are #543's composite of the two on the declared
  ranges;
- at a checked first source, for carriers that commute between checked tables: the composite
  commutes; its reindexing is #530's `composeSources` of the two, *an equality of functions*,
  #549's (B3) read on carriers; and the restriction of codes along the composite is the
  restriction along `ψ`, then along `φ`, *an equality of codes*;
- and at a checked first source the composite of two strict carriers is strict.

The composition on codes takes carriers that commute: at #549's two tables `pathTables` and
`parallelTables`, which are not well-formed, two identity carriers that do not commute fail it
(`CentralBundles.fixtureCodes`). Only the first source's ranges are read. -/
def centralBundles_comp : Prop :=
  (∀ (Ε Δ Γ Λ : Tables) (φ : Carrier Ε Δ) (ψ : Carrier Δ Γ) (χ : Carrier Γ Λ),
    (Carrier.identity Δ).comp φ = φ ∧ φ.comp (Carrier.identity Ε) = φ ∧
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) ∧
    Agree Ε (ψ.comp φ).total (ψ.total.comp φ.total)) ∧
  ∀ (Ε Δ Γ : Checked) (φ : Carrier Ε.tables Δ.tables) (ψ : Carrier Δ.tables Γ.tables),
    (φ.Commutes → ψ.Commutes →
      (ψ.comp φ).Commutes ∧
      (ψ.comp φ).total.reindex Ε.tables Γ.tables =
        composeSources (φ.total.reindex Ε.tables Δ.tables) (ψ.total.reindex Δ.tables Γ.tables) ∧
      ∀ c : Code Γ.tables, (ψ.comp φ).restrict c = φ.restrict (ψ.restrict c)) ∧
    (φ.Strict → ψ.Strict → (ψ.comp φ).Strict)

/-- **(6) Codes and admitted classes** (generated; ledger G1.rel, given S0.* and L.encoding;
proved in `CaseTyped.CentralBundleProofs`: `centralBundles_classes_holds`; the review of #553,
item 5: "identity/composition on finite codes and admitted classes"; the review of #543, review
6172297401, item 5: "coordinatewise equality of in-range codes"):
- *codes are classes of total assignments*: two total assignments have one code iff they agree at
  every coordinate; and along any carrier, the code of a total assignment's restriction (#543's
  reindexing) is the restriction of its code, *an equality of codes*;
- *admitted codes*: a code is admitted iff its total assignment is a record of which the seven laws
  hold; two codes in range are equal iff their values are, *an equality of closed values*; and the
  admitted values are the values of the admitted codes;
- *members' classes*: at every site, each member of the guarded behaviour, raw ones included, is
  `≃_c` to the closed point of the value of one admitted code, and of no other;
- *the restriction of admitted classes*: along a strict carrier from checked tables with a positive
  modulus, an admitted code restricts to an admitted code; and along two strict carriers between
  checked tables, the first source's modulus positive, the restriction of an admitted code along
  the composite is admitted, and is the restriction along `ψ`, then along `φ`.

The identity on admitted classes is `centralBundles_identity`'s on codes. The restriction goes one
way: an admitted code of the source need not be a restriction (#543's `fixtureNotConverse`).
*What the pole gives is #520's*, through #540's classification, in the clause on members; the
other clauses read admission, #540's (T4). -/
def centralBundles_classes : Prop :=
  (∀ (T : Tables) (a a' : Nat → Nat),
    codeOf T a = codeOf T a' ↔ ∀ i, i < T.coordinates.length → a i = a' i) ∧
  (∀ (Δ Γ : Tables) (φ : Carrier Δ Γ) (a : Nat → Nat),
    codeOf Δ (readThrough (φ.total.reindex Δ Γ) a) = φ.restrict (codeOf Γ a)) ∧
  (∀ (T : Tables) (c : Code T), c.Admitted ↔ T.IsRecord c.toRecord ∧ T.Laws c.toRecord) ∧
  (∀ (T : Tables) (c c' : Code T), T.IsRecord c.toRecord → T.IsRecord c'.toRecord →
    (T.shape.value c.toRecord = T.shape.value c'.toRecord ↔ c = c')) ∧
  (∀ (T : Tables) (v : Term signature),
    GuardAdmitted T.shape.sort (T.shape.guards T.constraints) v ↔
      ∃ c : Code T, c.Admitted ∧ T.shape.value c.toRecord = v) ∧
  (∀ (T : Tables) (o : StableSite) (Φ : RawConstellation signature),
    guardedBehaviour T.shape.sort o (T.shape.guards T.constraints) Φ →
      ∃ c : Code T, c.Admitted ∧
        EquivC (Location.single o T.shape.sort) Φ (point o (T.shape.value c.toRecord)) ∧
        ∀ c' : Code T, c'.Admitted →
          EquivC (Location.single o T.shape.sort) Φ (point o (T.shape.value c'.toRecord)) →
            c' = c) ∧
  (∀ (Δ Γ : Checked) (φ : Carrier Δ.tables Γ.tables), φ.Strict → 0 < Δ.tables.modulus →
    ∀ c : Code Γ.tables, c.Admitted → (φ.restrict c).Admitted) ∧
  ∀ (Ε Δ Γ : Checked) (φ : Carrier Ε.tables Δ.tables) (ψ : Carrier Δ.tables Γ.tables),
    φ.Strict → ψ.Strict → 0 < Ε.tables.modulus → ∀ c : Code Γ.tables, c.Admitted →
      ((ψ.comp φ).restrict c).Admitted ∧ (ψ.comp φ).restrict c = φ.restrict (ψ.restrict c)

end Statements

/-! ## The fixtures (calibration)

The tables are data; each fixture is a `Prop`, stated here and proved in
`CaseTyped.CentralBundleCalibration`, which nothing imports. Each says which equalities it
states. -/

namespace CentralBundles

open CentralLaws CentralRestriction CentralTables CentralStrictMaps

/-- **One loop that is idempotent** (calibration; ledger L.encoding): #549's `oneLoop`, with the
loop composed with itself giving the loop: one object, one point, the identity arrow `0` and the
loop `1`, `1` after `1` being `1`. The fibre is a monoid with no inverse for `1`. `m = 3`. -/
def idempotentLoop : Tables := { CentralStrictMaps.oneLoop with composites := [[0, 1], [1, 1]] }

/-- **No cell, and an extra entry** (calibration; ledger L.encoding): #549's `noCells`, with one
source object listed for a 1-cell that the tables do not declare. `m = 3`. -/
def extraEntry : Tables := { CentralStrictMaps.noCells with sources1 := [0] }

/-- **One loop, at the modulus `0`** (calibration; ledger L.encoding): #549's `oneLoop` with
`m = 0`. -/
def oneLoopModulusZero : Tables := { CentralStrictMaps.oneLoop with modulus := 0 }

/-- **(1) The three conditions are independent** (calibration; ledger G1.rel, given L.encoding;
proved in `CaseTyped.CentralBundleCalibration`: `CentralBundles.fixtureIndependent_holds`; the
review of #549, item 6: "do not conflate well-formedness with strict category/groupoid/action
laws"; the review of #553, item 5: "Keep WellFormed, StrictLaws and positive modulus separate"),
each checked apart by its own test:
- `idempotentLoop` is well-formed with a positive modulus, and fails the strict laws: its loop has
  no inverse; the checked constructor accepts it;
- `extraEntry` satisfies the strict laws, vacuously, with a positive modulus, and is not
  well-formed: a list is longer than declared; the checked constructor rejects it;
- `oneLoopModulusZero` is well-formed and satisfies the strict laws, at the modulus `0`.

So none of the three implies another: `StrictLaws` certifies no well-formedness, well-formedness
is no strict law, and neither gives a positive modulus. *Equalities of booleans and of numbers.* -/
def fixtureIndependent : Prop :=
  (validate idempotentLoop = true ∧ validateStrict idempotentLoop = false ∧
    WellFormed idempotentLoop ∧ ¬ StrictLaws idempotentLoop ∧ 0 < idempotentLoop.modulus ∧
    (check idempotentLoop).isSome = true) ∧
  (validate extraEntry = false ∧ validateStrict extraEntry = true ∧
    ¬ WellFormed extraEntry ∧ StrictLaws extraEntry ∧ 0 < extraEntry.modulus ∧
    check extraEntry = none) ∧
  (WellFormed oneLoopModulusZero ∧ StrictLaws oneLoopModulusZero ∧
    oneLoopModulusZero.modulus = 0)

/-- **(2) Three lookups, and the defective tables rejected** (calibration; ledger G1.rel, given
L.encoding; proved in `CaseTyped.CentralBundleCalibration`: `CentralBundles.fixtureLookups_holds`;
the review of #544, item 7): at the review's example `CentralTables.indiscrete 3`, which the
checked constructor accepts, for every bundle of it,
- `c(ab, ba)` looks up to the coordinate `0`, and reads as the form of the coordinate `0`;
- `c(aa, aa)`, `aa` the identity arrow of the point `a`, looks up to a legitimate zero;
- `c(ab, ab)`, two arrows that are not composable, looks up to invalid;
- both of the last read as the zero form, which the lookup tells apart;

and the checked constructor rejects #544's `CentralTables.defective`, whose ill-typed `c(ab, ab)`
an instance reads as the literal zero: the silent zero is not reached through the bundle.
*Equalities of results, of forms and of bundles.* -/
def fixtureLookups : Prop :=
  (check (indiscrete 3)).isSome = true ∧
  (∀ C : Checked, C.tables = indiscrete 3 →
    (∃ h, C.lookup (.c 1 2) = .coordinate 0 h) ∧ C.tables.read (.c 1 2) = Form.coord 0 ∧
    (∃ h h', C.lookup (.c 0 0) = .zero h h') ∧ C.tables.read (.c 0 0) = Form.zero ∧
    (∃ h, C.lookup (.c 1 1) = .invalid h) ∧ C.tables.read (.c 1 1) = Form.zero) ∧
  check defective = none

/-- **A composite beyond the declared arrows** (calibration; ledger L.encoding): #549's `oneLoop`,
with the loop after the identity listed as the arrow `5`, which the tables do not declare. `m = 3`.
-/
def outOfRange : Tables := { CentralStrictMaps.oneLoop with composites := [[0, 5], [1, 0]] }

/-- **(3) Agreement needs the ranges** (calibration; ledger G1.rel, given L.encoding; proved in
`CaseTyped.CentralBundleCalibration`: `CentralBundles.fixtureOutOfRange_holds`): at `outOfRange`,
- the lists do not have their ranges: the composite of the identity and the loop is `5`;
- #543's identity map of tables is strict, and agrees with the identity carrier's total components
  on the declared ranges;
- and the identity carrier is not strict: it reads the arrow `5` as `0`, where the table reads `5`.

So `Strict` does not depend on agreement alone at tables without their ranges, and the fourth
clause of `centralBundles_carriers` and the last of `centralBundles_identity` read the ranges.
*Equalities of booleans.* -/
def fixtureOutOfRange : Prop :=
  sized outOfRange = false ∧ ¬ Sized outOfRange ∧
  Strict TableMap.identity outOfRange outOfRange ∧
  Agree outOfRange (Carrier.identity outOfRange).total TableMap.identity ∧
  strict (Carrier.identity outOfRange).total outOfRange outOfRange = false ∧
  ¬ (Carrier.identity outOfRange).Strict

/-- **The identity carrier from `pathTables` to `parallelTables`** (calibration; ledger L.encoding):
#549's two tables declare the same cells, and every declared cell goes to itself. -/
def pathToParallel : Carrier pathTables parallelTables :=
  ⟨fun u => u, fun θ => θ, fun p => p, fun h => h⟩

/-- **The identity carrier from `parallelTables` to `pathTables`** (calibration; ledger
L.encoding). -/
def parallelToPath : Carrier parallelTables pathTables :=
  ⟨fun u => u, fun θ => θ, fun p => p, fun h => h⟩

/-- **(4) Codes: the composition needs carriers that commute, and the identity is the identity on
codes only** (calibration; ledger G1.rel, given L.encoding; proved in
`CaseTyped.CentralBundleCalibration`: `CentralBundles.fixtureCodes_holds`; the review of #549,
item 6; #549's `CentralStrictMaps.fixtureComposite`, read on carriers):
- with `φ = pathToParallel` and `ψ = parallelToPath`, the composite `ψ.comp φ` is the identity
  carrier of `pathTables`, *an equality of carriers*, and restricts the code `1` of its one
  coordinate `c(1, 0)` to itself; the restriction along `ψ`, then along `φ`, gives the code `0`,
  since `c(1, 0)` is no coordinate of `parallelTables`. So the composition on codes fails;
- neither carrier commutes, and neither table is checked: the checked constructor rejects both;
- at the review's example `CentralTables.indiscrete 3`, with its 10 coordinates, the total
  assignment `1` everywhere reads through #543's identity's reindexing to `0` at the place `10`,
  beyond the coordinates, and to `1` below: the identity on the declared coordinates only.

*Equalities of carriers, of codes and of numbers.* -/
def fixtureCodes : Prop :=
  parallelToPath.comp pathToParallel = Carrier.identity pathTables ∧
  (parallelToPath.comp pathToParallel).restrict (fun _ => 1) = (fun _ => 1) ∧
  pathToParallel.restrict (parallelToPath.restrict (fun _ => 1)) = (fun _ => 0) ∧
  (parallelToPath.comp pathToParallel).restrict (fun _ => 1) ≠
    pathToParallel.restrict (parallelToPath.restrict (fun _ => 1)) ∧
  ¬ pathToParallel.Commutes ∧ ¬ parallelToPath.Commutes ∧
  check pathTables = none ∧ check parallelTables = none ∧
  (indiscrete 3).coordinates.length = 10 ∧
  readThrough (TableMap.identity.reindex (indiscrete 3) (indiscrete 3)) (fun _ => 1) 10 = 0 ∧
  readThrough (TableMap.identity.reindex (indiscrete 3) (indiscrete 3)) (fun _ => 1) 9 = 1

end CentralBundles

end TranscendentalSyntax.MLL.CaseTyped
