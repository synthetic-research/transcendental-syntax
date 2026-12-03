import Experiments.CaseTyped.CentralRestriction
import Experiments.CaseTyped.CentralTables

/-!
# R_c⁺: strict maps between validated tables, and restriction along them, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the statement-first specification of the
bridge that the reviews of #543 and #544 set (review 6172297401, items 6, 8 and 9; review
6172458328, items 7 and 8). It joins #543's restriction of the central laws along a map of tables
(`CaseTyped.CentralRestriction`), whose equations `TableMap.Respects` are supplied there, with
#544's validated table interface (`CaseTyped.CentralTables`): between well-formed tables, a strict
map satisfies `Respects`, and the extra equation that #543's composition takes, so that #543's
theorems apply with the bridge in place of the supplied equations. Every target and every fixture
is a `def … : Prop`, stated here before any proof. The thirteen targets are since **proved**,
each by its `_holds` theorem, in `CaseTyped.CentralStrictMapProofs`; the fixtures are
proved in `CaseTyped.CentralStrictMapCalibration`. Nothing is proved in this module, and no
statement of another module changes. Since the consolidation after #549 (the reviews of #543,
review 6172297401, item 8, and of #549, review 6174340533, item 8), this module also defines
#543's `CentralRestriction.TableMap.CommutesOnTyped`, as `Commutes`, with its name and type
unchanged; #543's calibration, `CaseTyped.SelectorCalibration`, stated it, and now imports it
from here.

**Four things are kept apart.**
- *What is supplied*: the tables, the map of tables and the coefficients `Z/m`; #543's maps of
  tables, reindexing, read lists and equations; #544's validation, kinds of unknown and readings;
  and #530's maps of records. They are used unchanged.
- *What is checked*: the tables' well-formedness, #544's `CentralTables.WellFormed` with its test
  `CentralTables.validate`; and the map's strictness, this module's `CentralStrictMaps.Strict`
  with its test `CentralStrictMaps.strict`. Each is a proposition with a `Bool` that decides it.
- *What is derived*: what a strict map keeps between well-formed tables, on the typed unknowns;
  and from that #543's `TableMap.Respects`, which #543 supplied, and the extra equation of its
  composition. These are about tables, lists and congruences; no pole enters.
- *What the pole gives*: the clauses on members, through #543's (R2) and #530's classification,
  which read #520's theorems. Nothing about `P_sh` is stated again.

**What it defines.** All in the namespace `CentralStrictMaps`, but #543's name for `Commutes`,
in #543's namespace `CentralRestriction`.
- *A map that commutes with the tables* (`Commutes`, with its test `commutes`): #543's
  `CentralRestriction.TableMap.CommutesOnTyped`, which #543's calibration stated, written out
  clause by clause in the same order, a specification importing no calibration; the calibration
  states that the two are one proposition (`fixtureAudit`).
- *#543's name for it* (`CentralRestriction.TableMap.CommutesOnTyped`): since the consolidation
  after #549, defined here as `Commutes`, a thin wrapper, in #543's namespace, and no longer in
  a calibration.
- *A strict map* (`Strict`, with its test `strict`): `Commutes` with one modulus. A decidable
  predicate on a map of tables. It is not a proof that the tables are a strict 2-groupoid or the
  map a strict 2-functor, and it is compared with no formal definition.
- *The map on objects that a map induces* (`objectMap`): an object goes to the source of the
  image of its identity 1-cell. Not a component of the map: #543's `TableMap` has none.

**The audit of `CommutesOnTyped`,** clause by clause against what the proofs use (the review of
#543, item 6: "do not infer it just from the name CommutesOnTyped"; the review of #544, item 7:
"careful audit of range/fibre and object-map conditions, not just its name"). Its fourteen
clauses, in order, and where each is used:
1. to 4. the ranges of the maps on 1-cells, 2-cells, points and arrows: (K1) and (K4);
5. composable arrows and their composite: (K1) at `c`; (K4) at the cocycle and functor families;
6. composable 1-cells and their composite: (K1) at `t`; (K4) at the compositor naturality,
   associativity and horizontal families;
7. vertically composable 2-cells and their composite: (K4) at the vertical family;
8. the horizontal composite: (K4) at the horizontal family;
9. the source, the target and the identity test of an arrow: (K2) at `c` and `b`; (K4) at the
   naturality and compositor naturality families; and the fibres of arrows, below;
10. the identity test of a 1-cell: (K2) at `b` and `t`;
11. the source, the target and the identity test of a 2-cell: (K1) and (K2) at `z`; (K4) at the
    naturality, vertical and horizontal families;
12. a point over the source of a 1-cell, and its image: (K1) at `t`, `b` and `z`; (K4) at every
    family but the cocycle family, directly or through the fibres of arrows;
13. the image of an arrow: (K4) at the functor, naturality, compositor naturality and horizontal
    families;
14. the component of a 2-cell: (K4) at the naturality, vertical and horizontal families.

Every clause is used. What the reviews name as possibly missing:
- *Equal moduli*: **added**, the one clause added. `Strict` is `Commutes` with
  `Δ.modulus = Γ.modulus`. `Respects` asks it, and the laws are congruences modulo each table's
  own modulus. `CommutesOnTyped` does not ask it; #543's regression has equal moduli.
- *The ranges of the operations' results*: not added. At a source whose lists have their ranges
  (`CentralTables.Sized`), the result of an operation at declared cells is a declared cell, and
  clauses 1 to 4 send it to a declared cell of the target; clauses 5 to 14 then equate declared
  cells. No proof needs more.
- *Fibre and action membership*: not added. A point over the source of a 1-cell goes to a point
  over the source of its image, by clause 12. An arrow over it goes to an arrow over the source of
  its image: #540's `arrowOver u h` is `pointOver u (src h)`, so this follows from clause 12 at the
  arrow's source, which is a declared point at a sized source, and from clause 9. That the action
  sends a fibre into a fibre is #544's incidence at each table, and clauses 12 to 14 commute the
  map with the action; no proof needs it of the map.
- *A map on objects*: not added. No proof uses one. What plays its part is clauses 6 and 12, which
  keep the typing tests that compare objects, `composable1` and `pointOver`, at well-typed
  arguments, and clause 10, which keeps the identity 1-cells. At a well-formed source a map that
  commutes induces one map on objects, and only one, that is compatible with the sources of
  1-cells: `objectMap` (`centralStrictMaps_objects`). So no component on objects is added to
  `TableMap`.

**What it states.** Each is a `Prop`; none is proved here. Each takes the hypotheses that its
proof uses, no more: the source's ranges (`CentralTables.Sized`) or its well-formedness
(`CentralTables.WellFormed`, which is `Sized` with the incidence); the target's ranges; a map
that commutes (`Commutes`) or a strict map (`Strict`, which is `Commutes` with equal moduli); a
positive modulus. *No statement takes a strict law of #544* (`CentralTables.StrictLaws`).
- (D1) `centralStrictMaps_reads`: for each of the seven families and every index, #543's ordered
  read list is the list of unknowns of #544's reading, `cocycleReads T i` being
  `(cocycleReading T i.1 i.2.1 i.2.2).unknowns`, and so on. Of any tables.
- (S1) `centralStrictMaps_strict_iff`: the test decides the predicate, for `Commutes` and for
  `Strict`.
- (O) `centralStrictMaps_objects`: at a well-formed source, a map that commutes induces a map on
  objects; the only one compatible with the sources of 1-cells.
- (K1) `centralStrictMaps_typed`: typed unknowns go to typed unknowns. Source sized.
- (K2) `centralStrictMaps_normalised`: a typed unknown that is normalised goes to a normalised
  one. No hypothesis on the tables.
- (K3) `centralStrictMaps_zeros`: a typed unknown that is no coordinate goes to one that is no
  coordinate; at a sized source, to a typed unknown that is normalised, a legitimate zero.
- (K4) `centralStrictMaps_instances`: at a well-formed source, the image of an instance's index
  is an instance of the target, and the reading's unknowns go to those of the reading at the
  image, in order.
- (B1) `centralStrictMaps_respects`: at a well-formed source, a map that commutes respects each
  of the seven families, and a strict map satisfies `TableMap.Respects`.
- (B2) `centralStrictMaps_compositeZeros`: the extra equation of #543's composition: at a sized
  first source, for two maps that commute, the second keeps the literal zeros among the first's
  images of the first source's coordinates.
- (B3) `centralStrictMaps_comp`: the identity is strict; at a sized first source, maps that
  commute compose, strict maps compose, and the reindexing of a composite is #530's
  `composeSources` of the two, with no further premise, through #543's `reindex_comp`.
- (R1) `centralStrictMaps_laws`: at a well-formed source, along a strict map, a record that
  satisfies the target's laws reads through the reindexing to one that satisfies the source's,
  family by family and all seven; and records to records, for a positive modulus.
- (R2) `centralStrictMaps_admitted`: #543's (R2), on admitted values and on members, at a
  well-formed source along a strict map, for a positive modulus.
- (R3) `centralStrictMaps_classes`: the restriction of a record does not depend on the
  representative: coordinatewise, on codes in range, and on `≃_c`-classes of members, along any
  map of tables; and along a strict map from a well-formed source, for a positive modulus, a
  member of the target's guarded behaviour determines one value of the source, whose closed
  point is a member.

**The fixtures,** each a `Prop`, proved in `CaseTyped.CentralStrictMapCalibration`, which states
two more of its own: `fixtureAudit`, that `Commutes` is #543's `CommutesOnTyped`, which #543's
calibration stated and which is now defined here as `Commutes`; and `fixtureUnvalidatedRejected`,
#543's regression read through the interface, which reads #543's calibration.
- (C1) `CentralStrictMaps.fixtureInclusions`: #543's two inclusions, fixture 1 with its unit
  1-cell and fixture 2 with its identity 2-cell, are strict maps of well-formed tables, so their
  `Respects` follows from the bridge.
- (C3) `CentralStrictMaps.fixtureComposite`: the counterexample of #543's porter for the
  composite, as a checked fixture: two composable arrows and nothing else, two parallel arrows,
  and identity maps that respect the tables vacuously, where the composite's reindexing reads a
  coordinate and `composeSources` reads the literal zero. Neither table is well-formed, and
  neither map commutes.
- (C4) `CentralStrictMaps.fixtureFold`: a strict map that is not injective, between well-formed
  tables that satisfy the strict laws, sends an ill-typed unknown, which reads as the literal
  zero, to a coordinate. And `CentralStrictMaps.fixtureEmptySource`: a strict map from the
  tables with no cell sends an ill-typed unknown that `Normalised` reads as normalised to a
  coordinate. So (K1) to (K3) are on typed unknowns only.

**Source contract.**
- The review of #543 (review 6172297401), item 6, l. 15: "Do not call Respects alone a category
  with strictly functorial reindexing: it is composition-closed as a map predicate, but the
  strict action has an extra premise. Please promote the reported scratch counterexample to a
  checked calibration in the next relevant PR … For the validated-table bridge, define a typed
  universe of unknowns including normalized slots; prove strict maps preserve typed unknowns and
  normalized zeros on that universe, and derive both per-family Respects and hzero from those
  facts. Do not impose preservation of *all* ill-typed or out-of-range unknowns: a valid
  noninjective map can turn previously noncomposable arguments into composable ones. … Check all
  incidence and operation-range preservation, including fibre/action membership, in the future
  validated-map theorem; do not infer it just from the name CommutesOnTyped. That predicate
  currently does not require modulus equality; the fixture has equal modulus." Its item 5, l. 13:
  "Export independence of the representative and a quotient-level restriction map when needed,
  using coordinatewise equality of in-range codes". Its item 8, l. 19: "Keep RespectsFamily a
  general ordered-read transport lemma, not a competing mathematical definition of strict
  2-functor. Move CommutesOnTyped to the validated interface when that exists". Its item 9,
  l. 21: "the seven equations and their restriction are supplied coherence syntax, not yet a proof
  of correspondence to that higher structure."
- The review of #544 (review 6172458328), item 7, l. 17: "Reading is exactly the shared law
  descriptor missing from #543: after integration prove each #543 ordered read list equals
  Reading.unknowns … For strict-map restriction, establish preservation of WellTyped and
  Normalised on typed unknowns, incidence and ordered reads; derive Respects plus the stronger
  intermediate-zero premise of reindex_comp, and then strict restriction on admitted codes.
  #543's CommutesOnTyped requires careful audit of range/fibre and object-map conditions, not just
  its name; use an explicit base object map if the intended notion is a strict 2-functor with
  action map. No need to preserve invalid unknowns globally." Its item 1, l. 5: "StrictLaws alone
  is not a certificate of well-formedness"; its item 2, l. 7: "read_eq_zero_iff is literal
  Form.zero equality, not evaluation to zero".
- H8-15 (#58 record 7342327667), §c, l. 31: "Strict σ:Δ→Γ pulls back c,b,z,t by coordinate
  reindexing (Aσ strictly respects compositions, endpoints, identities and 2-actions).
  Identity-normal fields may be literal zeros. … gives strict composition of restrictions on
  record values. Source validity implies restricted validity, NOT converse in general." A hand
  statement, taken as written.
- `CaseTyped.CentralRestriction` (#543): `TableMap` (ll. 242–250), `TableMap.identity` and
  `TableMap.comp` (ll. 256–262), `TableMap.onUnknown` (ll. 266–270), `TableMap.images` and
  `TableMap.reindex` (ll. 276–288), the seven read lists (ll. 303–342), since the consolidation
  the readings' unknowns, `TableMap.RespectsFamily` (ll. 363–367), the seven families' equations
  and `TableMap.Respects` (ll. 372–429), `centralRestriction_laws` (ll. 457–477),
  `centralRestriction_admitted` (ll. 500–521), `centralRestriction_identity_comp`
  (ll. 539–552), `fixtureOneUnit` (ll. 572–594) and `fixtureTwoTrivial` (ll. 661–683). #543's
  calibration, `CaseTyped.SelectorCalibration`: `unvalidatedTables` (ll. 829–851),
  `collapseMap` (l. 856) and `fixtureUnvalidated` (ll. 877–887), read in this module's
  calibration only. #543's `TableMap.CommutesOnTyped`, which that calibration stated, is defined
  in this module since the consolidation.
- `CaseTyped.CentralTables` (#544): `Sized` (ll. 278–289), `Incident` (ll. 327–350),
  `WellFormed` (l. 387), `validate` (l. 393), `StrictLaws` (ll. 601–603), `WellTyped`
  (ll. 625–630), `Normalised` (ll. 637–641), `Reading` with its form and unknowns (ll. 647–675),
  the seven readings (ll. 682–730) and `centralTables_noSilentZero` (ll. 801–818).
- `CaseTyped.CentralLaws` (#540): `Tables`, `Unknown`, `Tables.coordinates`, the seven index
  lists and laws, `Tables.shape`, `Tables.constraints`, `fixtureOne` and `fixtureTwo`.
  `CaseTyped.ConstraintCompiler` (#530): `FieldSource`, `readThrough` and `composeSources`.
- The counterexample for the composite of #543's porter, a scratch evaluation reported in #543's
  description (§5), not in a branch: (C3) states it with tables of this module's own.

**What is not claimed.**
- Any proof in this module.
- That `Strict` is a strict 2-functor, or that tables are a strict 2-groupoid: `Strict` is a
  decidable predicate on a map of tables, compared with no formal definition. `StrictLaws` alone
  is no certificate of well-formedness, and well-formedness is no strict law: no statement here
  takes `StrictLaws`, and (C4)'s tables satisfy both, each checked apart.
- Any comparison with total pseudofunctors or with H8-13: the seven equations and their
  restriction are supplied coherence syntax, and no correspondence with that structure is
  claimed.
- A category of tables. (B3) states that strict maps compose, that the identity is strict, and
  that the reindexing of a composite is `composeSources` of the two; nothing is bundled, and
  `Respects` alone is not called a category with a strictly functorial reindexing.
- A bundled structure of validated tables, typed lookup results, a selector builder or anything
  new about lookups.
- Anything of an ill-typed unknown: (K1) to (K3) are on typed unknowns, and (C4) shows that a
  strict map need not keep ill-typed unknowns ill-typed, nor their literal zeros.
- "Reads as the literal zero" is equality with the zero form, `Tables.read x = Form.zero`, and not
  evaluation to zero; a coordinate is read as itself.
- (R2) is about an admitted closed representative of a member. It is no raw stellar substitution,
  and no equality of two admitted sets: the implication from the target's admission to the
  pull-back's is #543's. No global `HMGU` premise is taken.
- (R3) builds no quotient type: it states that the restriction of a record's code, and of a
  member's class, does not depend on the representative.
- The coefficients are the cyclic `Z/m`, which is called no field; the reading as records over
  the group `Z/m` is for `m > 0`.
- Nothing about dependent or higher types, identity types or univalence.

**Choices made here,** where the sources leave something open.
- *`Strict` is `CommutesOnTyped` with equal moduli*, and nothing else: the audit finds every
  other condition the reviews name derivable at a sized or well-formed source, or unused.
- *Two predicates on a map*: `Commutes`, which (O), (K1) to (K4), (B2) and the family-by-family
  clauses of (B1) and (B3) take, the moduli playing no part there; and `Strict`, which (B1)'s
  `Respects`, (R1) and (R2) take, since `Respects` and the laws read the moduli.
- *Two predicates on tables*: `Sized`, which (K1), (K3)'s second clause, (B2) and (B3) take, the
  ranges alone being used there; and `WellFormed`, which (O), (K4), (B1), (R1), (R2) and (R3)'s
  last clause take, the incidence being used there. *No statement takes the target's
  well-formedness*, but for (O)'s last clause, which takes the target's ranges.
- *(K4) is stated with #544's readings, and (B1) with #543's lists*: (D1) says that the two are
  one, so that (B1) is (K4) read in #543's terms.
- *Objects are induced, not supplied*: `objectMap`.
- *(C3) is stated with this module's own tables*, the scratch file not being built: three points
  and two composable arrows, and the same with the two arrows parallel.
- *(C4) is two fixtures*: a non-injective map that makes two arrows that are not composable
  composable, which is the review's case; and a map from the tables with no cell, whose indices
  are out of range, where `Normalised`, read on the indices alone, holds of an ill-typed unknown.
- *(R3) takes no hypothesis on the map* where none is used: the restriction of codes is a
  function of the codes along any map of tables. Strictness and the source's well-formedness enter
  only where the restriction must be a member.

**Choice.** No declaration of this module uses `Classical.choice`: the definitions are
computations on lists and numbers, and the statements are `Prop`s.

**Ledger** (plan §4). Scope: base. Supplied here: `Commutes`, `commutes`, `Strict`, `strict` and
`objectMap` (L.encoding); and, since the consolidation, #543's
`CentralRestriction.TableMap.CommutesOnTyped` (L.encoding), whose row keeps its records, with
this module and the kind supplied. Generated here, each stated here and proved in
`CaseTyped.CentralStrictMapProofs` (lean proved), none a target row, since in the base scope
target rows stand only in `CaseTyped.Targets`: the thirteen statements (G1.rel, given
L.encoding; given S0.* and L.encoding for (R1), (R2) and (R3), on records, admission and
members). Calibration: the fixtures' tables and maps (L.encoding; lean target, as #540's fixture
data), and the four fixtures (G1.rel, given L.encoding; lean proved, in
`CaseTyped.CentralStrictMapCalibration`).

**Imports.** `CaseTyped.CentralRestriction`, for #543's maps of tables, read lists, equations,
statements and fixture tables; `CaseTyped.CentralTables`, for #544's validation, kinds of unknown
and readings; through them `CaseTyped.CentralLaws` and #530's maps of records. No proof module and
no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralStrictMaps

open CentralLaws CentralRestriction CentralTables

/-! ## A strict map, as a decidable predicate -/

/-- **A map of tables commutes with the tables at every well-typed argument** (supplied; ledger
L.encoding; #58 record 7342327667, H8-15c, l. 31: "Aσ strictly respects compositions, endpoints,
identities and 2-actions"; the review of #543, review 6172297401, item 6): #543's
`CentralRestriction.TableMap.CommutesOnTyped`, which #543's calibration stated, written out
clause by clause in the same order, since a specification imports no calibration; since the
consolidation, `CommutesOnTyped` is defined as this predicate, below. Fourteen clauses: the four
maps keep the ranges; the map keeps the typing tests and commutes with the composite of arrows,
of 1-cells and of 2-cells at every composable pair, and with the horizontal composite; it
commutes with the source and the target of every arrow and of every 2-cell; it sends identities
to identities; and it
commutes with the action on points, on arrows and by components wherever the action is read.
Each clause is a decidable statement about table entries at declared cells. Moduli are not
compared: that is `Strict`. -/
def Commutes (σ : TableMap) (Δ Γ : Tables) : Prop :=
  (∀ u, u < Δ.cells1 → σ.one u < Γ.cells1) ∧ (∀ θ, θ < Δ.cells2 → σ.two θ < Γ.cells2) ∧
  (∀ p, p < Δ.points → σ.point p < Γ.points) ∧ (∀ h, h < Δ.arrows → σ.arrow h < Γ.arrows) ∧
  (∀ k, k < Δ.arrows → ∀ h, h < Δ.arrows → Δ.composable k h = true →
    Γ.composable (σ.arrow k) (σ.arrow h) = true ∧
      σ.arrow (Δ.comp k h) = Γ.comp (σ.arrow k) (σ.arrow h)) ∧
  (∀ w, w < Δ.cells1 → ∀ u, u < Δ.cells1 → Δ.composable1 w u = true →
    Γ.composable1 (σ.one w) (σ.one u) = true ∧
      σ.one (Δ.comp1 w u) = Γ.comp1 (σ.one w) (σ.one u)) ∧
  (∀ η, η < Δ.cells2 → ∀ θ, θ < Δ.cells2 → Δ.composable2 η θ = true →
    Γ.composable2 (σ.two η) (σ.two θ) = true ∧
      σ.two (Δ.vcomp η θ) = Γ.vcomp (σ.two η) (σ.two θ)) ∧
  (∀ η, η < Δ.cells2 → ∀ θ, θ < Δ.cells2 → Δ.composable1 (Δ.src2 η) (Δ.src2 θ) = true →
    σ.two (Δ.hcomp η θ) = Γ.hcomp (σ.two η) (σ.two θ)) ∧
  (∀ h, h < Δ.arrows →
    σ.point (Δ.src h) = Γ.src (σ.arrow h) ∧ σ.point (Δ.tgt h) = Γ.tgt (σ.arrow h) ∧
      (Δ.isIdent h = true → Γ.isIdent (σ.arrow h) = true)) ∧
  (∀ u, u < Δ.cells1 → Δ.isIdent1 u = true → Γ.isIdent1 (σ.one u) = true) ∧
  (∀ θ, θ < Δ.cells2 →
    σ.one (Δ.src2 θ) = Γ.src2 (σ.two θ) ∧ σ.one (Δ.tgt2 θ) = Γ.tgt2 (σ.two θ) ∧
      (Δ.isIdent2 θ = true → Γ.isIdent2 (σ.two θ) = true)) ∧
  (∀ u, u < Δ.cells1 → ∀ p, p < Δ.points → Δ.pointOver u p = true →
    Γ.pointOver (σ.one u) (σ.point p) = true ∧
      σ.point (Δ.actObj u p) = Γ.actObj (σ.one u) (σ.point p)) ∧
  (∀ u, u < Δ.cells1 → ∀ h, h < Δ.arrows → Δ.arrowOver u h = true →
    σ.arrow (Δ.actArr u h) = Γ.actArr (σ.one u) (σ.arrow h)) ∧
  ∀ θ, θ < Δ.cells2 → ∀ p, p < Δ.points → Δ.pointOver (Δ.src2 θ) p = true →
    σ.arrow (Δ.actCell θ p) = Γ.actCell (σ.two θ) (σ.point p)

/-- **The test of `Commutes`** (supplied; ledger L.encoding): its fourteen clauses, each computed
over the declared cells of the source with #544's bounded quantifier `CentralTables.allBelow`. That
it decides `Commutes` is (S1). -/
def commutes (σ : TableMap) (Δ Γ : Tables) : Bool :=
  (allBelow Δ.cells1 fun u => decide (σ.one u < Γ.cells1)) &&
  (allBelow Δ.cells2 fun θ => decide (σ.two θ < Γ.cells2)) &&
  (allBelow Δ.points fun p => decide (σ.point p < Γ.points)) &&
  (allBelow Δ.arrows fun h => decide (σ.arrow h < Γ.arrows)) &&
  (allBelow Δ.arrows fun k => allBelow Δ.arrows fun h => !Δ.composable k h ||
    (Γ.composable (σ.arrow k) (σ.arrow h) &&
      σ.arrow (Δ.comp k h) == Γ.comp (σ.arrow k) (σ.arrow h))) &&
  (allBelow Δ.cells1 fun w => allBelow Δ.cells1 fun u => !Δ.composable1 w u ||
    (Γ.composable1 (σ.one w) (σ.one u) &&
      σ.one (Δ.comp1 w u) == Γ.comp1 (σ.one w) (σ.one u))) &&
  (allBelow Δ.cells2 fun η => allBelow Δ.cells2 fun θ => !Δ.composable2 η θ ||
    (Γ.composable2 (σ.two η) (σ.two θ) &&
      σ.two (Δ.vcomp η θ) == Γ.vcomp (σ.two η) (σ.two θ))) &&
  (allBelow Δ.cells2 fun η => allBelow Δ.cells2 fun θ =>
    !Δ.composable1 (Δ.src2 η) (Δ.src2 θ) ||
      σ.two (Δ.hcomp η θ) == Γ.hcomp (σ.two η) (σ.two θ)) &&
  (allBelow Δ.arrows fun h =>
    σ.point (Δ.src h) == Γ.src (σ.arrow h) && σ.point (Δ.tgt h) == Γ.tgt (σ.arrow h) &&
      (!Δ.isIdent h || Γ.isIdent (σ.arrow h))) &&
  (allBelow Δ.cells1 fun u => !Δ.isIdent1 u || Γ.isIdent1 (σ.one u)) &&
  (allBelow Δ.cells2 fun θ =>
    σ.one (Δ.src2 θ) == Γ.src2 (σ.two θ) && σ.one (Δ.tgt2 θ) == Γ.tgt2 (σ.two θ) &&
      (!Δ.isIdent2 θ || Γ.isIdent2 (σ.two θ))) &&
  (allBelow Δ.cells1 fun u => allBelow Δ.points fun p => !Δ.pointOver u p ||
    (Γ.pointOver (σ.one u) (σ.point p) &&
      σ.point (Δ.actObj u p) == Γ.actObj (σ.one u) (σ.point p))) &&
  (allBelow Δ.cells1 fun u => allBelow Δ.arrows fun h => !Δ.arrowOver u h ||
    σ.arrow (Δ.actArr u h) == Γ.actArr (σ.one u) (σ.arrow h)) &&
  (allBelow Δ.cells2 fun θ => allBelow Δ.points fun p => !Δ.pointOver (Δ.src2 θ) p ||
    σ.arrow (Δ.actCell θ p) == Γ.actCell (σ.two θ) (σ.point p))

/-- **A strict map of tables** (supplied; ledger L.encoding; #58 record 7342327667, H8-15c, l. 31:
"Strict σ:Δ→Γ"; the review of #543, item 6: "That predicate currently does not require modulus
equality"; the review of #544, item 7): the two tables have one modulus, and the map commutes
with the tables at every well-typed argument (`Commutes`). This is #543's `CommutesOnTyped` with
the one clause that the audit adds, equal moduli. *A decidable predicate on a map of tables*: it
is not a proof that the tables are a strict 2-groupoid or the map a strict 2-functor, and it is
compared with no formal definition. -/
def Strict (σ : TableMap) (Δ Γ : Tables) : Prop := Δ.modulus = Γ.modulus ∧ Commutes σ Δ Γ

/-- **The test of `Strict`** (supplied; ledger L.encoding): the moduli compared, and `commutes`.
That it decides `Strict` is (S1). -/
def strict (σ : TableMap) (Δ Γ : Tables) : Bool := Δ.modulus == Γ.modulus && commutes σ Δ Γ

/-- **The map on objects that a map of tables induces** (supplied; ledger L.encoding; the review
of #544, item 7: "use an explicit base object map if the intended notion is a strict 2-functor
with action map"): an object of the source goes to the source, in the target, of the image of its
identity 1-cell. #540's tables never list their objects, and #543's `TableMap` has no component
on them; at a well-formed source this is the one map on objects compatible with the sources of
1-cells, for a map that commutes (`centralStrictMaps_objects`). No statement but (O) uses it. -/
def objectMap (σ : TableMap) (Δ Γ : Tables) (x : Nat) : Nat := Γ.src1 (σ.one (Δ.ident1 x))

end CentralStrictMaps

/-! ## #543's name for `Commutes` -/

namespace CentralRestriction

open CentralLaws

/-- **A map of tables that is strict at every well-typed argument** (supplied; ledger L.encoding;
#58 record 7342327667, H8-15c, l. 31: "Aσ strictly respects compositions, endpoints, identities
and 2-actions"; the review of #543, review 6172297401, item 8: "Move CommutesOnTyped to the
validated interface when that exists"; the review of #549, review 6174340533, item 8:
"CommutesOnTyped wrapper"): #543's name for `CentralStrictMaps.Commutes`, defined as it, with its
name and type unchanged. #543 stated it in its calibration, `CaseTyped.SelectorCalibration`,
clause by clause, for its regression `CentralRestriction.fixtureUnvalidated`; `Commutes` wrote the
same fourteen clauses in the same order, and is now its one definition. Moduli are not compared:
that is `CentralStrictMaps.Strict`. -/
def TableMap.CommutesOnTyped (σ : TableMap) (Δ Γ : Tables) : Prop :=
  CentralStrictMaps.Commutes σ Δ Γ

end CentralRestriction

/-! ## The statements

Each is a `Prop`, stated here before any proof; `CaseTyped.CentralStrictMapProofs` proves them,
each by its `_holds` theorem. Each takes the hypotheses that its proof uses, and no strict law of
#544. -/

section Statements

open CentralLaws CentralRestriction CentralTables CentralStrictMaps

/-- **(D1) #543's read lists are #544's readings' unknowns** (generated; ledger G1.rel, given
L.encoding; proved in `CaseTyped.CentralStrictMapProofs`: `centralStrictMaps_reads_holds`;
the review of #544, review 6172458328, item 7: "Reading is exactly the shared law descriptor
missing from #543: after integration prove each #543 ordered read list equals
Reading.unknowns"): for every tables, each of the seven families, and every index, #543's ordered
read list is the list of unknowns of #544's reading at that index, *an equality of lists of
unknowns*, in order and with repetitions. So the unknowns that `TableMap.Respects` reads are those
of `Reading`, whose form is the generated form. #543's lists are not removed; since the
consolidation after #549, each is defined as its reading's unknowns, a thin wrapper, in
`CaseTyped.CentralRestriction`, so this equality now holds by definition: a check of
compatibility, not independent evidence that two descriptions agree. That evidence is #549's
head, where the lists and the readings were written apart. Of any tables; no hypothesis. -/
def centralStrictMaps_reads : Prop :=
  ∀ T : Tables,
    (∀ i, cocycleReads T i = (cocycleReading T i.1 i.2.1 i.2.2).unknowns) ∧
    (∀ i, functorReads T i = (functorReading T i.1 i.2.1 i.2.2).unknowns) ∧
    (∀ i, naturalityReads T i = (naturalityReading T i.1 i.2).unknowns) ∧
    (∀ i, verticalReads T i = (verticalReading T i.1 i.2.1 i.2.2).unknowns) ∧
    (∀ i, compositorReads T i = (compositorReading T i.1 i.2.1 i.2.2).unknowns) ∧
    (∀ i, associativityReads T i =
      (associativityReading T i.1 i.2.1 i.2.2.1 i.2.2.2).unknowns) ∧
    (∀ i, horizontalReads T i = (horizontalReading T i.1 i.2.1 i.2.2).unknowns)

/-- **(S1) The test decides the predicate** (generated; ledger G1.rel, given L.encoding;
proved in `CaseTyped.CentralStrictMapProofs`: `centralStrictMaps_strict_iff_holds`; the review of
#543, item 6): for every map and every two tables, `commutes` is `true` iff the map commutes with
the tables, and `strict` is `true` iff the map is strict. So strictness of a supplied map is
decided by a computation on the tables' lists and the map's values at declared cells, as #544's
`validate` decides well-formedness. -/
def centralStrictMaps_strict_iff : Prop :=
  ∀ (σ : TableMap) (Δ Γ : Tables),
    (commutes σ Δ Γ = true ↔ Commutes σ Δ Γ) ∧ (strict σ Δ Γ = true ↔ Strict σ Δ Γ)

/-- **(O) A map on objects, induced** (generated; ledger G1.rel, given L.encoding; proved in
`CaseTyped.CentralStrictMapProofs`: `centralStrictMaps_objects_holds`; the review of #544, item 7:
"use an explicit base object map if the intended notion is a strict 2-functor with action map"):
at a well-formed source, for a map that commutes with the tables, `objectMap`
- commutes with the source and the target of every 1-cell, and with the object that every point
  lies over;
- sends the identity 1-cell of every object to the identity 1-cell of its image;
- is the only map on objects that commutes with the sources of 1-cells;
- and, at a sized target, sends objects to objects.

Equalities of numbers. The proofs of this module use no map on objects; this states that the one
the reviews ask about is determined by the map, so no component on objects is supplied. -/
def centralStrictMaps_objects : Prop :=
  ∀ (Δ Γ : Tables) (σ : TableMap), WellFormed Δ → Commutes σ Δ Γ →
    (∀ u, u < Δ.cells1 → objectMap σ Δ Γ (Δ.src1 u) = Γ.src1 (σ.one u) ∧
      objectMap σ Δ Γ (Δ.tgt1 u) = Γ.tgt1 (σ.one u)) ∧
    (∀ a, a < Δ.points → objectMap σ Δ Γ (Δ.over a) = Γ.over (σ.point a)) ∧
    (∀ x, x < objects Δ → σ.one (Δ.ident1 x) = Γ.ident1 (objectMap σ Δ Γ x)) ∧
    (∀ f : Nat → Nat, (∀ u, u < Δ.cells1 → f (Δ.src1 u) = Γ.src1 (σ.one u)) →
      ∀ x, x < objects Δ → f x = objectMap σ Δ Γ x) ∧
    (Sized Γ → ∀ x, x < objects Δ → objectMap σ Δ Γ x < objects Γ)

/-- **(K1) Typed unknowns go to typed unknowns** (generated; ledger G1.rel, given L.encoding;
proved in `CaseTyped.CentralStrictMapProofs`: `centralStrictMaps_typed_holds`; the review of
#543, item 6: "prove strict maps preserve typed unknowns … on that universe"; the review of #544,
item 7: "establish preservation of WellTyped … on typed unknowns"): at a source whose lists have
their ranges, for a map that commutes with the tables, the image of a well-typed unknown is
well-typed. The ranges are used at `b_u(h)`, where the source of `h` is read, and at `z_θ(a)`,
where the source 1-cell of `θ` is read. Nothing is said of an ill-typed unknown, which may go to a
well-typed one (`CentralStrictMaps.fixtureFold`). -/
def centralStrictMaps_typed : Prop :=
  ∀ (Δ Γ : Tables) (σ : TableMap), Sized Δ → Commutes σ Δ Γ →
    ∀ x, WellTyped Δ x → WellTyped Γ (σ.onUnknown x)

/-- **(K2) Normalised typed unknowns stay normalised** (generated; ledger G1.rel, given
L.encoding; proved in `CaseTyped.CentralStrictMapProofs`:
`centralStrictMaps_normalised_holds`; the review of #544, item 7: "establish preservation of …
Normalised on typed unknowns"): for a map that commutes with the tables, the image of a typed
unknown that H8-15b's normalisation makes zero is one that it makes zero. No hypothesis on the
tables: a typed unknown's indices are declared cells, where the map sends identities to
identities. Nothing is said of an ill-typed unknown (`CentralStrictMaps.fixtureEmptySource`). -/
def centralStrictMaps_normalised : Prop :=
  ∀ (Δ Γ : Tables) (σ : TableMap), Commutes σ Δ Γ →
    ∀ x, WellTyped Δ x → Normalised Δ x → Normalised Γ (σ.onUnknown x)

/-- **(K3) Legitimate zeros are kept** (generated; ledger G1.rel, given L.encoding; proved in
`CaseTyped.CentralStrictMapProofs`: `centralStrictMaps_zeros_holds`; the review of #543, item 6:
"prove strict maps preserve … normalized zeros on that universe"): for a map that commutes with the
tables,
- a typed unknown of the source that is no coordinate goes to one that is no coordinate of the
  target: what the source's device reads as the literal zero at a typed unknown, the target's
  reads as the literal zero at the image. No hypothesis on the tables;
- and at a source whose lists have their ranges, it goes to a legitimate zero: a typed unknown
  that the normalisation makes zero.

A typed unknown that is no coordinate is normalised (#544's `centralTables_noSilentZero`), and
(K2) keeps that. Nothing is said of an ill-typed unknown, whose literal zero a strict map need not
keep (`CentralStrictMaps.fixtureFold`): the review, "a valid noninjective map can turn previously
noncomposable arguments into composable ones". -/
def centralStrictMaps_zeros : Prop :=
  ∀ (Δ Γ : Tables) (σ : TableMap), Commutes σ Δ Γ →
    (∀ x, WellTyped Δ x → x ∉ Δ.coordinates → σ.onUnknown x ∉ Γ.coordinates) ∧
    (Sized Δ → ∀ x, WellTyped Δ x → x ∉ Δ.coordinates →
      WellTyped Γ (σ.onUnknown x) ∧ Normalised Γ (σ.onUnknown x))

/-- **(K4) The instances and their ordered reads are kept** (generated; ledger G1.rel, given
L.encoding; proved in `CaseTyped.CentralStrictMapProofs`: `centralStrictMaps_instances_holds`;
the review of #544, item 7: "establish preservation of … incidence and ordered reads"): at a
well-formed source, for a map that commutes with the tables, for each of the seven families and
each listed index of the source,
- the image index is a listed index of the target: the map keeps the typing tests there;
- the unknowns of the source's reading go to the unknowns of the target's reading at the image
  index, *an equality of lists of unknowns*, in order: the map commutes with the table entries
  that the instance reads.

The image index is #543's, family by family. The source's incidence is used where an index's
typing must be carried to another argument: the second arrow of a functor instance is over the
1-cell's source, the two 1-cells of a 2-cell are parallel, the component of a 2-cell lies over the
right object. -/
def centralStrictMaps_instances : Prop :=
  ∀ (Δ Γ : Tables) (σ : TableMap), WellFormed Δ → Commutes σ Δ Γ →
    (∀ i ∈ Δ.cocycleIndices,
      (σ.arrow i.1, σ.arrow i.2.1, σ.arrow i.2.2) ∈ Γ.cocycleIndices ∧
      (cocycleReading Δ i.1 i.2.1 i.2.2).unknowns.map σ.onUnknown =
        (cocycleReading Γ (σ.arrow i.1) (σ.arrow i.2.1) (σ.arrow i.2.2)).unknowns) ∧
    (∀ i ∈ Δ.functorIndices,
      (σ.one i.1, σ.arrow i.2.1, σ.arrow i.2.2) ∈ Γ.functorIndices ∧
      (functorReading Δ i.1 i.2.1 i.2.2).unknowns.map σ.onUnknown =
        (functorReading Γ (σ.one i.1) (σ.arrow i.2.1) (σ.arrow i.2.2)).unknowns) ∧
    (∀ i ∈ Δ.naturalityIndices, (σ.two i.1, σ.arrow i.2) ∈ Γ.naturalityIndices ∧
      (naturalityReading Δ i.1 i.2).unknowns.map σ.onUnknown =
        (naturalityReading Γ (σ.two i.1) (σ.arrow i.2)).unknowns) ∧
    (∀ i ∈ Δ.verticalIndices,
      (σ.two i.1, σ.two i.2.1, σ.point i.2.2) ∈ Γ.verticalIndices ∧
      (verticalReading Δ i.1 i.2.1 i.2.2).unknowns.map σ.onUnknown =
        (verticalReading Γ (σ.two i.1) (σ.two i.2.1) (σ.point i.2.2)).unknowns) ∧
    (∀ i ∈ Δ.compositorIndices,
      (σ.one i.1, σ.one i.2.1, σ.arrow i.2.2) ∈ Γ.compositorIndices ∧
      (compositorReading Δ i.1 i.2.1 i.2.2).unknowns.map σ.onUnknown =
        (compositorReading Γ (σ.one i.1) (σ.one i.2.1) (σ.arrow i.2.2)).unknowns) ∧
    (∀ i ∈ Δ.associativityIndices,
      (σ.one i.1, σ.one i.2.1, σ.one i.2.2.1, σ.point i.2.2.2) ∈ Γ.associativityIndices ∧
      (associativityReading Δ i.1 i.2.1 i.2.2.1 i.2.2.2).unknowns.map σ.onUnknown =
        (associativityReading Γ (σ.one i.1) (σ.one i.2.1) (σ.one i.2.2.1)
          (σ.point i.2.2.2)).unknowns) ∧
    (∀ i ∈ Δ.horizontalIndices,
      (σ.two i.1, σ.two i.2.1, σ.point i.2.2) ∈ Γ.horizontalIndices ∧
      (horizontalReading Δ i.1 i.2.1 i.2.2).unknowns.map σ.onUnknown =
        (horizontalReading Γ (σ.two i.1) (σ.two i.2.1) (σ.point i.2.2)).unknowns)

/-- **(B1) A strict map between validated tables satisfies `Respects`** (generated; ledger
G1.rel, given L.encoding; proved in `CaseTyped.CentralStrictMapProofs`:
`centralStrictMaps_respects_holds`; the review of #543, item 6: "derive both per-family Respects
and hzero from those facts"; the review of #544, item 7: "derive Respects"): at a well-formed
source,
- *family by family*: a map that commutes with the tables respects each of the seven families in
  #543's sense, `TableMap.RespectsCocycle` and its six companions;
- *and a strict map satisfies `TableMap.Respects`*, the moduli being equal.

Each family's three equations come from (K4), at #543's read lists by (D1), and from (K3) at the
unknowns that the source's instances read, which are typed at a well-formed source (#544's
`centralTables_noSilentZero`). `Respects`, which #543 supplied, is derived. The target's
well-formedness is not used. `RespectsFamily` stays #543's transport of ordered reads, and is not
a definition of a strict 2-functor. -/
def centralStrictMaps_respects : Prop :=
  ∀ (Δ Γ : Tables) (σ : TableMap), WellFormed Δ →
    (Commutes σ Δ Γ →
      σ.RespectsCocycle Δ Γ ∧ σ.RespectsFunctor Δ Γ ∧ σ.RespectsNaturality Δ Γ ∧
        σ.RespectsVertical Δ Γ ∧ σ.RespectsCompositor Δ Γ ∧ σ.RespectsAssociativity Δ Γ ∧
        σ.RespectsHorizontal Δ Γ) ∧
    (Strict σ Δ Γ → σ.Respects Δ Γ)

/-- **(B2) The extra equation of #543's composition** (generated; ledger G1.rel, given L.encoding;
proved in `CaseTyped.CentralStrictMapProofs`: `centralStrictMaps_compositeZeros_holds`; the
review of #543, item 6: "derive both per-family Respects and hzero from those facts"; the review
of #544, item 7: "the stronger intermediate-zero premise of reindex_comp"): for maps `τ : Ε → Δ`
and `σ : Δ → Γ` that commute with the tables, at a first source `Ε` whose lists have their
ranges, `σ` keeps the literal zeros among `τ`'s images of `Ε`'s coordinates: if the image of a
coordinate of `Ε` is no coordinate of `Δ`, its image in `Γ` is no coordinate of `Γ`. This is the
premise `hzero` of #543's `centralRestriction_identity_comp` and `TableMap.reindex_comp`.

A coordinate is typed, so its image under `τ` is typed (K1); if that is no coordinate, `σ` keeps
it no coordinate (K3). Neither `Δ`'s nor `Γ`'s well-formedness is used. -/
def centralStrictMaps_compositeZeros : Prop :=
  ∀ (Ε Δ Γ : Tables) (τ σ : TableMap), Sized Ε → Commutes τ Ε Δ → Commutes σ Δ Γ →
    ∀ x ∈ Ε.coordinates, τ.onUnknown x ∉ Δ.coordinates →
      σ.onUnknown (τ.onUnknown x) ∉ Γ.coordinates

/-- **(B3) Strict maps compose, and the identity is strict** (generated; ledger G1.rel, given
L.encoding; proved in `CaseTyped.CentralStrictMapProofs`: `centralStrictMaps_comp_holds`;
#58 record 7342327667, H8-15c, l. 31: "gives strict composition of restrictions on record
values"; the review of #543, item 6: "Do not call Respects alone a category with strictly
functorial reindexing"):
- the identity map of any tables is strict;
- at a first source `Ε` whose lists have their ranges, for maps `τ : Ε → Δ` and `σ : Δ → Γ` that
  commute with the tables, the composite commutes with the tables, and its reindexing is #530's
  `composeSources` of the two, *an equality of functions*, with no further premise: through
  #543's `TableMap.reindex_comp`, (B2) giving its premise. So reading a record of `Γ` through the
  composite is reading it through `σ`, then through `τ`, *an equality of records*;
- and at such a first source, the composite of two strict maps is strict.

Three facts, and nothing bundled: no category of tables is claimed. The ranges of `Ε` are used for
the composite's horizontal composites, images of arrows and components, where `τ` must carry a
typing test to `Δ` before `σ` applies. -/
def centralStrictMaps_comp : Prop :=
  (∀ T : Tables, Strict TableMap.identity T T) ∧
  ∀ (Ε Δ Γ : Tables) (τ σ : TableMap), Sized Ε →
    (Commutes τ Ε Δ → Commutes σ Δ Γ →
      Commutes (σ.comp τ) Ε Γ ∧
      (σ.comp τ).reindex Ε Γ = composeSources (τ.reindex Ε Δ) (σ.reindex Δ Γ) ∧
      ∀ a : Nat → Nat, readThrough ((σ.comp τ).reindex Ε Γ) a =
        readThrough (τ.reindex Ε Δ) (readThrough (σ.reindex Δ Γ) a)) ∧
    (Strict τ Ε Δ → Strict σ Δ Γ → Strict (σ.comp τ) Ε Γ)

/-- **(R1) Strict restriction keeps the laws** (generated; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.CentralStrictMapProofs`: `centralStrictMaps_laws_holds`;
#58 record 7342327667, H8-15c, l. 31: "Source validity implies restricted validity"): at a
well-formed source `Δ`, along a strict map `σ`, with `ρ` the reindexing, for every assignment `a`
of `Γ`'s coordinates,
- family by family, `Γ`'s law of `a` implies `Δ`'s law of the record read through `ρ`;
- `Γ`'s seven laws imply `Δ`'s seven;
- and, for a positive modulus, a record of `Γ` that satisfies `Γ`'s laws reads to a record of `Δ`
  that satisfies `Δ`'s.

Through #543's `centralRestriction_laws_holds`, with (B1) in place of the supplied equations. It
uses no strict law of #544, and not the target's well-formedness. Equations in the cyclic `Z/m`
on both sides; the converse is not claimed, and fails at #543's
`CentralRestriction.fixtureNotConverse`. -/
def centralStrictMaps_laws : Prop :=
  ∀ (Δ Γ : Tables) (σ : TableMap) (a : Nat → Nat), WellFormed Δ → Strict σ Δ Γ →
    (Γ.CocycleLaw a → Δ.CocycleLaw (readThrough (σ.reindex Δ Γ) a)) ∧
    (Γ.FunctorLaw a → Δ.FunctorLaw (readThrough (σ.reindex Δ Γ) a)) ∧
    (Γ.NaturalityLaw a → Δ.NaturalityLaw (readThrough (σ.reindex Δ Γ) a)) ∧
    (Γ.VerticalLaw a → Δ.VerticalLaw (readThrough (σ.reindex Δ Γ) a)) ∧
    (Γ.CompositorLaw a → Δ.CompositorLaw (readThrough (σ.reindex Δ Γ) a)) ∧
    (Γ.AssociativityLaw a → Δ.AssociativityLaw (readThrough (σ.reindex Δ Γ) a)) ∧
    (Γ.HorizontalLaw a → Δ.HorizontalLaw (readThrough (σ.reindex Δ Γ) a)) ∧
    (Γ.Laws a → Δ.Laws (readThrough (σ.reindex Δ Γ) a)) ∧
    (0 < Δ.modulus → Γ.IsRecord a → Γ.Laws a →
      Δ.IsRecord (readThrough (σ.reindex Δ Γ) a) ∧ Δ.Laws (readThrough (σ.reindex Δ Γ) a))

/-- **(R2) Strict restriction on admitted values and on members** (generated; ledger G1.rel, given
S0.* and L.encoding; proved in `CaseTyped.CentralStrictMapProofs`:
`centralStrictMaps_admitted_holds`; the review of #544, item 7: "then strict restriction on
admitted codes"): at a well-formed source `Δ`, along a strict map `σ`, for a positive modulus,
with `ρ` the reindexing, the clauses of #543's `centralRestriction_admitted`:
- `ρ` is a map of records from `Γ`'s shape to `Δ`'s, in #530's sense;
- `Γ`'s laws imply the pull-back of `Δ`'s constraints along `ρ`;
- a value that `Γ`'s family admits is admitted by the pulled-back family, and the value of an
  assignment that `Γ`'s family admits is read through `ρ` to a value that `Δ`'s family admits;
- at any two sites, the closed point of a record of `Γ` that satisfies the laws is read through
  `ρ` to a member of `Δ`'s guarded behaviour, and every member of `Γ`'s, raw ones included, is
  `≃_c` to the closed point of such a record.

Through #543's `centralRestriction_admitted_holds`, with (B1) in place of the supplied equations;
no strict law of #544, and no global `HMGU` premise. It is about an admitted closed representative
of a member: no raw stellar substitution, and no equality of two admitted sets. *What the pole
gives is #520's*, through #530, #535 and #540. -/
def centralStrictMaps_admitted : Prop :=
  ∀ (Δ Γ : Tables) (σ : TableMap), WellFormed Δ → Strict σ Δ Γ → 0 < Δ.modulus →
    Δ.shape.ReadsFrom Γ.shape (σ.reindex Δ Γ) ∧
    (∀ a : Nat → Nat, Γ.IsRecord a → Γ.Laws a →
      ∀ d ∈ Δ.constraints, (d.pull (σ.reindex Δ Γ)).Holds a) ∧
    (∀ v, GuardAdmitted Γ.shape.sort (Γ.shape.guards Γ.constraints) v →
      GuardAdmitted Γ.shape.sort
        (Γ.shape.guards (Δ.constraints.map (LocalConstraint.pull (σ.reindex Δ Γ)))) v) ∧
    (∀ a : Nat → Nat,
      GuardAdmitted Γ.shape.sort (Γ.shape.guards Γ.constraints) (Γ.shape.value a) →
        GuardAdmitted Δ.shape.sort (Δ.shape.guards Δ.constraints)
          (Δ.shape.value (readThrough (σ.reindex Δ Γ) a))) ∧
    ∀ o o' : StableSite,
      (∀ a : Nat → Nat, Γ.IsRecord a → Γ.Laws a →
        guardedBehaviour Δ.shape.sort o' (Δ.shape.guards Δ.constraints)
          (point o' (Δ.shape.value (readThrough (σ.reindex Δ Γ) a)))) ∧
      ∀ Φ, guardedBehaviour Γ.shape.sort o (Γ.shape.guards Γ.constraints) Φ →
        ∃ a : Nat → Nat, Γ.IsRecord a ∧ Γ.Laws a ∧
          EquivC (Location.single o Γ.shape.sort) Φ (point o (Γ.shape.value a)) ∧
          guardedBehaviour Δ.shape.sort o' (Δ.shape.guards Δ.constraints)
            (point o' (Δ.shape.value (readThrough (σ.reindex Δ Γ) a)))

/-- **(R3) Restriction on classes: independence of the representative** (generated; ledger
G1.rel, given S0.* and L.encoding; proved in `CaseTyped.CentralStrictMapProofs`:
`centralStrictMaps_classes_holds`; the review of #543, item 5: "Export independence of the
representative and a quotient-level restriction map when needed, using coordinatewise equality of
in-range codes"): for any two tables `Δ` and `Γ` and any map of tables `σ`, with `ρ` the
reindexing,
- *coordinatewise*: two assignments that agree at every coordinate of `Γ` read through `ρ` to
  records that agree at every coordinate of `Δ`;
- *on codes in range*: two records of `Γ` with one value read through `ρ` to records with one
  value of `Δ`'s shape, *an equality of closed values*;
- *on classes*: at every site, two records of `Γ` that satisfy `Γ`'s laws and whose closed points
  are `≃_c` to one constellation read through `ρ` to records with one value;
- *and the restriction of a member*: at a well-formed source, along a strict map, for a positive
  modulus, at any two sites, every member of `Γ`'s guarded behaviour determines one value of
  `Δ`'s shape, the value of the restriction of every record that represents it, of which there is
  one; and the closed point of that value is a member of `Δ`'s guarded behaviour.

The first two clauses hold along any map, with no hypothesis: the reindexing reads coordinates of
`Γ` in range, or constants. The third reads `Γ`'s classification (#530's, through #540), and the
fourth (R2). No quotient type is built: these clauses state that the restriction is a function of
the code and of the class. -/
def centralStrictMaps_classes : Prop :=
  ∀ (Δ Γ : Tables) (σ : TableMap),
    (∀ a a' : Nat → Nat, (∀ i, i < Γ.coordinates.length → a i = a' i) →
      ∀ j, j < Δ.coordinates.length →
        readThrough (σ.reindex Δ Γ) a j = readThrough (σ.reindex Δ Γ) a' j) ∧
    (∀ a a' : Nat → Nat, Γ.IsRecord a → Γ.IsRecord a' →
      Γ.shape.value a = Γ.shape.value a' →
        Δ.shape.value (readThrough (σ.reindex Δ Γ) a) =
          Δ.shape.value (readThrough (σ.reindex Δ Γ) a')) ∧
    (∀ (o : StableSite) (Φ : RawConstellation signature) (a a' : Nat → Nat),
      Γ.IsRecord a → Γ.Laws a → Γ.IsRecord a' → Γ.Laws a' →
      EquivC (Location.single o Γ.shape.sort) Φ (point o (Γ.shape.value a)) →
      EquivC (Location.single o Γ.shape.sort) Φ (point o (Γ.shape.value a')) →
        Δ.shape.value (readThrough (σ.reindex Δ Γ) a) =
          Δ.shape.value (readThrough (σ.reindex Δ Γ) a')) ∧
    (WellFormed Δ → Strict σ Δ Γ → 0 < Δ.modulus →
      ∀ (o o' : StableSite) (Φ : RawConstellation signature),
        guardedBehaviour Γ.shape.sort o (Γ.shape.guards Γ.constraints) Φ →
          ∃ v, guardedBehaviour Δ.shape.sort o' (Δ.shape.guards Δ.constraints) (point o' v) ∧
            (∃ a : Nat → Nat, Γ.IsRecord a ∧ Γ.Laws a ∧
              EquivC (Location.single o Γ.shape.sort) Φ (point o (Γ.shape.value a))) ∧
            ∀ a : Nat → Nat, Γ.IsRecord a → Γ.Laws a →
              EquivC (Location.single o Γ.shape.sort) Φ (point o (Γ.shape.value a)) →
                Δ.shape.value (readThrough (σ.reindex Δ Γ) a) = v)

end Statements

/-! ## The fixtures (calibration)

The tables and the maps are data; each fixture is a `Prop`, stated here and proved in
`CaseTyped.CentralStrictMapCalibration`. Each says which equalities it states. -/

namespace CentralStrictMaps

open CentralLaws CentralRestriction CentralTables

/-- **(C1) #543's two inclusions are strict maps of well-formed tables** (calibration; ledger
G1.rel, given L.encoding; proved in `CaseTyped.CentralStrictMapCalibration`:
`CentralStrictMaps.fixtureInclusions_holds`; the review of #543, item 7): the identity map of
tables, from #543's `fixtureOneUnit`, fixture 1 cut to its unit 1-cell, to #540's
`fixtureOne`, and from #543's `fixtureTwoTrivial`, fixture 2 cut to its identity 2-cell, to #540's
`fixtureTwo`:
- the four tables are well-formed;
- each inclusion is strict, *an equality of moduli* and the fourteen clauses of `Commutes`;
- so each satisfies `TableMap.Respects`, by (B1).

#543 proved the same two propositions `Respects` by evaluating the seven families' equations
(`CentralRestriction.fixtureOneUnit_respects`, `CentralRestriction.fixtureTwoTrivial_respects`);
here they are derived from the validation and the strict test. The two proofs agree: they prove
one proposition. -/
def fixtureInclusions : Prop :=
  (WellFormed fixtureOneUnit ∧ WellFormed fixtureOne ∧
    Strict TableMap.identity fixtureOneUnit fixtureOne ∧
    TableMap.identity.Respects fixtureOneUnit fixtureOne) ∧
  (WellFormed fixtureTwoTrivial ∧ WellFormed fixtureTwo ∧
    Strict TableMap.identity fixtureTwoTrivial fixtureTwo ∧
    TableMap.identity.Respects fixtureTwoTrivial fixtureTwo)

/-- **Two composable arrows and nothing else** (calibration; ledger L.encoding; the counterexample
of #543's porter, #543's description, §5): three points over one object `0`, the arrows
`0 : p0 → p1` and `1 : p1 → p2`, and no identity, no 1-cell and no 2-cell. `m = 3`. The arrow `1`
after `0` is composable, so `c(1, 0)` is the one coordinate. The tables list no object and no
identity: they are not well-formed. -/
def pathTables : Tables where
  modulus := 3
  cells1 := 0
  cells2 := 0
  points := 3
  arrows := 2
  sources1 := []
  targets1 := []
  identities1 := []
  composites1 := []
  sources2 := []
  targets2 := []
  identities2 := []
  verticals := []
  horizontals := []
  bases := [0, 0, 0]
  sources := [0, 1]
  targets := [1, 2]
  identities := []
  composites := []
  pointImages := []
  arrowImages := []
  components := []

/-- **Two parallel arrows and nothing else** (calibration; ledger L.encoding): `pathTables` with
both arrows from `p0` to `p1`. No two arrows are composable, so the tables have no coordinate. -/
def parallelTables : Tables := { pathTables with sources := [0, 0], targets := [1, 1] }

/-- **(C3) The composite's counterexample** (calibration; ledger G1.rel, given L.encoding;
proved in `CaseTyped.CentralStrictMapCalibration`: `CentralStrictMaps.fixtureComposite_holds`; the
review of #543, item 6: "Please promote the reported scratch counterexample to a checked
calibration in the next relevant PR"): with `τ` the identity map from `pathTables` to
`parallelTables` and `σ` the identity map back,
- `pathTables` has the one coordinate `c(1, 0)`, and `parallelTables` none;
- both maps satisfy `TableMap.Respects`, vacuously: no law has an instance at either table;
- the composite's reindexing reads the coordinate `0` at the coordinate `0`, and #530's
  `composeSources` of the two reindexings reads the literal zero there, *equalities of field
  sources*; so the two reindexings differ, *an inequality of functions*;
- #543's premise `hzero` fails: `τ`'s image of `c(1, 0)` is no coordinate of `parallelTables`,
  and `σ`'s image of it is a coordinate of `pathTables`;
- neither table is well-formed: the validation rejects both, at their lengths and ranges, since
  they list no object and no identity;
- and neither map commutes with the tables: `τ` does not keep the composable pair `(1, 0)`, and
  `σ` does not commute with the source of the arrow `1`.

So `Respects` alone does not give #543's composition equation, as #543 states. The bridge does
not apply here twice over, and (B2) and (B3) are not contradicted. -/
def fixtureComposite : Prop :=
  pathTables.coordinates = [.c 1 0] ∧ parallelTables.coordinates = [] ∧
  TableMap.identity.Respects pathTables parallelTables ∧
  TableMap.identity.Respects parallelTables pathTables ∧
  (TableMap.identity.comp TableMap.identity).reindex pathTables pathTables 0 = .coord 0 ∧
  composeSources (TableMap.identity.reindex pathTables parallelTables)
    (TableMap.identity.reindex parallelTables pathTables) 0 = .const 0 ∧
  (TableMap.identity.comp TableMap.identity).reindex pathTables pathTables ≠
    composeSources (TableMap.identity.reindex pathTables parallelTables)
      (TableMap.identity.reindex parallelTables pathTables) ∧
  ¬ (∀ x ∈ pathTables.coordinates,
    TableMap.identity.onUnknown x ∉ parallelTables.coordinates →
      TableMap.identity.onUnknown (TableMap.identity.onUnknown x) ∉ pathTables.coordinates) ∧
  sized pathTables = false ∧ sized parallelTables = false ∧
  validate pathTables = false ∧ validate parallelTables = false ∧
  ¬ WellFormed pathTables ∧ ¬ WellFormed parallelTables ∧
  ¬ Commutes TableMap.identity pathTables parallelTables ∧
  ¬ Commutes TableMap.identity parallelTables pathTables

/-- **Two loops at two points** (calibration; ledger L.encoding): one object with its identity
1-cell and identity 2-cell, acting as the identity; two points `p0` and `p1` over it; the arrows
`0` and `1`, the identities of `p0` and `p1`, the loop `2 : p0 → p0` and the loop `3 : p1 → p1`,
each its own inverse. So the fibre is `C2` at each point, two components, and the arrows `2` and
`3` are not composable. The entries at pairs that are not composable are fillers `0`, in range.
`m = 3`. -/
def twoLoops : Tables where
  modulus := 3
  cells1 := 1
  cells2 := 1
  points := 2
  arrows := 4
  sources1 := [0]
  targets1 := [0]
  identities1 := [0]
  composites1 := [[0]]
  sources2 := [0]
  targets2 := [0]
  identities2 := [0]
  verticals := [[0]]
  horizontals := [[0]]
  bases := [0, 0]
  sources := [0, 1, 0, 1]
  targets := [0, 1, 0, 1]
  identities := [0, 1]
  composites := [[0, 0, 2, 0], [0, 1, 0, 3], [2, 0, 0, 0], [0, 3, 0, 1]]
  pointImages := [[0, 1]]
  arrowImages := [[0, 1, 2, 3]]
  components := [[0, 1]]

/-- **One loop at one point** (calibration; ledger L.encoding): one object with its identity
1-cell and identity 2-cell, acting as the identity; one point; the arrows `0`, its identity, and
`1`, a loop that is its own inverse. The fibre is `C2`. `m = 3`. -/
def oneLoop : Tables where
  modulus := 3
  cells1 := 1
  cells2 := 1
  points := 1
  arrows := 2
  sources1 := [0]
  targets1 := [0]
  identities1 := [0]
  composites1 := [[0]]
  sources2 := [0]
  targets2 := [0]
  identities2 := [0]
  verticals := [[0]]
  horizontals := [[0]]
  bases := [0]
  sources := [0, 0]
  targets := [0, 0]
  identities := [0]
  composites := [[0, 1], [1, 0]]
  pointImages := [[0]]
  arrowImages := [[0, 1]]
  components := [[0]]

/-- **The fold of the two loops onto one** (calibration; ledger L.encoding): the 1-cell and the
2-cell to themselves, both points to the one point, the two identities to the identity and the two
loops to the loop: the arrow `h` to `h / 2`. Not injective, on points or on arrows. -/
def foldMap : TableMap := ⟨fun u => u, fun θ => θ, fun _ => 0, fun h => h / 2⟩

/-- **(C4) A strict map that is not injective makes an ill-typed unknown a coordinate**
(calibration; ledger G1.rel, given L.encoding; proved in
`CaseTyped.CentralStrictMapCalibration`: `CentralStrictMaps.fixtureFold_holds`; the review of
#543, item 6: "Do not impose preservation of *all* ill-typed or out-of-range unknowns: a valid
noninjective map can turn previously noncomposable arguments into composable ones"): with
`twoLoops`, `oneLoop` and `foldMap`,
- both tables are well-formed and satisfy the strict laws, each checked apart, and the map is
  strict;
- the map is not injective: it identifies the two points, and the two loops, *equalities of
  numbers*;
- `twoLoops` has the coordinates `c(2, 2)` and `c(3, 3)`, `oneLoop` the coordinate `c(1, 1)`,
  and the reindexing reads both of the first at the one of the second;
- `c(2, 3)`, the loop at `p0` after the loop at `p1`, is not well-typed at `twoLoops`, the two
  not being composable; it is not normalised, is no coordinate, and reads as the literal zero;
- its image is `c(1, 1)`, which is well-typed and not normalised at `oneLoop`: a coordinate, read
  as the coordinate `0`;
- and the map respects the seven families all the same, since no instance of a well-formed table
  reads an ill-typed unknown.

So a strict map between well-formed tables need not keep an ill-typed unknown ill-typed, nor its
literal zero: (K1) and (K3) are stated on typed unknowns. *Equalities of lists, of unknowns and of
forms.* -/
def fixtureFold : Prop :=
  WellFormed twoLoops ∧ StrictLaws twoLoops ∧ WellFormed oneLoop ∧ StrictLaws oneLoop ∧
  Strict foldMap twoLoops oneLoop ∧
  foldMap.point 0 = foldMap.point 1 ∧ foldMap.arrow 2 = foldMap.arrow 3 ∧
  twoLoops.coordinates = [.c 2 2, .c 3 3] ∧ oneLoop.coordinates = [.c 1 1] ∧
  foldMap.images twoLoops oneLoop = [some 0, some 0] ∧
  ¬ WellTyped twoLoops (.c 2 3) ∧ ¬ Normalised twoLoops (.c 2 3) ∧
  Unknown.c 2 3 ∉ twoLoops.coordinates ∧ twoLoops.read (.c 2 3) = Form.zero ∧
  foldMap.onUnknown (.c 2 3) = .c 1 1 ∧ WellTyped oneLoop (.c 1 1) ∧
  ¬ Normalised oneLoop (.c 1 1) ∧ Unknown.c 1 1 ∈ oneLoop.coordinates ∧
  oneLoop.read (.c 1 1) = Form.coord 0 ∧
  foldMap.Respects twoLoops oneLoop

/-- **The tables with no cell** (calibration; ledger L.encoding): no object, no cell, no point and
no arrow, every list empty. `m = 3`. They are well-formed and satisfy the strict laws, vacuously;
every unknown is ill-typed there. -/
def noCells : Tables where
  modulus := 3
  cells1 := 0
  cells2 := 0
  points := 0
  arrows := 0
  sources1 := []
  targets1 := []
  identities1 := []
  composites1 := []
  sources2 := []
  targets2 := []
  identities2 := []
  verticals := []
  horizontals := []
  bases := []
  sources := []
  targets := []
  identities := []
  composites := []
  pointImages := []
  arrowImages := []
  components := []

/-- **A map from the tables with no cell to the two loops** (calibration; ledger L.encoding): every
arrow to the loop `2`, and the 1-cells, 2-cells and points to themselves. It is read at no declared
cell. -/
def toLoop : TableMap := ⟨fun u => u, fun θ => θ, fun p => p, fun _ => 2⟩

/-- **(C4) A strict map sends an ill-typed unknown that reads as normalised to a coordinate**
(calibration; ledger G1.rel, given L.encoding; proved in
`CaseTyped.CentralStrictMapCalibration`: `CentralStrictMaps.fixtureEmptySource_holds`; the review
of #543, item 6: "Do not impose preservation of *all* ill-typed or out-of-range unknowns"): with
`noCells`, `twoLoops` and `toLoop`,
- the source is well-formed and satisfies the strict laws, vacuously, and the map is strict:
  every clause of `Commutes` is at declared cells of the source, and there is none;
- the source has no coordinate;
- `c(0, 0)` is not well-typed at `noCells`, its indices being out of range; `Normalised` holds of
  it all the same, since it is read on the indices alone and the entry beyond an empty table is
  `0`, so that `0` passes the identity test there;
- its image is `c(2, 2)`, which is well-typed and not normalised at `twoLoops`, a coordinate.

So (K2) is stated on typed unknowns: at an ill-typed unknown whose indices are out of range a
strict map need not keep what `Normalised` says. *Equalities of lists and of unknowns.* -/
def fixtureEmptySource : Prop :=
  WellFormed noCells ∧ StrictLaws noCells ∧ Strict toLoop noCells twoLoops ∧
  noCells.coordinates = [] ∧
  ¬ WellTyped noCells (.c 0 0) ∧ Normalised noCells (.c 0 0) ∧
  toLoop.onUnknown (.c 0 0) = .c 2 2 ∧ WellTyped twoLoops (.c 2 2) ∧
  ¬ Normalised twoLoops (.c 2 2) ∧ Unknown.c 2 2 ∈ twoLoops.coordinates

end CentralStrictMaps

end TranscendentalSyntax.MLL.CaseTyped
