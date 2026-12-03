import Experiments.CaseTyped.CentralLaws
import Experiments.CaseTyped.CentralTables

/-!
# R_c⁺: restriction of the central laws along a map of bases, statement first (H8-15c)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the statement-first specification of the
second half of H8-15c (#58 record 7342327667, l. 31): a map of supplied tables `σ : Δ → Γ` pulls
a record of `Γ` back to a record of `Δ` by reindexing its coordinates, and a record that
satisfies `Γ`'s seven central laws (#540, `CaseTyped.CentralLaws`) is pulled back to one that
satisfies `Δ`'s; not conversely. It is specified as the central laws were: every result and every
fixture is a `def … : Prop`, stated here before any proof. The three statements are since
**proved**, each by its `_holds` theorem, in `CaseTyped.CentralRestrictionProofs`; the two
fixtures are proved in `CaseTyped.SelectorCalibration`.
Nothing is proved in this module, and no existing module or statement changes.

**Three things are kept apart.**
- *What is supplied*: the two tables, the map of tables with the equations that the theorem uses,
  the unknowns that each law instance reads, the reindexing, and #530's encoding, maps of records
  and compiler. Everything under "What it defines" is a supplied row of the ledger.
- *What is derived here*: that the reindexing is a map of records in #530's sense, that
  restriction keeps each of the seven laws (`centralRestriction_laws`), and the identity and the
  composition of reindexings (`centralRestriction_identity_comp`). These are about lists and
  congruences; no pole enters.
- *What the pole gives*: the classification of the members, which is #520's, through #530, #535
  and #540 (`centralRestriction_admitted`'s clauses on members). Nothing about `P_sh` is stated
  again.

**What it defines.** All in the namespace `CentralRestriction`.
- *A map of tables* (`TableMap`): where each 1-cell, 2-cell, point and arrow of `Δ` goes in `Γ`,
  four functions on numbers; with the identity map and the composite (`TableMap.identity`,
  `TableMap.comp`), and its action on the unknowns of the record (`TableMap.onUnknown`).
- *The reindexing* (`TableMap.images`, `TableMap.reindex`): for each coordinate of `Δ`, the
  coordinate of `Γ` at which the image unknown stands, or the literal zero when `Γ`'s device
  reads the image as zero; a map `ρ` of records in #530's sense (`FieldSource`).
- *The unknowns that a law instance reads* (`cocycleReads`, `functorReads`, `naturalityReads`,
  `verticalReads`, `compositorReads`, `associativityReads`, `horizontalReads`): for each of
  #540's seven families, the unknowns of its law at an index, in the order of the law. Since
  the consolidation after #549 (the reviews of #544, review 6172458328, item 7, and of #549,
  review 6174340533, items 1 and 8), each is the list of unknowns of #544's reading at the index
  (`CentralTables.Reading.unknowns`), the one descriptor of what a law reads: a thin wrapper,
  with its name and type unchanged.
- *The equations* (`TableMap.RespectsFamily`, `TableMap.RespectsCocycle`, …,
  `TableMap.RespectsHorizontal`, `TableMap.Respects`): for a family, at every listed index of
  `Δ`, (i) the image index is a listed index of `Γ`, (ii) the unknowns read go to the unknowns
  that `Γ`'s instance reads at the image index, and (iii) an unknown that `Δ`'s device reads as
  the literal zero goes to one that `Γ`'s device reads as the literal zero. Each is a decidable
  statement about table entries.

**The equations, family by family.** (i) says that `σ` keeps the ranges and the typing tests at
the law's indices: sources, targets and the fibre that an index lies over. (ii) is an equality of
two lists of unknowns, that is, of table entries; written out, with `σ` for the map on each kind
of cell, it is these equations, at every listed index of `Δ` (proved equivalent to (ii) in
`CaseTyped.CentralRestrictionProofs`: `TableMap.cocycleReads_map_iff` and its six companions):
- cocycle, at `(h, k, l)`: `σ(kh) = σk·σh` and `σ(lk) = σl·σk`;
- functor, at `(u, h, k)`: `σ(kh) = σk·σh`, `σ(A_u k) = A_σu(σk)` and `σ(A_u h) = A_σu(σh)`;
- naturality, at `(θ, h)`: `σ(src θ) = src(σθ)`, `σ(tgt θ) = tgt(σθ)`, `σ(src h) = src(σh)`,
  `σ(tgt h) = tgt(σh)`, `σ(A_u h) = A_σu(σh)` and `σ(A_u′ h) = A_σu′(σh)` for the source `u` and
  the target `u′` of `θ`, and `σ((Aθ)_p) = (Aσθ)_σp` at the source and at the target `p` of `h`;
- vertical, at `(θ, η, p)`: `σ(η∘θ) = ση∘σθ`, `σ((Aη)_p) = (Aση)_σp` and
  `σ((Aθ)_p) = (Aσθ)_σp`;
- compositor naturality, at `(w, u, h)`: `σ(wu) = σw·σu`, `σ(A_u h) = A_σu(σh)`,
  `σ(src h) = src(σh)` and `σ(tgt h) = tgt(σh)`;
- associativity, at `(v, w, u, p)`: `σ(wu) = σw·σu`, `σ(vw) = σv·σw` and `σ(A_u p) = A_σu(σp)`;
- horizontal, at `(η, θ, p)`: `σ` commutes with the source and the target of `η` and of `θ`,
  with `η*θ`, with `A_u′ p`, with `(Aθ)_p`, with `(Aη)` at `A_u′ p`, and with `A_w` at `(Aθ)_p`,
  for the source `w` of `η` and the target `u′` of `θ`.

These are "compositions, endpoints, identities and 2-actions" (H8-15c, l. 31), taken at the
arguments that the laws read, and nowhere else. (iii) is what the theorem uses of the identities:
see the choices.

**What it states.** Each is a `Prop`; none is proved here. All three are proved, each by its
`_holds` theorem, in `CaseTyped.CentralRestrictionProofs`.
- (R1) `centralRestriction_laws`: the record read through the reindexing has, at each unknown
  whose image keeps the literal zeros, the value of the image unknown in `Γ`'s record; for tables
  with one modulus, each family's equations give that `Γ`'s law implies `Δ`'s law of the record
  read through; all seven give the seven laws; and, for a positive modulus, a record of `Γ` is
  read to a record of `Δ`.
- (R2) `centralRestriction_admitted`: the reindexing is a map of records (`ReadsFrom`); `Γ`'s
  laws imply the pull-back of `Δ`'s constraints along it; the admitted values of `Γ`'s family are
  admitted by the pulled-back family, and their restrictions by `Δ`'s; and the same on members,
  up to `≃_c`.
- (R4) `centralRestriction_identity_comp`: the identity map of tables satisfies the equations
  and reads each coordinate as itself; maps that satisfy the equations compose; and the
  reindexing of a composite is #530's `composeSources` of the two, when the second map keeps the
  literal zeros among the first map's images of coordinates.

**The fixtures,** each a `Prop`, proved in `CaseTyped.SelectorCalibration`:
- (R5) `CentralRestriction.fixtureUnitCell`: #540's `CentralLaws.fixtureOne` restricted to its
  unit 1-cell with its three 2-cells.
- (R3) `CentralRestriction.fixtureNotConverse`: #540's `CentralLaws.fixtureTwo` restricted to its
  identity 2-cell, where a record that satisfies `Δ`'s laws is the restriction of no record that
  satisfies `Γ`'s.

**The numbers, and their standing.** [computed] is the blind reproduction's `reproduce.out`
(ll. 22–23), on its form of fixture 1 with ten coordinates, where `Δ` has 4 coordinates; [hand]
is a hand count; a number is [Lean] once its fixture's `_holds` theorem is proved, and those of
the two fixtures now are. H8-15d's own numbers are evidence of nothing: its author withdrew them
(7343109274).
- (R5), at #540's form with fourteen coordinates: `Δ` has 6 coordinates [Lean; first by hand,
  the brief's]; 9 records satisfy `Δ`'s laws [Lean, as computed: "valid Δ-records 9"]; each is
  the restriction of 9 of the 81 records that satisfy `Γ`'s [Lean, as computed: "lifts per hit
  record [9]"].
- (R3): `Δ` has 4 coordinates [Lean], and one record that satisfies its laws is no restriction
  [Lean]. That 9 records satisfy its laws, of which 3 are restrictions, is by hand, this
  module's, and not stated.

**Source contract.** The #58 records, by comment id, with the lines of the comment body.
- H8-15 (7342327667), §c, l. 31: "Strict σ:Δ→Γ pulls back c,b,z,t by coordinate reindexing (Aσ
  strictly respects compositions, endpoints, identities and 2-actions). Identity-normal fields
  may be literal zeros. Pull a forbidden cylinder back along any such coordinate map:
  incompatible assignments to aliased coordinates or constants yield empty preimage (discard
  guard); otherwise merge agreeing assignments and retain the resulting cylinder. This proves
  exact preimage at the level of closed codes and hence rigid behaviours, not equality of raw
  guard lists, and gives strict composition of restrictions on record values. Source validity
  implies restricted validity, NOT converse in general." A hand statement, taken as written. Its
  restricted quotient of arrows (the rest of l. 31) is `CaseTyped.ConstraintCompilerCategory`'s,
  and is not used here.
- H8-15, §b, ll. 17–24: the seven laws, as #540 transcribes them. §d, l. 36: "Restriction along
  trivial base 1-group inclusion, retaining C3 2-cells: 9 target record values, 9 lifts each;
  direct target validity c0=c1,z00=z01 yields 9", the fixture's description, which is used; its
  numbers, which are not.
- The correction (7343109274): "none of the following is evidence", "restriction: 9 target
  values, with 9 lifts each" among them; "What stands: H8-15a–c as hand arguments only".
- The blind reproduction (7343331874; `evidence/h8-15` on `research/h8-evidence`):
  `reproduce.py`, `fixture1_restricted` (ll. 345–348) and `restriction` (ll. 388–403), which reads
  each coordinate of `Δ` at the coordinate of the same name in `Γ`; `reproduce.out`, ll. 22–23.
  Its counts are [computed]; it is not run here.
- The review of #530 (review 6164795280), item 10: "typed reindexing identities/composition";
  its item 6: "ReadsFrom is specifically coordinate selection and constants with compatible index
  ranges".
- The review of #535 (review 6166690965), item 5: "For a future category of typed record maps
  use finite-coordinate extensional equality (ρ is currently Nat→FieldSource and off-shape
  readings are irrelevant), and distinguish syntactic maps from their action on allowed records".
- The review of #540 (review 6170157907), item 8 (b): "Prove source validity implies pulled-back
  validity under the actual strict base-map conditions, not the converse." Its item 3: "This is
  checked construction of record scopes, not checked interpretation of table entries. … require
  a separate valid-table interface … Do not equate absent/ill-typed unknowns with legitimately
  normalized zeros in that validated interface." Its item 1: "the present implementation is for
  cyclic coefficients Z/m, with finite carrier representatives 0,...,m−1 when m>0".
- `CaseTyped.CentralLaws` (#540): `Tables`, `Unknown`, `Tables.coordinates`, `Tables.slot`,
  `Tables.value`, the seven families' indices and laws, `Tables.shape`, `Tables.constraints`,
  `fixtureOne` and `fixtureTwo`. `CaseTyped.ConstraintCompiler` (#530): `FieldSource`,
  `readThrough`, `composeSources`, `RecordShape.ReadsFrom`, `LocalConstraint.pull` and
  `constraintCompiler_substitution`. `CaseTyped.CentralTables` (#544): `Reading`, its unknowns
  `Reading.unknowns`, and the seven readings, `cocycleReading` to `horizontalReading`, whose
  unknowns the read lists are.

**What is not claimed.**
- Any proof in this module.
- *That the tables are a strict 2-groupoid, the action a functor, or the map of tables a strict
  2-functor.* No axiom is asked of `Tables`, whose entries are not validated (the review of #540,
  item 3), and a map of tables is four functions with the equations above, supplied by whoever
  writes it: every statement is about any tables and any map that satisfy them. A validated
  table interface is not built here.
- *That a literal zero is a normalisation.* #540's device reads an unknown that is no coordinate
  as the literal zero, whether the normalisation makes it zero or it is absent or ill-typed.
  Equation (iii) is stated of that reading, and does not tell the cases apart.
- The converse of (R1): `fixtureNotConverse` is a record of `Δ` that satisfies `Δ`'s laws and is
  the restriction of no record that satisfies `Γ`'s.
- A category of tables or of record maps; any comparison with pseudofunctors, with H8-13, with
  the table category or with the restricted category of well-scoped systems; anything about
  icons, weak names, dependent or higher types, identity types or univalence.
- An equality of guard lists or of cylinders under restriction (H8-15c, l. 31: "not equality of
  raw guard lists"): the statements are about records, admitted values and `≃_c`-classes.
- Minimality of the compiled family, or a bound that is polynomial in a scope's arity.
- Anything at `m = 0` as a finite model: the coefficients are the cyclic `Z/m`, a record's
  values being the numbers below `m`, the elements of that group when `m > 0`. The statements on
  laws hold at every `m`, as #540's do; those on records, on maps of records and on admitted
  values ask `m > 0`.

**Choices made here,** where the sources leave something open.
- *A map of tables is four functions on numbers*, not four lists: the composite is then
  composition, and the identity the identity. Objects of `Γ` are compared and never listed in
  #540's tables, so they have no component: that `σ` respects the sources and targets of 1-cells
  and the base of a point is (i), the typing tests kept at the laws' indices.
- *The equations are taken at the arguments that the laws read*, as the brief asks ("exactly the
  equations the theorem below uses"), each family having its own, so that (R1) is family by
  family. Stated at every well-typed argument instead, they do not give (R1) for tables that are
  not validated [Lean: `CentralRestriction.fixtureUnvalidated_holds`, a regression of the
  calibration]: a law of `Δ` reads `c(l, kh)`, and nothing says that `kh` is in range or
  composable with `l` in `Δ`. At a well-formed source, a map that commutes with the tables
  respects each family, and a strict map satisfies the equations: #549's (B1),
  `centralStrictMaps_respects_holds`, in `CaseTyped.CentralStrictMapProofs`.
- *Identities enter through the literal zeros.* An unknown with an identity among its indices is
  no coordinate, and reads as zero; so "σ respects identities" is used as (iii): what `Δ` reads
  as zero, `Γ` reads as zero at the image. The image of a coordinate of `Δ` may itself be read as
  zero in `Γ`: then the reindexing gives the constant `0` ("Identity-normal fields may be literal
  zeros").
- *The reindexing is `.const 0` beyond `Δ`'s coordinates*, as #540 reads an unknown that is no
  coordinate. So the identity map's reindexing is `FieldSource.coord` on the coordinates of the
  tables, not as a function on all numbers; (R4) is stated on the coordinates, as the review of
  #535 has it (item 5).
- *The composition of reindexings asks one more equation*: the second map keeps the literal
  zeros among the first map's images of coordinates. It holds when the first map sends
  coordinates to coordinates, as an inclusion does.
- *The converse fails at a fixture of this module*, fixture 2 restricted to its identity 2-cell;
  at (R5)'s fixture every record of `Δ` that satisfies the laws is a restriction, so no converse
  is stated there.
- *(R5)'s lifts are counted by a bijection*: the lifts of a record of `Δ` correspond to the
  choices of the two coordinates of `Γ` that the restriction does not determine, `b_s(ab)` and
  `t_(s,s)(a)`, 3 × 3 of them.

**Choice.** No declaration of this module uses `Classical.choice`: the definitions are
computations on lists, and the statements are `Prop`s.

**Ledger** (plan §4). Scope: base. Supplied here: the map of tables with its identity, composite
and action on unknowns, the reindexing, the unknowns that each family reads, and the equations
(L.encoding). Generated here, each stated here and proved in
`CaseTyped.CentralRestrictionProofs` (lean proved), none a target row: the three statements
(G1.rel, given S0.* and L.encoding). Calibration: the two fixtures' tables
(L.encoding; lean target, as #530's fixture data) and the two fixtures (G1.rel, given S0.* and
L.encoding; lean proved), proved in `CaseTyped.SelectorCalibration`.

**Imports.** `CaseTyped.CentralLaws`, for the tables, the laws and the two fixtures; through it
`CaseTyped.ConstraintCompilerChecked` and `CaseTyped.ConstraintCompiler`, for maps of records.
`CaseTyped.CentralTables`, #544's specification, for the readings, whose unknowns the read lists
are; it imports `CaseTyped.CentralLaws` alone, so no cycle arises.
Nothing of the restricted category: `CaseTyped.ConstraintCompilerCategory` and
`CaseTyped.ArrowCategory` are not imported. No proof module and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralRestriction

open CentralLaws

/-! ## A map of tables (H8-15c, l. 31) -/

/-- **A map of tables** (supplied; ledger L.encoding; #58 record 7342327667, H8-15c, l. 31:
"Strict σ:Δ→Γ pulls back c,b,z,t by coordinate reindexing"): where each 1-cell, 2-cell, point and
arrow of `Δ` goes in `Γ`. Four functions on numbers, read at the indices of `Δ`'s tables. It is
supplied data: that it respects anything is said by `TableMap.Respects`, and nothing says that it
is a strict 2-functor. Objects have no component: #540's tables compare them and never list
them. -/
structure TableMap where
  /-- The image of each 1-cell. -/
  one : Nat → Nat
  /-- The image of each 2-cell. -/
  two : Nat → Nat
  /-- The image of each point. -/
  point : Nat → Nat
  /-- The image of each arrow. -/
  arrow : Nat → Nat

namespace TableMap

/-- **The identity map of tables** (supplied; ledger L.encoding; the review of #530, item 10,
"typed reindexing identities/composition"): each cell goes to itself. -/
def identity : TableMap := ⟨fun u => u, fun θ => θ, fun p => p, fun h => h⟩

/-- **The composite of two maps of tables** (supplied; ledger L.encoding; H8-15c, l. 31, "strict
composition of restrictions"): `σ` after `τ`. -/
def comp (σ τ : TableMap) : TableMap :=
  ⟨fun u => σ.one (τ.one u), fun θ => σ.two (τ.two θ), fun p => σ.point (τ.point p),
    fun h => σ.arrow (τ.arrow h)⟩

/-- **The image of an unknown** (supplied; ledger L.encoding; H8-15c, l. 31, "pulls back
c,b,z,t"): the unknown of the same family at the images of its indices. -/
def onUnknown (σ : TableMap) : Unknown → Unknown
  | .c k h => .c (σ.arrow k) (σ.arrow h)
  | .b u h => .b (σ.one u) (σ.arrow h)
  | .t w u p => .t (σ.one w) (σ.one u) (σ.point p)
  | .z θ p => .z (σ.two θ) (σ.point p)

/-- **Where the coordinates of `Δ` are read in `Γ`** (supplied; ledger L.encoding; H8-15c, l. 31,
"coordinate reindexing … Identity-normal fields may be literal zeros"): for each coordinate of
`Δ`, in order, the coordinate of `Γ` at which the image unknown stands, or none when the image is
no coordinate of `Γ`, which `Γ`'s device reads as the literal zero. -/
def images (σ : TableMap) (Δ Γ : Tables) : List (Option Nat) :=
  Δ.coordinates.map fun x => Γ.slot (σ.onUnknown x)

/-- **The reindexing of a map of tables** (supplied; ledger L.encoding; #58 record 7342327667,
H8-15c, l. 31: "pulls back c,b,z,t by coordinate reindexing … Identity-normal fields may be
literal zeros"): a map `ρ` of records in #530's sense, from `Γ`'s shape to `Δ`'s. The coordinate
`j` of `Δ` reads the coordinate of `Γ` at which the image of its unknown stands, or is the
constant `0` when the image is no coordinate of `Γ`. Beyond `Δ`'s coordinates it is the constant
`0`. A record of `Γ` read through it (`readThrough`) is its restriction along `σ`. -/
def reindex (σ : TableMap) (Δ Γ : Tables) : Nat → FieldSource := fun j =>
  match (σ.images Δ Γ)[j]? with
  | some (some i) => .coord i
  | _ => .const 0

end TableMap

/-! ## The unknowns that a law instance reads (H8-15b, ll. 18–24)

For each of #540's seven families, the unknowns of the law at an index, in the order in which
`CaseTyped.CentralLaws` writes the law. The index is the family's tuple, as its list of indices
has it. Each list is the list of unknowns of #544's reading at the index
(`CentralTables.Reading.unknowns`), the one descriptor of what a law reads: a thin wrapper, with
its name and type unchanged (the review of #544, review 6172458328, item 7). -/

/-- **The unknowns of the cocycle law at `(h, k, l)`** (supplied; ledger L.encoding; H8-15b,
l. 18): `c(k, h)`, `c(l, kh)`, `c(l, k)` and `c(lk, h)`, the unknowns of #544's
`CentralTables.cocycleReading` at the index. -/
def cocycleReads (T : Tables) (i : Nat × Nat × Nat) : List Unknown :=
  (CentralTables.cocycleReading T i.1 i.2.1 i.2.2).unknowns

/-- **The unknowns of the functor law at `(u, h, k)`** (supplied; ledger L.encoding; H8-15b,
l. 19): `b_u(k)`, `b_u(h)`, `b_u(kh)`, `c(k, h)` and `c(A_u k, A_u h)`, the unknowns of #544's
`CentralTables.functorReading` at the index. -/
def functorReads (T : Tables) (i : Nat × Nat × Nat) : List Unknown :=
  (CentralTables.functorReading T i.1 i.2.1 i.2.2).unknowns

/-- **The unknowns of the naturality law at `(θ, h)`** (supplied; ledger L.encoding; H8-15b,
l. 20): `b_u′(h)`, `b_u(h)`, `z_θ(b)`, `z_θ(a)`, `c(α_b, A_u h)` and `c(A_u′ h, α_a)`, for
`θ : u ⇒ u′` with components `α` and `h : a → b`, the unknowns of #544's
`CentralTables.naturalityReading` at the index. -/
def naturalityReads (T : Tables) (i : Nat × Nat) : List Unknown :=
  (CentralTables.naturalityReading T i.1 i.2).unknowns

/-- **The unknowns of the vertical law at `(θ, η, p)`** (supplied; ledger L.encoding; H8-15b,
l. 21): `z_(η∘θ)(p)`, `z_θ(p)`, `z_η(p)` and `c((Aη)_p, (Aθ)_p)`, the unknowns of #544's
`CentralTables.verticalReading` at the index. -/
def verticalReads (T : Tables) (i : Nat × Nat × Nat) : List Unknown :=
  (CentralTables.verticalReading T i.1 i.2.1 i.2.2).unknowns

/-- **The unknowns of the compositor naturality law at `(w, u, h)`** (supplied; ledger
L.encoding; H8-15b, l. 22): `b_wu(h)`, `b_u(h)`, `b_w(A_u h)`, `t_(w,u)(a)` and `t_(w,u)(b)`, for
`h : a → b`, the unknowns of #544's `CentralTables.compositorReading` at the index. -/
def compositorReads (T : Tables) (i : Nat × Nat × Nat) : List Unknown :=
  (CentralTables.compositorReading T i.1 i.2.1 i.2.2).unknowns

/-- **The unknowns of the associativity law at `(v, w, u, p)`** (supplied; ledger L.encoding;
H8-15b, l. 23): `t_(w,u)(p)`, `t_(v,wu)(p)`, `t_(v,w)(A_u p)` and `t_(vw,u)(p)`, the unknowns of
#544's `CentralTables.associativityReading` at the index. -/
def associativityReads (T : Tables) (i : Nat × Nat × Nat × Nat) : List Unknown :=
  (CentralTables.associativityReading T i.1 i.2.1 i.2.2.1 i.2.2.2).unknowns

/-- **The unknowns of the horizontal law at `(η, θ, p)`** (supplied; ledger L.encoding; H8-15b,
l. 24): `z_η(A_u′ p)`, `z_θ(p)`, `b_w(α_p)`, `c(β_(A_u′ p), A_w α_p)`, `t_(w′,u′)(p)`,
`z_(η*θ)(p)` and `t_(w,u)(p)`, for `η : w ⇒ w′` with components `β` and `θ : u ⇒ u′` with
components `α`, the unknowns of #544's `CentralTables.horizontalReading` at the index. -/
def horizontalReads (T : Tables) (i : Nat × Nat × Nat) : List Unknown :=
  (CentralTables.horizontalReading T i.1 i.2.1 i.2.2).unknowns

/-! ## The equations that a map of tables satisfies -/

namespace TableMap

/-- **A map of tables respects a law family** (supplied; ledger L.encoding; #58 record
7342327667, H8-15c, l. 31: "Aσ strictly respects compositions, endpoints, identities and
2-actions"; the review of #540, item 8 (b), "the actual strict base-map conditions"): at every
listed index of `Δ`'s family,
- (i) the image index is a listed index of `Γ`'s family: `σ` keeps the ranges and the typing
  tests there;
- (ii) the unknowns that `Δ`'s instance reads go to the unknowns that `Γ`'s instance reads at
  the image index, in order: `σ` commutes with the table entries that the instance reads;
- (iii) an unknown that `Δ`'s instance reads and that is no coordinate of `Δ` goes to one that
  is no coordinate of `Γ`: what `Δ`'s device reads as the literal zero, `Γ`'s device reads as the
  literal zero at the image.

A decidable statement about table entries, and exactly what `centralRestriction_laws` uses for
the family. No validity of either table is assumed, and (iii) is about the device's reading of a
non-coordinate as zero, whether the unknown is normalised, absent or ill-typed. -/
def RespectsFamily {ι : Type} (σ : TableMap) (Δ Γ : Tables) (indices : Tables → List ι)
    (image : ι → ι) (reads : Tables → ι → List Unknown) : Prop :=
  ∀ i ∈ indices Δ, image i ∈ indices Γ ∧
    (reads Δ i).map σ.onUnknown = reads Γ (image i) ∧
    ∀ x ∈ reads Δ i, x ∉ Δ.coordinates → σ.onUnknown x ∉ Γ.coordinates

/-- **The equations of the cocycle family** (supplied; ledger L.encoding; H8-15b, l. 18): at
every composable triple `(h, k, l)` of `Δ`, the images are a composable triple of `Γ`,
`σ(kh) = σk·σh`, `σ(lk) = σl·σk`, and the four `c` keep the literal zeros. -/
def RespectsCocycle (σ : TableMap) (Δ Γ : Tables) : Prop :=
  σ.RespectsFamily Δ Γ Tables.cocycleIndices
    (fun i => (σ.arrow i.1, σ.arrow i.2.1, σ.arrow i.2.2)) cocycleReads

/-- **The equations of the functor family** (supplied; ledger L.encoding; H8-15b, l. 19): at
every index `(u, h, k)` of `Δ`, the image is an index of `Γ`, `σ(kh) = σk·σh`,
`σ(A_u k) = A_σu(σk)`, `σ(A_u h) = A_σu(σh)`, and the five unknowns keep the literal zeros. -/
def RespectsFunctor (σ : TableMap) (Δ Γ : Tables) : Prop :=
  σ.RespectsFamily Δ Γ Tables.functorIndices
    (fun i => (σ.one i.1, σ.arrow i.2.1, σ.arrow i.2.2)) functorReads

/-- **The equations of the naturality family** (supplied; ledger L.encoding; H8-15b, l. 20): at
every index `(θ, h)` of `Δ`, the image is an index of `Γ`; `σ` commutes with the source and the
target of `θ` and of `h`, with `A_u h` and `A_u′ h`, and with the components of `θ` at the source
and the target of `h`; and the six unknowns keep the literal zeros. -/
def RespectsNaturality (σ : TableMap) (Δ Γ : Tables) : Prop :=
  σ.RespectsFamily Δ Γ Tables.naturalityIndices (fun i => (σ.two i.1, σ.arrow i.2))
    naturalityReads

/-- **The equations of the vertical family** (supplied; ledger L.encoding; H8-15b, l. 21): at
every index `(θ, η, p)` of `Δ`, the image is an index of `Γ`, `σ(η∘θ) = ση∘σθ`, `σ` commutes
with the components of `η` and of `θ` at `p`, and the four unknowns keep the literal zeros. -/
def RespectsVertical (σ : TableMap) (Δ Γ : Tables) : Prop :=
  σ.RespectsFamily Δ Γ Tables.verticalIndices
    (fun i => (σ.two i.1, σ.two i.2.1, σ.point i.2.2)) verticalReads

/-- **The equations of the compositor naturality family** (supplied; ledger L.encoding; H8-15b,
l. 22): at every index `(w, u, h)` of `Δ`, the image is an index of `Γ`, `σ(wu) = σw·σu`,
`σ(A_u h) = A_σu(σh)`, `σ` commutes with the source and the target of `h`, and the five unknowns
keep the literal zeros. -/
def RespectsCompositor (σ : TableMap) (Δ Γ : Tables) : Prop :=
  σ.RespectsFamily Δ Γ Tables.compositorIndices
    (fun i => (σ.one i.1, σ.one i.2.1, σ.arrow i.2.2)) compositorReads

/-- **The equations of the associativity family** (supplied; ledger L.encoding; H8-15b, l. 23):
at every index `(v, w, u, p)` of `Δ`, the image is an index of `Γ`, `σ(wu) = σw·σu`,
`σ(vw) = σv·σw`, `σ(A_u p) = A_σu(σp)`, and the four `t` keep the literal zeros. -/
def RespectsAssociativity (σ : TableMap) (Δ Γ : Tables) : Prop :=
  σ.RespectsFamily Δ Γ Tables.associativityIndices
    (fun i => (σ.one i.1, σ.one i.2.1, σ.one i.2.2.1, σ.point i.2.2.2)) associativityReads

/-- **The equations of the horizontal family** (supplied; ledger L.encoding; H8-15b, l. 24): at
every index `(η, θ, p)` of `Δ`, the image is an index of `Γ`; `σ` commutes with the source and
the target of `η` and of `θ`, with `η*θ`, with `A_u′ p`, with the component of `θ` at `p`, with
the component of `η` at `A_u′ p` and with `A_w` at the component of `θ`; and the seven unknowns
keep the literal zeros. -/
def RespectsHorizontal (σ : TableMap) (Δ Γ : Tables) : Prop :=
  σ.RespectsFamily Δ Γ Tables.horizontalIndices
    (fun i => (σ.two i.1, σ.two i.2.1, σ.point i.2.2)) horizontalReads

/-- **A map of tables that satisfies the equations** (supplied; ledger L.encoding; #58 record
7342327667, H8-15c, l. 31; the review of #540, item 8 (b)): the two tables have one modulus, and
the map respects each of the seven families. A decidable statement about table entries; it does
not say that the tables are valid, or that the map is a strict 2-functor. -/
def Respects (σ : TableMap) (Δ Γ : Tables) : Prop :=
  Δ.modulus = Γ.modulus ∧ σ.RespectsCocycle Δ Γ ∧ σ.RespectsFunctor Δ Γ ∧
    σ.RespectsNaturality Δ Γ ∧ σ.RespectsVertical Δ Γ ∧ σ.RespectsCompositor Δ Γ ∧
    σ.RespectsAssociativity Δ Γ ∧ σ.RespectsHorizontal Δ Γ

end TableMap

end CentralRestriction

/-! ## The statements

Each is a `Prop`, stated here before any proof; `CaseTyped.CentralRestrictionProofs` proves
them, each by its `_holds` theorem. They are stated of every two tables and every map of tables,
with no hypothesis but the equations named. -/

/-- **(R1) Restriction keeps the laws** (generated; ledger G1.rel, given S0.* and L.encoding;
proved in `CaseTyped.CentralRestrictionProofs`: `centralRestriction_laws_holds`; #58 record
7342327667, H8-15c, l. 31: "Source validity implies restricted validity"; the review of #540,
item 8 (b)): for every two tables `Δ` and `Γ`, every map of tables `σ` and every assignment `a`
of `Γ`'s coordinates, with `ρ` the reindexing,
- *the record read through `ρ` reads each unknown at its image*: for an unknown `x` whose image
  keeps the literal zero, the value of `x` in the record read through `ρ`, as `Δ`'s device reads
  it, is the value of the image of `x` in `a`, as `Γ`'s device reads it. An equality of
  integers;
- and when the two tables have one modulus, *family by family*: if `σ` respects the family,
  `Γ`'s law of `a` implies `Δ`'s law of the record read through `ρ`; if `σ` respects all seven,
  `Γ`'s seven laws imply `Δ`'s seven; and, for a positive modulus, a record of `Γ` is read to a
  record of `Δ`.

Equations in the cyclic `Z/m` on both sides; no pole, and no validity of the tables. The
converse is not claimed, and fails (`CentralRestriction.fixtureNotConverse`). -/
def centralRestriction_laws : Prop :=
  ∀ (Δ Γ : CentralLaws.Tables) (σ : CentralRestriction.TableMap) (a : Nat → Nat),
    (∀ x : CentralLaws.Unknown, (x ∉ Δ.coordinates → σ.onUnknown x ∉ Γ.coordinates) →
      Δ.value (readThrough (σ.reindex Δ Γ) a) x = Γ.value a (σ.onUnknown x)) ∧
    (Δ.modulus = Γ.modulus →
      (σ.RespectsCocycle Δ Γ → Γ.CocycleLaw a →
        Δ.CocycleLaw (readThrough (σ.reindex Δ Γ) a)) ∧
      (σ.RespectsFunctor Δ Γ → Γ.FunctorLaw a →
        Δ.FunctorLaw (readThrough (σ.reindex Δ Γ) a)) ∧
      (σ.RespectsNaturality Δ Γ → Γ.NaturalityLaw a →
        Δ.NaturalityLaw (readThrough (σ.reindex Δ Γ) a)) ∧
      (σ.RespectsVertical Δ Γ → Γ.VerticalLaw a →
        Δ.VerticalLaw (readThrough (σ.reindex Δ Γ) a)) ∧
      (σ.RespectsCompositor Δ Γ → Γ.CompositorLaw a →
        Δ.CompositorLaw (readThrough (σ.reindex Δ Γ) a)) ∧
      (σ.RespectsAssociativity Δ Γ → Γ.AssociativityLaw a →
        Δ.AssociativityLaw (readThrough (σ.reindex Δ Γ) a)) ∧
      (σ.RespectsHorizontal Δ Γ → Γ.HorizontalLaw a →
        Δ.HorizontalLaw (readThrough (σ.reindex Δ Γ) a)) ∧
      (σ.Respects Δ Γ → Γ.Laws a → Δ.Laws (readThrough (σ.reindex Δ Γ) a)) ∧
      (0 < Δ.modulus → Γ.IsRecord a → Δ.IsRecord (readThrough (σ.reindex Δ Γ) a)))

/-- **(R2) Restriction on admitted values and on members, through #530's substitution**
(generated; ledger G1.rel, given S0.* and L.encoding; proved in
`CaseTyped.CentralRestrictionProofs`: `centralRestriction_admitted_holds`; #58 record 7342327667,
H8-15c, l. 31: "This proves exact preimage at the level of closed codes and hence rigid
behaviours, not equality of raw guard lists"): for tables `Δ` and `Γ` with a positive modulus and
a map of tables `σ` that satisfies the equations, with `ρ` the reindexing,
- `ρ` is a map of records from `Γ`'s shape to `Δ`'s, in #530's sense (`RecordShape.ReadsFrom`);
- *`Γ`'s laws imply the pull-back of `Δ`'s constraints along `ρ`*: of a record of `Γ` that
  satisfies `Γ`'s seven laws, every constraint of `Δ` pulled back along `ρ` holds;
- *on admitted values*: a value that `Γ`'s compiled family admits is admitted by the compiled
  family of `Δ`'s constraints pulled back along `ρ`; and the value of an assignment that `Γ`'s
  family admits is read through `ρ` to a value that `Δ`'s family admits;
- *on members*, at any two sites: the closed point of a record of `Γ` that satisfies the laws is
  read through `ρ` to a member of `Δ`'s guarded behaviour; and every member of `Γ`'s guarded
  behaviour, raw ones included, is `≃_c` to the closed point of such a record.

The second and third clauses are #530's `constraintCompiler_substitution_holds`, read through
(R1). *What the pole gives is #520's*, through #530, #535 and #540's
`centralLaws_classification_holds`; nothing about it is proved again. The same admitted values
in the third clause, `≃_c`-classes in the fourth; the two families stand at different sorts, and
no guard list is compared. -/
def centralRestriction_admitted : Prop :=
  ∀ (Δ Γ : CentralLaws.Tables) (σ : CentralRestriction.TableMap),
    σ.Respects Δ Γ → 0 < Δ.modulus →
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

/-- **(R4) The identity and the composition of reindexings** (generated; ledger G1.rel, given
S0.* and L.encoding; proved in `CaseTyped.CentralRestrictionProofs`:
`centralRestriction_identity_comp_holds`; the review of #530, review 6164795280, item 10: "typed
reindexing identities/composition"; H8-15c, l. 31, "strict composition of restrictions on record
values"):
- *the identity*: for every tables, the identity map satisfies the equations; its reindexing
  reads each coordinate of the tables as itself, `FieldSource.coord` on the coordinates; and a
  record read through it is unchanged at every coordinate;
- *the composition*: for maps `τ : Ε → Δ` and `σ : Δ → Γ`, if both satisfy the equations, so does
  the composite; and if `σ` keeps the literal zeros among `τ`'s images of the coordinates of
  `Ε`, the reindexing of the composite is #530's `composeSources` of the two, *an equality of
  functions*, so that reading a record of `Γ` through it is reading through `σ`'s reindexing,
  then through `τ`'s.

Equalities of maps of records and of records; the identity's on the coordinates of the tables,
as the review of #535 has it (item 5). No category of tables is defined. -/
def centralRestriction_identity_comp : Prop :=
  (∀ T : CentralLaws.Tables,
    CentralRestriction.TableMap.identity.Respects T T ∧
    (∀ j, j < T.coordinates.length →
      CentralRestriction.TableMap.identity.reindex T T j = .coord j) ∧
    ∀ (a : Nat → Nat) (j : Nat), j < T.coordinates.length →
      readThrough (CentralRestriction.TableMap.identity.reindex T T) a j = a j) ∧
  ∀ (Ε Δ Γ : CentralLaws.Tables) (τ σ : CentralRestriction.TableMap),
    (τ.Respects Ε Δ → σ.Respects Δ Γ → (σ.comp τ).Respects Ε Γ) ∧
    ((∀ x ∈ Ε.coordinates, τ.onUnknown x ∉ Δ.coordinates →
        σ.onUnknown (τ.onUnknown x) ∉ Γ.coordinates) →
      (σ.comp τ).reindex Ε Γ = composeSources (τ.reindex Ε Δ) (σ.reindex Δ Γ) ∧
      ∀ a : Nat → Nat, readThrough ((σ.comp τ).reindex Ε Γ) a =
        readThrough (τ.reindex Ε Δ) (readThrough (σ.reindex Δ Γ) a))

/-! ## The fixtures (calibration)

The tables are data; each fixture is a `Prop`, stated here and proved in
`CaseTyped.SelectorCalibration`. Every number is labelled: [Lean] now that its fixture's `_holds`
theorem is proved, with [computed] where it is also the blind reproduction's (`reproduce.out`),
and [hand] where it is not stated. None is H8-15d's own: the correction (7343109274) withdrew
those. -/

namespace CentralRestriction

open CentralLaws

/-- **Fixture 1, restricted to its unit 1-cell** (calibration; ledger L.encoding; #58 record
7342327667, H8-15d, l. 36: "Restriction along trivial base 1-group inclusion, retaining C3
2-cells"; the reproduction's `fixture1_restricted`): the tables of `CentralLaws.fixtureOne` with
the 1-cell `e` alone and its three 2-cells; the same points and arrows. Each list is the
corresponding list of fixture 1, cut to the 1-cell `0` and the 2-cells `0`, `1` and `2`
(`fixtureUnitCell`). `m = 3`. The entries are supplied and not validated. -/
def fixtureOneUnit : Tables where
  modulus := 3
  cells1 := 1
  cells2 := 3
  points := 2
  arrows := 4
  sources1 := [0]
  targets1 := [0]
  identities1 := [0]
  composites1 := [[0]]
  sources2 := [0, 0, 0]
  targets2 := [0, 0, 0]
  identities2 := [0]
  verticals := [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
  horizontals := [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
  bases := [0, 0]
  sources := [0, 0, 1, 1]
  targets := [0, 1, 0, 1]
  identities := [0, 3]
  composites := [[0, 0, 2, 2], [1, 1, 3, 3], [0, 0, 2, 2], [1, 1, 3, 3]]
  pointImages := [[0, 1]]
  arrowImages := [[0, 1, 2, 3]]
  components := [[0, 3], [0, 3], [0, 3]]

/-- **(R5) Fixture 1 restricted to its unit 1-cell** (calibration; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.SelectorCalibration`:
`CentralRestriction.fixtureUnitCell_holds`; H8-15d, l. 36; `reproduce.out`, ll. 22–23): with `Δ`
the restricted tables, `Γ` fixture 1 and the identity map of tables, the inclusion,
- *the tables are fixture 1's, cut*: equalities of lists;
- `Δ` has 6 coordinates, `c(ab, ba)`, `c(ba, ab)`, and `z_θ(a)`, `z_θ(b)` for the two 2-cells
  that are no identity [Lean; first by hand, the brief's]; the reproduction's form has 4, one
  `z` being derived there;
- the inclusion satisfies the equations, and reads the six coordinates at the coordinates 0, 1,
  6, 7, 8 and 9 of `Γ`: none is a literal zero;
- *`Δ`'s laws, solved*: of a record of `Δ`, the seven laws hold iff `c(ba, ab) = c(ab, ba)`,
  `z_1(b) = z_1(a)` and `z_2(a) = z_2(b) = 2 z_1(a)`, equations between numbers below 3; so the
  compiled family of `Δ` admits exactly 9 values [Lean, as computed: "valid Δ-records 9"];
- *every record of `Δ` that satisfies the laws is a restriction, of 9 of the 81*: for each choice
  of two numbers below 3 there is a record of `Γ` that satisfies `Γ`'s laws, has those values at
  the coordinates `b_s(ab)` and `t_(s,s)(a)`, and is read to the record of `Δ`; and two records
  of `Γ` that satisfy the laws, are read to one record of `Δ` and agree at those two coordinates
  agree at all fourteen. So the lifts of a record are the 3 × 3 choices [Lean, as computed:
  "lifts per hit record [9]"].

A bijection in the last clause; *admission* in the count of 9; no pole. At this fixture the
converse of (R1) holds, so none is stated; `fixtureNotConverse` is where it fails. -/
def fixtureUnitCell : Prop :=
  (fixtureOneUnit.sources1 = fixtureOne.sources1.take 1 ∧
    fixtureOneUnit.targets1 = fixtureOne.targets1.take 1 ∧
    fixtureOneUnit.identities1 = fixtureOne.identities1 ∧
    fixtureOneUnit.composites1 = (fixtureOne.composites1.take 1).map (fun r => r.take 1) ∧
    fixtureOneUnit.sources2 = fixtureOne.sources2.take 3 ∧
    fixtureOneUnit.targets2 = fixtureOne.targets2.take 3 ∧
    fixtureOneUnit.identities2 = fixtureOne.identities2.take 1 ∧
    fixtureOneUnit.verticals = (fixtureOne.verticals.take 3).map (fun r => r.take 3) ∧
    fixtureOneUnit.horizontals = (fixtureOne.horizontals.take 3).map (fun r => r.take 3) ∧
    fixtureOneUnit.bases = fixtureOne.bases ∧ fixtureOneUnit.sources = fixtureOne.sources ∧
    fixtureOneUnit.targets = fixtureOne.targets ∧
    fixtureOneUnit.identities = fixtureOne.identities ∧
    fixtureOneUnit.composites = fixtureOne.composites ∧
    fixtureOneUnit.pointImages = fixtureOne.pointImages.take 1 ∧
    fixtureOneUnit.arrowImages = fixtureOne.arrowImages.take 1 ∧
    fixtureOneUnit.components = fixtureOne.components.take 3) ∧
  fixtureOneUnit.coordinates = [.c 1 2, .c 2 1, .z 1 0, .z 1 1, .z 2 0, .z 2 1] ∧
  TableMap.identity.Respects fixtureOneUnit fixtureOne ∧
  TableMap.identity.images fixtureOneUnit fixtureOne =
    [some 0, some 1, some 6, some 7, some 8, some 9] ∧
  (∀ b : Nat → Nat, fixtureOneUnit.IsRecord b →
    (fixtureOneUnit.Laws b ↔
      b 1 = b 0 ∧ b 3 = b 2 ∧ b 4 = (2 * b 2) % 3 ∧ b 5 = (2 * b 2) % 3)) ∧
  (∃ L : List (Term signature), L.Nodup ∧ L.length = 9 ∧
    ∀ v, GuardAdmitted fixtureOneUnit.shape.sort
      (fixtureOneUnit.shape.guards fixtureOneUnit.constraints) v ↔ v ∈ L) ∧
  (∀ b : Nat → Nat, fixtureOneUnit.IsRecord b → fixtureOneUnit.Laws b →
    ∀ x y : Nat, x < 3 → y < 3 →
      ∃ a : Nat → Nat, fixtureOne.IsRecord a ∧ fixtureOne.Laws a ∧ a 2 = x ∧ a 4 = y ∧
        ∀ j, j < 6 →
          readThrough (TableMap.identity.reindex fixtureOneUnit fixtureOne) a j = b j) ∧
  (∀ a a' : Nat → Nat, fixtureOne.IsRecord a → fixtureOne.Laws a → fixtureOne.IsRecord a' →
    fixtureOne.Laws a' →
    (∀ j, j < 6 → readThrough (TableMap.identity.reindex fixtureOneUnit fixtureOne) a j =
      readThrough (TableMap.identity.reindex fixtureOneUnit fixtureOne) a' j) →
    a 2 = a' 2 → a 4 = a' 4 → ∀ i, i < 14 → a i = a' i) ∧
  9 = 3 * 3

/-- **Fixture 2, restricted to its identity 2-cell** (calibration; ledger L.encoding): the tables
of `CentralLaws.fixtureTwo` with the one 2-cell `0`, the identity; the same 1-cell, point and
arrows. `Γ = B²C3` acting on `BC3` is cut to the group `C3` with no 2-cell but identities. `m = 3`.
The entries are supplied and not validated. -/
def fixtureTwoTrivial : Tables where
  modulus := 3
  cells1 := 1
  cells2 := 1
  points := 1
  arrows := 3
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
  sources := [0, 0, 0]
  targets := [0, 0, 0]
  identities := [0]
  composites := [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
  pointImages := [[0]]
  arrowImages := [[0, 1, 2]]
  components := [[0]]

/-- **(R3) Not the converse** (calibration; ledger G1.rel, given S0.* and L.encoding;
proved in `CaseTyped.SelectorCalibration`: `CentralRestriction.fixtureNotConverse_holds`; #58
record 7342327667, H8-15c, l. 31: "Source validity implies restricted validity, NOT converse in
general"): with `Δ` fixture 2 restricted to its identity 2-cell, `Γ` fixture 2 and the identity
map of tables, the inclusion,
- *the tables are fixture 2's, cut* to the 2-cell `0`: equalities of lists;
- `Δ` has 4 coordinates, `c(1, 1)`, `c(1, 2)`, `c(2, 1)` and `c(2, 2)`, and no `z`;
- the inclusion satisfies the equations, and reads the four coordinates at the coordinates 0, 1,
  2 and 3 of `Γ`;
- the record `(1, 1, 1, 0)` of `Δ` satisfies `Δ`'s seven laws. Read by hand, it is a normalised
  2-cocycle of `C3` with values in `Z/3`, `c(1, 2) = c(2, 1) = c(1, 1) + c(2, 2)`; no cohomology
  is formalised;
- *and it is the restriction of no record of `Γ` that satisfies `Γ`'s seven laws*: `Γ`'s laws
  give `c(1, 1) = c(2, 2)` (#540's `fixtureTwoSolved`), and here they are `1` and `0`.

So the converse of (R1) fails at this fixture [Lean; a fixture of this module's author, with
no reference]. By hand, not stated: 9 records satisfy `Δ`'s laws, and 3 of them are
restrictions. -/
def fixtureNotConverse : Prop :=
  (fixtureTwoTrivial.sources2 = fixtureTwo.sources2.take 1 ∧
    fixtureTwoTrivial.targets2 = fixtureTwo.targets2.take 1 ∧
    fixtureTwoTrivial.identities2 = fixtureTwo.identities2 ∧
    fixtureTwoTrivial.verticals = (fixtureTwo.verticals.take 1).map (fun r => r.take 1) ∧
    fixtureTwoTrivial.horizontals = (fixtureTwo.horizontals.take 1).map (fun r => r.take 1) ∧
    fixtureTwoTrivial.components = fixtureTwo.components.take 1 ∧
    fixtureTwoTrivial.sources1 = fixtureTwo.sources1 ∧
    fixtureTwoTrivial.targets1 = fixtureTwo.targets1 ∧
    fixtureTwoTrivial.identities1 = fixtureTwo.identities1 ∧
    fixtureTwoTrivial.composites1 = fixtureTwo.composites1 ∧
    fixtureTwoTrivial.bases = fixtureTwo.bases ∧ fixtureTwoTrivial.sources = fixtureTwo.sources ∧
    fixtureTwoTrivial.targets = fixtureTwo.targets ∧
    fixtureTwoTrivial.identities = fixtureTwo.identities ∧
    fixtureTwoTrivial.composites = fixtureTwo.composites ∧
    fixtureTwoTrivial.pointImages = fixtureTwo.pointImages ∧
    fixtureTwoTrivial.arrowImages = fixtureTwo.arrowImages) ∧
  fixtureTwoTrivial.coordinates = [.c 1 1, .c 1 2, .c 2 1, .c 2 2] ∧
  TableMap.identity.Respects fixtureTwoTrivial fixtureTwo ∧
  TableMap.identity.images fixtureTwoTrivial fixtureTwo = [some 0, some 1, some 2, some 3] ∧
  fixtureTwoTrivial.IsRecord (fun i => [1, 1, 1, 0].getD i 0) ∧
  fixtureTwoTrivial.Laws (fun i => [1, 1, 1, 0].getD i 0) ∧
  ∀ a : Nat → Nat, fixtureTwo.IsRecord a → fixtureTwo.Laws a →
    ¬ ∀ j, j < 4 →
      readThrough (TableMap.identity.reindex fixtureTwoTrivial fixtureTwo) a j =
        [1, 1, 1, 0].getD j 0

end CentralRestriction

end TranscendentalSyntax.MLL.CaseTyped
