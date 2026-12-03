import Experiments.CaseTyped.CentralLaws

/-!
# R_c⁺: selectors with variable endpoints, statement first (H8-15c)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the statement-first specification of the first
half of H8-15c (#58 record 7342327667, l. 29), which the reviews of #530 and of #535 put after
H8-15b's law families (review 6164795280, item 10; review 6166690965, item 9): a lookup whose
endpoints are fields of the record, `q = b_u(h)` with `u` and `h` unknown, compiled to constraints
of #530's compiler by enumerating the valid selector tuples. It is specified as the compiler and
the central laws were: every result and every fixture is a `def … : Prop`, stated here before any
proof. The seven statements are since **proved**, each by its `_holds` theorem, in
`CaseTyped.SelectorProofs`; the four fixtures are proved in `CaseTyped.SelectorCalibration`.
Nothing is proved in this module, and no existing module or statement changes.

**Three things are kept apart.**
- *What is supplied*: the lookup, that is, its selector coordinates, its output coordinate and its
  table of rows; the record's shape; the constraints that the lookup compiles to; and #530's
  encoding and compiler. Everything under "What it defines" is a supplied row of the ledger.
- *What is derived here*: that a row's constraint means its branch (`selectors_row_iff`), that the
  lookup's constraints mean the function it tabulates (`selectors_lookup_iff`), that they are
  well-scoped exactly when the lookup is (`selectors_wellScoped`), what a row out of range
  compiles to (`selectors_outOfRange`), and what a system with the lookup admits
  (`selectors_added`). These are about lists and records; no pole enters.
- *What the pole gives*: the classification of the members of the guarded behaviour, which is
  #520's, through #530 and #535 (`selectors_admitted`, `selectors_classification`). Nothing about
  `P_sh` is stated again.

**What it defines.** All in the namespace `Selectors`.
- *What a row selects* (`select`, `sourceSlots`): #530's `FieldSource`, a coordinate of the record
  or a constant. "Constants use no field coordinate" (H8-15c, l. 29). So a selected value is one
  of three things: a coordinate; a constant; or, for an unknown of #540's central record that is
  no coordinate, the literal zero that #540's device reads there (`sourceOf`), which is the
  constant `0`.
- *A lookup* (`Row`, `Lookup`): selector coordinates, an output coordinate, and a finite table of
  rows, each a selector tuple with what the output must equal there. A selector tuple with no row
  is rejected, as an ill-typed one. The rows are the supplied list of the valid tuples: nothing
  here says that they are exactly the tuples that an interpretation types.
- *Its constraints* (`Lookup.rowConstraint`, `Lookup.validConstraint`, `Lookup.constraints`), as
  #530's `LocalConstraint`s over a shape: one for each row, on the selectors, the output and the
  selected coordinate, which allows every assignment except those at the row's tuple whose output
  differs from the selected value; and one on the selectors, which allows exactly the tuples that
  have a row. *Aliasing comes before the complement is enumerated*: each scope is the distinct
  coordinates (`Lookup.rowScope`, `Lookup.validScope`), so a selected coordinate that is a
  selector, or the output itself, is one slot, and a relation is listed on the distinct
  coordinates, read through `tupleRecord`.
- *What the lookup means* (`Lookup.InGraph`, `Lookup.rowAt`, `Lookup.valueAt`): the record's
  selector tuple has a row and its output is the value that each such row selects; and the partial
  function that the table tabulates.
- *The side conditions* (`Lookup.WellScoped`, `SourceTyped`, `Lookup.Valid`) and the validation
  (`sourceTyped`, `Lookup.validate`), a `Bool`.
- *A record with the lookup's fields set* (`Lookup.withTuple`, `Lookup.place`), and the records
  that a system with the lookup admits (`Lookup.Admits`).
- *The fixture's data* (`extend`, `sourceOf`, `endpointFields`, `endpointShape`,
  `endpointLookup`, `fixtureOneShape`, `fixtureOneLookup`, and the small shapes and lookups of the
  regressions).

**What it states.** Each is a `Prop`; none is proved here. All seven are proved, each by its
`_holds` theorem, in `CaseTyped.SelectorProofs`.
- (S1) `selectors_wellScoped`: the validation decides the side conditions; the lookup's
  constraints are well-scoped iff the lookup is, and #535's validation and checked compiler
  succeed on them iff it is; each constraint has no coordinate twice, no row twice, rows that are
  assignments of allowed values, and is its own aliased form; and a well-scoped system with a
  well-scoped lookup is a `WellScopedSystem`.
- (S2) `selectors_row_iff`: a row's constraint reads the selectors, the output and the selected
  coordinate, each once, and holds of a record iff the record is in range on them and either its
  selectors are not the row's tuple or its output is the selected value.
- (S3) `selectors_lookup_iff`: the constraint on the selectors holds iff the tuple has a row; on a
  record in range, all the lookup's constraints hold iff the record is in the lookup's graph; when
  no tuple has two rows, that is the function the table tabulates, and a record has one row; and
  the output is determined by the rest of the record.
- `selectors_outOfRange`: what a row out of range compiles to.
- (S4) `selectors_admitted` and `selectors_classification`: admission and the classification of
  the members for a system with a lookup, instances of #535's two checked theorems.
- (S5) `selectors_added`: a system on the fields that are neither a selector nor the output, with
  the lookup, admits exactly the pairs of an admitted record and a row, the output read off; a
  bijection, with the count as its last clause.

**The fixtures,** each a `Prop`, proved in `CaseTyped.SelectorCalibration`:
(S6) `Selectors.fixtureEndpoints`, H8-15b's lookup `q = b_u(h : a → d)` at #540's
`CentralLaws.fixtureOne`, with its counts of cylinders; `Selectors.fixtureEndpointsAdmitted` and
`Selectors.fixtureEndpointsCandidates`, the admitted values with and without the lookup; and
`Selectors.fixtureRegressions`, on three fields: an ill-typed selector, a selected coordinate that
is a selector or the output, rows out of range, and an ill-scoped lookup.

**The numbers, and their standing.** [computed] is the blind reproduction's `reproduce.out`
(ll. 18–20), on its form of fixture 1 with ten coordinates, which #540 does not have; a number
is [Lean] once its fixture's `_holds` theorem is proved, and every number below now is. H8-15d's
own numbers are evidence of nothing: its author withdrew them (7343109274).
- The lookup has 8 rows, one for each selector triple, and none is ill-typed [Lean; first by
  hand].
- It compiles to 24 forbidden cylinders, 2 for each of the six rows whose value is the literal
  zero and 6 for each of the two rows that read a coordinate [Lean, as computed: "forbidden
  cylinders 24"].
- The four new fields have one reserve cylinder each [Lean, as computed: "reserve guards 4 (u,
  a, d, q)"]; the shape has 18 fields, so the lookup alone compiles to 18 + 24 cylinders [Lean; a
  new number].
- The system without the lookup admits 1,944 values on that shape, and with it 648, which is
  81 × 8 [Lean, as computed: "candidates … 1,944; admitted 648"]. The reproduction's
  candidates are its 81 records with each selector triple and each output; here they are the
  admitted values of the 14-coordinate system on the extended shape.

**Source contract.** The #58 records, by comment id, with the lines of the comment body.
- H8-15 (7342327667), §c, l. 29: "A lookup like q=b_u(h) with u,h unknown is a constraint with
  selector coordinates. Enumerate each well-typed selector tuple s (reject ill-typed choices by
  separate guards). For that branch, read only the selected coordinate i(s), and generate
  forbidden cylinders fixing s, q and that coordinate when q≠r_i(s). Constants use no field
  coordinate. More general equations select finitely many coordinates per branch, merge aliases
  and enumerate inconsistent local valuations. Soundness/completeness: every closed candidate has
  one selector branch; only that branch's cylinders can match; their complement is exactly the
  required relation. No claim that an arbitrary stellar variable can dynamically index a field
  without this finite branching. Distinguish record sharing (one field slot) from wildcard
  variables in each guard's separate scope." A hand statement, taken as written.
- H8-15, §a, l. 13: "identify aliases BEFORE enumerating forbidden assignments, or enumerate
  consistent valuations on distinct coordinates". §d, l. 36: "Variable endpoints: extra selectors
  u,a,d∈{0,1} and output q∈C3 for b_u(h:a→d)", the fixture's description, which is used; its
  numbers, which are not.
- The correction (7343109274): "none of the following is evidence", of all of §d, "variable
  endpoints: 24 cylinders and 4 reserve guards, and 1,944 candidates with 648 admitted" among
  them; "What stands: H8-15a–c as hand arguments only".
- The blind reproduction (7343331874; `evidence/h8-15` on `research/h8-evidence`):
  `reproduce.py`, `variable_endpoints` (ll. 351–385), which lists a cylinder for each selector
  triple, output and value that disagree; `reproduce.out`, ll. 18–20; its README, ll. 43–44 and
  60. Its counts are [computed]; it is not run here.
- The review of #530 (review 6164795280), item 10: "Then variable-endpoint selector compilation
  (finite valid selector tuples, ill-typed selector rejection, aliasing before complement
  enumeration), and typed reindexing identities/composition." Its item 3: "do not conflate an
  empty allowed relation with malformed scope".
- The review of #540 (review 6170157907, of its head 174cfb91), item 8 (b): "Proceed to H8-15c's
  variable-endpoint branch compiler with typed selector rejection, aliasing of selector/output/read
  slots, constants/normalizations, exact branch completeness and read-through restriction. … Do
  not require polynomial complexity for arbitrary local scope." Its item 3: "This is checked
  construction of record scopes, not checked interpretation of table entries. … Before selector
  compilation is advertised as valid coherence of user-supplied mathematical structures, require a
  separate valid-table interface … Do not equate absent/ill-typed unknowns with legitimately
  normalized zeros in that validated interface." Its item 1: "the present implementation is for
  cyclic coefficients Z/m".
- The review of #535 (review 6166690965), item 9: "Then variable-endpoint selector compilation
  with checked scope/range semantics, and the finite-table comparison. Keep finite field carriers,
  laws and encoding supplied; interaction supplies admission/classification under the stipulated
  guard regime. No claim of dependent formation, higher identity or original C3/B1.5 closure." Its
  item 1: "Accept validation of scopes only … Do not impose extra row-validity policy on this
  API."
- `CaseTyped.ConstraintCompiler` (#530), `CaseTyped.ConstraintCompilerChecked` (#535) and
  `CaseTyped.CentralLaws` (#540): `LocalConstraint`, `FieldSource`, `slotValue`,
  `distinctCoordinates`, `RecordShape` and its operations, `WellScopedSystem`,
  `RecordShape.validate`, `RecordShape.compileChecked`, and, for the fixture,
  `CentralLaws.Tables` and `CentralLaws.fixtureOne`.

**What is not claimed.**
- Any proof in this module.
- That a stellar variable indexes a field (H8-15c, l. 29: "No claim that an arbitrary stellar
  variable can dynamically index a field without this finite branching"). A selector is a field
  of the record with finitely many values, and the branching is enumerated: one constraint for
  each row.
- Several selected coordinates in one branch, or several lookups in an order of dependency. This
  is one lookup with one output, and a row reads one coordinate or a constant. H8-15c's branch
  equations with several selected coordinates need a generalisation, and cycles between lookups
  are not covered.
- "More general equations" (l. 29): a row selects one coordinate or a constant. No equation that
  selects several coordinates in a branch is compiled.
- Anything about dependent or higher types, identity types or univalence. A lookup is supplied
  data, three finite lists; what interaction supplies is admission and the classification, in the
  stipulated guard regime.
- *Valid coherence of a mathematical structure.* The lookup and its theorems are relative to
  supplied data. `CentralLaws.Tables`' entries are not validated (the review of #540, item 3):
  nothing here says that the fixture's tables are a strict 2-groupoid with a strict action, and
  #540's device reads an unknown that is absent or ill-typed as the literal zero, exactly as it
  reads a normalised one. `sourceOf` copies that reading and does not call it a normalisation;
  at fixture 1 the fixture states that each row that selects the literal zero is that of a typed,
  normalised unknown. A validated table interface is not built here.
- A bound that is polynomial in a scope's arity: a row's relation is listed by enumerating the
  assignments of its scope, as #530's compiler enumerates its complement.
- Minimality of the compiled family, or deduplication: a row's forbidden assignments are
  enumerated, and two rows may give one cylinder.
- A comparison with the table category, with the restricted category of well-scoped systems or
  with pseudofunctors; no raw symbolic compilation of arrows.
- The reproduction's form of fixture 1 with ten coordinates. The fixture is #540's, with
  fourteen.

**Choices made here,** where the sources leave something open.
- *A row's value is #530's `FieldSource`*, a coordinate or a constant, the type of a map of
  records' entries. An unknown of the central record that is no coordinate is the constant `0`,
  as #540's device reads it (H8-15c, l. 31: "Identity-normal fields may be literal zeros").
- *The coefficients are the cyclic `Z/m`*, as in #540: a coordinate's values are the numbers below
  `m`, which are the elements of the group `Z/m` when `m > 0`. The fixture has `m = 3`. Nothing
  here uses a rank or a nullity.
- *The constraints are relative to a shape*: a relation is listed by enumerating the assignments
  of allowed values to its scope, so the ranges are the shape's.
- *Each constraint is written on its distinct coordinates*, in the order of the first slots: the
  selectors, the output, the selected coordinate. It is its own aliased form, so #530's aliasing
  step finds nothing to merge.
- *Two levels of side conditions.* `Lookup.WellScoped` is what well-scoped constraints need, and
  no more: #535's checked compiler succeeds iff it holds. `Lookup.Valid` adds what makes the
  lookup a function with the stated count: distinct selectors, an output that is no selector,
  rows whose tuples are assignments of allowed values, no tuple twice, and values typed for the
  output, none of them the output itself.
- *A row out of range is not rejected by #535's checked compiler*, which validates scopes only, as
  its review decided (item 1). `selectors_outOfRange` says what it compiles to: a tuple that is no
  assignment of allowed values to the selectors compiles to no cylinder, and its row is listed in
  vain; a constant that is no allowed value of the output closes its branch, one cylinder for each
  assignment at the row's tuple. `Lookup.validate` rejects both.
- *A value is typed for the output* when it is an allowed constant, or a coordinate of the shape,
  other than the output, with at most as many allowed values: #530's condition on a map of
  records (`RecordShape.ReadsFrom`), at one coordinate.
- *(S5) is on one shape*: the system's constraints read neither a selector nor the output, and an
  admitted record is taken up to those fields. It is stated as a bijection, by `Lookup.place`;
  the count is its last clause. Its multiplier is the number of the system's satisfying
  assignments on the coordinates outside the lookup, which a supplied list gives. It is not the
  number of the system's admitted values on the shape, where the lookup's fields are free.
- *The order*: the rows' constraints in the order of the table, then the constraint on the
  selectors.
- *The fixture's lookup reads the endpoints* `a` and `d` of `h : a → d`, as H8-15d describes it;
  that determines `h` at fixture 1, whose fibre is a pair groupoid, the arrow `a → d` being the
  number `2a + d`. The new fields follow the record's fourteen, in the order `u`, `a`, `d`, `q`.

**Choice.** No declaration of this module uses `Classical.choice`: the definitions are
computations on lists, and the statements are `Prop`s.

**Ledger** (plan §4). Scope: base. Supplied here: what a row selects, the lookup, its constraints,
its meaning, its side conditions and validation, and the records with its fields set
(L.encoding). Generated here, each stated here and proved in `CaseTyped.SelectorProofs` (lean
proved), none a target row, since in the base scope target rows stand only in
`CaseTyped.Targets`: the seven statements (G1.rel, given S0.* and L.encoding). Calibration: the
fixtures' data (S0.sorts, L.encoding; lean target, as #530's fixture data) and the four fixtures
(G1.rel, given S0.* and L.encoding; lean proved), proved in `CaseTyped.SelectorCalibration`.

**Imports.** `CaseTyped.CentralLaws`, for the fixture's tables, and through it
`CaseTyped.ConstraintCompilerChecked` and `CaseTyped.ConstraintCompiler`, for the constraints,
the shapes and the checked compiler. Nothing of the restricted
category: `CaseTyped.ConstraintCompilerCategory` and `CaseTyped.ArrowCategory` are not imported.
No proof module and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace Selectors

deriving instance DecidableEq for FieldSource

/-! ## What a row selects -/

/-- **The value that a source selects in a record** (supplied; ledger L.encoding; #58 record
7342327667, H8-15c, l. 29: "read only the selected coordinate i(s) … Constants use no field
coordinate"): the record's value at the coordinate, or the constant. -/
def select (v : FieldSource) (a : Nat → Nat) : Nat :=
  match v with
  | .coord i => a i
  | .const k => k

/-- **The coordinate that a source reads** (supplied; ledger L.encoding; H8-15c, l. 29,
"Constants use no field coordinate"): the one coordinate, or none for a constant. -/
def sourceSlots : FieldSource → List Nat
  | .coord i => [i]
  | .const _ => []

/-- **The record of a tuple on a scope** (supplied; ledger L.encoding): the value that the tuple
gives each coordinate of the scope, at its first slot (#530's `slotValue`), and `0` elsewhere. A
relation on distinct coordinates is listed by reading a property of records on it. -/
def tupleRecord (J u : List Nat) : Nat → Nat := fun i => (slotValue J u i).getD 0

/-! ## A lookup (H8-15c, l. 29) -/

/-- **A row of a lookup** (supplied; ledger L.encoding; #58 record 7342327667, H8-15c, l. 29:
"Enumerate each well-typed selector tuple s … For that branch, read only the selected coordinate
i(s)"): a selector tuple, one value for each selector, and what the output must equal at it, a
coordinate of the record or a constant. -/
structure Row where
  /-- The selector tuple: a value for each selector coordinate. -/
  tuple : List Nat
  /-- What the output equals at this tuple: a coordinate, or a constant. -/
  value : FieldSource
  deriving DecidableEq

/-- **A lookup** (supplied; ledger L.encoding; #58 record 7342327667, H8-15c, l. 29: "A lookup
like q=b_u(h) with u,h unknown is a constraint with selector coordinates"): the coordinates of the
selectors, the coordinate of the output, and a finite table of rows. The selector tuples that have
a row are the valid ones, by supply, and a tuple with no row is rejected: no typing of the tuples
is checked against an interpretation. A selector is a field of the record,
with finitely many values; nothing here is a stellar variable. It is supplied data. -/
structure Lookup where
  /-- The selector coordinates, in the order of the tuples' entries. -/
  selectors : List Nat
  /-- The output coordinate. -/
  output : Nat
  /-- The table: a row for each valid selector tuple. -/
  rows : List Row
  deriving DecidableEq

namespace Lookup

/-- **The slots that a row reads, as written** (supplied; ledger L.encoding; H8-15c, l. 29,
"fixing s, q and that coordinate"): the selectors, the output and the selected coordinate. A
coordinate may stand at two slots: the selected coordinate may be a selector, or the output. -/
def slots (L : Lookup) (r : Row) : List Nat := L.selectors ++ L.output :: sourceSlots r.value

/-- **The scope of a row's constraint** (supplied; ledger L.encoding; #58 record 7342327667,
H8-15a, l. 13: "identify aliases BEFORE enumerating forbidden assignments"; the review of #530,
item 10, "aliasing before complement enumeration"): the distinct coordinates of the row's slots,
each once, in the order of the first slots. A selected coordinate that is a selector, or the
output itself, is one slot of the scope, not two. -/
def rowScope (L : Lookup) (r : Row) : List Nat := distinctCoordinates (L.slots r)

/-- **The constraint of a row** (supplied; ledger L.encoding; #58 record 7342327667, H8-15c,
l. 29: "generate forbidden cylinders fixing s, q and that coordinate when q≠r_i(s)"): on the
row's scope, the relation that lists every assignment of allowed values except those at the row's
selector tuple whose output differs from the selected value. The ranges are the shape's. Its
forbidden assignments, which #530's compiler enumerates, are those at this tuple with another
output. That it holds iff the branch does is `selectors_row_iff`. -/
def rowConstraint (S : RecordShape) (L : Lookup) (r : Row) : LocalConstraint where
  scope := L.rowScope r
  allowed := (S.assignments (L.rowScope r)).filter fun u =>
    decide (L.selectors.map (tupleRecord (L.rowScope r) u) ≠ r.tuple ∨
      tupleRecord (L.rowScope r) u L.output = select r.value (tupleRecord (L.rowScope r) u))

/-- **The scope of the constraint on the selectors** (supplied; ledger L.encoding): the distinct
selector coordinates. -/
def validScope (L : Lookup) : List Nat := distinctCoordinates L.selectors

/-- **The constraint on the selectors** (supplied; ledger L.encoding; #58 record 7342327667,
H8-15c, l. 29: "Enumerate each well-typed selector tuple s (reject ill-typed choices by separate
guards)"; the review of #530, item 10, "finite valid selector tuples, ill-typed selector
rejection"): on the selectors, the relation that lists exactly the assignments whose selector
tuple has a row. Its forbidden assignments are the tuples with no row, one cylinder each: the
tuples that the supplied table treats as ill-typed. -/
def validConstraint (S : RecordShape) (L : Lookup) : LocalConstraint where
  scope := L.validScope
  allowed := (S.assignments L.validScope).filter fun u =>
    decide (L.selectors.map (tupleRecord L.validScope u) ∈ L.rows.map Row.tuple)

/-- **The constraints of a lookup** (supplied; ledger L.encoding; H8-15c, l. 29): one for each
row, in the order of the table, then the one on the selectors. With a shape they are the input of
#535's checked compiler; that they are well-scoped iff the lookup is, is
`selectors_wellScoped`. -/
def constraints (S : RecordShape) (L : Lookup) : List LocalConstraint :=
  L.rows.map (L.rowConstraint S) ++ [L.validConstraint S]

/-! ### What a lookup means -/

/-- **A record in the graph of a lookup** (supplied; ledger L.encoding; H8-15c, l. 29: "every
closed candidate has one selector branch … their complement is exactly the required relation"):
the record's selector tuple has a row, and the record's output is the value that each row of that
tuple selects. When no tuple has two rows this is `q = f(selectors)` for the function `f` that the
table tabulates (`Lookup.valueAt`). -/
def InGraph (L : Lookup) (a : Nat → Nat) : Prop :=
  (∃ r ∈ L.rows, r.tuple = L.selectors.map a) ∧
    ∀ r ∈ L.rows, r.tuple = L.selectors.map a → a L.output = select r.value a

/-- **The row of a selector tuple** (supplied; ledger L.encoding): the first row of the table at
that tuple, if there is one. -/
def rowAt (L : Lookup) (s : List Nat) : Option Row := L.rows.find? fun r => decide (r.tuple = s)

/-- **The function that a lookup tabulates** (supplied; ledger L.encoding; H8-15c, l. 29, "A
lookup like q=b_u(h)"): the value that the row of the record's selector tuple selects in the
record; none when the tuple is ill-typed. A partial function of the record. -/
def valueAt (L : Lookup) (a : Nat → Nat) : Option Nat :=
  (L.rowAt (L.selectors.map a)).map fun r => select r.value a

/-! ### The side conditions, and the validation -/

/-- **A well-scoped lookup** (supplied; ledger L.encoding; H8-15a, l. 7, "scope J⊆I"): every
selector is a coordinate of the shape, and so are the output and the selected coordinate of each
row. It is exactly what the lookup's constraints need to be well-scoped
(`selectors_wellScoped`). The rows' tuples and constants are not read. -/
def WellScoped (S : RecordShape) (L : Lookup) : Prop :=
  (∀ i ∈ L.selectors, i < S.arity) ∧
    ∀ r ∈ L.rows, L.output < S.arity ∧ ∀ i ∈ sourceSlots r.value, i < S.arity

end Lookup

/-- **A value typed for an output** (supplied; ledger L.encoding; the review of #535, item 9,
"checked scope/range semantics"): a constant that is an allowed value of the output; or a
coordinate of the shape, other than the output, with at most as many allowed values as the
output. It is #530's condition on a map of records (`RecordShape.ReadsFrom`), at one coordinate,
with the output excluded. -/
def SourceTyped (S : RecordShape) (out : Nat) : FieldSource → Prop
  | .coord i => i < S.arity ∧ i ≠ out ∧ S.size i ≤ S.size out
  | .const k => k < S.size out

/-- **The check that a value is typed for an output** (supplied; ledger L.encoding):
`SourceTyped`, as a `Bool`. -/
def sourceTyped (S : RecordShape) (out : Nat) : FieldSource → Bool
  | .coord i => decide (i < S.arity) && decide (i ≠ out) && decide (S.size i ≤ S.size out)
  | .const k => decide (k < S.size out)

namespace Lookup

/-- **A valid lookup** (supplied; ledger L.encoding; the review of #535, item 9, "checked
scope/range semantics"; H8-15c, l. 29, "each well-typed selector tuple"): the selectors and the
output are coordinates of the shape; no coordinate is a selector twice, and the output is no
selector; every row's tuple is an assignment of allowed values to the selectors; no tuple has two
rows; and every row's value is typed for the output. Under it the lookup is a function of the
selectors and of the selected coordinates, with values in the output's range
(`selectors_added`). It is decided by `Lookup.validate`. -/
def Valid (S : RecordShape) (L : Lookup) : Prop :=
  (∀ i ∈ L.selectors, i < S.arity) ∧ L.output < S.arity ∧ L.selectors.Nodup ∧
    L.output ∉ L.selectors ∧ (∀ r ∈ L.rows, r.tuple ∈ S.assignments L.selectors) ∧
    (L.rows.map Row.tuple).Nodup ∧ ∀ r ∈ L.rows, SourceTyped S L.output r.value

/-- **The validation of a lookup** (supplied; ledger L.encoding; the review of #530, item 3,
"Ideally add decidable validation and an iff for success"; the review of #535, item 9, "checked
scope/range semantics"): `true` when the lookup is valid for the shape
(`selectors_wellScoped`). Unlike #535's validation, which reads the scopes only, it reads the
table: a row out of range fails it. -/
def validate (S : RecordShape) (L : Lookup) : Bool :=
  L.selectors.all (fun i => decide (i < S.arity)) && decide (L.output < S.arity) &&
    decide L.selectors.Nodup && decide (L.output ∉ L.selectors) &&
    L.rows.all (fun r => decide (r.tuple ∈ S.assignments L.selectors)) &&
    decide (L.rows.map Row.tuple).Nodup && L.rows.all fun r => sourceTyped S L.output r.value

/-- **A record that a system with a lookup admits** (supplied; ledger L.encoding; H8-15a, l. 9):
it has an allowed value at every coordinate, every constraint of the system holds of it, and it
is in the lookup's graph. -/
def Admits (S : RecordShape) (cs : List LocalConstraint) (L : Lookup) (a : Nat → Nat) : Prop :=
  (∀ i, i < S.arity → a i < S.size i) ∧ (∀ c ∈ cs, c.Holds a) ∧ L.InGraph a

/-- **A record with the selectors set to a tuple** (supplied; ledger L.encoding): each selector
holds the tuple's entry at its first slot, and every other coordinate the record's value. -/
def withTuple (L : Lookup) (a : Nat → Nat) (s : List Nat) : Nat → Nat := fun i =>
  (slotValue L.selectors s i).getD (a i)

/-- **A record placed at a row** (supplied; ledger L.encoding; H8-15c, l. 29, "every closed
candidate has one selector branch"): the selectors hold the row's tuple, the output holds the
value that the row selects there, and every other coordinate keeps the record's value. The pair
of a record and a row, as one record. -/
def place (L : Lookup) (a : Nat → Nat) (r : Row) : Nat → Nat := fun i =>
  if i = L.output then select r.value (L.withTuple a r.tuple) else L.withTuple a r.tuple i

end Lookup

end Selectors

/-! ## The statements

Each is a `Prop`, stated here before any proof; `CaseTyped.SelectorProofs` proves them, each by
its `_holds` theorem. They are stated of every shape and every lookup. -/

/-- **(S1) The lookup's constraints are well-scoped exactly when the lookup is** (generated;
ledger G1.rel, given S0.* and L.encoding; proved in `CaseTyped.SelectorProofs`:
`selectors_wellScoped_holds`; the review of #530, review 6164795280, item 3, "decidable validation
and an iff for success"; the review of #535, review 6166690965, item 9, "checked scope/range
semantics"): for every shape and every lookup,
- the validation is `true` iff the lookup is valid, and a valid lookup is well-scoped;
- every constraint of the lookup is well-scoped iff the lookup is: the selectors are coordinates
  of the shape, and so are the output and the selected coordinate of each row. These are the side
  conditions, and no other is needed;
- #535's validation accepts the constraints iff the lookup is well-scoped, and so does its checked
  compiler succeed;
- whatever the lookup, each of its constraints has no coordinate twice in its scope and no row
  twice in its relation, each row is an assignment of allowed values to the scope, and the
  constraint is its own aliased form, *an equality of constraints*: #530's aliasing step finds
  nothing to merge, the aliasing having come before the relation was listed;
- and a well-scoped system with a well-scoped lookup is a `WellScopedSystem`, on which the checked
  compiler returns `RecordShape.compile`'s family.

Equalities of lists and of constraints; nothing here concerns the pole. -/
def selectors_wellScoped : Prop :=
  ∀ (S : RecordShape) (L : Selectors.Lookup),
    (L.validate S = true ↔ L.Valid S) ∧
    (L.Valid S → L.WellScoped S) ∧
    ((∀ c ∈ L.constraints S, c.WellScoped S) ↔ L.WellScoped S) ∧
    (S.validate (L.constraints S) = true ↔ L.WellScoped S) ∧
    ((∃ F : List Cylinder, S.compileChecked (L.constraints S) = .ok F) ↔ L.WellScoped S) ∧
    (∀ c ∈ L.constraints S, c.scope.Nodup ∧ c.allowed.Nodup ∧
      (∀ u ∈ c.allowed, u ∈ S.assignments c.scope) ∧ c.alias = c) ∧
    ∀ cs : List LocalConstraint, (∀ c ∈ cs, c.WellScoped S) → L.WellScoped S →
      (∃ A : WellScopedSystem, A.shape = S ∧ A.constraints = cs ++ L.constraints S) ∧
      S.compileChecked (cs ++ L.constraints S) = .ok (S.compile (cs ++ L.constraints S))

/-- **(S2) A row's constraint means its branch** (generated; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.SelectorProofs`: `selectors_row_iff_holds`; #58 record
7342327667, H8-15c, l. 29: "generate forbidden cylinders fixing s, q and that coordinate when
q≠r_i(s) … only that branch's cylinders can match"): for every shape, every lookup and every
row,
- the scope of the row's constraint is the selectors, the output and the selected coordinate, and
  nothing else;
- the constraint holds of an assignment iff the assignment has an allowed value at every
  coordinate of the scope and either its selectors are not the row's tuple or its output is the
  selected value;
- so, for a row of a well-scoped lookup and a record in range, the constraint holds iff the
  selectors are not this row's tuple, or the output is the selected value.

Satisfaction of a constraint on one side, a branch of the lookup on the other. -/
def selectors_row_iff : Prop :=
  ∀ (S : RecordShape) (L : Selectors.Lookup) (r : Selectors.Row),
    (∀ i, i ∈ (L.rowConstraint S r).scope ↔
      i ∈ L.selectors ∨ i = L.output ∨ r.value = .coord i) ∧
    (∀ a : Nat → Nat, (L.rowConstraint S r).Holds a ↔
      (∀ i ∈ (L.rowConstraint S r).scope, a i < S.size i) ∧
        (L.selectors.map a ≠ r.tuple ∨ a L.output = Selectors.select r.value a)) ∧
    (L.WellScoped S → r ∈ L.rows → ∀ a : Nat → Nat, (∀ i, i < S.arity → a i < S.size i) →
      ((L.rowConstraint S r).Holds a ↔
        (L.selectors.map a ≠ r.tuple ∨ a L.output = Selectors.select r.value a)))

/-- **(S3) The lookup means the function it tabulates** (generated; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.SelectorProofs`: `selectors_lookup_iff_holds`; #58 record
7342327667, H8-15c, l. 29: "Soundness/completeness: every closed candidate has one selector
branch; only that branch's cylinders can match; their complement is exactly the required
relation"): for every shape and every lookup,
- the constraint on the selectors holds of an assignment iff the assignment has an allowed value
  at every selector and its selector tuple has a row: an ill-typed tuple is rejected;
- for a well-scoped lookup and a record in range, all the lookup's constraints hold iff the record
  is in the lookup's graph: its selector tuple has a row, and its output is the value that each
  row of that tuple selects;
- when no tuple has two rows, a record is in the graph iff the function that the table tabulates
  gives the record's output, and the record's selector tuple has at most one row: *every admitted
  record has one branch*;
- and when the output is no selector and no row selects the output itself, *the output is
  determined by the rest of the record*: two records in the graph that agree at every other
  coordinate agree at the output.

Satisfaction of constraints on one side, the graph of a function on the other. -/
def selectors_lookup_iff : Prop :=
  ∀ (S : RecordShape) (L : Selectors.Lookup),
    (∀ a : Nat → Nat, (L.validConstraint S).Holds a ↔
      (∀ i ∈ L.selectors, a i < S.size i) ∧
        L.selectors.map a ∈ L.rows.map Selectors.Row.tuple) ∧
    (L.WellScoped S → ∀ a : Nat → Nat, (∀ i, i < S.arity → a i < S.size i) →
      ((∀ c ∈ L.constraints S, c.Holds a) ↔ L.InGraph a)) ∧
    ((L.rows.map Selectors.Row.tuple).Nodup → ∀ a : Nat → Nat,
      (L.InGraph a ↔ L.valueAt a = some (a L.output)) ∧
      ∀ r ∈ L.rows, ∀ r' ∈ L.rows, r.tuple = L.selectors.map a →
        r'.tuple = L.selectors.map a → r = r') ∧
    (L.output ∉ L.selectors → (∀ r ∈ L.rows, r.value ≠ .coord L.output) →
      ∀ a a' : Nat → Nat, L.InGraph a → L.InGraph a' → (∀ i, i ≠ L.output → a i = a' i) →
        a L.output = a' L.output)

/-- **What a row out of range compiles to** (generated; ledger G1.rel, given S0.* and L.encoding;
proved in `CaseTyped.SelectorProofs`: `selectors_outOfRange_holds`; the review of #535,
review 6166690965, item 9, "checked scope/range semantics", and item 1, "out-of-range rows
irrelevant on allowed records"): for every shape, every lookup and every row,
- a row whose tuple is no assignment of allowed values to the selectors, one of the wrong length
  or with an entry that is no allowed value, forbids nothing: its constraint compiles to no
  cylinder. No record in range has that selector tuple, so the row is listed in vain, here and in
  the constraint on the selectors;
- a row whose constant is no allowed value of the output closes its branch: its constraint holds
  of an assignment iff the assignment is in range on the scope and its selectors are not the
  row's tuple.

Neither is a scope error: #535's checked compiler, which reads scopes only, accepts both
(`selectors_wellScoped`), and the lookup's own validation rejects both, a valid lookup having
neither. -/
def selectors_outOfRange : Prop :=
  ∀ (S : RecordShape) (L : Selectors.Lookup) (r : Selectors.Row),
    (r.tuple ∉ S.assignments L.selectors → S.forbidden (L.rowConstraint S r) = []) ∧
    (∀ k, r.value = .const k → S.size L.output ≤ k → ∀ a : Nat → Nat,
      ((L.rowConstraint S r).Holds a ↔
        (∀ i ∈ (L.rowConstraint S r).scope, a i < S.size i) ∧ L.selectors.map a ≠ r.tuple)) ∧
    (L.Valid S → r ∈ L.rows →
      r.tuple ∈ S.assignments L.selectors ∧ ∀ k, r.value = .const k → k < S.size L.output)

/-- **(S4) Admission, through #535** (generated; ledger G1.rel, given S0.* and L.encoding;
proved in `CaseTyped.SelectorProofs`: `selectors_admitted_holds`; #58 record 7342327667, H8-15a,
l. 9; the review of #535, item 9: "interaction supplies admission/classification under the
stipulated guard regime"): for a well-scoped system and a well-scoped lookup on one shape, #535's
checked compiler returns a family on the system with the lookup's constraints, and
- a closed value is admitted by that family iff it is the value of a record that the system with
  the lookup admits: in range, satisfying the system's constraints, and in the lookup's graph;
- and the value of an assignment is admitted iff the assignment is such a record.

An instance of `constraintCompiler_checked_admitted_holds`, read through `selectors_lookup_iff`.
*Admission* on one side, the graph of the lookup on the other; nothing about the pole. With no
constraint, it is the lookup alone. -/
def selectors_admitted : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint) (L : Selectors.Lookup),
    (∀ c ∈ cs, c.WellScoped S) → L.WellScoped S →
      ∃ F : List Cylinder, S.compileChecked (cs ++ L.constraints S) = .ok F ∧
        (∀ v, GuardAdmitted S.sort (F.map Cylinder.guard) v ↔
          ∃ a : Nat → Nat, v = S.value a ∧ L.Admits S cs a) ∧
        ∀ a : Nat → Nat,
          (GuardAdmitted S.sort (F.map Cylinder.guard) (S.value a) ↔ L.Admits S cs a)

/-- **(S4) The classification, through #535** (generated; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.SelectorProofs`: `selectors_classification_holds`; #58
record 7342327667, H8-15a, ll. 9 and 11; the review of #535, item 9): for a well-scoped system and
a well-scoped lookup on one shape, #535's checked compiler returns a family on the system with the
lookup's constraints, and at every site, for the behaviour guarded by that family's guards,
- the closed point of the value of every record that the system with the lookup admits is a
  member;
- every member, raw ones included, is `≃_c` to the closed point of the value of such a record;
- the closed points of two such records are `≃_c` iff the records agree at every coordinate;
- the behaviour is the biorthogonal of the closed points of the values of such records;
- and it has a member iff some record is admitted.

*What the pole gives is #520's*, read by #530 at the compiled family and by #535 at the checked
compiler: this is an instance of `constraintCompiler_checked_classification_holds`, and nothing
about the pole is proved again. The lookup, the fields and the encoding are supplied; this is not
a formation of dependent types, and no stellar variable indexes a field. -/
def selectors_classification : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint) (L : Selectors.Lookup),
    (∀ c ∈ cs, c.WellScoped S) → L.WellScoped S →
      ∃ F : List Cylinder, S.compileChecked (cs ++ L.constraints S) = .ok F ∧
        ∀ o : StableSite,
          (∀ a : Nat → Nat, L.Admits S cs a →
            guardedBehaviour S.sort o (F.map Cylinder.guard) (point o (S.value a))) ∧
          (∀ Φ, guardedBehaviour S.sort o (F.map Cylinder.guard) Φ →
            ∃ a : Nat → Nat, L.Admits S cs a ∧
              EquivC (Location.single o S.sort) Φ (point o (S.value a))) ∧
          (∀ a a' : Nat → Nat, L.Admits S cs a → L.Admits S cs a' →
            (EquivC (Location.single o S.sort) (point o (S.value a)) (point o (S.value a')) ↔
              ∀ i, i < S.arity → a i = a' i)) ∧
          (∀ Φ, guardedBehaviour S.sort o (F.map Cylinder.guard) Φ ↔
            membersOf (Location.single o S.sort) (testsOf (Location.single o S.sort)
              (pointsOf o fun (_ : SortCtx genSignature) v =>
                ∃ a : Nat → Nat, v = S.value a ∧ L.Admits S cs a)) Φ) ∧
          ((∃ Φ, guardedBehaviour S.sort o (F.map Cylinder.guard) Φ) ↔
            ∃ a : Nat → Nat, L.Admits S cs a)

/-- **(S5) A lookup added to a system** (generated; ledger G1.rel, given S0.* and L.encoding;
proved in `CaseTyped.SelectorProofs`: `selectors_added_holds`; #58 record 7342327667, H8-15c,
l. 29: "every closed candidate has one selector branch"; H8-15d, l. 36, "one q for each
record/selector triple"): let a well-scoped system and a valid lookup stand on one shape, no
constraint of the system reading a selector or the output. Then, *a bijection*:
- the value of an assignment satisfies the system with the lookup iff it satisfies the system and
  the assignment is in the lookup's graph;
- for a record that satisfies the system and a row of the table, the record placed at the row
  satisfies the system with the lookup, has the row's tuple at the selectors, and keeps every
  coordinate that is neither a selector nor the output;
- every record that satisfies the system with the lookup is itself placed at the row of its
  selector tuple;
- two such placed records have one value iff their rows are equal and the records agree at every
  coordinate of the shape that is neither a selector nor the output.

So the admitted values of the system with the lookup are the pairs of an admitted record, taken
up to the lookup's fields, and a valid selector tuple, with the output read off. The multiplier is
the number of those classes of records. It is not the number of the system's admitted values on
the shape, where the lookup's fields are free. *The count* is
the last clause: for a list of records that satisfy the system, pairwise different at some
coordinate that is neither a selector nor the output, and holding every such record up to those
fields, the values of its records placed at the rows are listed without repetition, as many as
the list's length times the number of rows, and they are exactly the admitted values of the
system with the lookup. *Admission* in that clause; no pole. -/
def selectors_added : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint) (L : Selectors.Lookup),
    (∀ c ∈ cs, c.WellScoped S) → L.Valid S →
    (∀ c ∈ cs, ∀ i ∈ c.scope, i ∉ L.selectors ∧ i ≠ L.output) →
      (∀ a : Nat → Nat, S.Satisfies (cs ++ L.constraints S) (S.value a) ↔
        S.Satisfies cs (S.value a) ∧ L.InGraph a) ∧
      (∀ (a : Nat → Nat) (r : Selectors.Row), S.Satisfies cs (S.value a) → r ∈ L.rows →
        S.Satisfies (cs ++ L.constraints S) (S.value (L.place a r)) ∧
        L.selectors.map (L.place a r) = r.tuple ∧
        ∀ i, i ∉ L.selectors → i ≠ L.output → L.place a r i = a i) ∧
      (∀ a : Nat → Nat, S.Satisfies (cs ++ L.constraints S) (S.value a) →
        ∃ r ∈ L.rows, r.tuple = L.selectors.map a ∧ ∀ i, L.place a r i = a i) ∧
      (∀ (a a' : Nat → Nat) (r r' : Selectors.Row),
        S.Satisfies cs (S.value a) → S.Satisfies cs (S.value a') → r ∈ L.rows → r' ∈ L.rows →
        (S.value (L.place a r) = S.value (L.place a' r') ↔
          r = r' ∧ ∀ i, i < S.arity → i ∉ L.selectors → i ≠ L.output → a i = a' i)) ∧
      ∀ R : List (Nat → Nat),
        (∀ a ∈ R, S.Satisfies cs (S.value a)) →
        R.Pairwise (fun a a' =>
          ∃ i, i < S.arity ∧ i ∉ L.selectors ∧ i ≠ L.output ∧ a i ≠ a' i) →
        (∀ a : Nat → Nat, S.Satisfies cs (S.value a) →
          ∃ b ∈ R, ∀ i, i < S.arity → i ∉ L.selectors → i ≠ L.output → a i = b i) →
          (R.flatMap fun a => L.rows.map fun r => S.value (L.place a r)).Nodup ∧
          (R.flatMap fun a => L.rows.map fun r => S.value (L.place a r)).length =
            R.length * L.rows.length ∧
          ∀ v, GuardAdmitted S.sort (S.guards (cs ++ L.constraints S)) v ↔
            v ∈ R.flatMap fun a => L.rows.map fun r => S.value (L.place a r)

/-! ## The fixtures (calibration)

The data are definitions; each fixture is a `Prop`, stated here and proved in
`CaseTyped.SelectorCalibration`. Every number is labelled: [Lean] now that its fixture's `_holds`
theorem is proved, with [computed] where it is also the blind reproduction's (`reproduce.out`).
None is H8-15d's own: the correction (7343109274) withdrew those. -/

namespace Selectors

/-- **A shape with further fields** (calibration; ledger S0.sorts): the fields of a shape,
followed by those of a product of right combs. The coordinates of the shape keep their numbers,
and the new ones follow them. -/
def extend : RecordShape → CombProduct → RecordShape
  | .unit, Q => .fields Q
  | .fields P, Q => .fields (.prod P Q)

/-- **What an unknown of the central record selects** (calibration; ledger L.encoding; #58 record
7342327667, H8-15c, l. 31: "Identity-normal fields may be literal zeros"): its coordinate, or the
constant `0` when it is no coordinate, which is how #540's device reads it (`Tables.read`,
`Tables.value`). An unknown is no coordinate when the normalisation makes it zero, and also when
it is absent or ill-typed: the tables' entries are not validated, and this definition does not
tell the two apart. -/
def sourceOf (T : CentralLaws.Tables) (x : CentralLaws.Unknown) : FieldSource :=
  match T.slot x with
  | some i => .coord i
  | none => .const 0

/-- **The fields of the lookup `q = b_u(h : a → d)`** (calibration; ledger S0.sorts; #58 record
7342327667, H8-15d, l. 36: "extra selectors u,a,d∈{0,1} and output q∈C3"): a field for the 1-cell
`u`, two for the points `a` and `d`, and one for the output `q`, with as many allowed values as
there are 1-cells, points, points and numbers below `m`, the elements of the cyclic `Z/m` when
`m > 0`. -/
def endpointFields (T : CentralLaws.Tables) : CombProduct :=
  .prod (.comb T.cells1) (.prod (.comb T.points) (.prod (.comb T.points) (.comb T.modulus)))

/-- **The record's shape with the lookup's fields** (calibration; ledger S0.sorts; H8-15d,
l. 36): the central record's coordinates, then `u`, `a`, `d` and `q`. -/
def endpointShape (T : CentralLaws.Tables) : RecordShape := extend T.shape (endpointFields T)

/-- **The lookup `q = b_u(h : a → d)` with variable endpoints** (calibration; ledger L.encoding;
#58 record 7342327667, H8-15c, l. 29: "A lookup like q=b_u(h) with u,h unknown is a constraint
with selector coordinates"; H8-15d, l. 36; the reproduction's `variable_endpoints`): the selectors
are the three coordinates after the record's, `u`, `a` and `d`; the output `q` is the fourth; and
there is a row for each 1-cell `u` and each pair of points `a`, `d`, which selects the coordinate
`b_u(h)` of the arrow `h` that the supplied function gives the endpoints, or the constant `0`
where #540's device reads that unknown as the literal zero (`sourceOf`). The rows are in the
order of the reproduction's loops. The tables are supplied and not validated: a row is listed for
every 1-cell and every pair of points, whether or not the unknown is well-typed. The supplied
function gives one arrow for each pair of points, so the rows list every arrow only where a pair
of points has at most one, as in a pair groupoid. -/
def endpointLookup (T : CentralLaws.Tables) (arrowOf : Nat → Nat → Nat) : Lookup where
  selectors := [T.coordinates.length, T.coordinates.length + 1, T.coordinates.length + 2]
  output := T.coordinates.length + 3
  rows := (List.range T.cells1).flatMap fun u => (List.range T.points).flatMap fun a =>
    (List.range T.points).map fun d => ⟨[u, a, d], sourceOf T (.b u (arrowOf a d))⟩

/-- **Fixture 1's shape with the lookup's fields** (calibration; ledger S0.sorts; H8-15d, l. 36):
the fourteen coordinates of `CentralLaws.fixtureOne`, then `u`, `a` and `d` with two allowed
values each, and `q` with three. -/
def fixtureOneShape : RecordShape := endpointShape CentralLaws.fixtureOne

/-- **Fixture 1's lookup `q = b_u(h : a → d)`** (calibration; ledger L.encoding; H8-15d, l. 36):
at `CentralLaws.fixtureOne`, where the arrow `a → d` of the pair groupoid is the number
`2a + d`. -/
def fixtureOneLookup : Lookup := endpointLookup CentralLaws.fixtureOne fun a d => 2 * a + d

/-- **(S6) H8-15b's lookup `q = b_u(h : a → d)` at fixture 1, compiled and counted** (calibration;
ledger G1.rel, given S0.* and L.encoding; proved in `CaseTyped.SelectorCalibration`:
`Selectors.fixtureEndpoints_holds`; #58 record 7342327667, H8-15d, l. 36; the reproduction's
`reproduce.out`, ll. 18–19): *equalities of lists and of numbers*, each computed by the kernel,
and one equivalence.
- The shape has 18 fields: the record's fourteen, with three allowed values each, then `u`, `a`
  and `d` with two, and `q` with three.
- The lookup is the described one: selectors 14, 15 and 16, output 17, and 8 rows. Six rows
  select the literal zero; the rows at `(s, a, b)` and `(s, b, a)` select the coordinates
  `b_s(ab)` and `b_s(ba)`, which are 2 and 3.
- *Each literal zero is that of a typed, normalised unknown*: at every row the arrow is in the
  fibre over the source of the 1-cell, and the row selects the literal zero iff the 1-cell is the
  identity `e` or the arrow is an identity. No row reads an absent or ill-typed unknown.
- The lookup is valid for the shape.
- No selector triple is ill-typed: the constraint on the selectors forbids nothing [Lean].
- The rows forbid 2, 2, 2, 2, 2, 6, 6 and 2 assignments, in all 24 [Lean, as computed:
  "forbidden cylinders 24"].
- The scopes: the selectors and the output; with the coordinate 2 or 3 at the two rows that read
  one; and the selectors alone.
- The lookup's constraints compile to 42 cylinders [Lean; a new number]: the 18 reserve
  cylinders, of which 4 are those of `u`, `a`, `d` and `q` [Lean, as computed: "reserve guards
  4"], and the 24.
- *The lookup means `q = b_u(h)`*: a record whose selectors are in range is in the lookup's graph
  iff its output is the record's accessor `b` at the 1-cell `u` and the arrow `2a + d`. An
  equation between a number and #540's accessor, in the integers.

The reproduction has 24 distinct cylinders for its form with ten coordinates; the device's 24
are forbidden assignments, not deduplicated. By hand, not stated: here no two give one cylinder,
each fixing another selector triple, output or value. -/
def fixtureEndpoints : Prop :=
  fixtureOneShape.sizes = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 3] ∧
  fixtureOneShape.arity = CentralLaws.fixtureOne.shape.arity + 4 ∧
  fixtureOneLookup = ⟨[14, 15, 16], 17,
    [⟨[0, 0, 0], .const 0⟩, ⟨[0, 0, 1], .const 0⟩, ⟨[0, 1, 0], .const 0⟩, ⟨[0, 1, 1], .const 0⟩,
      ⟨[1, 0, 0], .const 0⟩, ⟨[1, 0, 1], .coord 2⟩, ⟨[1, 1, 0], .coord 3⟩,
      ⟨[1, 1, 1], .const 0⟩]⟩ ∧
  (∀ r ∈ fixtureOneLookup.rows,
    CentralLaws.fixtureOne.arrowOver (r.tuple.getD 0 0)
      (2 * r.tuple.getD 1 0 + r.tuple.getD 2 0) = true ∧
    (r.value = .const 0 ↔
      CentralLaws.fixtureOne.isIdent1 (r.tuple.getD 0 0) = true ∨
        CentralLaws.fixtureOne.isIdent (2 * r.tuple.getD 1 0 + r.tuple.getD 2 0) = true)) ∧
  fixtureOneLookup.validate fixtureOneShape = true ∧
  fixtureOneShape.forbidden (fixtureOneLookup.validConstraint fixtureOneShape) = [] ∧
  (fixtureOneLookup.rows.map fun r =>
    (fixtureOneShape.forbidden (fixtureOneLookup.rowConstraint fixtureOneShape r)).length) =
      [2, 2, 2, 2, 2, 6, 6, 2] ∧
  (2 + 2 + 2 + 2 + 2 + 6 + 6 + 2 = 24) ∧
  ((fixtureOneLookup.constraints fixtureOneShape).map fun c => c.scope) =
    [[14, 15, 16, 17], [14, 15, 16, 17], [14, 15, 16, 17], [14, 15, 16, 17], [14, 15, 16, 17],
      [14, 15, 16, 17, 2], [14, 15, 16, 17, 3], [14, 15, 16, 17], [14, 15, 16]] ∧
  (fixtureOneShape.compile (fixtureOneLookup.constraints fixtureOneShape)).length = 18 + 24 ∧
  ∀ a : Nat → Nat, a 14 < 2 → a 15 < 2 → a 16 < 2 →
    (fixtureOneLookup.InGraph a ↔
      (a 17 : Int) = CentralLaws.fixtureOne.b a (a 14) (2 * a 15 + a 16))

/-- **(S6) Fixture 1 with the lookup: the admitted values** (calibration; ledger G1.rel, given
S0.* and L.encoding; proved in `CaseTyped.SelectorCalibration`:
`Selectors.fixtureEndpointsAdmitted_holds`; H8-15d, l. 36; `reproduce.out`, l. 20): the compiled
family of fixture 1's 196 constraints with the lookup's nine, on the shape with 18 fields, admits
exactly 648 closed values [Lean, as computed: "admitted 648"], listed without repetition;
648 is 81 times 8, the admitted records of fixture 1 times the selector triples; and *there is
one output for each record and selector triple*: two admitted records that agree at every
coordinate other than `q` agree at `q`. *Admission*; through (S5) at the fixture, with no pole
and no enumeration of the candidates. -/
def fixtureEndpointsAdmitted : Prop :=
  (∃ A : List (Term signature), A.Nodup ∧ A.length = 648 ∧
    ∀ v, GuardAdmitted fixtureOneShape.sort
      (fixtureOneShape.guards (CentralLaws.fixtureOne.constraints ++
        fixtureOneLookup.constraints fixtureOneShape)) v ↔ v ∈ A) ∧
  648 = 81 * 8 ∧
  ∀ a a' : Nat → Nat,
    fixtureOneLookup.Admits fixtureOneShape CentralLaws.fixtureOne.constraints a →
    fixtureOneLookup.Admits fixtureOneShape CentralLaws.fixtureOne.constraints a' →
    (∀ i, i ≠ 17 → a i = a' i) → a 17 = a' 17

/-- **(S6) Fixture 1 without the lookup: the candidates** (calibration; ledger G1.rel, given S0.*
and L.encoding; proved in `CaseTyped.SelectorCalibration`:
`Selectors.fixtureEndpointsCandidates_holds`; H8-15d, l. 36; `reproduce.out`, l. 20): on the
shape with 18 fields, the compiled family of fixture 1's 196 constraints alone admits exactly
1,944 closed values [Lean, as computed: "candidates (admitted records × selectors × q): 1,944"],
listed without repetition: each of the 81 admitted records with each of the 8 selector triples
and each of the 3 outputs. So the lookup keeps a third of them, one output each.
*Admission*; no pole. -/
def fixtureEndpointsCandidates : Prop :=
  (∃ C : List (Term signature), C.Nodup ∧ C.length = 1944 ∧
    ∀ v, GuardAdmitted fixtureOneShape.sort
      (fixtureOneShape.guards CentralLaws.fixtureOne.constraints) v ↔ v ∈ C) ∧
  1944 = 81 * 8 * 3 ∧ 1944 = 648 * 3

/-! ### Regressions on three fields -/

/-- **Three fields `u`, `q` and `x`** (calibration; ledger S0.sorts): with three, two and two
allowed values. -/
def regressionShape : RecordShape := .fields (.prod (.comb 3) (.prod (.comb 2) (.comb 2)))

/-- **A lookup with an ill-typed selector** (calibration; ledger L.encoding; H8-15c, l. 29,
"reject ill-typed choices by separate guards"): the selector `u`, the output `q`; at `u = 0` the
output is the coordinate `x`, at `u = 1` the constant `1`, and `u = 2` has no row. -/
def regressionLookup : Lookup := ⟨[0], 1, [⟨[0], .coord 2⟩, ⟨[1], .const 1⟩]⟩

/-- **A lookup whose rows select the selector, and the output itself** (calibration; ledger
L.encoding; H8-15a, l. 13, "repeated occurrences of one field must use one coordinate"): at
`u = 0` the output is the selector `u`; at `u = 1` it is the output `q` itself. -/
def aliasedLookup : Lookup := ⟨[0], 1, [⟨[0], .coord 0⟩, ⟨[1], .coord 1⟩]⟩

/-- **The row `q = u` as written, not aliased** (calibration; ledger L.encoding; H8-15a, l. 13):
the constraint of `aliasedLookup`'s first row on its three slots `u`, `q`, `u`, its relation
listed on the slots as written: every triple of allowed values but those with `0` at the first
slot and different values at the other two. -/
def writtenRow : LocalConstraint :=
  ⟨[0, 1, 0], (tuplesBelow [3, 2, 3]).filter fun t =>
    decide (t.getD 0 0 ≠ 0 ∨ t.getD 1 0 = t.getD 2 0)⟩

/-- **A lookup with rows out of range** (calibration; ledger L.encoding; the review of #535,
item 9, "checked scope/range semantics"): at `u = 0` the constant `5`, which is no allowed value
of `q`; and a row at `u = 7`, which is no allowed value of `u`. -/
def outOfRangeLookup : Lookup := ⟨[0], 1, [⟨[0], .const 5⟩, ⟨[7], .const 0⟩]⟩

/-- **An ill-scoped lookup** (calibration; ledger L.encoding; the review of #530, item 3, "do not
silently accept a missing field"): a second selector, and a selected coordinate, that the shape
does not have. -/
def illScopedLookup : Lookup := ⟨[0, 5], 1, [⟨[0, 0], .coord 9⟩]⟩

/-- **Regressions: an ill-typed selector, aliasing, rows out of range and an ill-scoped lookup**
(calibration; ledger G1.rel, given S0.* and L.encoding; proved in
`CaseTyped.SelectorCalibration`: `Selectors.fixtureRegressions_holds`; the review of #530, item
10, "finite valid selector tuples, ill-typed selector rejection, aliasing before complement
enumeration"; the review of #535, item 9, "checked scope/range semantics"): on the three fields
`u`, `q` and `x`, *equalities of lists*, each computed by the kernel.
- *An ill-typed selector is rejected by a cylinder.* `regressionLookup` is valid; its rows have
  the scopes `(u, q, x)` and `(u, q)` and forbid `(0, 0, 1)`, `(0, 1, 0)` and `(1, 0)`; the
  constraint on the selectors forbids `u = 2`, the tuple with no row.
- *Aliasing comes first.* `aliasedLookup`'s rows have the scope `(u, q)`, one slot for each
  coordinate; the row `q = u` forbids `(0, 1)` alone, and the row `q = q` nothing. The lookup is
  not valid, a row selecting the output itself, but it is well-scoped, and the checked compiler
  succeeds on it. Enumerated as written, on the slots `u`, `q`, `u`, the row `q = u` would forbid
  the four triples with `0` at the first slot and different values at the other two, whose
  cylinders, read at the first slots, fix `(u, q)` to `(0, 0)` and to `(0, 1)`: that family
  rejects `(0, 0)`, which satisfies `q = u`.
- *Rows out of range.* `outOfRangeLookup` is well-scoped, so the checked compiler succeeds on it,
  and it is not valid. Its row with the constant `5` forbids both assignments at `u = 0`: the
  branch is closed. Its row at `u = 7` forbids nothing, and the constraint on the selectors
  forbids `u = 1` and `u = 2`: the row is listed in vain.
- *An ill-scoped lookup is rejected.* `illScopedLookup` is not well-scoped: #535's validation
  rejects its constraints, and the checked compiler returns the error that names the constraint
  at the place `0` and the coordinate `5`. -/
def fixtureRegressions : Prop :=
  regressionLookup.validate regressionShape = true ∧
  ((regressionLookup.constraints regressionShape).map fun c =>
    (c.scope, regressionShape.forbidden c)) =
      [([0, 1, 2], [[0, 0, 1], [0, 1, 0]]), ([0, 1], [[1, 0]]), ([0], [[2]])] ∧
  ((aliasedLookup.constraints regressionShape).map fun c =>
    (c.scope, regressionShape.forbidden c)) =
      [([0, 1], [[0, 1]]), ([0, 1], []), ([0], [[2]])] ∧
  aliasedLookup.validate regressionShape = false ∧
  regressionShape.validate (aliasedLookup.constraints regressionShape) = true ∧
  regressionShape.forbidden writtenRow =
    [[0, 0, 1], [0, 0, 2], [0, 1, 0], [0, 1, 2]] ∧
  ((regressionShape.forbidden writtenRow).map fun t =>
    [0, 1].map fun i => (slotValue [0, 1, 0] t i).getD 0) = [[0, 0], [0, 0], [0, 1], [0, 1]] ∧
  ((outOfRangeLookup.constraints regressionShape).map fun c =>
    (c.scope, regressionShape.forbidden c)) =
      [([0, 1], [[0, 0], [0, 1]]), ([0, 1], []), ([0], [[1], [2]])] ∧
  outOfRangeLookup.validate regressionShape = false ∧
  regressionShape.validate (outOfRangeLookup.constraints regressionShape) = true ∧
  illScopedLookup.validate regressionShape = false ∧
  regressionShape.validate (illScopedLookup.constraints regressionShape) = false ∧
  regressionShape.compileChecked (illScopedLookup.constraints regressionShape) = .error ⟨0, 5⟩

end Selectors

end TranscendentalSyntax.MLL.CaseTyped
