import Experiments.CaseTyped.NegativeGuards

/-!
# R_c⁺: the finite local constraint compiler, statement first (H8-15a, H8-15c)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the statement-first specification of H8-15a's
uniform compiler (#58 record 7342327667, ll. 7–13), the step that the review of #520 sets next (its
item 5): from finite fields and finite local constraints, a finite family of cylinders, one reserve
cylinder for each field and one cylinder for each forbidden local assignment; with H8-15c's
restriction and substitution along a map of records (l. 31). It is specified as Gate 0 (#474), D-5
(#493), P3 (#506) and the negative-guard calibration (#513) were: every result and every fixture is
a `def … : Prop`, stated here before any proof, and since **proved**, each by its `_holds` theorem:
the statements in `CaseTyped.ConstraintCompilerProofs`, and the fixtures in
`CaseTyped.ConstraintCompilerCalibration`. Nothing is proved in this module, no Gate 0 definition,
base target or existing module changes, and `CaseTyped.NegativeGuards` is not edited.

**Since the review of #530** (review 6164795280, items 3 and 8), two things are elsewhere.
- *The twelfth statement,* `constraintCompiler_composition`, operational composition on admitted
  inputs, is `CaseTyped.ConstraintCompilerCategory`'s, with its name and its statement, and its
  proof `CaseTyped.ConstraintCompilerCategoryProofs`'s. So this module no longer imports
  `CaseTyped.ArrowCategory`: the compiler's specification, its arithmetic, exact admission and the
  classification do not depend on the arrow category.
- *The checked entry point* is `CaseTyped.ConstraintCompilerChecked`'s. `RecordShape.compile`, here,
  is the unchecked primitive: it does not validate scopes (`Fixtures.fixtureIllScoped`).

**Since the review of #535** (review 6166690965, item 8), one definition came the other way:
`RecordShape.ClassesCorrespond`, the correspondence of the `≃_c`-classes of two guarded behaviours,
is here, moved from `CaseTyped.ConstraintCompilerCalibration` with its name and its statement, and
its three lemmas are `CaseTyped.ConstraintCompilerProofs`'s. They are general, and no fixture.

**Two things are kept apart.**
- *What is supplied*, by this module: the fields, their values, the comb encoding with its reserved
  leaf, the constraints as lists, and the compiler, a function on lists. Everything under "What it
  defines" is a supplied row of the ledger, but the correspondence of classes, which supplies
  nothing: it is a `Prop` about two guarded behaviours.
- *What the pole gives*: the classification of the members of the guarded behaviour, which is
  #520's (`guardedBehaviour_members_iff`, `guardedBehaviour_classification`). The statements here
  read it at the compiled family. Two read #520's raw-member theorem beyond that instance:
  `constraintCompiler_sameAdmitted`, at any two well-sorted families, and the zero-coordinate
  product, where #520's classification has no shape. Nothing about `P_sh` is stated again.

**What it defines.**
- *Fields* (H8-15a, l. 7): a field with `n` allowed values is the right comb `combSort n`, with the
  leaves `combLeaf n 0`, …, `combLeaf n (n - 1)`, and the reserved last leaf `combLeaf n n`. `n = 0`
  is allowed: the field's one value is the reserved one.
- *Shapes*: a nonempty shape is a `CombProduct`, with its coordinates numbered from `0`, left to
  right (`CombProduct.arity`, `CombProduct.sizes`). A record `a : Nat → Nat` gives the value with
  the leaf `a i` at the coordinate `i` (`CombProduct.valueFrom`), and a partial record
  `σ : Nat → Option Nat` the cylinder that fixes the coordinates where `σ` is defined and is free
  elsewhere (`CombProduct.cylinderFrom`).
- *The zero-coordinate product* (H8-15a, l. 7, "empty product is unit"): `CombProduct` has no
  constructor for it, so `RecordShape` adds it: `RecordShape.unit`, of sort `1`, with no field and
  no reserve cylinder, whose one value `⋆` is no reserved leaf, and whose all-wildcard cylinder is
  one variable of sort `1`; `RecordShape.fields P` is a `CombProduct`. It is not `comb 0`, a field
  whose one value is reserved, though the two have the same sort.
- *Local constraints* (`LocalConstraint`; H8-15a, l. 7): a scope, the list of the coordinates that
  the constraint reads, one for each slot, and an allowed relation, the list of the allowed tuples
  of value indices. A scope as written may repeat a coordinate, and may be empty; a constraint
  holds of a record when the record's tuple on the scope is in the list (`LocalConstraint.Holds`).
- *Aliasing* (H8-15a, l. 13): `LocalConstraint.alias` identifies the slots of one coordinate. Its
  scope is the distinct coordinates (`distinctCoordinates`), and its relation the consistent
  tuples, read at each coordinate's first slot (`slotValue`).
- *The compiler* (H8-15a, l. 7): `RecordShape.compile S cs` is the reserve cylinders of `S`,
  followed, for each constraint, after aliasing, by one cylinder for each assignment of allowed
  values to its scope (`tuplesBelow`, `RecordShape.assignments`) that its relation does not list
  (`RecordShape.forbidden`, `RecordShape.constraintCylinders`). `RecordShape.guards` are its
  guards, and `RecordShape.Satisfies` is what a closed value satisfies: no coordinate is reserved,
  and every constraint holds of its coordinates.
- *Restriction and substitution* (H8-15c, l. 31): `LocalConstraint.keep`, the unary constraint that
  keeps some of a field's allowed values; and `LocalConstraint.pull`, the constraint pulled back
  along a map of records, each coordinate of the target read at a coordinate of the source or held
  constant (`FieldSource`, `readThrough`, `RecordShape.ReadsFrom`, `composeSources`). Fixing a
  field to one value is the pullback along `fixSource`.
- *A permutation of a field's allowed values*: `LocalConstraint.permuteValues`.
- *A correspondence of classes* (`RecordShape.ClassesCorrespond`; the review of #530, item 7): what
  it is for a relabelling of records to give a bijection between the `≃_c`-classes of the members
  of two guarded behaviours, four clauses on closed points and members, with no quotient type. The
  corollary on a permutation of a field's allowed values is stated with it, in
  `CaseTyped.ConstraintCompilerProofs` (`constraintCompiler_permuteValues_classes`).

**What it states,** in the brief's order, eleven groups, twenty statements. Each is a `Prop`; none
is proved here. All are proved, each by its `_holds` theorem, in
`CaseTyped.ConstraintCompilerProofs`.
1. `constraintCompiler_records`: the supplied encoding is exact. The closed values of a shape's
   sort are its records, two records give one value iff they agree at every coordinate up to the
   reserved leaf, and the values with a reserved leaf are those with a coordinate at or beyond its
   field's size.
2. `constraintCompiler_wellFormed`: every compiled cylinder is well-formed, of the shape's sort,
   and the compiled guards are a well-sorted family.
3. `constraintCompiler_coversReserves`: the compiled family holds the reserve cylinders, and
   covers the reserved values (`CoversReserves`).
4. `constraintCompiler_admitted_iff`: exact admission. A closed value is admitted by the compiled
   family (`GuardAdmitted`) iff it satisfies the system; and a record's value satisfies the system
   iff the record has an allowed value at every coordinate and every constraint holds of it.
5. `constraintCompiler_classification`: the members of the guarded behaviour up to `≃_c` are the
   closed points of the satisfying values, one class each; the behaviour is their biorthogonal;
   and it has a member iff the system is satisfiable. An instance of #520's theorems.
6. `constraintCompiler_size` and `constraintCompiler_size_listed`: the compiled family has one
   cylinder for each field and, for each constraint, one for each assignment that it forbids;
   H8-15a's `|I| + Σ_q (∏|A_i| − |R_q|)` (l. 13). No minimality is claimed.
7. `constraintCompiler_aliasing`: the aliased constraint has distinct coordinates, the same
   coordinates as the scope as written, and holds of the same records; and compiling a system
   agrees, as lists, with compiling its aliased constraints.
8. The edge cases: `constraintCompiler_emptyRelation` (an empty allowed relation admits nothing),
   `constraintCompiler_emptyField` (a field with no allowed value admits nothing),
   `constraintCompiler_zeroCoordinates` and `constraintCompiler_zeroCoordinates_false` (the
   zero-coordinate product, unconstrained and with a false constraint), and
   `constraintCompiler_emptyScope` (a true relation on the empty scope adds no cylinder, a false
   one the all-wildcard cylinder, which covers every value).
9. Restriction: `constraintCompiler_keep`, in place, an equality of lists and the same admitted
   values; and `constraintCompiler_fix`, a field fixed to one allowed value and removed, the same
   admitted values along the insertion of that value.
10. Substitution (H8-15c, l. 31): `constraintCompiler_substitution`, the exact preimage of the
    admitted values along a map of records; `constraintCompiler_substitution_behaviours`, what it
    gives for the two guarded behaviours, up to `≃_c`; and `constraintCompiler_substitution_comp`,
    the strict composition of pullbacks, an equality of constraints.
11. Encoding independence, two cases only: `constraintCompiler_sameAdmitted`, a guarded behaviour
    depends on its family only through the admitted values, so two systems with the same
    satisfying values have one behaviour; and `constraintCompiler_permuteValues`, permuting a
    field's allowed values.

The twelfth of #530, `constraintCompiler_composition` (H8-15c, l. 31), is stated in
`CaseTyped.ConstraintCompilerCategory` since the review of #530 (item 8).

**The fixtures,** in `Fixtures`, each a `Prop`, proved in `CaseTyped.ConstraintCompilerCalibration`:
`fixtureCompiledC2`, #513's C2 family as the compiled family of the one constraint `e·a = 0` on
`c2Shape`, equal as lists; `fixtureCompiledC2Fibres`, #513's fibres as the restrictions of that
system to a fixed `(e, a)`, the empty one being the false constraint on the empty scope;
`fixtureAliasing`, where enumerating before aliasing gives a family that admits nothing while
every value without a reserved leaf satisfies the constraint; `fixtureEmptyRelation`,
`fixtureEmptyField`, `fixtureZeroCoordinates` and `fixtureEmptyScope`, one for each edge case;
`fixtureDiagonal`, a substitution that identifies two coordinates; and `fixtureIllScoped`, a
constraint outside the shape's coordinates, for which exact admission fails.

**Source contract.** The #58 records, by comment id, with the lines of the comment body.
- H8-15 (7342327667). §a, ll. 5–13: the fields, the right combs with a reserved last leaf, "Empty
  A_i is allowed (D_i=1, its sole value reserved); empty product is unit", the constraints, "scope
  J⊆I (distinct coordinate identities) and allowed relation R_J⊆∏_{i∈J} A_i", and the compiler,
  "(i) one reserve cylinder fixing j_i for each i, (ii) one cylinder for each locally forbidden
  tuple in ∏ A_i \ R_J, fixing exactly J and assigning pairwise fresh sorted variables to other
  coordinates. Empty scope with false constraint generates the all-wildcard guard" (l. 7); the
  admitted values and the behaviour (l. 9); rigidity and the classification (l. 11); the size, and
  aliasing: "identify aliases BEFORE enumerating forbidden assignments, or enumerate consistent
  valuations on distinct coordinates" (l. 13). §c, ll. 27–31: "Constants use no field coordinate"
  (l. 29); the pullback of a cylinder along a coordinate map, "incompatible assignments to aliased
  coordinates or constants yield empty preimage (discard guard); otherwise merge agreeing
  assignments and retain the resulting cylinder. This proves exact preimage at the level of closed
  codes and hence rigid behaviours, not equality of raw guard lists, and gives strict composition
  of restrictions on record values" (l. 31). The restricted quotient of the same line is
  `CaseTyped.ConstraintCompilerCategory`'s.
- The correction (7343109274): H8-15d's computations had no substantiated run when posted, and
  "What stands: H8-15a–c as hand arguments only" (l. 13). The blind reproduction (7343331874; its
  README on `research/h8-evidence`, ll. 47 and 51) reproduced each reported count but one: Fixture
  2's "45 local instances" is reached only by counting three of the seven law families, and all
  seven give 67 [computed, by that reproduction; not checked in this module]. That correction
  stands as recorded. None of H8-15b's law families and none of H8-15d's counts is stated or
  used here: since #540 they are `CaseTyped.CentralLaws`'s, where the 67 is a theorem.
- H8-14 (7341973333): §b, ll. 23–26, the C2 encoding and its fibres, which the fixtures recover.
- The review of #513: its point 5, "explicitly handle the zero-field product as unit with no
  reserve guards and false empty-scope constraint as wildcard, rather than encoding it as comb 0";
  its point 7, "exact admitted closed records for a family of local forbidden assignments,
  including aliases, zero-coordinate and empty-allowed cases; distinguish external finite
  compilation from internal formation".
- The review of #520, its item 5: "implement the finite local forbidden-tuple compiler with one
  reserve cylinder per field and one cylinder per forbidden local tuple, alias repeated slots
  before enumeration, allow empty allowed sets and zero-coordinate unit products, and handle false
  empty-scope constraints. Prove restriction/substitution at the appropriate equality level, then
  operational composition on admitted inputs. Keep separate the supplied finite carrier encoding
  and the interaction-derived classification; investigate encoding independence."

**What is not claimed.**
- Any proof in this module: the statements are proved in `CaseTyped.ConstraintCompilerProofs`, and
  the fixtures in `CaseTyped.ConstraintCompilerCalibration`.
- Encoding independence, beyond the two stated cases: nothing says that the classification is
  independent of the comb encoding or of the reserved leaf's place. Of the bracketing and of the
  order of the fields, there is only what `constraintCompiler_substitution` gives along the
  identity or a permutation of the coordinates: corresponding admitted values and
  `≃_c`-classes, at two different sorts.
- Anything about dependent or higher types, central extensions, 2-groupoids or weak names. The
  compiler is an external function on finite lists, not a type former of R_c⁺, and a record is a
  value of a product of sums.
- H8-15b's coherence laws as local constraints, and every count of H8-15d (see the correction).
- Minimality of the compiled family, a bound polynomial in the scopes' arities, or deduplication
  (H8-15a, l. 13: "No minimality assertion").
- An equality of guard lists under substitution: the correspondence is of admitted values and of
  `≃_c`-classes (H8-15c, l. 31: "not equality of raw guard lists").
- Anything about arrows: operational composition on admitted inputs and the restricted category
  are `CaseTyped.ConstraintCompilerCategory`'s, and no compiler from guards to case-defined arrows
  is claimed anywhere.
- H8-15c's variable endpoints, the selectors of l. 29, and #504's selected executions of closed
  tables of admitted codes.

**Choices made here,** where the sources leave something open.
- *Coordinates are numbers*, `0`, `1`, … from left to right, and a record is a function
  `Nat → Nat`, read on the coordinates of the shape only.
- *Value indices*: the leaf `k` of a field with `n` allowed values is an allowed value for `k < n`
  and the reserved leaf for `k = n`; `combLeaf n k` is the reserved leaf for `k ≥ n` too, so every
  record gives a value and every compiled cylinder is well-formed, with no side condition.
- *The zero-coordinate product* is a constructor of `RecordShape`, beside the `CombProduct`s; a
  unit factor inside a product is not a shape.
- *The allowed relation is a list* of tuples as long as the scope. A tuple of another length, or
  with an index that is no allowed value, is listed in vain: it holds of no record.
- *Aliasing keeps the first slot*: the aliased scope lists each coordinate at its first slot, and
  a tuple is consistent when every slot holds its coordinate's first value.
- *Enumeration order*: the reserve cylinders in the order of the coordinates; then the constraints
  in order, each one's forbidden assignments in the lexicographic order of its aliased scope.
  Nothing is deduplicated.
- *Well-scoped constraints*: the statements that read a constraint's meaning take its scope within
  the shape's coordinates (`LocalConstraint.WellScoped`), as H8-15a's `J ⊆ I`. Without it exact
  admission fails: a coordinate outside the shape has no allowed value to enumerate, so a
  constraint that reads one compiles to no cylinder, whatever its relation
  (`Fixtures.fixtureIllScoped`).
- *A map of records* reads each coordinate of its target at a coordinate of its source with at
  most as many allowed values, or holds it at an allowed constant. Fixing a field is the map that
  inserts the constant, onto any shape whose fields are the others, in any bracketing.
- *The equality levels*: lists for the C2 family, for restriction in place, for aliasing and for
  the composition of pullbacks; the same admitted values for a pullback, hence `≃_c`-classes for
  the behaviours, since the two families stand at different sorts.

**Choice.** No declaration of this module uses `Classical.choice`.

**Ledger** (plan §4). Scope: base. Supplied here: the fields, shapes and their values (S0.sorts,
S0.pres), the constraints and their operations (L.encoding), and the compiler (S0.pres).
Generated here, each stated here and proved in `CaseTyped.ConstraintCompilerProofs` (lean proved),
none a target row, since in the base scope target rows stand only in `CaseTyped.Targets`: the
statements (G1.rel, given S0.* and L.encoding). Calibration: the fixtures (G1.rel, given S0.* and
L.encoding), proved in `CaseTyped.ConstraintCompilerCalibration`, and their data (S0.sorts,
S0.pres, L.encoding; lean target, as #513's fixture data). Support: `RecordShape.ClassesCorrespond`
(G1.rel, lean proved), moved from the calibration (the review of #535, item 8), whose row is a
support row since the review of #539 (item 7).

**Imports.** `CaseTyped.NegativeGuards`, for cylinders, right combs and their products, the
reserve cylinders, the guarded behaviour, `GuardAdmitted`, `CoversReserves` and the C2 data.
Nothing else: `CaseTyped.ArrowCategory` is no longer imported, since
`constraintCompiler_composition` moved to `CaseTyped.ConstraintCompilerCategory`, which imports it.
No proof module and no calibration module: `CaseTyped.ConstraintCompilerProofs` proves the
statements, importing this module with `CaseTyped.NegativeGuardProofs`, and
`CaseTyped.ConstraintCompilerCalibration` the fixtures.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Fields and shapes (H8-15a, l. 7) -/

/-- **The `k`-th leaf of the right comb `combSort n`** (supplied; ledger S0.pres; #58 record
7342327667, H8-15a, l. 7: "use right-comb sum D_i with |A_i|+1 unit leaves, last leaf reserved
j_i"): `inl ⋆`, `inr (inl ⋆)`, …, the `n` allowed values of a field, for `k < n`; and the reserved
leaf `combReserved n` for `k = n`. For `k > n` it is the reserved leaf too, a choice that makes
every record a value. H8-14b's `0`, `1` and `j` are `combLeaf 2 0`, `combLeaf 2 1` and
`combLeaf 2 2`. -/
def combLeaf : Nat → Nat → Term signature
  | 0, _ => unitTerm
  | _ + 1, 0 => inlTerm unitTerm
  | n + 1, k + 1 => inrTerm (combLeaf n k)

namespace CombProduct

/-- **The number of coordinates of a product of right combs** (supplied; ledger S0.sorts; H8-15a,
l. 7, the fields `I`): its leaves. -/
def arity : CombProduct → Nat
  | .comb _ => 1
  | .prod l r => l.arity + r.arity

/-- **The fields' sizes** (supplied; ledger S0.sorts; H8-15a, l. 7, `|A_i|`): the number of allowed
values of each coordinate, from left to right. -/
def sizes : CombProduct → List Nat
  | .comb n => [n]
  | .prod l r => l.sizes ++ r.sizes

/-- **The value of a record, its coordinates numbered from `n`** (supplied; ledger S0.pres;
H8-15a, l. 7, "Fix product bracketing T"): the leaf `a i` of its comb at the coordinate `i`, under
`pair` at the products. -/
def valueFrom : CombProduct → (Nat → Nat) → Nat → Term signature
  | .comb m, a, n => combLeaf m (a n)
  | .prod l r, a, n => pairTerm (l.valueFrom a n) (r.valueFrom a (n + l.arity))

/-- **The cylinder of a partial record, its coordinates numbered from `n`** (supplied; ledger
S0.pres; H8-15a, l. 7: "fixing exactly J and assigning pairwise fresh sorted variables to other
coordinates"): the coordinate `i` is fixed to the leaf `k` where `σ i = some k`, and free where
`σ i = none`. -/
def cylinderFrom : CombProduct → (Nat → Option Nat) → Nat → Cylinder
  | .comb m, σ, n =>
      match σ n with
      | some k => .fixed (combSort m) (combLeaf m k)
      | none => .wild (combSort m)
  | .prod l r, σ, n => .prod (l.cylinderFrom σ n) (r.cylinderFrom σ (n + l.arity))

end CombProduct

/-- **A record shape** (supplied; ledger S0.sorts; H8-15a, l. 7: "empty product is unit. Fix
product bracketing T"; the review of #513, point 5: "explicitly handle the zero-field product as
unit with no reserve guards … rather than encoding it as comb 0"): the zero-coordinate product, or
a product of right combs in a fixed bracketing. `CombProduct` has no constructor for the first, and
`comb 0` is a field whose one value is reserved, so the zero-coordinate product is a constructor
here. -/
inductive RecordShape where
  /-- The zero-coordinate product: no field, the sort `1`, the one value `⋆`. -/
  | unit
  /-- A product of right combs, one for each field. -/
  | fields (P : CombProduct)

namespace RecordShape

/-- **The sort of a record shape** (supplied; ledger S0.sorts; H8-15a, l. 7): `1` for the
zero-coordinate product, and the product's sort. -/
def sort : RecordShape → CaseSort genSignature.Base
  | .unit => .one
  | .fields P => P.sort

/-- **The fields' sizes** (supplied; ledger S0.sorts; H8-15a, l. 7, `|A_i|`): none for the
zero-coordinate product. -/
def sizes : RecordShape → List Nat
  | .unit => []
  | .fields P => P.sizes

/-- **The number of coordinates** (supplied; ledger S0.sorts; H8-15a, l. 7, `|I|`). -/
def arity : RecordShape → Nat
  | .unit => 0
  | .fields P => P.arity

/-- **The number of allowed values of the coordinate `i`** (supplied; ledger S0.sorts; H8-15a,
l. 7, `|A_i|`): `0` beyond the shape's coordinates. -/
def size (S : RecordShape) (i : Nat) : Nat := S.sizes.getD i 0

/-- **The value of a record** (supplied; ledger S0.pres; H8-15a, l. 7): the leaf `a i` at the
coordinate `i`; `⋆` at the zero-coordinate product. The record is read at the shape's coordinates
only. -/
def value : RecordShape → (Nat → Nat) → Term signature
  | .unit, _ => unitTerm
  | .fields P, a => P.valueFrom a 0

/-- **The cylinder of a partial record** (supplied; ledger S0.pres; H8-15a, l. 7): fixed where
`σ` is defined, free elsewhere. At the zero-coordinate product it fixes nothing: one variable of
sort `1`. -/
def cylinder : RecordShape → (Nat → Option Nat) → Cylinder
  | .unit, _ => .wild .one
  | .fields P, σ => P.cylinderFrom σ 0

/-- **The all-wildcard cylinder** (supplied; ledger S0.pres; H8-15a, l. 7: "Empty scope with false
constraint generates the all-wildcard guard"; the review of #513, point 5, "false empty-scope
constraint as wildcard"): a fresh variable at each coordinate, and one variable of sort `1` at the
zero-coordinate product. -/
def wildCylinder : RecordShape → Cylinder
  | .unit => .wild .one
  | .fields P => P.wildCylinder

/-- **The reserve cylinders** (supplied; ledger S0.pres; H8-15a, l. 7: "(i) one reserve cylinder
fixing j_i for each i"): `CombProduct.reserveCylinders`, one for each field, and none at the
zero-coordinate product, which has no field. -/
def reserveCylinders : RecordShape → List Cylinder
  | .unit => []
  | .fields P => P.reserveCylinders

end RecordShape

/-! ## Local constraints, and aliasing (H8-15a, ll. 7 and 13) -/

/-- **A finite local constraint** (supplied; ledger L.encoding; #58 record 7342327667, H8-15a,
l. 7: "A finite constraint is scope J⊆I (distinct coordinate identities) and allowed relation
R_J⊆∏_{i∈J} A_i"): as written, a list of slots, each reading a coordinate, and the list of the
allowed tuples, one value index for each slot. A coordinate may be read at several slots (l. 13,
"repeated occurrences of one field"), and the scope may be empty: its relation is then true, when
it lists the empty tuple, or false. -/
structure LocalConstraint where
  /-- The coordinate that each slot reads. -/
  scope : List Nat
  /-- The allowed tuples: an index of an allowed value for each slot. -/
  allowed : List (List Nat)

namespace LocalConstraint

/-- **The constraint holds of a record** (supplied; ledger L.encoding; H8-15a, l. 9, "satisfy every
constraint"): the record's values at the slots' coordinates are an allowed tuple. Two slots of one
coordinate read one value. -/
def Holds (c : LocalConstraint) (a : Nat → Nat) : Prop := c.scope.map a ∈ c.allowed

end LocalConstraint

/-- **The value that a tuple gives a coordinate, at its first slot** (supplied; ledger L.encoding;
H8-15a, l. 13): for a scope `J` and a tuple `u`, the entry of `u` at the first slot of `J` that
reads `i`, if there is one. It is the partial record of a tuple on a scope. -/
def slotValue : List Nat → List Nat → Nat → Option Nat
  | j :: J, k :: u, i => if i = j then some k else slotValue J u i
  | _, _, _ => none

/-- **The distinct coordinates of a scope** (supplied; ledger L.encoding; H8-15a, l. 7, "distinct
coordinate identities"; l. 13, "enumerate consistent valuations on distinct coordinates"): each
coordinate once, in the order of the first slots. -/
def distinctCoordinates : List Nat → List Nat
  | [] => []
  | i :: J => i :: (distinctCoordinates J).filter fun j => decide (j ≠ i)

/-- **The aliasing step** (supplied; ledger L.encoding; #58 record 7342327667, H8-15a, l. 13: "A
forbidden equality involving repeated occurrences of one field must use one coordinate: identify
aliases BEFORE enumerating forbidden assignments, or enumerate consistent valuations on distinct
coordinates"): the constraint on its distinct coordinates. Its relation keeps the consistent
tuples, those with one value for each slot and the same value at every slot of one coordinate, each
read at the coordinates' first slots. It holds of the same records
(`constraintCompiler_aliasing`), and the compiler enumerates only after it. -/
def LocalConstraint.alias (c : LocalConstraint) : LocalConstraint where
  scope := distinctCoordinates c.scope
  allowed := (c.allowed.filter fun t =>
    decide (c.scope.map (slotValue c.scope t) = t.map some)).map fun t =>
      (distinctCoordinates c.scope).map fun i => (slotValue c.scope t i).getD 0

/-! ## The compiler (H8-15a, l. 7) -/

/-- **The tuples below a list of bounds** (supplied; ledger L.encoding; H8-15a, l. 7,
`∏_{i∈J} A_i`): every tuple with one index below each bound, in lexicographic order. -/
def tuplesBelow : List Nat → List (List Nat)
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun k => (tuplesBelow ns).map (k :: ·)

namespace RecordShape

/-- **The assignments of allowed values to a scope** (supplied; ledger S0.pres; H8-15a, l. 7,
`∏_{i∈J} A_i`): one index of an allowed value for each slot, in lexicographic order. On the empty
scope there is one, the empty one; with a field that has no allowed value, none. -/
def assignments (S : RecordShape) (J : List Nat) : List (List Nat) := tuplesBelow (J.map S.size)

/-- **The forbidden assignments of a constraint** (supplied; ledger S0.pres; H8-15a, l. 7: "each
locally forbidden tuple in ∏ A_i \ R_J"): the assignments of allowed values to its scope that its
relation does not list. The compiler takes them of an aliased constraint. -/
def forbidden (S : RecordShape) (c : LocalConstraint) : List (List Nat) :=
  (S.assignments c.scope).filter fun u => decide (u ∉ c.allowed)

/-- **The cylinders of a constraint** (supplied; ledger S0.pres; H8-15a, l. 7: "(ii) one cylinder
for each locally forbidden tuple …, fixing exactly J and assigning pairwise fresh sorted variables
to other coordinates"): one for each forbidden assignment, which fixes the scope's coordinates to
the assignment's values and is free elsewhere. A forbidden assignment on the empty scope gives the
all-wildcard cylinder. -/
def constraintCylinders (S : RecordShape) (c : LocalConstraint) : List Cylinder :=
  (S.forbidden c).map fun u => S.cylinder (slotValue c.scope u)

/-- **The compiled family** (supplied; ledger S0.pres; #58 record 7342327667, H8-15a, l. 7:
"Compile (i) one reserve cylinder fixing j_i for each i, (ii) one cylinder for each locally
forbidden tuple"): the reserve cylinders, in the order of the fields, then the cylinders of each
constraint, aliased first, in the order of the constraints. A function on lists: it enumerates the
assignments of each scope, never the records.

*It is the unchecked primitive: it does not validate scopes.* A constraint that reads a coordinate
the shape lacks compiles to no cylinder, whatever its relation, so the family then admits values
that do not satisfy the system (`Fixtures.fixtureIllScoped`); exact admission and the
classification take `LocalConstraint.WellScoped` as a hypothesis. The checked entry points are
`WellScopedSystem.compile`, which takes a well-scoped system, and `RecordShape.compileChecked`,
which returns an explicit error on an ill-scoped input (`CaseTyped.ConstraintCompilerChecked`). -/
def compile (S : RecordShape) (cs : List LocalConstraint) : List Cylinder :=
  S.reserveCylinders ++ cs.flatMap fun c => S.constraintCylinders c.alias

/-- **The compiled guards** (supplied; ledger S0.pres; H8-15a, l. 7: "Each cylinder is a separate
N_g"): the guards of the compiled cylinders, each tested on its own by `guardedBehaviour`. -/
def guards (S : RecordShape) (cs : List LocalConstraint) : GuardFamily genSignature :=
  (S.compile cs).map Cylinder.guard

/-- **A value satisfies a system** (supplied; ledger S0.pres; H8-15a, l. 9: "all closed instances
satisfy every constraint and contain no reserve"): it is the value of a record with an allowed
value at every coordinate, of which every constraint holds. -/
def Satisfies (S : RecordShape) (cs : List LocalConstraint) (v : Term signature) : Prop :=
  ∃ a : Nat → Nat, v = S.value a ∧ (∀ i, i < S.arity → a i < S.size i) ∧ ∀ c ∈ cs, c.Holds a

end RecordShape

/-- **A well-scoped constraint** (supplied; ledger L.encoding; H8-15a, l. 7, "scope J⊆I"): every
slot reads a coordinate of the shape. On the zero-coordinate product the scope is then empty. -/
def LocalConstraint.WellScoped (S : RecordShape) (c : LocalConstraint) : Prop :=
  ∀ i ∈ c.scope, i < S.arity

/-! ## Restriction and substitution (H8-15c, l. 31) -/

/-- **Keeping some of a field's allowed values** (supplied; ledger L.encoding): the unary
constraint on the coordinate `i` whose relation lists the values of `K`. With `K = [k]` it fixes
the field to `k`, in place. -/
def LocalConstraint.keep (i : Nat) (K : List Nat) : LocalConstraint := ⟨[i], K.map fun k => [k]⟩

/-- **Where a coordinate of the target record reads its value** (supplied; ledger L.encoding; #58
record 7342327667, H8-15c, l. 31: "pulls back … by coordinate reindexing … Identity-normal fields
may be literal zeros"; l. 29: "Constants use no field coordinate"): at a coordinate of the source
record, or nowhere, being a constant. -/
inductive FieldSource where
  /-- The coordinate `i` of the source record. -/
  | coord (i : Nat)
  /-- The constant value index `k`. -/
  | const (k : Nat)

/-- **The record read through a map** (supplied; ledger L.encoding; H8-15c, l. 31, "coordinate
reindexing"): the target record whose coordinate `j` holds the source record's value at the
coordinate that `ρ j` names, or the constant. -/
def readThrough (ρ : Nat → FieldSource) (a : Nat → Nat) : Nat → Nat := fun j =>
  match ρ j with
  | .coord i => a i
  | .const k => k

/-- **The scope pulled back** (supplied; ledger L.encoding; H8-15c, l. 31): the source coordinates
that the slots read, in order; a slot that reads a constant has none. Two slots may now read one
coordinate: the map identifies them, and the aliasing step merges them. -/
def pullScope (ρ : Nat → FieldSource) : List Nat → List Nat
  | [] => []
  | j :: J =>
      match ρ j with
      | .coord i => i :: pullScope ρ J
      | .const _ => pullScope ρ J

/-- **A tuple pulled back** (supplied; ledger L.encoding; H8-15c, l. 31: "incompatible assignments
to … constants yield empty preimage"): the tuple's values at the slots that read a coordinate, if
it has one value for each slot and the constant at every slot that reads a constant; otherwise
none. -/
def pullTuple (ρ : Nat → FieldSource) : List Nat → List Nat → Option (List Nat)
  | [], [] => some []
  | j :: J, x :: t =>
      match ρ j with
      | .coord _ => (pullTuple ρ J t).map (x :: ·)
      | .const k => if x = k then pullTuple ρ J t else none
  | _, _ => none

/-- **The constraint pulled back along a map of records** (supplied; ledger L.encoding; #58 record
7342327667, H8-15c, l. 31: "Pull a forbidden cylinder back along any such coordinate map:
incompatible assignments to aliased coordinates or constants yield empty preimage (discard guard);
otherwise merge agreeing assignments and retain the resulting cylinder"): the constraint, written
on the source's coordinates, that holds of a source record iff the constraint holds of the record
read through the map (`constraintCompiler_substitution`). Slots that the map identifies are left
as written; compiling it aliases them, which discards the tuples that disagree there and merges
the others. -/
def LocalConstraint.pull (ρ : Nat → FieldSource) (c : LocalConstraint) : LocalConstraint where
  scope := pullScope ρ c.scope
  allowed := c.allowed.filterMap (pullTuple ρ c.scope)

/-- **A map of records from `S` to `T`** (supplied; ledger L.encoding; H8-15c, l. 31): each
coordinate of `T` reads a coordinate of `S` with at most as many allowed values, or is held at an
allowed constant. Read through it, a record of `S` with allowed values is one of `T`. -/
def RecordShape.ReadsFrom (T S : RecordShape) (ρ : Nat → FieldSource) : Prop :=
  ∀ j, j < T.arity →
    match ρ j with
    | .coord i => i < S.arity ∧ S.size i ≤ T.size j
    | .const k => k < T.size j

/-- **Fixing the field `i` to the value `k`** (supplied; ledger L.encoding; #58 record 7341973333,
H8-14b, l. 26: "Fixing (e,a) gives lift behaviour on D"): the map of records that inserts the
constant `k` at the coordinate `i`. The coordinates before `i` read themselves, and those after
it the coordinate one place before. -/
def fixSource (i k : Nat) : Nat → FieldSource := fun j =>
  if j < i then .coord j else if j = i then .const k else .coord (j - 1)

/-- **Two maps of records, composed** (supplied; ledger L.encoding; H8-15c, l. 31, "strict
composition of restrictions on record values"): `ρ` read through `ρ'`. A coordinate that `ρ` reads
at `i` reads what `ρ'` gives `i`, and a constant stays. -/
def composeSources (ρ ρ' : Nat → FieldSource) : Nat → FieldSource := fun j =>
  match ρ j with
  | .coord i => ρ' i
  | .const k => .const k

/-- **A tuple with a field's values permuted** (supplied; ledger L.encoding): `π` at the slots
that read the coordinate `i`. -/
def permuteSlots (i : Nat) (π : Nat → Nat) : List Nat → List Nat → List Nat
  | j :: J, x :: t => (if j = i then π x else x) :: permuteSlots i π J t
  | _, t => t

/-- **A constraint with a field's allowed values permuted** (supplied; ledger L.encoding; the
review of #520, item 5, "investigate encoding independence"): the same scope, and `π` applied to
the values at the slots of the coordinate `i`. -/
def LocalConstraint.permuteValues (i : Nat) (π : Nat → Nat) (c : LocalConstraint) :
    LocalConstraint :=
  ⟨c.scope, c.allowed.map (permuteSlots i π c.scope)⟩

/-! ## The statements: the supplied encoding and the compiled family -/

/-- **1. The supplied encoding is exact** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_records_holds`; ledger G1.rel, given
S0.* and L.encoding; #58 record 7342327667, H8-15a, l. 7): at every shape,
- the closed values of its sort are the values of its records;
- two records give one value iff, at every coordinate, they hold the same leaf, an index at or
  beyond the field's size being the reserved leaf;
- and, at a product of right combs, the values with a reserved leaf are those of the records with
  such an index at some coordinate.

So a closed value has no reserved leaf iff it is the value of a record with an allowed value at
every coordinate, and that record is unique on the coordinates. Nothing here concerns the pole. -/
def constraintCompiler_records : Prop :=
  (∀ S : RecordShape,
    (∀ v, IsValue genSignature S.sort v ↔ ∃ a : Nat → Nat, v = S.value a) ∧
    ∀ a b : Nat → Nat, S.value a = S.value b ↔
      ∀ i, i < S.arity → min (a i) (S.size i) = min (b i) (S.size i)) ∧
  ∀ (P : CombProduct) (a : Nat → Nat),
    P.HasReservedLeaf ((RecordShape.fields P).value a) ↔
      ∃ i, i < P.arity ∧ (RecordShape.fields P).size i ≤ a i

/-- **2. Well-formedness** (generated, proved in `CaseTyped.ConstraintCompilerProofs`:
`constraintCompiler_wellFormed_holds`; ledger G1.rel, given S0.* and L.encoding; H8-15a, l. 7):
every compiled cylinder is well-formed, of the shape's sort, whatever the constraints; so the
compiled guards are a well-sorted family, which #520's theorems ask. -/
def constraintCompiler_wellFormed : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint),
    (∀ c ∈ S.compile cs, c.WellFormed ∧ c.sort = S.sort) ∧
    WellSortedFamily genSignature S.sort (S.guards cs)

/-- **3. Reserve coverage** (generated, proved in `CaseTyped.ConstraintCompilerProofs`:
`constraintCompiler_coversReserves_holds`; ledger G1.rel, given S0.* and L.encoding; H8-15a, l. 7,
"(i) one reserve cylinder fixing j_i for each i"; the review of #513, answer 1): at a product of
right combs, the compiled family holds the reserve cylinders, so it covers every value with a
reserved leaf (`CoversReserves`), whatever the constraints. The zero-coordinate product has no
reserved leaf, and nothing to cover. -/
def constraintCompiler_coversReserves : Prop :=
  ∀ (P : CombProduct) (cs : List LocalConstraint),
    (∀ c ∈ P.reserveCylinders, c ∈ (RecordShape.fields P).compile cs) ∧
    CoversReserves P ((RecordShape.fields P).guards cs)

/-- **4. Exact admission** (generated, proved in `CaseTyped.ConstraintCompilerProofs`:
`constraintCompiler_admitted_iff_holds`; ledger G1.rel, given S0.* and L.encoding; #58 record
7342327667, H8-15a, l. 9: "for typed t, B(point t) iff all closed instances satisfy every constraint
and contain no reserve"; the review of #513, point 7, "exact admitted closed records"): for a system
of well-scoped constraints,
- a closed value is admitted by the compiled family, that is, it is a value of the shape's sort
  that no compiled guard covers, iff it satisfies the system;
- and the value of a record satisfies the system iff the record has an allowed value at every
  coordinate and every constraint holds of it.

Aliased scopes, empty scopes, empty relations, fields without allowed values and the
zero-coordinate product are all within it. This is about the supplied family and instance sets
only; the pole enters with `constraintCompiler_classification`. -/
def constraintCompiler_admitted_iff : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint), (∀ c ∈ cs, c.WellScoped S) →
    (∀ v, GuardAdmitted S.sort (S.guards cs) v ↔ S.Satisfies cs v) ∧
    ∀ a : Nat → Nat, S.Satisfies cs (S.value a) ↔
      (∀ i, i < S.arity → a i < S.size i) ∧ ∀ c ∈ cs, c.Holds a

/-- **5. The classification, through #520** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_classification_holds`; ledger G1.rel,
given S0.* and L.encoding; #58 record 7342327667, H8-15a, l. 9: "B is exactly the biorthogonal of
valid closed records"; l. 11: "equivC_point_iff then classifies B modulo EquivC by valid records,
including the empty-behaviour case"): for a system of well-scoped constraints, at every site,
- the closed point `[−o(v)]` of every satisfying value is a member of the guarded behaviour;
- every member, raw ones included, is `≃_c` to the closed point of a satisfying value;
- the closed points of two satisfying values are `≃_c` iff the values are equal;
- the behaviour is the biorthogonal of the closed points of the satisfying values;
- and it has a member iff the system is satisfiable.

So the members up to `≃_c` and the satisfying values correspond one to one. *What the pole gives
is #520's*: `guardedBehaviour_classification` and `guardedBehaviour_members_iff`, at the compiled
family, read through exact admission. At the zero-coordinate product, where `CombProduct` has no
shape and #520's rigidity no instance, the second clause rests on `guardedBehaviour_members_iff`
alone: the sort `1` has one value. -/
def constraintCompiler_classification : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint), (∀ c ∈ cs, c.WellScoped S) →
    ∀ o : StableSite,
      (∀ v, S.Satisfies cs v → guardedBehaviour S.sort o (S.guards cs) (point o v)) ∧
      (∀ Φ, guardedBehaviour S.sort o (S.guards cs) Φ →
        ∃ v, S.Satisfies cs v ∧ EquivC (Location.single o S.sort) Φ (point o v)) ∧
      (∀ v v', S.Satisfies cs v → S.Satisfies cs v' →
        (EquivC (Location.single o S.sort) (point o v) (point o v') ↔ v = v')) ∧
      (∀ Φ, guardedBehaviour S.sort o (S.guards cs) Φ ↔
        membersOf (Location.single o S.sort) (testsOf (Location.single o S.sort)
          (pointsOf o fun (_ : SortCtx genSignature) v => S.Satisfies cs v)) Φ) ∧
      ((∃ Φ, guardedBehaviour S.sort o (S.guards cs) Φ) ↔ ∃ v, S.Satisfies cs v)

/-- **6a. The size of the compiled family** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_size_holds`; ledger G1.rel, given S0.* and
L.encoding; #58 record 7342327667, H8-15a, l. 13: "Compiler size ≤ |I| + Σ_q (∏_{i∈J_q}|A_i| −
|R_q|), before deduplication. … No minimality assertion"): the compiled family has one cylinder for
each field and, for each constraint, one for each assignment that its aliased form forbids; and, for
any constraint, the forbidden assignments and the assignments that its relation lists are together
all the assignments of allowed values to its scope, whose number is the product of the fields'
sizes. Nothing is deduplicated, so H8-15a's bound is an equality here; no bound in the scopes'
arities and no minimality is claimed. -/
def constraintCompiler_size : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint),
    (S.compile cs).length = S.arity + (cs.map fun c => (S.forbidden c.alias).length).sum ∧
    ∀ c : LocalConstraint,
      (S.forbidden c).length +
          ((S.assignments c.scope).filter fun u => decide (u ∈ c.allowed)).length =
        (c.scope.map S.size).foldr (· * ·) 1

/-- **6b. The size, for a relation listed without repetition** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_size_listed_holds`; ledger G1.rel, given
S0.* and L.encoding; H8-15a, l. 13, `∏_{i∈J_q}|A_i| − |R_q|`): when the relation lists assignments
of allowed values to the scope, each once, the forbidden assignments are as many as the product of
the fields' sizes less the length of the list. -/
def constraintCompiler_size_listed : Prop :=
  ∀ (S : RecordShape) (c : LocalConstraint), c.allowed.Nodup →
    (∀ t ∈ c.allowed, t ∈ S.assignments c.scope) →
      (S.forbidden c).length + c.allowed.length = (c.scope.map S.size).foldr (· * ·) 1

/-- **7. Aliasing** (generated, proved in `CaseTyped.ConstraintCompilerProofs`:
`constraintCompiler_aliasing_holds`; ledger G1.rel, given S0.* and L.encoding; #58 record
7342327667, H8-15a, l. 13: "identify aliases BEFORE enumerating forbidden assignments, or enumerate
consistent valuations on distinct coordinates"): for every constraint as written,
- its aliased form has no coordinate twice, and the coordinates of the scope as written;
- on a scope with no coordinate twice the aliased scope is the scope;
- the aliased form holds of the same records;
- aliasing twice is aliasing once;
- and compiling a system agrees with compiling its aliased constraints, *as lists*.

So a scope with a repeated coordinate is compiled as the constraint on its distinct coordinates,
restricted to the consistent tuples. `Fixtures.fixtureAliasing` is the case where enumerating
before aliasing gives a wrong family. -/
def constraintCompiler_aliasing : Prop :=
  ∀ c : LocalConstraint,
    c.alias.scope.Nodup ∧ (∀ i, i ∈ c.alias.scope ↔ i ∈ c.scope) ∧
    (c.scope.Nodup → c.alias.scope = c.scope) ∧
    (∀ a : Nat → Nat, c.alias.Holds a ↔ c.Holds a) ∧
    c.alias.alias = c.alias ∧
    ∀ (S : RecordShape) (cs : List LocalConstraint),
      S.compile cs = S.compile (cs.map LocalConstraint.alias)

/-! ## The statements: the edge cases -/

/-- **8a. An empty allowed relation** (generated, proved in `CaseTyped.ConstraintCompilerProofs`:
`constraintCompiler_emptyRelation_holds`; ledger G1.rel, given S0.* and L.encoding; the review of
#520, item 5, "allow empty allowed sets"): a constraint whose relation lists nothing forbids every
assignment of allowed values to its distinct coordinates, one cylinder each; a system that holds it
admits no value, and its guarded behaviour has no member. On a nonempty scope these are the
cylinders that fix the scope in every way; on the empty scope it is the false constraint of
`constraintCompiler_emptyScope`. -/
def constraintCompiler_emptyRelation : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint) (c : LocalConstraint),
    (∀ c ∈ cs, c.WellScoped S) → c ∈ cs → c.allowed = [] →
      S.forbidden c.alias = S.assignments c.alias.scope ∧
      (∀ v, ¬ GuardAdmitted S.sort (S.guards cs) v) ∧
      ∀ (o : StableSite) (Φ : RawConstellation signature),
        ¬ guardedBehaviour S.sort o (S.guards cs) Φ

/-- **8b. A field with no allowed value** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_emptyField_holds`; ledger G1.rel, given
S0.* and L.encoding; H8-15a, l. 7: "Empty A_i is allowed (D_i=1, its sole value reserved)"): a shape
with a field of size `0` admits no value, whatever the constraints, since that field's one value is
reserved; and the guarded behaviour has no member, although the sort is inhabited. -/
def constraintCompiler_emptyField : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint) (i : Nat), i < S.arity → S.size i = 0 →
    (∀ v, ¬ GuardAdmitted S.sort (S.guards cs) v) ∧
    ∀ (o : StableSite) (Φ : RawConstellation signature),
      ¬ guardedBehaviour S.sort o (S.guards cs) Φ

/-- **8c. The zero-coordinate product, unconstrained** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_zeroCoordinates_holds`; ledger G1.rel,
given S0.* and L.encoding; H8-15a, l. 7, "empty product is unit"; the review of #513, point 5, "the
zero-field product as unit with no reserve guards"): with no constraint, the compiled family is
empty; `⋆` is the one admitted value; and at every site `[−o(⋆)]` is a member of the guarded
behaviour and every member is `≃_c` to it: one class. -/
def constraintCompiler_zeroCoordinates : Prop :=
  RecordShape.unit.compile [] = [] ∧
  (∀ v, GuardAdmitted RecordShape.unit.sort (RecordShape.unit.guards []) v ↔ v = unitTerm) ∧
  ∀ o : StableSite,
    guardedBehaviour RecordShape.unit.sort o (RecordShape.unit.guards []) (point o unitTerm) ∧
    ∀ Φ, guardedBehaviour RecordShape.unit.sort o (RecordShape.unit.guards []) Φ →
      EquivC (Location.single o RecordShape.unit.sort) Φ (point o unitTerm)

/-- **8d. The zero-coordinate product, with a false constraint** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_zeroCoordinates_false_holds`; ledger
G1.rel, given S0.* and L.encoding; H8-15a, l. 7: "Empty scope with false constraint generates the
all-wildcard guard"; the review of #513, point 5): the false constraint on the empty scope compiles
to the one variable of sort `1`; and a system on the zero-coordinate product with a constraint that
does not list the empty tuple admits nothing, and its guarded behaviour has no member, although `1`
is inhabited. -/
def constraintCompiler_zeroCoordinates_false : Prop :=
  RecordShape.unit.compile [⟨[], []⟩] = [Cylinder.wild .one] ∧
  ∀ (cs : List LocalConstraint) (c : LocalConstraint),
    (∀ c ∈ cs, c.WellScoped RecordShape.unit) → c ∈ cs → [] ∉ c.allowed →
      (∀ v, ¬ GuardAdmitted RecordShape.unit.sort (RecordShape.unit.guards cs) v) ∧
      ∀ (o : StableSite) (Φ : RawConstellation signature),
        ¬ guardedBehaviour RecordShape.unit.sort o (RecordShape.unit.guards cs) Φ

/-- **8e. A constraint on the empty scope** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_emptyScope_holds`; ledger G1.rel, given
S0.* and L.encoding; H8-15a, l. 7: "Empty scope with false constraint generates the all-wildcard
guard"; the review of #520, item 5, "handle false empty-scope constraints"): at any shape, added to
any system, a constraint on the empty scope adds no cylinder when its relation lists the empty
tuple, and exactly the all-wildcard cylinder when it does not, *as lists*; and the all-wildcard
cylinder is well-formed, of the shape's sort, and its values are all the values of the sort. -/
def constraintCompiler_emptyScope : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint) (c : LocalConstraint), c.scope = [] →
    ([] ∈ c.allowed → S.compile (cs ++ [c]) = S.compile cs) ∧
    ([] ∉ c.allowed → S.compile (cs ++ [c]) = S.compile cs ++ [S.wildCylinder]) ∧
    S.wildCylinder.WellFormed ∧ S.wildCylinder.sort = S.sort ∧
    ∀ v, S.wildCylinder.Mem v ↔ IsValue genSignature S.sort v

/-! ## The statements: restriction and substitution (H8-15c, l. 31) -/

/-- **9a. Restriction in place: keeping some of a field's allowed values** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_keep_holds`; ledger G1.rel, given S0.* and
L.encoding; the review of #520, item 5, "Prove restriction/substitution at the appropriate equality
level"): adding the unary constraint `LocalConstraint.keep i K` to a system
- appends to the compiled family, *as lists*, one cylinder for each allowed value of the field
  that `K` does not list, in increasing order, which fixes the coordinate `i` to it and is free
  elsewhere; nothing else changes;
- and, for a coordinate of the shape, keeps *the same admitted values* among those whose
  coordinate `i` is listed in `K`.

Fixing the field to one allowed value, in place, is `K = [k]`. -/
def constraintCompiler_keep : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint) (i : Nat) (K : List Nat),
    S.compile (cs ++ [LocalConstraint.keep i K]) = S.compile cs ++
      ((List.range (S.size i)).filter fun k => decide (k ∉ K)).map
        (fun k => S.cylinder (slotValue [i] [k])) ∧
    (i < S.arity → ∀ a : Nat → Nat,
      (S.Satisfies (cs ++ [LocalConstraint.keep i K]) (S.value a) ↔
        S.Satisfies cs (S.value a) ∧ a i ∈ K))

/-- **9b. Restriction to a fibre: a field fixed to one allowed value, and removed** (generated,
proved in `CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_fix_holds`; ledger G1.rel, given
S0.* and L.encoding; #58 record 7341973333, H8-14b, l. 26: "Fixing (e,a) gives lift behaviour on D
with reserve test (j); if e=a=1 also a wildcard guard at D"): let `S'` be any shape whose fields are
those of `S` without the field `i`, in any bracketing, the zero-coordinate product when `S` has one
field. Then `fixSource i k` is a map of records from `S'` to `S`, and the system pulled back along
it has *the same admitted values, along the insertion of `k`*: a value of `S'` is admitted by the
compiled family of the pulled-back system iff it has no reserved coordinate and, with `k` inserted
at the coordinate `i`, it is admitted by the compiled family of the system. The two families stand
at different sorts, and no equality of lists is claimed;
`constraintCompiler_substitution_behaviours` gives the `≃_c`-classes. A constraint whose scope is
the field alone becomes a constraint on the empty scope, true or false. -/
def constraintCompiler_fix : Prop :=
  ∀ (S S' : RecordShape) (cs : List LocalConstraint) (i k : Nat),
    i < S.arity → k < S.size i → S'.sizes = S.sizes.eraseIdx i → (∀ c ∈ cs, c.WellScoped S) →
      S.ReadsFrom S' (fixSource i k) ∧
      ∀ a' : Nat → Nat,
        (GuardAdmitted S'.sort (S'.guards (cs.map (LocalConstraint.pull (fixSource i k))))
            (S'.value a') ↔
          (∀ j, j < S'.arity → a' j < S'.size j) ∧
            GuardAdmitted S.sort (S.guards cs) (S.value (readThrough (fixSource i k) a')))

/-- **10a. Substitution: the admitted values** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_substitution_holds`; ledger G1.rel, given
S0.* and L.encoding; #58 record 7342327667, H8-15c, l. 31: "Pull a forbidden cylinder back along any
such coordinate map: incompatible assignments to aliased coordinates or constants yield empty
preimage (discard guard); otherwise merge agreeing assignments and retain the resulting cylinder.
This proves exact preimage at the level of closed codes"): for a map of records `ρ` from `S` to `T`
and a system of well-scoped constraints on `T`,
- each pulled-back constraint is well-scoped on `S`, and holds of a record of `S` iff the
  constraint holds of the record read through `ρ`;
- and the compiled family of the pulled-back system admits *exactly the preimage*: the value of a
  record of `S` is admitted iff the record has an allowed value at every coordinate and the value
  of the record read through `ρ` is admitted by the compiled family of the system on `T`.

*The equality level* is the admitted values. The two families are over different sorts, so their
lists are not compared; and the compiled family of the pulled-back system is not the list of the
pulled-back cylinders: where `ρ` identifies two coordinates of a scope, aliasing discards the
tuples that disagree there, and no cylinder is made for them. -/
def constraintCompiler_substitution : Prop :=
  ∀ (S T : RecordShape) (ρ : Nat → FieldSource) (ds : List LocalConstraint),
    T.ReadsFrom S ρ → (∀ d ∈ ds, d.WellScoped T) →
      (∀ d ∈ ds, (d.pull ρ).WellScoped S ∧
        ∀ a : Nat → Nat, (d.pull ρ).Holds a ↔ d.Holds (readThrough ρ a)) ∧
      ∀ a : Nat → Nat,
        (GuardAdmitted S.sort (S.guards (ds.map (LocalConstraint.pull ρ))) (S.value a) ↔
          (∀ i, i < S.arity → a i < S.size i) ∧
            GuardAdmitted T.sort (T.guards ds) (T.value (readThrough ρ a)))

/-- **10b. Substitution: the two guarded behaviours** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_substitution_behaviours_holds`; ledger
G1.rel, given S0.* and L.encoding; H8-15c, l. 31: "exact preimage at the level of closed codes and
hence rigid behaviours, not equality of raw guard lists"): for a map of records `ρ` from `S` to `T`
and a system of well-scoped constraints on `T`, at any two sites,
- the closed point of a record of `S` is a member of the pulled-back system's behaviour iff the
  record has an allowed value at every coordinate and the closed point of the record read through
  `ρ` is a member of the system's behaviour;
- and every member of the pulled-back system's behaviour is `≃_c` to the closed point of such a
  record.

*The equality level* is `≃_c`-classes: with `constraintCompiler_classification`, the classes of
the pulled-back behaviour are those of the records, with allowed values, whose image is a class of
the system's behaviour. The behaviours stand at different sorts, and are not compared as sets. -/
def constraintCompiler_substitution_behaviours : Prop :=
  ∀ (S T : RecordShape) (ρ : Nat → FieldSource) (ds : List LocalConstraint),
    T.ReadsFrom S ρ → (∀ d ∈ ds, d.WellScoped T) → ∀ o o' : StableSite,
      (∀ a : Nat → Nat,
        guardedBehaviour S.sort o (S.guards (ds.map (LocalConstraint.pull ρ)))
            (point o (S.value a)) ↔
          (∀ i, i < S.arity → a i < S.size i) ∧
            guardedBehaviour T.sort o' (T.guards ds) (point o' (T.value (readThrough ρ a)))) ∧
      ∀ Φ, guardedBehaviour S.sort o (S.guards (ds.map (LocalConstraint.pull ρ))) Φ →
        ∃ a : Nat → Nat, (∀ i, i < S.arity → a i < S.size i) ∧
          EquivC (Location.single o S.sort) Φ (point o (S.value a)) ∧
          guardedBehaviour T.sort o' (T.guards ds) (point o' (T.value (readThrough ρ a)))

/-- **10c. Substitution composes strictly** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_substitution_comp_holds`; ledger G1.rel,
given S0.* and L.encoding; H8-15c, l. 31: "gives strict composition of restrictions on record
values"): reading through two maps is reading through their composite, and pulling a constraint back
twice is pulling it back along the composite, *an equality of constraints*, scope and list. -/
def constraintCompiler_substitution_comp : Prop :=
  ∀ (ρ ρ' : Nat → FieldSource),
    (∀ a : Nat → Nat, readThrough ρ (readThrough ρ' a) = readThrough (composeSources ρ ρ') a) ∧
    ∀ c : LocalConstraint, (c.pull ρ).pull ρ' = c.pull (composeSources ρ ρ')

/-! ## The statements: encoding independence, two cases -/

/-- **11a. A guarded behaviour depends on its family through the admitted values only** (generated,
proved in `CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_sameAdmitted_holds`; ledger
G1.rel, given S0.* and L.encoding; the review of #520, item 5, "investigate encoding independence";
H8-15a, l. 9): two well-sorted guard families at one type with the same admitted values have the
same guarded behaviour, at every site, *as sets of constellations*; so two systems on one shape with
the same satisfying values have one behaviour, whatever their constraints, their order, and the
lists of their relations. This is the one independence of the presentation that is stated: of the
family, not of the fields' encoding. It is #520's `guardedBehaviour_members_iff`, read on two
families. -/
def constraintCompiler_sameAdmitted : Prop :=
  (∀ (τ : CaseSort genSignature.Base) (o : StableSite) (G G' : GuardFamily genSignature),
    WellSortedFamily genSignature τ G → WellSortedFamily genSignature τ G' →
    (∀ v, GuardAdmitted τ G v ↔ GuardAdmitted τ G' v) →
      ∀ Φ, guardedBehaviour τ o G Φ ↔ guardedBehaviour τ o G' Φ) ∧
  ∀ (S : RecordShape) (cs cs' : List LocalConstraint),
    (∀ c ∈ cs, c.WellScoped S) → (∀ c ∈ cs', c.WellScoped S) →
    (∀ v, S.Satisfies cs v ↔ S.Satisfies cs' v) →
      ∀ (o : StableSite) (Φ : RawConstellation signature),
        guardedBehaviour S.sort o (S.guards cs) Φ ↔ guardedBehaviour S.sort o (S.guards cs') Φ

/-- **11b. Permuting a field's allowed values** (generated, proved in
`CaseTyped.ConstraintCompilerProofs`: `constraintCompiler_permuteValues_holds`; ledger G1.rel, given
S0.* and L.encoding; the review of #520, item 5, "investigate encoding independence"): let `π` be
injective and keep the allowed values of the field `i`, as a permutation of them extended by the
identity does. Then the system with `π` applied to that field's values in every relation admits
exactly the values of the admitted records with `π` applied at the coordinate `i`. The reserved leaf
stays last, so this is independence of the order in which a field's allowed values are listed, and
of nothing else in the encoding. -/
def constraintCompiler_permuteValues : Prop :=
  ∀ (S : RecordShape) (cs : List LocalConstraint) (i : Nat) (π : Nat → Nat),
    (∀ x y, π x = π y → x = y) → (∀ x, π x < S.size i ↔ x < S.size i) →
    (∀ c ∈ cs, c.WellScoped S) →
      ∀ a : Nat → Nat,
        (GuardAdmitted S.sort (S.guards (cs.map (LocalConstraint.permuteValues i π)))
            (S.value fun j => if j = i then π (a j) else a j) ↔
          GuardAdmitted S.sort (S.guards cs) (S.value a))

/-! ## A correspondence of the classes of two guarded behaviours (the review of #530, item 7)

The definition that the corollary on a permutation of a field's allowed values is stated with
(`constraintCompiler_permuteValues_classes`, in `CaseTyped.ConstraintCompilerProofs`). It is a
definition, not a statement: nothing is asserted here. -/

/-- **A relabelling of records gives a bijection between the `≃_c`-classes of two guarded
behaviours** (support; ledger G1.rel; the review of #530, item 7, "a bijection on admitted
classes"): for two systems on one shape, at two sites, and a map `p` of records,
- the closed point of a record is a member of the first behaviour iff the closed point of its
  image is a member of the second;
- every member of the first is `≃_c` to the closed point of a record whose image's closed point
  is a member of the second: the correspondence is defined on every class;
- every member of the second is `≃_c` to the closed point of the image of a record whose closed
  point is a member of the first: it reaches every class;
- and two closed points that are members of the first are `≃_c` iff their images' closed points
  are: it is well defined on the classes, and injective.

*The equality* is `≃_c`, on both sides: the classes of members correspond one to one. No raw
constellation of one behaviour is compared with one of the other, and nothing is said of the
cylinders.

Moved here from `CaseTyped.ConstraintCompilerCalibration`, its name and its statement unchanged
(the review of #535, review 6166690965, item 8: "Move general ClassesCorrespond and its three
supporting lemmas/theorem to compiler spec/proofs rather than leave general results inside
calibration"). Its row of the ledger changed module then, and is a support row since the review
of #539 (item 7): the definition is general, and no fixture's. -/
def RecordShape.ClassesCorrespond (S : RecordShape) (cs cs' : List LocalConstraint)
    (p : (Nat → Nat) → Nat → Nat) (o o' : StableSite) : Prop :=
  (∀ a : Nat → Nat,
    guardedBehaviour S.sort o (S.guards cs) (point o (S.value a)) ↔
      guardedBehaviour S.sort o' (S.guards cs') (point o' (S.value (p a)))) ∧
  (∀ Φ, guardedBehaviour S.sort o (S.guards cs) Φ →
    ∃ a : Nat → Nat, EquivC (Location.single o S.sort) Φ (point o (S.value a)) ∧
      guardedBehaviour S.sort o' (S.guards cs') (point o' (S.value (p a)))) ∧
  (∀ Ψ, guardedBehaviour S.sort o' (S.guards cs') Ψ →
    ∃ a : Nat → Nat, EquivC (Location.single o' S.sort) Ψ (point o' (S.value (p a))) ∧
      guardedBehaviour S.sort o (S.guards cs) (point o (S.value a))) ∧
  ∀ a b : Nat → Nat,
    guardedBehaviour S.sort o (S.guards cs) (point o (S.value a)) →
    guardedBehaviour S.sort o (S.guards cs) (point o (S.value b)) →
      (EquivC (Location.single o S.sort) (point o (S.value a)) (point o (S.value b)) ↔
        EquivC (Location.single o' S.sort) (point o' (S.value (p a)))
          (point o' (S.value (p b))))

/-! ## The fixtures -/

namespace Fixtures

/-- **H8-14b's record shape** (calibration; ledger S0.sorts; #58 record 7341973333, H8-14b, l. 23):
`c2Shape`, three fields `e`, `a` and `z` with the two allowed values `0` and `1` each. -/
def c2Record : RecordShape := .fields c2Shape

/-- **The splitting constraint `e·a = 0`** (calibration; ledger L.encoding; H8-14b, l. 23:
"admitted triple iff e,a,z∈{0,1}, e a=0"): on the coordinates `e` and `a`, the three pairs other
than `(1, 1)`. -/
def c2Constraint : LocalConstraint := ⟨[0, 1], [[0, 0], [0, 1], [1, 0]]⟩

/-- **#513's C2 family, compiled** (calibration, proved in
`CaseTyped.ConstraintCompilerCalibration`: `Fixtures.fixtureCompiledC2_holds`; ledger G1.rel, given
S0.* and L.encoding; #58 record 7341973333, H8-14b, ll. 23–25: "Generate exactly four guards"): the
compiled family of the one constraint `e·a = 0` on `c2Shape` is `c2Cylinders`, the three reserve
cylinders and `(1, 1, x)`, *equal as lists*, in that order; so its guards are `c2Guards`, and the
satisfying values are #513's six admitted triples. -/
def fixtureCompiledC2 : Prop :=
  c2Constraint.WellScoped c2Record ∧
  c2Record.compile [c2Constraint] = c2Cylinders ∧
  c2Record.guards [c2Constraint] = c2Guards ∧
  ∀ v, c2Record.Satisfies [c2Constraint] v ↔ v ∈ c2Admitted

/-- **One field `D`** (calibration; ledger S0.sorts; H8-14b, l. 26): the shape of a fibre. -/
def c2FibreRecord : RecordShape := .fields (.comb 2)

/-- **Two fields `D × D`** (calibration; ledger S0.sorts): the shape of `(a, z)`, after `e` is
fixed. -/
def c2PairRecord : RecordShape := .fields (.prod (.comb 2) (.comb 2))

/-- **The C2 constraint at a fixed `(e, a)`** (calibration; ledger L.encoding; H8-14b, l. 26,
"Fixing (e,a)"): `e` fixed and removed, then `a`. A constraint on the empty scope. -/
def c2FibreConstraint (e a : Nat) : LocalConstraint :=
  (c2Constraint.pull (fixSource 0 e)).pull (fixSource 0 a)

/-- **#513's fibres, as restrictions** (calibration, proved in
`CaseTyped.ConstraintCompilerCalibration`: `Fixtures.fixtureCompiledC2Fibres_holds`; ledger G1.rel,
given S0.* and L.encoding; #58 record 7341973333, H8-14b, l. 26: "Fixing (e,a) gives lift behaviour
on D with reserve test (j); if e=a=1 also a wildcard guard at D (rejects all points)"): fixing `e`
and `a` in the C2 system leaves a constraint on the empty scope over the one field `z`,
- true at `(0, 0)`, `(0, 1)` and `(1, 0)`, where the compiled family is `[(j)]`;
- false at `(1, 1)`, where it is `[(j), (x)]`, the wildcard guard being the false constraint's;

*as lists*: the two families of `fixtureC2Fibres`. And for `e, a < 2`, the fibre's admitted values
are the `z` with `(e, a, z)` admitted by the C2 family, as `constraintCompiler_fix` says. -/
def fixtureCompiledC2Fibres : Prop :=
  (∀ p ∈ [(0, 0), (0, 1), (1, 0)],
    c2FibreConstraint p.1 p.2 = ⟨[], [[]]⟩ ∧
    c2FibreRecord.compile [c2FibreConstraint p.1 p.2] = [c2FibreReserve]) ∧
  c2FibreConstraint 1 1 = ⟨[], []⟩ ∧
  c2FibreRecord.compile [c2FibreConstraint 1 1] = [c2FibreReserve, c2FibreWildcard] ∧
  ∀ e a z : Nat, e < 2 → a < 2 →
    (GuardAdmitted c2Field (c2FibreRecord.guards [c2FibreConstraint e a])
        (c2FibreRecord.value fun _ => z) ↔
      z < 2 ∧ GuardAdmitted c2Ambient c2Guards (c2Record.value fun i => [e, a, z].getD i 0))

/-- **`x = x`, written on two slots of one coordinate** (calibration; ledger L.encoding; H8-15a,
l. 13, "A forbidden equality involving repeated occurrences of one field"): the equality relation
on a scope that reads the coordinate `0` twice. -/
def selfEquality : LocalConstraint := ⟨[0, 0], [[0, 0], [1, 1]]⟩

/-- **The compiler without its aliasing step** (calibration; ledger S0.pres; H8-15a, l. 13): the
reserve cylinders, then the cylinders of each constraint as written. On a scope that repeats a
coordinate it enumerates assignments that give one coordinate two values. -/
def unaliasedFamily (S : RecordShape) (cs : List LocalConstraint) : List Cylinder :=
  S.reserveCylinders ++ cs.flatMap fun c => S.constraintCylinders c

/-- **Enumerating before aliasing gives a wrong family** (calibration, proved in
`CaseTyped.ConstraintCompilerCalibration`: `Fixtures.fixtureAliasing_holds`; ledger G1.rel, given
S0.* and L.encoding; #58 record 7342327667, H8-15a, l. 13: "identify aliases BEFORE enumerating
forbidden assignments"): on the one field `D`, the constraint `x = x` on two slots
- aliases to the constraint on one slot that lists `0` and `1`, and compiles to the reserve
  cylinder alone, which admits `0` and `1`, as it must: the constraint holds of every record with
  an allowed value;
- while, enumerated as written, it forbids `(0, 1)` and `(1, 0)`, whose cylinders, read at the
  first slot, are `(0)` and `(1)`: that family admits nothing. -/
def fixtureAliasing : Prop :=
  selfEquality.alias = ⟨[0], [[0], [1]]⟩ ∧
  c2FibreRecord.compile [selfEquality] = [c2FibreReserve] ∧
  (∀ v, GuardAdmitted c2Field (c2FibreRecord.guards [selfEquality]) v ↔
    v = c2Zero ∨ v = c2One) ∧
  (∀ a : Nat → Nat, a 0 < 2 → selfEquality.Holds a) ∧
  unaliasedFamily c2FibreRecord [selfEquality] =
    [c2FibreReserve, .fixed c2Field c2Zero, .fixed c2Field c2One] ∧
  ∀ v, ¬ GuardAdmitted c2Field
    ((unaliasedFamily c2FibreRecord [selfEquality]).map Cylinder.guard) v

/-- **An empty allowed relation on one field** (calibration, proved in
`CaseTyped.ConstraintCompilerCalibration`: `Fixtures.fixtureEmptyRelation_holds`; ledger G1.rel,
given S0.* and L.encoding; the review of #520, item 5, "allow empty allowed sets"): on the one field
`D`, the constraint on the coordinate `0` that lists nothing compiles to `[(j), (0), (1)]`, *as
lists*; nothing is admitted, and at every site the guarded behaviour has no member. -/
def fixtureEmptyRelation : Prop :=
  c2FibreRecord.compile [⟨[0], []⟩] =
    [c2FibreReserve, .fixed c2Field c2Zero, .fixed c2Field c2One] ∧
  (∀ v, ¬ GuardAdmitted c2Field (c2FibreRecord.guards [⟨[0], []⟩]) v) ∧
  ∀ (o : StableSite) (Φ : RawConstellation signature),
    ¬ guardedBehaviour c2Field o (c2FibreRecord.guards [⟨[0], []⟩]) Φ

/-- **A field with no allowed value beside the field `D`** (calibration; ledger S0.sorts; H8-15a,
l. 7, "Empty A_i is allowed (D_i=1, its sole value reserved)"): `1 × D`, the first field `comb 0`.
-/
def emptyFieldRecord : RecordShape := .fields (.prod (.comb 0) (.comb 2))

/-- **A field with no allowed value** (calibration, proved in
`CaseTyped.ConstraintCompilerCalibration`: `Fixtures.fixtureEmptyField_holds`; ledger G1.rel, given
S0.* and L.encoding; H8-15a, l. 7): at `1 × D`, whose first field has no allowed value, the compiled
family of no constraint is the two reserve cylinders `(⋆, x)` and `(x, j)`; the first covers every
value, so nothing is admitted, and at every site the guarded behaviour has no member, although the
sort is inhabited. -/
def fixtureEmptyField : Prop :=
  emptyFieldRecord.sizes = [0, 2] ∧
  emptyFieldRecord.compile [] =
    [.prod (.fixed .one unitTerm) (.wild c2Field), .prod (.wild .one) (.fixed c2Field c2Reserve)] ∧
  (∃ v, IsValue genSignature emptyFieldRecord.sort v) ∧
  (∀ v, ¬ GuardAdmitted emptyFieldRecord.sort (emptyFieldRecord.guards []) v) ∧
  ∀ (o : StableSite) (Φ : RawConstellation signature),
    ¬ guardedBehaviour emptyFieldRecord.sort o (emptyFieldRecord.guards []) Φ

/-- **`x = 0` on one field** (calibration; ledger L.encoding): the unary constraint that lists the
value `0`. -/
def zeroOnly : LocalConstraint := ⟨[0], [[0]]⟩

/-- **The zero-coordinate product, as the fibres of a one-field system** (calibration, proved in
`CaseTyped.ConstraintCompilerCalibration`: `Fixtures.fixtureZeroCoordinates_holds`; ledger G1.rel,
given S0.* and L.encoding; H8-15a, l. 7, "empty product is unit … Empty scope with false constraint
generates the all-wildcard guard"; the review of #513, point 5): fixing the one field of the system
`x = 0` leaves the zero-coordinate product with a constraint on the empty scope,
- true at `x = 0`: the compiled family is empty, `⋆` is the one admitted value, `[−o(⋆)]` is a
  member at every site, and every member is `≃_c` to it;
- false at `x = 1`: the compiled family is the one variable of sort `1`, nothing is admitted, and
  the guarded behaviour has no member. -/
def fixtureZeroCoordinates : Prop :=
  zeroOnly.pull (fixSource 0 0) = ⟨[], [[]]⟩ ∧
  RecordShape.unit.compile [zeroOnly.pull (fixSource 0 0)] = [] ∧
  zeroOnly.pull (fixSource 0 1) = ⟨[], []⟩ ∧
  RecordShape.unit.compile [zeroOnly.pull (fixSource 0 1)] = [Cylinder.wild .one] ∧
  (∀ v, GuardAdmitted RecordShape.unit.sort
    (RecordShape.unit.guards [zeroOnly.pull (fixSource 0 0)]) v ↔ v = unitTerm) ∧
  (∀ v, ¬ GuardAdmitted RecordShape.unit.sort
    (RecordShape.unit.guards [zeroOnly.pull (fixSource 0 1)]) v) ∧
  ∀ o : StableSite,
    guardedBehaviour RecordShape.unit.sort o
      (RecordShape.unit.guards [zeroOnly.pull (fixSource 0 0)]) (point o unitTerm) ∧
    (∀ Φ, guardedBehaviour RecordShape.unit.sort o
      (RecordShape.unit.guards [zeroOnly.pull (fixSource 0 0)]) Φ →
        EquivC (Location.single o RecordShape.unit.sort) Φ (point o unitTerm)) ∧
    ∀ Φ, ¬ guardedBehaviour RecordShape.unit.sort o
      (RecordShape.unit.guards [zeroOnly.pull (fixSource 0 1)]) Φ

/-- **#513's two fields `(1 + 1) × (1 + 1)`, as a record shape** (calibration; ledger S0.sorts):
`overlapShape`, each field with the one allowed value `inl ⋆`. -/
def overlapRecord : RecordShape := .fields overlapShape

/-- **A constraint on the empty scope, true and false** (calibration, proved in
`CaseTyped.ConstraintCompilerCalibration`: `Fixtures.fixtureEmptyScope_holds`; ledger G1.rel, given
S0.* and L.encoding; H8-15a, l. 7; the review of #520, item 5, "handle false empty-scope
constraints"): at `(1 + 1) × (1 + 1)`,
- the true constraint on the empty scope adds no cylinder: the compiled family is the two reserve
  cylinders, #513's overlapping family, and `(inl ⋆, inl ⋆)` is the one admitted value;
- the false one adds the all-wildcard cylinder `(x, y)`, after them: nothing is admitted, and at
  every site the guarded behaviour has no member. -/
def fixtureEmptyScope : Prop :=
  overlapRecord.compile [⟨[], [[]]⟩] = overlapShape.reserveCylinders ∧
  overlapRecord.compile [⟨[], []⟩] = overlapShape.reserveCylinders ++ [overlapShape.wildCylinder] ∧
  (∀ v, GuardAdmitted overlapShape.sort (overlapRecord.guards [⟨[], [[]]⟩]) v ↔
    v = overlapAdmitted) ∧
  (∀ v, ¬ GuardAdmitted overlapShape.sort (overlapRecord.guards [⟨[], []⟩]) v) ∧
  ∀ (o : StableSite) (Φ : RawConstellation signature),
    ¬ guardedBehaviour overlapShape.sort o (overlapRecord.guards [⟨[], []⟩]) Φ

/-- **The diagonal `e = a`** (calibration; ledger L.encoding; H8-15c, l. 31, "aliased
coordinates"): the map of records from `(x, z)` to `(e, a, z)` whose `e` and `a` both read `x`. -/
def c2Diagonal : Nat → FieldSource := fun j => if j < 2 then .coord 0 else .coord 1

/-- **A substitution that identifies two coordinates** (calibration, proved in
`CaseTyped.ConstraintCompilerCalibration`: `Fixtures.fixtureDiagonal_holds`; ledger G1.rel, given
S0.* and L.encoding; #58 record 7342327667, H8-15c, l. 31: "incompatible assignments to aliased
coordinates … yield empty preimage (discard guard); otherwise merge agreeing assignments"): the C2
constraint `e·a = 0` pulled back along the diagonal `e = a` is, as written, the same relation on two
slots of the coordinate `x`. Aliasing discards `(0, 1)` and `(1, 0)`, which disagree at the two
slots, and merges `(0, 0)`: the constraint `x = 0`. The compiled family is the two reserve cylinders
and `(1, y)`, the merged forbidden pair `(1, 1)`, *as lists*; and the value of `(x, z)` is admitted
iff `x = 0` and `z` is an allowed value. -/
def fixtureDiagonal : Prop :=
  c2Record.ReadsFrom c2PairRecord c2Diagonal ∧
  c2Constraint.pull c2Diagonal = ⟨[0, 0], [[0, 0], [0, 1], [1, 0]]⟩ ∧
  (c2Constraint.pull c2Diagonal).alias = ⟨[0], [[0]]⟩ ∧
  c2PairRecord.compile [c2Constraint.pull c2Diagonal] =
    [.prod (.fixed c2Field c2Reserve) (.wild c2Field),
      .prod (.wild c2Field) (.fixed c2Field c2Reserve),
      .prod (.fixed c2Field c2One) (.wild c2Field)] ∧
  ∀ x z : Nat,
    (GuardAdmitted c2PairRecord.sort (c2PairRecord.guards [c2Constraint.pull c2Diagonal])
        (c2PairRecord.value fun i => [x, z].getD i 0) ↔ x = 0 ∧ z < 2)

/-- **Without well-scoped constraints exact admission fails** (calibration, proved in
`CaseTyped.ConstraintCompilerCalibration`: `Fixtures.fixtureIllScoped_holds`; ledger G1.rel, given
S0.* and L.encoding; #58 record 7342327667, H8-15a, l. 7, "scope J⊆I"; the choice "Well-scoped
constraints" of this module): on the one field `D`, the constraint whose scope reads the coordinate
`1`, which the shape does not have, and whose relation lists nothing
- is not well-scoped;
- compiles to no cylinder, that coordinate having no allowed value to enumerate: the compiled
  family is the reserve cylinder alone, *as lists*, and it admits `0` and `1`;
- yet no value satisfies the system, the relation being empty.

So `constraintCompiler_admitted_iff` needs `LocalConstraint.WellScoped`. -/
def fixtureIllScoped : Prop :=
  ¬ (⟨[1], []⟩ : LocalConstraint).WellScoped c2FibreRecord ∧
  c2FibreRecord.compile [⟨[1], []⟩] = [c2FibreReserve] ∧
  (∀ v, GuardAdmitted c2Field (c2FibreRecord.guards [⟨[1], []⟩]) v ↔ v = c2Zero ∨ v = c2One) ∧
  ∀ v, ¬ c2FibreRecord.Satisfies [⟨[1], []⟩] v

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
