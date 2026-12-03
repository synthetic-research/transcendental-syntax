import Experiments.CaseTyped.ConstraintCompilerChecked

/-!
# R_c⁺: H8-15b's central laws as generated well-scoped systems, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the statement-first specification of the step
that the review of #535 sets next (review 6166690965, item 9): H8-15b's seven central coherence
law families with its normalisation (#58 record 7342327667, ll. 15–25), generated from supplied
finite tables as constraints of #530's compiler, well-scoped by construction and entered through
#535's checked compiler. It is specified as the compiler was: every result and every fixture is a
`def … : Prop`, stated here before any proof, and since **proved**, each by its `_holds` theorem:
the statements in `CaseTyped.CentralLawProofs`, and the fixtures in
`CaseTyped.CentralLawCalibration`. Nothing is proved in this module, and no existing module or
statement changes.

**Three things are kept apart.**
- *What is supplied*: the tables, the coefficients `Z/m`, the record's coordinates, the
  normalisation, the seven generators with their affine forms, and #530's encoding and compiler.
  Everything under "What it defines" is a supplied row of the ledger.
- *What is derived here*: that each generated constraint means its equation
  (`centralLaws_constraint_iff`), and that the generated system means the seven laws
  (`centralLaws_cocycle`, …, `centralLaws_system`), with the system well-scoped
  (`centralLaws_wellScoped`). These are about lists and congruences; no pole enters.
- *What the pole gives*: the classification of the members of the guarded behaviour, which is
  #520's, through #530 and #535 (`centralLaws_admitted`, `centralLaws_classification`). Nothing
  about `P_sh` is stated again.

**What it defines.** All in the namespace `CentralLaws`.
- *The coefficients*: the cyclic group `Z/m`, the numbers below `m` with congruence modulo `m`.
  A coordinate's values are numbers below `m`; an equation in `Z/m` is `EqMod m x y`, two
  integers with one remainder. H8-15b's `M` is any finite abelian group: only the cyclic case is
  here, and it models the group `Z/m` for `m > 0` only ("Choices made here").
- *Affine forms* (`Form`): a list of terms, each a coordinate with an integer coefficient, and a
  constant; with `Form.zero`, `Form.coord`, sum, negative and difference, the value at an
  assignment (`Form.eval`), and being zero there in `Z/m` (`Form.ZeroAt`).
- *The normal form* (`Form.normal`): the terms merged by coordinate, in increasing order of the
  coordinates, the coefficients reduced modulo `m`, the zero ones dropped. *Aliasing comes before
  the scope is read*: a coordinate that occurs twice is one slot with the sum of its coefficients
  (`Form.coeff`), and it leaves the scope when that sum is zero in `Z/m`. Two forms count as equal
  in `Z/m` when they have one normal form, and `Form.isZero` is having the normal form
  `Form.zero`.
- *The constraint of a form* (`Form.constraint`): #530's `LocalConstraint` whose scope is the
  normal form's coordinates and whose relation lists the assignments of numbers below `m` to the
  scope at which the form is zero in `Z/m`. A form with no coordinate left has the empty scope,
  true or unsatisfiable according to its constant.
- *The tables* (`Tables`; H8-15b, l. 17): one structure of finite lists with what the seven laws
  read, at H8-15b's own generality: several objects of `Γ`, 2-cells between different 1-cells, and
  the fibres `A_x` in one list of points and one of arrows, each point over an object. The
  operations are total tables, read by `entry` and `entry2`, with the typing tests
  `Tables.composable`, `Tables.composable1`, `Tables.composable2`, `Tables.pointOver` and
  `Tables.arrowOver`, and the identity tests `Tables.isIdent`, `Tables.isIdent1` and
  `Tables.isIdent2`.
- *The record* (H8-15b, l. 17): its unknowns `c(k, h)`, `b_u(h)`, `t_(w,u)(a)` and `z_θ(a)`
  (`Unknown`); its coordinates (`Tables.coordinates`), the well-typed unknowns that the
  normalisation does not make zero, in one fixed order; its shape (`Tables.shape`), one field with
  `m` allowed values for each coordinate (`uniformShape`); and its four accessors, as integers
  (`Tables.c`, `Tables.b`, `Tables.z`, `Tables.t`) and as affine forms (`Tables.cForm`, …). An
  unknown that is no coordinate reads as the literal zero.
- *The seven generators* (H8-15b, ll. 18–24), in the note's order and with the reproduction's
  names: cocycle, functor, naturality, vertical, compositor naturality, associativity and
  horizontal. Each has its well-typed indices, a list (`Tables.cocycleIndices`, …); its affine
  form at an index, the law's left side less its right side (`Tables.cocycleForm`, …); its family
  (`Tables.cocycleForms`, …); and its law of a record, written with the accessors as the note
  writes it (`Tables.CocycleLaw`, …).
- *The generated system*: `Tables.forms`, the seven families in order; `Tables.constraints`, their
  constraints; `Tables.Laws`, the seven laws; with `Tables.shape` it is the input of #535's
  checked compiler.
- *Counts*, read on the generated lists: `Tables.instanceCounts`, `Tables.nonzeroCounts`,
  `Tables.largestScope` and `Tables.distinctForms`.

**What it states.** Each is a `Prop`; none is proved here. All thirteen are proved, each by its
`_holds` theorem, in `CaseTyped.CentralLawProofs`.
- (T1) `centralLaws_wellScoped`: the generated system is a `WellScopedSystem`, with no row of the
  wrong length and no entry out of range, and #535's checked compiler succeeds on it.
- (T2) `centralLaws_constraint_iff`: an affine constraint has in its scope the coordinates with a
  nonzero coefficient, is its own aliased form, and holds of an assignment iff the assignment is
  in range on the scope and the form is zero at it, in `Z/m`.
- `centralLaws_normalisation`: the coordinates are the unknowns that the normalisation does not
  make zero, each once, and the accessors satisfy H8-15b's six normalisation equations.
- (T3) `centralLaws_cocycle`, `centralLaws_functor`, `centralLaws_naturality`,
  `centralLaws_vertical`, `centralLaws_compositor`, `centralLaws_associativity` and
  `centralLaws_horizontal`: each family's constraints hold of a record iff its law holds at every
  well-typed index; and `centralLaws_system`: a record satisfies the generated system iff all
  seven laws hold.
- (T4) `centralLaws_admitted` and `centralLaws_classification`: a closed value is admitted by the
  compiled family iff it is the value of a record of which the seven laws hold, and the members
  of the guarded behaviour up to `≃_c` are those records' closed points. Instances of #535's two
  checked theorems.

**The fixtures,** H8-15d's two (ll. 35 and 37), as tables, each fixture a `Prop`, proved in
`CaseTyped.CentralLawCalibration`: `CentralLaws.fixtureTables`, the tables are the described ones;
(T5) `CentralLaws.fixtureOneCounts` and `CentralLaws.fixtureTwoCounts`, the coordinates, the
instances by family, the largest scope and the other counts; `CentralLaws.fixtureOneSolved` and
`CentralLaws.fixtureTwoSolved`, the solved form of the seven laws; `CentralLaws.fixtureOneAdmitted`
and `CentralLaws.fixtureTwoAdmitted`, the number of admitted values and of classes of members;
and (T6) `CentralLaws.fixtureTwoIncidence`, the 67 instances against the 45 by explicit counting.

**The numbers, and their standing.** [computed] is the blind reproduction's `reproduce.out`;
[hand] is a hand analysis; a number is [Lean] once its fixture's `_holds` theorem is proved, and
every number below now is. H8-15d's own numbers are evidence of nothing: its author withdrew them
(7343109274).
- Fixture 1, with every `z` that is no identity a coordinate: 14 coordinates; 16, 16, 24, 36, 16,
  16 and 72 instances, in all 196; largest scope 4; 62 distinct forms that are not zero; 81
  admitted records. All [Lean], and as [computed].
- Fixture 2: 6 coordinates; 27, 9, 9, 9, 3, 1 and 9 instances, in all 67; largest scope 3; 14
  distinct forms that are not zero; 9 admitted records of 729. All [Lean], and as [computed].
- The instances whose form is not zero, by family: 8, 0, 2, 4, 0, 0, 4 at fixture 2 and 2, 2, 8,
  16, 2, 2, 48 at fixture 1; the sizes of the compiled families, 830 and 258, not deduplicated;
  and the two solved forms. These were found by evaluating this module's definitions before they
  were stated, some of fixture 2's by hand in the brief too, and are [Lean].
- The 67 against the 45, at fixture 2: the brief's hand analysis, [Lean] in every clause.

**Source contract.** The #58 records, by comment id, with the lines of the comment body.
- H8-15 (7342327667), §b, ll. 15–25. The setting, l. 17: "Fix finite strict 2-groupoid Γ, strict
  A=Eρ:Γ→FinGpd, finite abelian M; all incidence/composition/transport tables supplied. Unknown
  record c_x(k,h), b_u(h), z_θ(a), t_(w,u)(a) with normalized unit coordinates (can fix to 0).
  θ:u⇒u', α=Aθ; η:w⇒w', β=Aη. … Each law only reads finitely many slots … Enumerate all well-typed
  indices of each law, not all record assignments. Normalization constraints c(id,h)=c(k,id)=0,
  b_id=0,b_u(id)=0,z_id=0,t(id,u)=t(w,id)=0." The seven laws, ll. 18–24, each quoted at its
  generator. They are hand statements, and are taken as written.
- H8-15, §a: l. 7, the constraints and the compiler; l. 13, "identify aliases BEFORE enumerating
  forbidden assignments". §c, l. 31: "Identity-normal fields may be literal zeros". §d, ll. 35 and
  37: the two fixtures' descriptions, which are used; its numbers, which are not.
- The correction (7343109274): "none of the following is evidence", of all of §d; "What stands:
  H8-15a–c as hand arguments only".
- The blind reproduction (7343331874; `evidence/h8-15` on `research/h8-evidence`): `reproduce.py`,
  its classes `Groupoid` (ll. 53–62) and `Setup` (ll. 76–192), with `Setup.coordinates`
  (ll. 119–135) and `Setup.local_laws` (ll. 138–192), and its fixtures (ll. 324–342);
  `reproduce.out`, ll. 11–16 and 25–30; its README, ll. 47 and 51, "Counting all seven gives 67".
  It is the reference for the conventions that the note leaves open, within what it covers: a `Γ`
  with one object whose 2-cells are automorphisms of 1-cells, both compositions of 2-cells by
  addition. Its counts are [computed]; it is not run here.
- The review of #535 (review 6166690965), item 9: "Proceed with H8-15b's actual seven central
  coherence law families and normalization, not further compiler plumbing. Generate well-scoped
  systems by construction, prove each local relation iff its equation, alias before complement
  enumeration, and independently verify the 67/45 discrepancy with explicit
  incidence/normalization counting. … Keep finite field carriers, laws and encoding supplied;
  interaction supplies admission/classification under the stipulated guard regime. No claim of
  dependent formation, higher identity or original C3/B1.5 closure."
- The review of #530 (review 6164795280), item 10: "make validated local system generation for
  H8-15b's seven coherence law families plus normalization, with explicit field identity, finite
  group/2-groupoid incidence and relation semantics. … prove satisfaction iff the supplied central
  coherence equations, not an equivalence modulo icons or all weak dependent names."
- `CaseTyped.ConstraintCompiler` (#530) and `CaseTyped.ConstraintCompilerChecked` (#535):
  `LocalConstraint`, `tuplesBelow`, `RecordShape`, `WellScopedSystem`, `RecordShape.validate`,
  `RecordShape.compileChecked` and the statements `constraintCompiler_checked_admitted` and
  `constraintCompiler_checked_classification`.

**What is not claimed.**
- Any proof in this module.
- That the tables are a strict 2-groupoid, or the action a strict functor. No axiom is asked of
  `Tables`, and every statement is about any tables: that they present what H8-15b fixes is
  supplied by whoever writes them, and is used by no theorem. At tables that are not what they
  should be a law may read an unknown that is no coordinate; it then reads zero.
- That the seven laws are the right ones. They are H8-15b's hand statements, transcribed; nothing
  here compares them with pseudofunctors, with the reproduction's total system, or with H8-13, and
  nothing concerns icons, weak names, dependent or higher types, identity types or univalence.
- Anything of H8-15c: no selector, no variable endpoint, and no restriction along a map of bases.
  They are `CaseTyped.Selectors`' and `CaseTyped.CentralRestriction`'s, which import this module.
- A derived unknown. The reproduction's form of fixture 1 with ten coordinates, where `z` at one
  2-cell is derived by the vertical law, is not expressed, so its 228 distinct cylinders have no
  counterpart here: the form with fourteen coordinates has no reference count of cylinders.
- Minimality of the compiled family, deduplication, or a bound polynomial in an equation's arity.
  A relation is listed by enumerating the assignments of its scope. Nor is a normal form a least
  defining equation: a form times a unit of `Z/m` has another normal form and the same relation.
- An arbitrary finite abelian `M`, which H8-15b allows: the coefficients are cyclic. A product of
  cyclic groups would compile each component with its own modulus; that is not done here. And
  `Z/m` is treated as no field: `m` need not be prime, and no rank or nullity argument is used.
- A model of `Z/0`: at `m = 0` the theorems hold as stated, with equality of integers and no
  allowed value at any coordinate, which is no finite model of the group `Z`.
- A validation of the tables. The record's scopes are checked; the tables' entries are not, and
  an absent or ill-typed read is the literal zero, as a normalised unknown is. The validated
  table interface that keeps the two apart is `CaseTyped.CentralTables`', a later module; this
  one's theorems are about any tables.
- Internal type formation. The carriers, the laws and the encoding are supplied data; what
  interaction supplies is admission and the classification, in the stipulated guard regime.

**Choices made here,** where the sources leave something open.
- *The generality is H8-15b's*: the tables are stated for several objects and for 2-cells between
  different 1-cells, flat and decidable. The reproduction covers one object and 2-automorphisms
  only, so at any other tables the conventions are this module's reading of the note: the typing
  tests, the fibre that an index lies over, and the roles of `u`, `u′`, `w` and `w′` in the
  naturality and horizontal laws. The calibration has one regression at two objects
  (`CentralLaws.fixtureTwoObjects`), and none with a 2-cell between different 1-cells. That one
  is `CaseTyped.CentralTables`' (`CentralTables.indiscrete`), where the generated forms of those
  two laws agree with H8-15b's equations at every row that it lists.
- *Total tables with typing tests*, not `Option`: a composite is read at any pair, an entry
  beyond a table is `0`, and each law lists its instances at its well-typed indices only. An arrow
  is over the source of a 1-cell when its source point is.
- *An identity* is a loop that is the identity of its source, as the reproduction's `is_id`.
- *The order of the coordinates* is the reproduction's: the `c`, the `b`, the `t`, then the `z`,
  each in the order of its indices. The note lists `z` before `t`.
- *The normalised unknowns are literal zeros, not coordinates* (H8-15c, l. 31), as the
  reproduction has them; so is any unknown that is no coordinate.
- *Coefficients are integers and equations are congruences*: a form is evaluated in the integers
  and compared modulo `m`, so that the note's differences are written as they are. `m ≥ 1` is not
  asked: at `m = 0` the congruence is equality of integers and no coordinate has an allowed
  value. The theorems hold there as stated, but the reading as records over the group `Z/m` is
  for `m > 0`.
- *The scope is in increasing order of the coordinates*, each once, and the relation is listed in
  `tuplesBelow`'s lexicographic order, each row once.
- *The order of the instances* is that of the reproduction's loops, and the families follow the
  note's order. An instance whose form is the zero form is kept: it is a constraint on the empty
  scope that lists the empty tuple, and compiles to no cylinder.
- *Each law is stated twice*: as a list of forms at listed indices, the generator, and as an
  equation at every index that passes the typing tests, the law. That the two agree is what (T3)
  says.

**A remark on the other choice.** If the normalised unknowns were coordinates held at zero by unary
constraints, the record would have more fields (at fixture 2, sixteen: nine `c`, three `b`, one
`t` and three `z`, in place of six), one unary constraint for each normalised field, and larger
scopes, since a law would read the normalised slots that it mentions. The admitted records would
correspond to these ones, with zeros inserted: fixing a field to a constant is a pullback along a
map of records, whose admitted values #530's `constraintCompiler_fix` gives. The counts of
coordinates, of scopes and of cylinders would all differ. Nothing is proved about that form here.

**Choice.** No declaration of this module uses `Classical.choice`: the definitions are
computations on lists and integers, and the statements are `Prop`s whose terms use at most
`propext` and `Quot.sound`.

**Ledger** (plan §4). Scope: base. Supplied here: the coefficients, the affine forms with their
operations, normal form and constraint, the tables with their readers and tests, the unknowns, the
coordinates, the accessors, the seven generators, their laws, the generated system and its counts
(L.encoding); and the record's shape (S0.sorts). Generated here, each stated here and proved in
`CaseTyped.CentralLawProofs` (lean proved), none a target row, since in the base scope target
rows stand only in `CaseTyped.Targets`: the thirteen statements (G1.rel, given S0.* and
L.encoding). Calibration: the two fixtures' tables and their solved forms (L.encoding; lean target,
as #530's fixture data), and the eight fixtures (G1.rel, given S0.* and L.encoding; lean proved),
proved in `CaseTyped.CentralLawCalibration`.

**Imports.** `CaseTyped.ConstraintCompilerChecked`, for `WellScopedSystem`,
`RecordShape.validate` and `RecordShape.compileChecked`; through it `CaseTyped.ConstraintCompiler`,
for `LocalConstraint`, `tuplesBelow`, `RecordShape` and its operations, and
`CaseTyped.NegativeGuards`, for `CombProduct`, `Cylinder`, `GuardAdmitted` and `guardedBehaviour`.
Nothing of the restricted category: `CaseTyped.ConstraintCompilerCategory` and
`CaseTyped.ArrowCategory` are not imported. No proof module and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralLaws

/-! ## The coefficients: `Z/m` -/

/-- **Equality in `Z/m`** (supplied; ledger L.encoding; #58 record 7342327667, H8-15b, l. 17,
"finite abelian M"): two integers with one remainder modulo `m`. The coefficients are the cyclic
`Z/m`, of the note's finite abelian groups the cyclic ones only; a coordinate's values are the
numbers below `m`, and an equation in `Z/m` is such a congruence. -/
def EqMod (m : Nat) (x y : Int) : Prop := x % (m : Int) = y % (m : Int)

/-! ## Affine forms, and the constraint of a form -/

/-- **An affine form over the coordinates, as written** (supplied; ledger L.encoding): a list of
terms, each a coordinate with an integer coefficient, and a constant. A coordinate may occur at
several terms; the form's coefficient at it is then the sum of theirs, taken by `Form.normal`. -/
structure Form where
  /-- The terms: a coordinate and its coefficient. -/
  terms : List (Nat × Int)
  /-- The constant. -/
  const : Int
  deriving DecidableEq, Repr

namespace Form

/-- **The zero form** (supplied; ledger L.encoding): no term, and the constant `0`. It is what a
normalised unknown reads as (H8-15c, l. 31: "Identity-normal fields may be literal zeros"). -/
def zero : Form := ⟨[], 0⟩

/-- **The form of one coordinate** (supplied; ledger L.encoding): the coordinate `i`, with the
coefficient `1`. -/
def coord (i : Nat) : Form := ⟨[(i, 1)], 0⟩

/-- **The sum of two forms** (supplied; ledger L.encoding): their terms, one list after the other,
and the sum of their constants. Nothing is merged here. -/
def add (f g : Form) : Form := ⟨f.terms ++ g.terms, f.const + g.const⟩

/-- **The negative of a form** (supplied; ledger L.encoding): every coefficient and the constant
negated. -/
def neg (f : Form) : Form := ⟨f.terms.map fun p => (p.1, -p.2), -f.const⟩

/-- **The difference of two forms** (supplied; ledger L.encoding): the first plus the negative of
the second. A law `l = r` is generated as the form `l − r`. -/
def sub (f g : Form) : Form := f.add g.neg

instance : Add Form := ⟨add⟩

instance : Neg Form := ⟨neg⟩

instance : Sub Form := ⟨sub⟩

/-- **The value of a list of terms at an assignment** (supplied; ledger L.encoding): the sum of the
coefficients times the coordinates' values, an integer. -/
def evalTerms (a : Nat → Nat) : List (Nat × Int) → Int
  | [] => 0
  | p :: ts => p.2 * (a p.1 : Int) + evalTerms a ts

/-- **The value of a form at an assignment** (supplied; ledger L.encoding): its constant plus the
value of its terms, an integer. The form is zero at the assignment, in `Z/m`, when this value is
`0` modulo `m` (`Form.ZeroAt`). -/
def eval (f : Form) (a : Nat → Nat) : Int := f.const + evalTerms a f.terms

/-- **The coefficient of a coordinate in a form** (supplied; ledger L.encoding): the sum of the
coefficients of its occurrences, an integer, and `0` when it does not occur. It is the value of
the form's terms at the assignment that is `1` at the coordinate and `0` elsewhere. -/
def coeff (f : Form) (i : Nat) : Int := evalTerms (fun j => if j = i then 1 else 0) f.terms

/-- **A form is zero at an assignment, in `Z/m`** (supplied; ledger L.encoding): its value there is
a multiple of `m`. This is the equation that the form's constraint means
(`centralLaws_constraint_iff`). -/
def ZeroAt (m : Nat) (f : Form) (a : Nat → Nat) : Prop := EqMod m (f.eval a) 0

/-- **A term added to a list of terms sorted by coordinate** (supplied; ledger L.encoding; #58
record 7342327667, H8-15a, l. 13, "identify aliases BEFORE enumerating forbidden assignments"): the
coefficient is added to the term of the same coordinate, if there is one; otherwise the term is
inserted at its place in the increasing order of the coordinates. -/
def insertTerm (i : Nat) (k : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => [(i, k)]
  | p :: ts =>
      if i < p.1 then (i, k) :: p :: ts
      else if i = p.1 then (i, p.2 + k) :: ts
      else p :: insertTerm i k ts

/-- **The terms of a form, merged** (supplied; ledger L.encoding; H8-15a, l. 13): one term for each
coordinate that occurs, with the sum of its coefficients, in the increasing order of the
coordinates. A coordinate that occurs twice is one slot. -/
def mergeTerms : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | p :: ts => insertTerm p.1 p.2 (mergeTerms ts)

/-- **The terms of a form, reduced modulo `m`** (supplied; ledger L.encoding): each coefficient is
replaced by its remainder modulo `m`, and the terms whose coefficient is then `0` are dropped. A
coordinate whose coefficients sum to `0` in `Z/m` leaves the form. -/
def reduceTerms (m : Nat) (ts : List (Nat × Int)) : List (Nat × Int) :=
  (ts.map fun p => (p.1, p.2 % (m : Int))).filter fun p => decide (p.2 ≠ 0)

/-- **The normal form of a form in `Z/m`** (supplied; ledger L.encoding; H8-15a, l. 13; the review
of #535, item 9, "alias before complement enumeration"): its terms merged, then reduced modulo `m`,
and its constant reduced modulo `m`. So it has one term for each coordinate whose coefficient in
`Z/m` is not zero, in the increasing order of the coordinates, with that coefficient between `1`
and `m - 1` when `m > 0`; at `m = 0` nothing is reduced, and the coefficients are the merged
integers. *Two forms count as equal in `Z/m` when they have the same normal form*, and a form
is the zero form in `Z/m` when its normal form is `Form.zero`. The scope and the relation of a
form's constraint are read on the normal form: aliasing comes before the scope is read. -/
def normal (m : Nat) (f : Form) : Form := ⟨reduceTerms m (mergeTerms f.terms), f.const % (m : Int)⟩

/-- **A form is the zero form in `Z/m`** (supplied; ledger L.encoding): its normal form has no term
and the constant `0`. Its constraint then holds of every record. -/
def isZero (m : Nat) (f : Form) : Bool := decide (f.normal m = zero)

/-- **The value of a list of terms on a tuple** (supplied; ledger L.encoding): the sum of the
coefficients times the tuple's entries, slot by slot. -/
def rowValue : List (Nat × Int) → List Nat → Int
  | p :: ts, x :: u => p.2 * (x : Int) + rowValue ts u
  | _, _ => 0

/-- **The constraint of an affine form, over `Z/m`** (supplied; ledger L.encoding; #58 record
7342327667, H8-15a, l. 7: "A finite constraint is scope J⊆I (distinct coordinate identities) and
allowed relation R_J⊆∏_{i∈J} A_i"; l. 13, aliasing first): read on the form's normal form,
- its scope is the coordinates with a nonzero coefficient in `Z/m`, each once, in increasing
  order;
- its allowed relation lists the assignments of numbers below `m` to the scope at which the form
  is zero in `Z/m`, in the lexicographic order of `tuplesBelow`.

A form with no coordinate left has the empty scope: its relation lists the empty tuple when its
constant is zero in `Z/m`, and nothing otherwise, the unsatisfiable constraint. That the
constraint holds of a record iff the form is zero at it is `centralLaws_constraint_iff`. -/
def constraint (m : Nat) (f : Form) : LocalConstraint where
  scope := (f.normal m).terms.map fun p => p.1
  allowed := (tuplesBelow ((f.normal m).terms.map fun _ => m)).filter fun u =>
    decide (((f.normal m).const + rowValue (f.normal m).terms u) % (m : Int) = 0)

end Form

/-! ## The record's shape: fields with `m` allowed values -/

/-- **A product of `n + 1` right combs with `m` allowed values each** (supplied; ledger S0.sorts;
H8-15a, l. 7, "Fix product bracketing T"): bracketed to the right, as #513's `c2Shape`. -/
def uniformProduct (m : Nat) : Nat → CombProduct
  | 0 => .comb m
  | n + 1 => .prod (.comb m) (uniformProduct m n)

/-- **The shape of a record of `n` coordinates in `Z/m`** (supplied; ledger S0.sorts; H8-15a,
l. 7): `n` fields with `m` allowed values each, the numbers below `m`; the zero-coordinate product
when `n = 0`. -/
def uniformShape (m : Nat) : Nat → RecordShape
  | 0 => .unit
  | n + 1 => .fields (uniformProduct m n)

/-! ## The tables (H8-15b, l. 17) -/

/-- **An entry of a table** (supplied; ledger L.encoding): the `i`-th, and `0` beyond the table. -/
def entry (l : List Nat) (i : Nat) : Nat := l.getD i 0

/-- **An entry of a table with two indices** (supplied; ledger L.encoding): the `j`-th of the
`i`-th row, and `0` beyond the table. -/
def entry2 (l : List (List Nat)) (i j : Nat) : Nat := (l.getD i []).getD j 0

/-- **The supplied tables** (supplied; ledger L.encoding; #58 record 7342327667, H8-15b, l. 17:
"Fix finite strict 2-groupoid Γ, strict A=Eρ:Γ→FinGpd, finite abelian M; all
incidence/composition/transport tables supplied"): the finite index sets and the tables that the
seven laws read, and nothing else.
- `M` is the cyclic `Z/m`, `m` the `modulus`. The note's `M` is any finite abelian group.
- `Γ`: its 1-cells are the numbers below `cells1` and its 2-cells those below `cells2`; its
  objects are numbers, compared and never listed. A 1-cell has a source and a target object, an
  object an identity 1-cell, and `w` after `u` a composite. A 2-cell `θ : u ⇒ u′` has a source and
  a target 1-cell, a 1-cell an identity 2-cell, and two 2-cells a vertical composite, `η` after
  `θ`, and a horizontal one, `η * θ`.
- The fibres `A_x`, all in one: their objects, the *points*, are the numbers below `points`, each
  over an object of `Γ`; their arrows are the numbers below `arrows`, with source, target,
  identities and composites, `k` after `h`.
- The action: a 1-cell `u` sends a point `a` to `A_u a` and an arrow `h` to `A_u h`, and a 2-cell
  `θ` has a component `(Aθ)_a` at each point, an arrow.

Each table is a list, read by `entry` or `entry2`, so an entry beyond a table is `0`, and the
operations are total: a composite is read whether or not the two cells are composable, and each
law lists its instances at its well-typed indices only (`Tables.composable` and the tests beside
it). *No axiom of a 2-groupoid or of a functor is asked of the tables*: that they present a strict
2-groupoid and a strict action is supplied by whoever writes them, and is used by no theorem.
Inverses are not among them: no law reads one. -/
structure Tables where
  /-- The modulus `m` of the coefficients `Z/m`. -/
  modulus : Nat
  /-- The number of 1-cells of `Γ`. -/
  cells1 : Nat
  /-- The number of 2-cells of `Γ`. -/
  cells2 : Nat
  /-- The number of points: the objects of all the fibres. -/
  points : Nat
  /-- The number of arrows of all the fibres. -/
  arrows : Nat
  /-- The source object of each 1-cell. -/
  sources1 : List Nat
  /-- The target object of each 1-cell. -/
  targets1 : List Nat
  /-- The identity 1-cell of each object. -/
  identities1 : List Nat
  /-- The composite of two 1-cells: the row `w`, the column `u`, `w` after `u`. -/
  composites1 : List (List Nat)
  /-- The source 1-cell of each 2-cell. -/
  sources2 : List Nat
  /-- The target 1-cell of each 2-cell. -/
  targets2 : List Nat
  /-- The identity 2-cell of each 1-cell. -/
  identities2 : List Nat
  /-- The vertical composite of two 2-cells: the row `η`, the column `θ`, `η` after `θ`. -/
  verticals : List (List Nat)
  /-- The horizontal composite of two 2-cells: the row `η`, the column `θ`, `η * θ`. -/
  horizontals : List (List Nat)
  /-- The object of `Γ` that each point lies over. -/
  bases : List Nat
  /-- The source point of each arrow. -/
  sources : List Nat
  /-- The target point of each arrow. -/
  targets : List Nat
  /-- The identity arrow of each point. -/
  identities : List Nat
  /-- The composite of two arrows: the row `k`, the column `h`, `k` after `h`. -/
  composites : List (List Nat)
  /-- The image of a point under a 1-cell: the row `u`, the column `a`, `A_u a`. -/
  pointImages : List (List Nat)
  /-- The image of an arrow under a 1-cell: the row `u`, the column `h`, `A_u h`. -/
  arrowImages : List (List Nat)
  /-- The component of a 2-cell at a point: the row `θ`, the column `a`, the arrow `(Aθ)_a`. -/
  components : List (List Nat)
  deriving DecidableEq, Repr

namespace Tables

/-- **The source object of a 1-cell** (supplied; ledger L.encoding; H8-15b, l. 17). -/
def src1 (T : Tables) (u : Nat) : Nat := entry T.sources1 u

/-- **The target object of a 1-cell** (supplied; ledger L.encoding; H8-15b, l. 17). -/
def tgt1 (T : Tables) (u : Nat) : Nat := entry T.targets1 u

/-- **The identity 1-cell of an object** (supplied; ledger L.encoding; H8-15b, l. 17). -/
def ident1 (T : Tables) (x : Nat) : Nat := entry T.identities1 x

/-- **The composite of two 1-cells** (supplied; ledger L.encoding; H8-15b, l. 17): `w` after `u`,
the note's `wu`. -/
def comp1 (T : Tables) (w u : Nat) : Nat := entry2 T.composites1 w u

/-- **The source 1-cell of a 2-cell** (supplied; ledger L.encoding; H8-15b, l. 17, "θ:u⇒u'"). -/
def src2 (T : Tables) (θ : Nat) : Nat := entry T.sources2 θ

/-- **The target 1-cell of a 2-cell** (supplied; ledger L.encoding; H8-15b, l. 17, "θ:u⇒u'"). -/
def tgt2 (T : Tables) (θ : Nat) : Nat := entry T.targets2 θ

/-- **The identity 2-cell of a 1-cell** (supplied; ledger L.encoding; H8-15b, l. 17). -/
def ident2 (T : Tables) (u : Nat) : Nat := entry T.identities2 u

/-- **The vertical composite of two 2-cells** (supplied; ledger L.encoding; H8-15b, l. 21): `η`
after `θ`, the note's `η∘θ`. -/
def vcomp (T : Tables) (η θ : Nat) : Nat := entry2 T.verticals η θ

/-- **The horizontal composite of two 2-cells** (supplied; ledger L.encoding; H8-15b, l. 24): the
note's `η*θ`, from `wu` to `w′u′` for `η : w ⇒ w′` and `θ : u ⇒ u′`. -/
def hcomp (T : Tables) (η θ : Nat) : Nat := entry2 T.horizontals η θ

/-- **The object of `Γ` that a point lies over** (supplied; ledger L.encoding; H8-15b, l. 17):
the `x` whose fibre `A_x` has the point. -/
def over (T : Tables) (a : Nat) : Nat := entry T.bases a

/-- **The source point of an arrow** (supplied; ledger L.encoding; H8-15b, l. 20, "h:a→b"). -/
def src (T : Tables) (h : Nat) : Nat := entry T.sources h

/-- **The target point of an arrow** (supplied; ledger L.encoding; H8-15b, l. 20, "h:a→b"). -/
def tgt (T : Tables) (h : Nat) : Nat := entry T.targets h

/-- **The identity arrow of a point** (supplied; ledger L.encoding; H8-15b, l. 17). -/
def ident (T : Tables) (a : Nat) : Nat := entry T.identities a

/-- **The composite of two arrows** (supplied; ledger L.encoding; H8-15b, l. 18): `k` after `h`,
the note's `kh`. -/
def comp (T : Tables) (k h : Nat) : Nat := entry2 T.composites k h

/-- **The image of a point under a 1-cell** (supplied; ledger L.encoding; H8-15b, l. 23, "Au a"):
`A_u a`. -/
def actObj (T : Tables) (u a : Nat) : Nat := entry2 T.pointImages u a

/-- **The image of an arrow under a 1-cell** (supplied; ledger L.encoding; H8-15b, l. 19, "Au h"):
`A_u h`. -/
def actArr (T : Tables) (u h : Nat) : Nat := entry2 T.arrowImages u h

/-- **The component of a 2-cell at a point** (supplied; ledger L.encoding; H8-15b, l. 17,
"α=Aθ"): the arrow `α_a = (Aθ)_a`, from `A_u a` to `A_u′ a` for `θ : u ⇒ u′`. -/
def actCell (T : Tables) (θ a : Nat) : Nat := entry2 T.components θ a

/-! ### The typing tests -/

/-- **Two arrows are composable** (supplied; ledger L.encoding): `k` after `h`, the source of `k`
being the target of `h`. -/
def composable (T : Tables) (k h : Nat) : Bool := T.src k == T.tgt h

/-- **Two 1-cells are composable** (supplied; ledger L.encoding): `w` after `u`. -/
def composable1 (T : Tables) (w u : Nat) : Bool := T.src1 w == T.tgt1 u

/-- **Two 2-cells are vertically composable** (supplied; ledger L.encoding; H8-15b, l. 21, "for
vertical η:u'⇒u''"): `η` after `θ`, the source 1-cell of `η` being the target 1-cell of `θ`. -/
def composable2 (T : Tables) (η θ : Nat) : Bool := T.src2 η == T.tgt2 θ

/-- **A point is in the fibre over the source of a 1-cell** (supplied; ledger L.encoding): the
point `a` lies over the source object of `u`, so `A_u a` is read. -/
def pointOver (T : Tables) (u a : Nat) : Bool := T.over a == T.src1 u

/-- **An arrow is in the fibre over the source of a 1-cell** (supplied; ledger L.encoding): the
source point of `h` lies over the source object of `u`, so `A_u h` is read. -/
def arrowOver (T : Tables) (u h : Nat) : Bool := T.over (T.src h) == T.src1 u

/-- **An arrow is an identity** (supplied; ledger L.encoding; H8-15b, l. 17, "normalized unit
coordinates"): a loop that is the identity arrow of its source. -/
def isIdent (T : Tables) (h : Nat) : Bool := T.src h == T.tgt h && h == T.ident (T.src h)

/-- **A 1-cell is an identity** (supplied; ledger L.encoding; H8-15b, l. 17): a loop that is the
identity 1-cell of its source. -/
def isIdent1 (T : Tables) (u : Nat) : Bool := T.src1 u == T.tgt1 u && u == T.ident1 (T.src1 u)

/-- **A 2-cell is an identity** (supplied; ledger L.encoding; H8-15b, l. 17): a 2-cell from a
1-cell to itself that is the identity 2-cell of it. -/
def isIdent2 (T : Tables) (θ : Nat) : Bool := T.src2 θ == T.tgt2 θ && θ == T.ident2 (T.src2 θ)

end Tables

/-! ## The record: its unknowns, and its coordinates (H8-15b, l. 17) -/

/-- **An unknown of the record** (supplied; ledger L.encoding; #58 record 7342327667, H8-15b,
l. 17: "Unknown record c_x(k,h), b_u(h), z_θ(a), t_(w,u)(a)"): one of the four families, with its
indices. Which of them are coordinates is `Tables.coordinates`; the others read as zero. -/
inductive Unknown where
  /-- `c(k, h)`, for two arrows, `k` after `h`. -/
  | c (k h : Nat)
  /-- `b_u(h)`, for a 1-cell and an arrow. -/
  | b (u h : Nat)
  /-- `t_(w,u)(a)`, for two 1-cells, `w` after `u`, and a point. -/
  | t (w u a : Nat)
  /-- `z_θ(a)`, for a 2-cell and a point. -/
  | z (θ a : Nat)
  deriving DecidableEq, Repr

/-- **The place of an unknown in a list** (supplied; ledger L.encoding): that of its first
occurrence, from `0`, if it occurs. -/
def position (x : Unknown) : List Unknown → Option Nat
  | [] => none
  | y :: ys => if x = y then some 0 else (position x ys).map fun i => i + 1

namespace Tables

/-- **The coordinates `c(k, h)`** (supplied; ledger L.encoding; H8-15b, l. 17, "c(id,h)=c(k,id)=0"):
the composable pairs of arrows neither of which is an identity, `k` first. -/
def cUnknowns (T : Tables) : List Unknown :=
  (List.range T.arrows).flatMap fun k =>
    ((List.range T.arrows).filter fun h =>
      T.composable k h && !T.isIdent k && !T.isIdent h).map fun h => Unknown.c k h

/-- **The coordinates `b_u(h)`** (supplied; ledger L.encoding; H8-15b, l. 17,
"b_id=0,b_u(id)=0"): the 1-cells that are no identity, each with the arrows of the fibre over its
source that are no identity. -/
def bUnknowns (T : Tables) : List Unknown :=
  (List.range T.cells1).flatMap fun u =>
    ((List.range T.arrows).filter fun h =>
      !T.isIdent1 u && T.arrowOver u h && !T.isIdent h).map fun h => Unknown.b u h

/-- **The coordinates `t_(w,u)(a)`** (supplied; ledger L.encoding; H8-15b, l. 17,
"t(id,u)=t(w,id)=0"): the composable pairs of 1-cells neither of which is an identity, each with
the points of the fibre over the source of `u`. -/
def tUnknowns (T : Tables) : List Unknown :=
  (List.range T.cells1).flatMap fun w => (List.range T.cells1).flatMap fun u =>
    ((List.range T.points).filter fun a =>
      T.composable1 w u && !T.isIdent1 w && !T.isIdent1 u && T.pointOver u a).map fun a =>
        Unknown.t w u a

/-- **The coordinates `z_θ(a)`** (supplied; ledger L.encoding; H8-15b, l. 17, "z_id=0"): the
2-cells that are no identity, each with the points of the fibre over the source of its 1-cells. -/
def zUnknowns (T : Tables) : List Unknown :=
  (List.range T.cells2).flatMap fun θ =>
    ((List.range T.points).filter fun a =>
      !T.isIdent2 θ && T.pointOver (T.src2 θ) a).map fun a => Unknown.z θ a

/-- **The record's coordinates** (supplied; ledger L.encoding; #58 record 7342327667, H8-15b,
l. 17: "Unknown record c_x(k,h), b_u(h), z_θ(a), t_(w,u)(a) with normalized unit coordinates (can
fix to 0)"; H8-15c, l. 31: "Identity-normal fields may be literal zeros"): the unknowns that the
normalisation does not make zero, in one fixed order, the `c`, then the `b`, the `t` and the `z`,
which is the order of the reproduction's `Setup.coordinates`. The coordinate `i` is the `i`-th of
this list, a field with `m` allowed values. The normalised unknowns are not coordinates: they are
literal zeros (`Tables.read`, `Tables.value`). -/
def coordinates (T : Tables) : List Unknown :=
  T.cUnknowns ++ T.bUnknowns ++ T.tUnknowns ++ T.zUnknowns

/-- **The coordinate of an unknown** (supplied; ledger L.encoding): its place among the
coordinates, if it is one. -/
def slot (T : Tables) (x : Unknown) : Option Nat := position x T.coordinates

/-- **An unknown, as an affine form** (supplied; ledger L.encoding; H8-15c, l. 31:
"Identity-normal fields may be literal zeros"): the form of its coordinate, and the zero form when
it is no coordinate. So a normalised unknown is a literal zero, with no slot in any scope. -/
def read (T : Tables) (x : Unknown) : Form :=
  match T.slot x with
  | some i => Form.coord i
  | none => Form.zero

/-- **An unknown's value in a record** (supplied; ledger L.encoding): the record's value at its
coordinate, and `0` when it is no coordinate. -/
def value (T : Tables) (a : Nat → Nat) (x : Unknown) : Int :=
  match T.slot x with
  | some i => (a i : Int)
  | none => 0

/-- **The record's accessor `c(k, h)`** (supplied; ledger L.encoding; H8-15b, l. 17). -/
def c (T : Tables) (a : Nat → Nat) (k h : Nat) : Int := T.value a (.c k h)

/-- **The record's accessor `b_u(h)`** (supplied; ledger L.encoding; H8-15b, l. 17). -/
def b (T : Tables) (a : Nat → Nat) (u h : Nat) : Int := T.value a (.b u h)

/-- **The record's accessor `z_θ(a)`** (supplied; ledger L.encoding; H8-15b, l. 17). -/
def z (T : Tables) (a : Nat → Nat) (θ p : Nat) : Int := T.value a (.z θ p)

/-- **The record's accessor `t_(w,u)(a)`** (supplied; ledger L.encoding; H8-15b, l. 17). -/
def t (T : Tables) (a : Nat → Nat) (w u p : Nat) : Int := T.value a (.t w u p)

/-- **`c(k, h)` as an affine form** (supplied; ledger L.encoding). -/
def cForm (T : Tables) (k h : Nat) : Form := T.read (.c k h)

/-- **`b_u(h)` as an affine form** (supplied; ledger L.encoding). -/
def bForm (T : Tables) (u h : Nat) : Form := T.read (.b u h)

/-- **`z_θ(a)` as an affine form** (supplied; ledger L.encoding). -/
def zForm (T : Tables) (θ p : Nat) : Form := T.read (.z θ p)

/-- **`t_(w,u)(a)` as an affine form** (supplied; ledger L.encoding). -/
def tForm (T : Tables) (w u p : Nat) : Form := T.read (.t w u p)

/-- **A record of the tables** (supplied; ledger L.encoding): an assignment with a number below
`m` at every coordinate, that is, an allowed value of every field. -/
def IsRecord (T : Tables) (a : Nat → Nat) : Prop :=
  ∀ i, i < T.coordinates.length → a i < T.modulus

/-- **The shape of the record** (supplied; ledger S0.sorts; H8-15a, l. 7): one field with `m`
allowed values for each coordinate. -/
def shape (T : Tables) : RecordShape := uniformShape T.modulus T.coordinates.length

/-- **The constraints of a list of forms** (supplied; ledger L.encoding): the constraint of each,
over `Z/m`, in order. -/
def constraintsOf (T : Tables) (fs : List Form) : List LocalConstraint :=
  fs.map (Form.constraint T.modulus)

end Tables

/-! ## The seven generators (H8-15b, ll. 18–24) -/

namespace Tables

/-! ### 1. The cocycle law -/

/-- **The well-typed indices of the cocycle law** (supplied; ledger L.encoding; #58 record
7342327667, H8-15b, l. 18): the triples `(h, k, l)` of arrows with `k` after `h` and `l` after `k`
composable, in the order of the reproduction's `local_laws`. -/
def cocycleIndices (T : Tables) : List (Nat × Nat × Nat) :=
  (List.range T.arrows).flatMap fun h => (List.range T.arrows).flatMap fun k =>
    ((List.range T.arrows).filter fun l => T.composable k h && T.composable l k).map fun l =>
      (h, k, l)

/-- **The cocycle law's form at an index** (supplied; ledger L.encoding; H8-15b, l. 18:
"c(k,h)+c(l,kh)=c(l,k)+c(lk,h)"): the left side less the right side. -/
def cocycleForm (T : Tables) (h k l : Nat) : Form :=
  (T.cForm k h + T.cForm l (T.comp k h)) - (T.cForm l k + T.cForm (T.comp l k) h)

/-- **The cocycle family** (supplied; ledger L.encoding; H8-15b, l. 18): the form of each
well-typed index, in order. -/
def cocycleForms (T : Tables) : List Form :=
  T.cocycleIndices.map fun i => T.cocycleForm i.1 i.2.1 i.2.2

/-- **The cocycle law, of a record** (supplied; ledger L.encoding; #58 record 7342327667, H8-15b,
l. 18: "c(k,h)+c(l,kh)=c(l,k)+c(lk,h)"): the equation, in `Z/m`, at every composable triple of
arrows. -/
def CocycleLaw (T : Tables) (a : Nat → Nat) : Prop :=
  ∀ h k l, h < T.arrows → k < T.arrows → l < T.arrows →
    T.composable k h = true → T.composable l k = true →
      EqMod T.modulus (T.c a k h + T.c a l (T.comp k h)) (T.c a l k + T.c a (T.comp l k) h)

/-! ### 2. The functor law -/

/-- **The well-typed indices of the functor law** (supplied; ledger L.encoding; H8-15b, l. 19):
the triples `(u, h, k)` of a 1-cell and two arrows of the fibre over its source, `k` after `h`
composable. -/
def functorIndices (T : Tables) : List (Nat × Nat × Nat) :=
  (List.range T.cells1).flatMap fun u => (List.range T.arrows).flatMap fun h =>
    ((List.range T.arrows).filter fun k => T.arrowOver u h && T.composable k h).map fun k =>
      (u, h, k)

/-- **The functor law's form at an index** (supplied; ledger L.encoding; H8-15b, l. 19:
"b_u(k)+b_u(h)−b_u(kh)=c_x(k,h)−c_y(Au k,Au h)"): the left side less the right side. -/
def functorForm (T : Tables) (u h k : Nat) : Form :=
  (T.bForm u k + T.bForm u h - T.bForm u (T.comp k h)) -
    (T.cForm k h - T.cForm (T.actArr u k) (T.actArr u h))

/-- **The functor family** (supplied; ledger L.encoding; H8-15b, l. 19). -/
def functorForms (T : Tables) : List Form :=
  T.functorIndices.map fun i => T.functorForm i.1 i.2.1 i.2.2

/-- **The functor law, of a record** (supplied; ledger L.encoding; #58 record 7342327667, H8-15b,
l. 19: "b_u(k)+b_u(h)−b_u(kh)=c_x(k,h)−c_y(Au k,Au h)"): the equation, in `Z/m`, at every 1-cell
`u` and every composable pair of arrows of the fibre over its source. -/
def FunctorLaw (T : Tables) (a : Nat → Nat) : Prop :=
  ∀ u h k, u < T.cells1 → h < T.arrows → k < T.arrows →
    T.arrowOver u h = true → T.composable k h = true →
      EqMod T.modulus (T.b a u k + T.b a u h - T.b a u (T.comp k h))
        (T.c a k h - T.c a (T.actArr u k) (T.actArr u h))

/-! ### 3. The naturality law -/

/-- **The well-typed indices of the naturality law** (supplied; ledger L.encoding; H8-15b,
l. 20): the pairs `(θ, h)` of a 2-cell `θ : u ⇒ u′` and an arrow of the fibre over the source of
`u`. -/
def naturalityIndices (T : Tables) : List (Nat × Nat) :=
  (List.range T.cells2).flatMap fun θ =>
    ((List.range T.arrows).filter fun h => T.arrowOver (T.src2 θ) h).map fun h => (θ, h)

/-- **The naturality law's form at an index** (supplied; ledger L.encoding; H8-15b, l. 20:
"b_u'(h)−b_u(h)=zθ(b)−zθ(a)+c_y(α_b,Au h)−c_y(Au' h,α_a), h:a→b"): the left side less the right
side, with `u` the source and `u′` the target of `θ`, and `α` its components. When `u′ = u`, the
two `b` are one slot with the coefficient zero, and it leaves the scope. -/
def naturalityForm (T : Tables) (θ h : Nat) : Form :=
  (T.bForm (T.tgt2 θ) h - T.bForm (T.src2 θ) h) -
    (T.zForm θ (T.tgt h) - T.zForm θ (T.src h) +
        T.cForm (T.actCell θ (T.tgt h)) (T.actArr (T.src2 θ) h) -
      T.cForm (T.actArr (T.tgt2 θ) h) (T.actCell θ (T.src h)))

/-- **The naturality family** (supplied; ledger L.encoding; H8-15b, l. 20). -/
def naturalityForms (T : Tables) : List Form :=
  T.naturalityIndices.map fun i => T.naturalityForm i.1 i.2

/-- **The naturality law, of a record** (supplied; ledger L.encoding; #58 record 7342327667,
H8-15b, l. 20: "b_u'(h)−b_u(h)=zθ(b)−zθ(a)+c_y(α_b,Au h)−c_y(Au' h,α_a), h:a→b"): the equation, in
`Z/m`, at every 2-cell `θ : u ⇒ u′` and every arrow `h : a → b` of the fibre over the source of
`u`. -/
def NaturalityLaw (T : Tables) (a : Nat → Nat) : Prop :=
  ∀ θ h, θ < T.cells2 → h < T.arrows → T.arrowOver (T.src2 θ) h = true →
    EqMod T.modulus (T.b a (T.tgt2 θ) h - T.b a (T.src2 θ) h)
      (T.z a θ (T.tgt h) - T.z a θ (T.src h) +
          T.c a (T.actCell θ (T.tgt h)) (T.actArr (T.src2 θ) h) -
        T.c a (T.actArr (T.tgt2 θ) h) (T.actCell θ (T.src h)))

/-! ### 4. The vertical law -/

/-- **The well-typed indices of the vertical law** (supplied; ledger L.encoding; H8-15b, l. 21):
the triples `(θ, η, a)` of two 2-cells, `η` after `θ` vertically composable, and a point of the
fibre over the source of their 1-cells. -/
def verticalIndices (T : Tables) : List (Nat × Nat × Nat) :=
  (List.range T.cells2).flatMap fun θ => (List.range T.cells2).flatMap fun η =>
    ((List.range T.points).filter fun p =>
      T.composable2 η θ && T.pointOver (T.src2 θ) p).map fun p => (θ, η, p)

/-- **The vertical law's form at an index** (supplied; ledger L.encoding; H8-15b, l. 21:
"z_(η∘θ)(a)=zθ(a)+zη(a)+c_y((Aη)_a,α_a) for vertical η:u'⇒u''"): the left side less the right
side. -/
def verticalForm (T : Tables) (θ η p : Nat) : Form :=
  T.zForm (T.vcomp η θ) p -
    (T.zForm θ p + T.zForm η p + T.cForm (T.actCell η p) (T.actCell θ p))

/-- **The vertical family** (supplied; ledger L.encoding; H8-15b, l. 21). -/
def verticalForms (T : Tables) : List Form :=
  T.verticalIndices.map fun i => T.verticalForm i.1 i.2.1 i.2.2

/-- **The vertical law, of a record** (supplied; ledger L.encoding; #58 record 7342327667, H8-15b,
l. 21: "z_(η∘θ)(a)=zθ(a)+zη(a)+c_y((Aη)_a,α_a) for vertical η:u'⇒u''"): the equation, in `Z/m`, at
every vertically composable pair of 2-cells and every point of the fibre over the source of their
1-cells. -/
def VerticalLaw (T : Tables) (a : Nat → Nat) : Prop :=
  ∀ θ η p, θ < T.cells2 → η < T.cells2 → p < T.points →
    T.composable2 η θ = true → T.pointOver (T.src2 θ) p = true →
      EqMod T.modulus (T.z a (T.vcomp η θ) p)
        (T.z a θ p + T.z a η p + T.c a (T.actCell η p) (T.actCell θ p))

/-! ### 5. The compositor naturality law -/

/-- **The well-typed indices of the compositor naturality law** (supplied; ledger L.encoding;
H8-15b, l. 22): the triples `(w, u, h)` of two 1-cells, `w` after `u` composable, and an arrow of
the fibre over the source of `u`. -/
def compositorIndices (T : Tables) : List (Nat × Nat × Nat) :=
  (List.range T.cells1).flatMap fun w => (List.range T.cells1).flatMap fun u =>
    ((List.range T.arrows).filter fun h => T.composable1 w u && T.arrowOver u h).map fun h =>
      (w, u, h)

/-- **The compositor naturality law's form at an index** (supplied; ledger L.encoding; H8-15b,
l. 22: "b_wu(h)−b_u(h)−b_w(Au h)=t(w,u,a)−t(w,u,b)"): the left side less the right side, for
`h : a → b`. -/
def compositorForm (T : Tables) (w u h : Nat) : Form :=
  (T.bForm (T.comp1 w u) h - T.bForm u h - T.bForm w (T.actArr u h)) -
    (T.tForm w u (T.src h) - T.tForm w u (T.tgt h))

/-- **The compositor naturality family** (supplied; ledger L.encoding; H8-15b, l. 22). -/
def compositorForms (T : Tables) : List Form :=
  T.compositorIndices.map fun i => T.compositorForm i.1 i.2.1 i.2.2

/-- **The compositor naturality law, of a record** (supplied; ledger L.encoding; #58 record
7342327667, H8-15b, l. 22: "b_wu(h)−b_u(h)−b_w(Au h)=t(w,u,a)−t(w,u,b)"): the equation, in `Z/m`,
at every composable pair of 1-cells and every arrow `h : a → b` of the fibre over the source of
`u`. -/
def CompositorLaw (T : Tables) (a : Nat → Nat) : Prop :=
  ∀ w u h, w < T.cells1 → u < T.cells1 → h < T.arrows →
    T.composable1 w u = true → T.arrowOver u h = true →
      EqMod T.modulus (T.b a (T.comp1 w u) h - T.b a u h - T.b a w (T.actArr u h))
        (T.t a w u (T.src h) - T.t a w u (T.tgt h))

/-! ### 6. The associativity law -/

/-- **The well-typed indices of the associativity law** (supplied; ledger L.encoding; H8-15b,
l. 23): the quadruples `(v, w, u, a)` of three 1-cells, `v` after `w` and `w` after `u`
composable, and a point of the fibre over the source of `u`. -/
def associativityIndices (T : Tables) : List (Nat × Nat × Nat × Nat) :=
  (List.range T.cells1).flatMap fun v => (List.range T.cells1).flatMap fun w =>
    (List.range T.cells1).flatMap fun u =>
      ((List.range T.points).filter fun p =>
        T.composable1 v w && T.composable1 w u && T.pointOver u p).map fun p => (v, w, u, p)

/-- **The associativity law's form at an index** (supplied; ledger L.encoding; H8-15b, l. 23:
"t(w,u,a)+t(v,wu,a)=t(v,w,Au a)+t(vw,u,a)"): the left side less the right side. -/
def associativityForm (T : Tables) (v w u p : Nat) : Form :=
  (T.tForm w u p + T.tForm v (T.comp1 w u) p) -
    (T.tForm v w (T.actObj u p) + T.tForm (T.comp1 v w) u p)

/-- **The associativity family** (supplied; ledger L.encoding; H8-15b, l. 23). -/
def associativityForms (T : Tables) : List Form :=
  T.associativityIndices.map fun i => T.associativityForm i.1 i.2.1 i.2.2.1 i.2.2.2

/-- **The associativity law, of a record** (supplied; ledger L.encoding; #58 record 7342327667,
H8-15b, l. 23: "t(w,u,a)+t(v,wu,a)=t(v,w,Au a)+t(vw,u,a)"): the equation, in `Z/m`, at every
composable triple of 1-cells and every point of the fibre over the source of `u`. -/
def AssociativityLaw (T : Tables) (a : Nat → Nat) : Prop :=
  ∀ v w u p, v < T.cells1 → w < T.cells1 → u < T.cells1 → p < T.points →
    T.composable1 v w = true → T.composable1 w u = true → T.pointOver u p = true →
      EqMod T.modulus (T.t a w u p + T.t a v (T.comp1 w u) p)
        (T.t a v w (T.actObj u p) + T.t a (T.comp1 v w) u p)

/-! ### 7. The horizontal law -/

/-- **The well-typed indices of the horizontal law** (supplied; ledger L.encoding; H8-15b, l. 24):
the triples `(η, θ, a)` of two 2-cells `η : w ⇒ w′` and `θ : u ⇒ u′` with `w` after `u`
composable, and a point of the fibre over the source of `u`. -/
def horizontalIndices (T : Tables) : List (Nat × Nat × Nat) :=
  (List.range T.cells2).flatMap fun η => (List.range T.cells2).flatMap fun θ =>
    ((List.range T.points).filter fun p =>
      T.composable1 (T.src2 η) (T.src2 θ) && T.pointOver (T.src2 θ) p).map fun p => (η, θ, p)

/-- **The horizontal law's form at an index** (supplied; ledger L.encoding; H8-15b, l. 24: "let
H=zη(Au' a)+zθ(a)+b_w(α_a)+c_z(β_(Au' a),Aw α_a). Then H−t(w',u',a)=z_(η*θ)(a)−t(w,u,a)"): the
left side less the right side, for `η : w ⇒ w′` with components `β` and `θ : u ⇒ u′` with
components `α`. -/
def horizontalForm (T : Tables) (η θ p : Nat) : Form :=
  (T.zForm η (T.actObj (T.tgt2 θ) p) + T.zForm θ p + T.bForm (T.src2 η) (T.actCell θ p) +
        T.cForm (T.actCell η (T.actObj (T.tgt2 θ) p)) (T.actArr (T.src2 η) (T.actCell θ p)) -
      T.tForm (T.tgt2 η) (T.tgt2 θ) p) -
    (T.zForm (T.hcomp η θ) p - T.tForm (T.src2 η) (T.src2 θ) p)

/-- **The horizontal family** (supplied; ledger L.encoding; H8-15b, l. 24). -/
def horizontalForms (T : Tables) : List Form :=
  T.horizontalIndices.map fun i => T.horizontalForm i.1 i.2.1 i.2.2

/-- **The horizontal law, of a record** (supplied; ledger L.encoding; #58 record 7342327667,
H8-15b, l. 24: "For horizontal η,θ let H=zη(Au' a)+zθ(a)+b_w(α_a)+c_z(β_(Au' a),Aw α_a). Then
H−t(w',u',a)=z_(η*θ)(a)−t(w,u,a)"): the equation, in `Z/m`, at every horizontally composable pair
of 2-cells `η : w ⇒ w′` and `θ : u ⇒ u′` and every point of the fibre over the source of `u`. -/
def HorizontalLaw (T : Tables) (a : Nat → Nat) : Prop :=
  ∀ η θ p, η < T.cells2 → θ < T.cells2 → p < T.points →
    T.composable1 (T.src2 η) (T.src2 θ) = true → T.pointOver (T.src2 θ) p = true →
      EqMod T.modulus
        (T.z a η (T.actObj (T.tgt2 θ) p) + T.z a θ p + T.b a (T.src2 η) (T.actCell θ p) +
            T.c a (T.actCell η (T.actObj (T.tgt2 θ) p))
              (T.actArr (T.src2 η) (T.actCell θ p)) -
          T.t a (T.tgt2 η) (T.tgt2 θ) p)
        (T.z a (T.hcomp η θ) p - T.t a (T.src2 η) (T.src2 θ) p)

/-! ### The generated system -/

/-- **The forms of the seven families** (supplied; ledger L.encoding; H8-15b, ll. 18–24): in the
note's order, the cocycle, functor, naturality, vertical, compositor naturality, associativity and
horizontal families, each at its well-typed indices. -/
def forms (T : Tables) : List Form :=
  T.cocycleForms ++ T.functorForms ++ T.naturalityForms ++ T.verticalForms ++
    T.compositorForms ++ T.associativityForms ++ T.horizontalForms

/-- **The generated constraints** (supplied; ledger L.encoding; H8-15b, l. 17: "Each law only
reads finitely many slots … Enumerate all well-typed indices of each law, not all record
assignments"): the constraint of each form of the seven families, in order. With `Tables.shape`
they are the generated system; that it is well-scoped is `centralLaws_wellScoped`. -/
def constraints (T : Tables) : List LocalConstraint := T.constraintsOf T.forms

/-- **The seven laws, of a record** (supplied; ledger L.encoding; H8-15b, ll. 18–24): all of
them. -/
def Laws (T : Tables) (a : Nat → Nat) : Prop :=
  T.CocycleLaw a ∧ T.FunctorLaw a ∧ T.NaturalityLaw a ∧ T.VerticalLaw a ∧ T.CompositorLaw a ∧
    T.AssociativityLaw a ∧ T.HorizontalLaw a

/-! ### Counts, read on the generated lists -/

/-- **The number of instances of each family** (supplied; ledger L.encoding): the number of
well-typed indices of each law, in the note's order. An instance whose form is the zero form is
counted. -/
def instanceCounts (T : Tables) : List Nat :=
  [T.cocycleForms.length, T.functorForms.length, T.naturalityForms.length,
    T.verticalForms.length, T.compositorForms.length, T.associativityForms.length,
    T.horizontalForms.length]

/-- **The number of forms of a list that are not the zero form in `Z/m`** (supplied; ledger
L.encoding). -/
def nonzeroCount (T : Tables) (fs : List Form) : Nat :=
  (fs.filter fun f => !f.isZero T.modulus).length

/-- **The number of instances of each family whose form is not the zero form** (supplied; ledger
L.encoding): in the note's order. -/
def nonzeroCounts (T : Tables) : List Nat :=
  [T.nonzeroCount T.cocycleForms, T.nonzeroCount T.functorForms,
    T.nonzeroCount T.naturalityForms, T.nonzeroCount T.verticalForms,
    T.nonzeroCount T.compositorForms, T.nonzeroCount T.associativityForms,
    T.nonzeroCount T.horizontalForms]

/-- **The largest scope** (supplied; ledger L.encoding; H8-15b, l. 17: "Each law only reads
finitely many slots (typically at most 4 …)"): the largest number of coordinates in the scope of
a generated constraint, after aliasing; `0` when there is no constraint. -/
def largestScope (T : Tables) : Nat :=
  (T.constraints.map fun c => c.scope.length).foldr max 0

/-- **The distinct forms that are not zero** (supplied; ledger L.encoding): the normal forms in
`Z/m` of the generated forms, without the zero form and without repetition. Two forms count as
equal when they have the same normal form, so a form and its negative count as two. -/
def distinctForms (T : Tables) : List Form :=
  ((T.forms.map (Form.normal T.modulus)).filter fun f => decide (f ≠ Form.zero)).eraseDups

end Tables

end CentralLaws

/-! ## The statements

Each is a `Prop`, stated here before any proof; `CaseTyped.CentralLawProofs` proves them, each by
its `_holds` theorem. They are stated of every `Tables`, with no hypothesis on them. -/

/-- **(T1) The generated system is well-scoped by construction** (generated; ledger G1.rel, given
S0.* and L.encoding; proved in `CaseTyped.CentralLawProofs`:
`centralLaws_wellScoped_holds`; the review of #535, review 6166690965, item 9: "Generate
well-scoped systems by construction"; H8-15a, l. 7, "scope J⊆I"): for every tables,
- the record's shape has one field for each coordinate, each with `m` allowed values;
- every generated constraint is well-scoped: its scope reads coordinates of the shape only;
- every generated constraint has no coordinate twice in its scope and no row twice in its
  relation, and each row is an assignment of allowed values to the scope: *no row has the wrong
  length and no entry is out of range*;
- so the shape and the constraints are a `WellScopedSystem`;
- and #535's validation accepts them, and its checked compiler succeeds on them, with
  `RecordShape.compile`'s family.

An equality of lists in the last clause; nothing here concerns the pole. -/
def centralLaws_wellScoped : Prop :=
  ∀ T : CentralLaws.Tables,
    T.shape.arity = T.coordinates.length ∧
    (∀ i, i < T.coordinates.length → T.shape.size i = T.modulus) ∧
    (∀ c ∈ T.constraints, c.WellScoped T.shape) ∧
    (∀ c ∈ T.constraints, c.scope.Nodup ∧ c.allowed.Nodup ∧
      ∀ u ∈ c.allowed, u ∈ T.shape.assignments c.scope) ∧
    (∃ A : WellScopedSystem, A.shape = T.shape ∧ A.constraints = T.constraints) ∧
    T.shape.validate T.constraints = true ∧
    T.shape.compileChecked T.constraints = .ok (T.shape.compile T.constraints)

/-- **(T2) An affine constraint means its equation** (generated; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.CentralLawProofs`:
`centralLaws_constraint_iff_holds`; the review of #535, item 9: "prove each local relation iff its
equation, alias before complement enumeration"; H8-15a, l. 13): for every modulus `m` and every
affine form, the form's constraint over `Z/m`
- has in its scope exactly the coordinates whose coefficient in the form, the sum over the
  coordinate's occurrences, is not zero in `Z/m`, each once: a coordinate that occurs twice is one
  slot, and it leaves the scope when its coefficients sum to zero;
- lists each row once, and each row is an assignment of numbers below `m` to the scope;
- is its own aliased form, *an equality of constraints*: the compiler's aliasing step finds
  nothing to merge, the aliasing having come before the scope was read;
- and *holds of an assignment iff the assignment has a number below `m` at every coordinate of
  the scope and the form is zero at it, in `Z/m`*.

So on an assignment whose coordinates are in range, the constraint holds iff the form is zero
there; and a form with no coordinate left gives a constraint on the empty scope, which holds iff
the form's constant is zero in `Z/m`. Satisfaction of a constraint on one side, an equation in
`Z/m` on the other. -/
def centralLaws_constraint_iff : Prop :=
  ∀ (m : Nat) (f : CentralLaws.Form),
    (f.constraint m).scope.Nodup ∧
    (∀ i, i ∈ (f.constraint m).scope ↔ ¬ CentralLaws.EqMod m (f.coeff i) 0) ∧
    (f.constraint m).allowed.Nodup ∧
    (∀ u ∈ (f.constraint m).allowed,
      u ∈ tuplesBelow ((f.constraint m).scope.map fun _ => m)) ∧
    (f.constraint m).alias = f.constraint m ∧
    ∀ a : Nat → Nat,
      ((f.constraint m).Holds a ↔
        (∀ i ∈ (f.constraint m).scope, a i < m) ∧ f.ZeroAt m a)

/-- **The coordinates and the normalisation are what H8-15b says** (generated; ledger G1.rel, given
S0.* and L.encoding; proved in `CaseTyped.CentralLawProofs`:
`centralLaws_normalisation_holds`; #58 record 7342327667, H8-15b, l. 17: "Normalization
constraints c(id,h)=c(k,id)=0, b_id=0,b_u(id)=0,z_id=0,t(id,u)=t(w,id)=0"): for every tables,
- no unknown is a coordinate twice;
- the coordinates are the well-typed unknowns that the normalisation does not make zero: `c(k, h)`
  for composable arrows neither of which is an identity; `b_u(h)` for `u` no identity and `h` an
  arrow of the fibre over its source, no identity; `t_(w,u)(a)` for composable 1-cells neither of
  which is an identity and `a` a point of the fibre over the source of `u`; `z_θ(a)` for `θ` no
  identity and `a` a point of the fibre over the source of its 1-cells;
- in every record, each coordinate is the value of its unknown, and an unknown that is no
  coordinate has the value `0`;
- so the six normalisation equations hold, as literal zeros.

About the supplied lists only. -/
def centralLaws_normalisation : Prop :=
  ∀ T : CentralLaws.Tables,
    T.coordinates.Nodup ∧
    (∀ k h, CentralLaws.Unknown.c k h ∈ T.coordinates ↔
      k < T.arrows ∧ h < T.arrows ∧ T.composable k h = true ∧ T.isIdent k = false ∧
        T.isIdent h = false) ∧
    (∀ u h, CentralLaws.Unknown.b u h ∈ T.coordinates ↔
      u < T.cells1 ∧ h < T.arrows ∧ T.isIdent1 u = false ∧ T.arrowOver u h = true ∧
        T.isIdent h = false) ∧
    (∀ w u p, CentralLaws.Unknown.t w u p ∈ T.coordinates ↔
      w < T.cells1 ∧ u < T.cells1 ∧ p < T.points ∧ T.composable1 w u = true ∧
        T.isIdent1 w = false ∧ T.isIdent1 u = false ∧ T.pointOver u p = true) ∧
    (∀ θ p, CentralLaws.Unknown.z θ p ∈ T.coordinates ↔
      θ < T.cells2 ∧ p < T.points ∧ T.isIdent2 θ = false ∧ T.pointOver (T.src2 θ) p = true) ∧
    ∀ a : Nat → Nat,
      (∀ i x, T.coordinates[i]? = some x → T.value a x = (a i : Int)) ∧
      (∀ x, x ∉ T.coordinates → T.value a x = 0) ∧
      (∀ k h, T.isIdent k = true ∨ T.isIdent h = true → T.c a k h = 0) ∧
      (∀ u h, T.isIdent1 u = true ∨ T.isIdent h = true → T.b a u h = 0) ∧
      (∀ θ p, T.isIdent2 θ = true → T.z a θ p = 0) ∧
      (∀ w u p, T.isIdent1 w = true ∨ T.isIdent1 u = true → T.t a w u p = 0)

/-- **(T3.1) The cocycle family means the cocycle law** (generated; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.CentralLawProofs`:
`centralLaws_cocycle_holds`; #58 record 7342327667, H8-15b, l. 18: "c(k,h)+c(l,kh)=c(l,k)+c(lk,h)"):
for every tables,
- at every assignment, the family's forms are all zero, in `Z/m`, iff the law holds at every
  well-typed index, written with the record's accessors;
- and of every record, the family's constraints all hold iff the law does.

Satisfaction of constraints on one side, equations in `Z/m` on the other. -/
def centralLaws_cocycle : Prop :=
  ∀ (T : CentralLaws.Tables) (a : Nat → Nat),
    ((∀ f ∈ T.cocycleForms, f.ZeroAt T.modulus a) ↔ T.CocycleLaw a) ∧
    (T.IsRecord a → ((∀ c ∈ T.constraintsOf T.cocycleForms, c.Holds a) ↔ T.CocycleLaw a))

/-- **(T3.2) The functor family means the functor law** (generated; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.CentralLawProofs`:
`centralLaws_functor_holds`; H8-15b, l. 19: "b_u(k)+b_u(h)−b_u(kh)=c_x(k,h)−c_y(Au k,Au h)"): the
two clauses of `centralLaws_cocycle`, for the functor family and `Tables.FunctorLaw`. -/
def centralLaws_functor : Prop :=
  ∀ (T : CentralLaws.Tables) (a : Nat → Nat),
    ((∀ f ∈ T.functorForms, f.ZeroAt T.modulus a) ↔ T.FunctorLaw a) ∧
    (T.IsRecord a → ((∀ c ∈ T.constraintsOf T.functorForms, c.Holds a) ↔ T.FunctorLaw a))

/-- **(T3.3) The naturality family means the naturality law** (generated; ledger G1.rel, given
S0.* and L.encoding; proved in `CaseTyped.CentralLawProofs`:
`centralLaws_naturality_holds`; H8-15b, l. 20:
"b_u'(h)−b_u(h)=zθ(b)−zθ(a)+c_y(α_b,Au h)−c_y(Au' h,α_a), h:a→b"): the two clauses of
`centralLaws_cocycle`, for the naturality family and `Tables.NaturalityLaw`. -/
def centralLaws_naturality : Prop :=
  ∀ (T : CentralLaws.Tables) (a : Nat → Nat),
    ((∀ f ∈ T.naturalityForms, f.ZeroAt T.modulus a) ↔ T.NaturalityLaw a) ∧
    (T.IsRecord a →
      ((∀ c ∈ T.constraintsOf T.naturalityForms, c.Holds a) ↔ T.NaturalityLaw a))

/-- **(T3.4) The vertical family means the vertical law** (generated; ledger G1.rel, given S0.*
and L.encoding; proved in `CaseTyped.CentralLawProofs`:
`centralLaws_vertical_holds`; H8-15b, l. 21: "z_(η∘θ)(a)=zθ(a)+zη(a)+c_y((Aη)_a,α_a) for vertical
η:u'⇒u''"): the two clauses of `centralLaws_cocycle`, for the vertical family and
`Tables.VerticalLaw`. -/
def centralLaws_vertical : Prop :=
  ∀ (T : CentralLaws.Tables) (a : Nat → Nat),
    ((∀ f ∈ T.verticalForms, f.ZeroAt T.modulus a) ↔ T.VerticalLaw a) ∧
    (T.IsRecord a → ((∀ c ∈ T.constraintsOf T.verticalForms, c.Holds a) ↔ T.VerticalLaw a))

/-- **(T3.5) The compositor naturality family means the compositor naturality law** (generated;
ledger G1.rel, given S0.* and L.encoding; proved in
`CaseTyped.CentralLawProofs`: `centralLaws_compositor_holds`; H8-15b, l. 22:
"b_wu(h)−b_u(h)−b_w(Au h)=t(w,u,a)−t(w,u,b)"): the two clauses of `centralLaws_cocycle`, for the
compositor naturality family and `Tables.CompositorLaw`. -/
def centralLaws_compositor : Prop :=
  ∀ (T : CentralLaws.Tables) (a : Nat → Nat),
    ((∀ f ∈ T.compositorForms, f.ZeroAt T.modulus a) ↔ T.CompositorLaw a) ∧
    (T.IsRecord a →
      ((∀ c ∈ T.constraintsOf T.compositorForms, c.Holds a) ↔ T.CompositorLaw a))

/-- **(T3.6) The associativity family means the associativity law** (generated; ledger G1.rel,
given S0.* and L.encoding; proved in `CaseTyped.CentralLawProofs`:
`centralLaws_associativity_holds`; H8-15b, l. 23: "t(w,u,a)+t(v,wu,a)=t(v,w,Au a)+t(vw,u,a)"): the
two clauses of `centralLaws_cocycle`, for the associativity family and
`Tables.AssociativityLaw`. -/
def centralLaws_associativity : Prop :=
  ∀ (T : CentralLaws.Tables) (a : Nat → Nat),
    ((∀ f ∈ T.associativityForms, f.ZeroAt T.modulus a) ↔ T.AssociativityLaw a) ∧
    (T.IsRecord a →
      ((∀ c ∈ T.constraintsOf T.associativityForms, c.Holds a) ↔ T.AssociativityLaw a))

/-- **(T3.7) The horizontal family means the horizontal law** (generated; ledger G1.rel, given
S0.* and L.encoding; proved in `CaseTyped.CentralLawProofs`:
`centralLaws_horizontal_holds`; H8-15b, l. 24: "let H=zη(Au' a)+zθ(a)+b_w(α_a)+c_z(β_(Au' a),Aw
α_a). Then H−t(w',u',a)=z_(η*θ)(a)−t(w,u,a)"): the two clauses of `centralLaws_cocycle`, for the
horizontal family and `Tables.HorizontalLaw`. -/
def centralLaws_horizontal : Prop :=
  ∀ (T : CentralLaws.Tables) (a : Nat → Nat),
    ((∀ f ∈ T.horizontalForms, f.ZeroAt T.modulus a) ↔ T.HorizontalLaw a) ∧
    (T.IsRecord a →
      ((∀ c ∈ T.constraintsOf T.horizontalForms, c.Holds a) ↔ T.HorizontalLaw a))

/-- **(T3) The generated system means the seven laws** (generated; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.CentralLawProofs`:
`centralLaws_system_holds`; the review of #530, review 6164795280, item 10: "prove satisfaction
iff the supplied central coherence equations"; H8-15b, ll. 18–24): for every tables,
- at every assignment, the generated forms are all zero, in `Z/m`, iff the seven laws hold;
- of every record, the generated constraints all hold iff the seven laws hold;
- and the value of an assignment satisfies the generated system (`RecordShape.Satisfies`) iff the
  assignment is a record and the seven laws hold of it.

What is derived here is this equivalence, between the supplied constraints and the supplied
equations. It is not a statement about pseudofunctors, icons or weak names. -/
def centralLaws_system : Prop :=
  ∀ (T : CentralLaws.Tables) (a : Nat → Nat),
    ((∀ f ∈ T.forms, f.ZeroAt T.modulus a) ↔ T.Laws a) ∧
    (T.IsRecord a → ((∀ c ∈ T.constraints, c.Holds a) ↔ T.Laws a)) ∧
    (T.shape.Satisfies T.constraints (T.shape.value a) ↔ T.IsRecord a ∧ T.Laws a)

/-- **(T4) Admission, through #535** (generated; ledger G1.rel, given S0.* and L.encoding; proved
in `CaseTyped.CentralLawProofs`: `centralLaws_admitted_holds`; #58 record
7342327667, H8-15a, l. 9; the review of #535, item 9: "interaction supplies
admission/classification under the stipulated guard regime"): for every tables, #535's checked
compiler returns a family on the generated system, and
- a closed value is admitted by that family, that is, it is a value of the shape's sort that no
  compiled guard covers, iff it is the value of a record of which the seven laws hold;
- and the value of an assignment is admitted iff the assignment is a record and the seven laws
  hold of it.

An instance of `constraintCompiler_checked_admitted_holds`, read through `centralLaws_system`.
*Admission* on one side, equations in `Z/m` on the other; nothing about the pole. -/
def centralLaws_admitted : Prop :=
  ∀ T : CentralLaws.Tables, ∃ F : List Cylinder,
    T.shape.compileChecked T.constraints = .ok F ∧
    (∀ v, GuardAdmitted T.shape.sort (F.map Cylinder.guard) v ↔
      ∃ a : Nat → Nat, v = T.shape.value a ∧ T.IsRecord a ∧ T.Laws a) ∧
    ∀ a : Nat → Nat,
      (GuardAdmitted T.shape.sort (F.map Cylinder.guard) (T.shape.value a) ↔
        T.IsRecord a ∧ T.Laws a)

/-- **(T4) The classification, through #535** (generated; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.CentralLawProofs`:
`centralLaws_classification_holds`; #58 record 7342327667, H8-15a, ll. 9 and 11; the review of
#535, item 9): for every tables, #535's checked compiler returns a family on the generated system,
and at every site, for the behaviour guarded by that family's guards,
- the closed point of the value of every record of which the seven laws hold is a member;
- every member, raw ones included, is `≃_c` to the closed point of the value of such a record;
- the closed points of two such records are `≃_c` iff the records agree at every coordinate;
- the behaviour is the biorthogonal of the closed points of the values of such records;
- and it has a member iff some record satisfies the seven laws.

So the members up to `≃_c` and the records of which the seven laws hold correspond one to one.
*What the pole gives is #520's*, read by #530 at the compiled family and by #535 at the checked
compiler: this is an instance of `constraintCompiler_checked_classification_holds`, and nothing
about the pole is proved again. The carriers, the laws and the encoding are supplied; this is not
a formation of dependent or higher types. -/
def centralLaws_classification : Prop :=
  ∀ T : CentralLaws.Tables, ∃ F : List Cylinder,
    T.shape.compileChecked T.constraints = .ok F ∧ ∀ o : StableSite,
      (∀ a : Nat → Nat, T.IsRecord a → T.Laws a →
        guardedBehaviour T.shape.sort o (F.map Cylinder.guard) (point o (T.shape.value a))) ∧
      (∀ Φ, guardedBehaviour T.shape.sort o (F.map Cylinder.guard) Φ →
        ∃ a : Nat → Nat, T.IsRecord a ∧ T.Laws a ∧
          EquivC (Location.single o T.shape.sort) Φ (point o (T.shape.value a))) ∧
      (∀ a a' : Nat → Nat, T.IsRecord a → T.Laws a → T.IsRecord a' → T.Laws a' →
        (EquivC (Location.single o T.shape.sort) (point o (T.shape.value a))
            (point o (T.shape.value a')) ↔
          ∀ i, i < T.coordinates.length → a i = a' i)) ∧
      (∀ Φ, guardedBehaviour T.shape.sort o (F.map Cylinder.guard) Φ ↔
        membersOf (Location.single o T.shape.sort) (testsOf (Location.single o T.shape.sort)
          (pointsOf o fun (_ : SortCtx genSignature) v =>
            ∃ a : Nat → Nat, v = T.shape.value a ∧ T.IsRecord a ∧ T.Laws a)) Φ) ∧
      ((∃ Φ, guardedBehaviour T.shape.sort o (F.map Cylinder.guard) Φ) ↔
        ∃ a : Nat → Nat, T.IsRecord a ∧ T.Laws a)

/-! ## The two fixtures of H8-15d (calibration)

The tables are data; each fixture is a `Prop`, stated here and proved in
`CaseTyped.CentralLawCalibration`. Every number below is labelled: [Lean] now that its fixture's
`_holds` theorem is proved, with [computed] where it is also the blind reproduction's
(`reproduce.out`) and "by hand" where a hand analysis had it first. None is H8-15d's own: the
correction (7343109274) withdrew those. -/

namespace CentralLaws

/-- **Fixture 1's tables** (calibration; ledger L.encoding; #58 record 7342327667, H8-15d, l. 35:
"Γ one-object strict 2-groupoid with base 1-group C2, C3 2-automorphisms at each 1-arrow
(horizontal additive), A fibre pair groupoid on two objects, nonidentity base arrow swaps objects,
2-action trivial, M=C3"; the reproduction's `fixture1`): one object; the 1-cells `e = 0` and
`s = 1`, composed as `C2`; the 2-cell `θ` of `C3` at the 1-cell `u` is the number `3u + θ`, and
both compositions add in `C3`; the points `a = 0` and `b = 1`; the arrow `x → y` of the pair
groupoid is the number `2x + y`; `s` swaps the two points, and every component is an identity.
`m = 3`. Entries at pairs that are not composable are `0`, and no law reads them. -/
def fixtureOne : Tables where
  modulus := 3
  cells1 := 2
  cells2 := 6
  points := 2
  arrows := 4
  sources1 := [0, 0]
  targets1 := [0, 0]
  identities1 := [0]
  composites1 := [[0, 1], [1, 0]]
  sources2 := [0, 0, 0, 1, 1, 1]
  targets2 := [0, 0, 0, 1, 1, 1]
  identities2 := [0, 3]
  verticals := [[0, 1, 2, 0, 0, 0], [1, 2, 0, 0, 0, 0], [2, 0, 1, 0, 0, 0],
    [0, 0, 0, 3, 4, 5], [0, 0, 0, 4, 5, 3], [0, 0, 0, 5, 3, 4]]
  horizontals := [[0, 1, 2, 3, 4, 5], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4],
    [3, 4, 5, 0, 1, 2], [4, 5, 3, 1, 2, 0], [5, 3, 4, 2, 0, 1]]
  bases := [0, 0]
  sources := [0, 0, 1, 1]
  targets := [0, 1, 0, 1]
  identities := [0, 3]
  composites := [[0, 0, 2, 2], [1, 1, 3, 3], [0, 0, 2, 2], [1, 1, 3, 3]]
  pointImages := [[0, 1], [1, 0]]
  arrowImages := [[0, 1, 2, 3], [3, 2, 1, 0]]
  components := [[0, 3], [0, 3], [0, 3], [3, 0], [3, 0], [3, 0]]

/-- **Fixture 2's tables** (calibration; ledger L.encoding; #58 record 7342327667, H8-15d, l. 37:
"Fixture 2 exercises nontrivial base 2-action: Γ=B²C3, A=BC3, Eθ=θ, M=C3"; the reproduction's
`fixture2`): one object and its identity 1-cell; the 2-cells are the three numbers of `C3`, and
both compositions add; one point, whose arrows are the three numbers of `C3`, composed by
addition; the 1-cell acts as the identity, and the component of the 2-cell `θ` is the arrow `θ`.
`m = 3`. -/
def fixtureTwo : Tables where
  modulus := 3
  cells1 := 1
  cells2 := 3
  points := 1
  arrows := 3
  sources1 := [0]
  targets1 := [0]
  identities1 := [0]
  composites1 := [[0]]
  sources2 := [0, 0, 0]
  targets2 := [0, 0, 0]
  identities2 := [0]
  verticals := [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
  horizontals := [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
  bases := [0]
  sources := [0, 0, 0]
  targets := [0, 0, 0]
  identities := [0]
  composites := [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
  pointImages := [[0]]
  arrowImages := [[0, 1, 2]]
  components := [[0], [1], [2]]

/-- **The fixtures' tables are the described ones** (calibration; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.CentralLawCalibration`:
`CentralLaws.fixtureTables_holds`; H8-15d, ll. 35 and 37): *equalities of lists* between the
tables as written and the formulas of the two descriptions.
- Fixture 1: `C2` composes the 1-cells; the 2-cell `3u + θ` has the 1-cell `u` as source and
  target, the identity of `u` is `3u`, the vertical composite adds `θ` at one 1-cell, and the
  horizontal composite adds the 1-cells in `C2` and the `θ` in `C3`; the arrow `2x + y` goes from
  `x` to `y`, the identity of `x` is `3x`, and `k` after `h` goes from the source of `h` to the
  target of `k`; `s` swaps the points, hence the arrows' ends, and the component of a 2-cell at
  `u` is the identity of `A_u a`.
- Fixture 2: the three compositions are the addition of `C3`, and the component of `θ` is `θ`.

This says that the lists are those formulas, and no more: that either fixture is a strict
2-groupoid with a strict action is not stated. -/
def fixtureTables : Prop :=
  fixtureOne.composites1 = (List.range 2).map (fun w => (List.range 2).map fun u => (w + u) % 2) ∧
  fixtureOne.sources2 = (List.range 6).map (fun θ => θ / 3) ∧
  fixtureOne.targets2 = fixtureOne.sources2 ∧
  fixtureOne.identities2 = (List.range 2).map (fun u => 3 * u) ∧
  fixtureOne.verticals = (List.range 6).map (fun η => (List.range 6).map fun θ =>
    if η / 3 = θ / 3 then 3 * (θ / 3) + (η % 3 + θ % 3) % 3 else 0) ∧
  fixtureOne.horizontals = (List.range 6).map (fun η => (List.range 6).map fun θ =>
    3 * ((η / 3 + θ / 3) % 2) + (η % 3 + θ % 3) % 3) ∧
  fixtureOne.sources = (List.range 4).map (fun h => h / 2) ∧
  fixtureOne.targets = (List.range 4).map (fun h => h % 2) ∧
  fixtureOne.identities = (List.range 2).map (fun x => 3 * x) ∧
  fixtureOne.composites = (List.range 4).map (fun k => (List.range 4).map fun h =>
    2 * (h / 2) + k % 2) ∧
  fixtureOne.pointImages = (List.range 2).map (fun u => (List.range 2).map fun x => (x + u) % 2) ∧
  fixtureOne.arrowImages = (List.range 2).map (fun u => (List.range 4).map fun h =>
    2 * ((h / 2 + u) % 2) + (h % 2 + u) % 2) ∧
  fixtureOne.components = (List.range 6).map (fun θ => (List.range 2).map fun x =>
    3 * ((x + θ / 3) % 2)) ∧
  fixtureTwo.verticals = (List.range 3).map (fun η => (List.range 3).map fun θ => (η + θ) % 3) ∧
  fixtureTwo.horizontals = fixtureTwo.verticals ∧
  fixtureTwo.composites = fixtureTwo.verticals ∧
  fixtureTwo.arrowImages = [List.range 3] ∧
  fixtureTwo.components = (List.range 3).map (fun θ => [θ])

/-- **Fixture 1, counted** (calibration; ledger G1.rel, given S0.* and L.encoding; proved in
`CaseTyped.CentralLawCalibration`: `CentralLaws.fixtureOneCounts_holds`; H8-15d,
l. 35; the reproduction's `reproduce.out`, ll. 11–16, its variant where every `z` that is no
identity is a coordinate): *equalities of lists and of numbers*, each to be computed by the kernel.
- The coordinates, in order: `c(ab, ba)`, `c(ba, ab)`; `b_s(ab)`, `b_s(ba)`; `t_(s,s)(a)`,
  `t_(s,s)(b)`; and `z_θ(a)`, `z_θ(b)` for the four 2-cells `θ` that are no identity. They are
  14 [Lean, as computed].
- The instances by family, 16, 16, 24, 36, 16, 16 and 72, in all 196 [Lean, as computed]. An
  instance count is the number of well-typed indices; it includes the instances whose form is the
  zero form.
- The instances whose form is not the zero form in `Z/3`, by family: 2, 2, 8, 16, 2, 2 and 48, new
  numbers [Lean].
- The largest scope: 4 [Lean, as computed].
- The distinct forms that are not zero, two forms counting as equal when they have one normal
  form, so that a form and its negative count as two: 62 [Lean, as computed].
- The size of the compiled family, with nothing deduplicated: 830, the 14 reserve cylinders and
  816 forbidden assignments; a new number [Lean]. The reproduction
  has no count of cylinders for this form: its 228 distinct cylinders are those of its form with
  ten coordinates, where `z` at one 2-cell is derived, which this device does not express. The
  two numbers count different things, and no discrepancy is to be read between them. -/
def fixtureOneCounts : Prop :=
  fixtureOne.coordinates =
    [.c 1 2, .c 2 1, .b 1 1, .b 1 2, .t 1 1 0, .t 1 1 1, .z 1 0, .z 1 1, .z 2 0, .z 2 1,
      .z 4 0, .z 4 1, .z 5 0, .z 5 1] ∧
  fixtureOne.coordinates.length = 14 ∧
  fixtureOne.instanceCounts = [16, 16, 24, 36, 16, 16, 72] ∧
  fixtureOne.constraints.length = 196 ∧
  fixtureOne.nonzeroCounts = [2, 2, 8, 16, 2, 2, 48] ∧
  fixtureOne.largestScope = 4 ∧
  fixtureOne.distinctForms.length = 62 ∧
  (fixtureOne.shape.compile fixtureOne.constraints).length = 830

/-- **Fixture 1's free coordinates** (calibration; ledger L.encoding): `c(ab, ba)`, `b_s(ab)`,
`t_(s,s)(a)` and `z_(e,1)(a)`. -/
def fixtureOneFree : List Nat := [0, 2, 4, 6]

/-- **Fixture 1's solved form** (calibration; ledger L.encoding): each other coordinate, with the
affine form of the free coordinates that it equals in `Z/3`. `c(ba, ab) = c(ab, ba)`;
`b_s(ba) = −b_s(ab)`; `t_(s,s)(b) = t_(s,s)(a)`; and, with `ζ = z_(e,1)(a)`, the `z` at the two
2-cells `(e, 1)` and `(s, 1)` are `ζ` at both points, and those at `(e, 2)` and `(s, 2)` are
`2ζ`. -/
def fixtureOneSolution : List (Nat × Form) :=
  [(1, .coord 0), (3, ⟨[(2, 2)], 0⟩), (5, .coord 4), (7, .coord 6), (8, ⟨[(6, 2)], 0⟩),
    (9, ⟨[(6, 2)], 0⟩), (10, .coord 6), (11, .coord 6), (12, ⟨[(6, 2)], 0⟩),
    (13, ⟨[(6, 2)], 0⟩)]

/-- **Fixture 1, solved** (calibration; ledger G1.rel, given S0.* and L.encoding; proved in
`CaseTyped.CentralLawCalibration`: `CentralLaws.fixtureOneSolved_holds`): the seven
laws at fixture 1 are the solved form [Lean; found by hand, and checked by a search of the `3^14`
records with these definitions before it was stated].
- The solved form reads the four free coordinates only, and the free and the solved coordinates
  are the fourteen, each once.
- At every assignment, the seven laws hold iff each solved coordinate equals its affine form of
  the free ones, in `Z/3`: *equations in `Z/3`* on both sides.
- Of every record, the seven laws hold iff the ten equations hold as written, between numbers
  below 3.

So a record of which the laws hold is a choice of the four free coordinates. -/
def fixtureOneSolved : Prop :=
  (∀ p ∈ fixtureOneSolution, ∀ q ∈ p.2.terms, q.1 ∈ fixtureOneFree) ∧
  (fixtureOneFree ++ fixtureOneSolution.map fun p => p.1).Nodup ∧
  (∀ i, i < 14 → i ∈ fixtureOneFree ++ fixtureOneSolution.map fun p => p.1) ∧
  (∀ a : Nat → Nat,
    fixtureOne.Laws a ↔ ∀ p ∈ fixtureOneSolution, EqMod 3 (a p.1) (p.2.eval a)) ∧
  ∀ a : Nat → Nat, fixtureOne.IsRecord a →
    (fixtureOne.Laws a ↔
      a 1 = a 0 ∧ a 3 = (2 * a 2) % 3 ∧ a 5 = a 4 ∧ a 7 = a 6 ∧ a 8 = (2 * a 6) % 3 ∧
        a 9 = (2 * a 6) % 3 ∧ a 10 = a 6 ∧ a 11 = a 6 ∧ a 12 = (2 * a 6) % 3 ∧
        a 13 = (2 * a 6) % 3)

/-- **Fixture 1's admitted records** (calibration; ledger G1.rel, given S0.* and L.encoding;
proved in `CaseTyped.CentralLawCalibration`: `CentralLaws.fixtureOneAdmitted_holds`;
H8-15d, l. 35; `reproduce.out`, l. 16): the compiled family of fixture 1 admits exactly 81 closed
values [Lean, as computed], listed without repetition; and at every site the members of the guarded
behaviour are, up to `≃_c`, the closed points of those 81 values, one class each. *Admission* in
the first clause; *`≃_c`-classes* in the second, which is #520's classification through #530 and
#535 and nothing new about the pole. -/
def fixtureOneAdmitted : Prop :=
  ∃ L : List (Term signature), L.Nodup ∧ L.length = 81 ∧
    (∀ v, GuardAdmitted fixtureOne.shape.sort (fixtureOne.shape.guards fixtureOne.constraints) v ↔
      v ∈ L) ∧
    ∀ o : StableSite,
      (∀ v ∈ L, guardedBehaviour fixtureOne.shape.sort o
        (fixtureOne.shape.guards fixtureOne.constraints) (point o v)) ∧
      (∀ Φ, guardedBehaviour fixtureOne.shape.sort o
          (fixtureOne.shape.guards fixtureOne.constraints) Φ →
        ∃ v ∈ L, EquivC (Location.single o fixtureOne.shape.sort) Φ (point o v)) ∧
      ∀ v ∈ L, ∀ v' ∈ L,
        (EquivC (Location.single o fixtureOne.shape.sort) (point o v) (point o v') ↔ v = v')

/-- **Fixture 2, counted** (calibration; ledger G1.rel, given S0.* and L.encoding; proved in
`CaseTyped.CentralLawCalibration`: `CentralLaws.fixtureTwoCounts_holds`; H8-15d,
l. 37; `reproduce.out`, ll. 25–30): *equalities of lists and of numbers*, each to be computed by
the kernel.
- The coordinates, in order: `c(1, 1)`, `c(1, 2)`, `c(2, 1)`, `c(2, 2)`, `z_1` and `z_2`. They are
  6 [Lean, as computed], so there are `3^6 = 729` records.
- The instances by family, 27, 9, 9, 9, 3, 1 and 9, in all 67 [Lean, as computed]: all seven
  families, where H8-15d's withdrawn count was 45.
- The instances whose form is not the zero form in `Z/3`, by family: 8, 0, 2, 4, 0, 0 and 4
  [Lean; by hand in the brief for the cocycle, naturality and vertical families].
- The largest scope: 3 [Lean, as computed].
- The distinct forms that are not zero, a form and its negative counting as two: 14 [Lean, as
  computed].
- The size of the compiled family, with nothing deduplicated: 258, the 6 reserve cylinders and 252
  forbidden assignments; a new number [Lean]. -/
def fixtureTwoCounts : Prop :=
  fixtureTwo.coordinates = [.c 1 1, .c 1 2, .c 2 1, .c 2 2, .z 1 0, .z 2 0] ∧
  fixtureTwo.coordinates.length = 6 ∧
  3 ^ fixtureTwo.coordinates.length = 729 ∧
  fixtureTwo.instanceCounts = [27, 9, 9, 9, 3, 1, 9] ∧
  fixtureTwo.constraints.length = 67 ∧
  fixtureTwo.nonzeroCounts = [8, 0, 2, 4, 0, 0, 4] ∧
  fixtureTwo.largestScope = 3 ∧
  fixtureTwo.distinctForms.length = 14 ∧
  (fixtureTwo.shape.compile fixtureTwo.constraints).length = 258

/-- **Fixture 2's free coordinates** (calibration; ledger L.encoding): `z_1` and `z_2`. -/
def fixtureTwoFree : List Nat := [4, 5]

/-- **Fixture 2's solved form** (calibration; ledger L.encoding): each `c`, with the affine form
of `z_1` and `z_2` that it equals in `Z/3`: `c(1, 1) = c(2, 2) = z_1 + z_2` and
`c(1, 2) = c(2, 1) = 2(z_1 + z_2)`. It is the vertical law read as
`c(η, θ) = z_(η+θ) − z_θ − z_η`. -/
def fixtureTwoSolution : List (Nat × Form) :=
  [(0, ⟨[(4, 1), (5, 1)], 0⟩), (1, ⟨[(4, 2), (5, 2)], 0⟩), (2, ⟨[(4, 2), (5, 2)], 0⟩),
    (3, ⟨[(4, 1), (5, 1)], 0⟩)]

/-- **Fixture 2, solved** (calibration; ledger G1.rel, given S0.* and L.encoding; proved in
`CaseTyped.CentralLawCalibration`: `CentralLaws.fixtureTwoSolved_holds`): the seven
laws at fixture 2 are the solved form [Lean; found by hand, and checked by evaluating these
definitions on the 729 records before it was stated].
- The solved form reads the two free coordinates only, and the free and the solved coordinates
  are the six, each once.
- At every assignment, the seven laws hold iff each `c` equals its affine form of `z_1` and `z_2`,
  in `Z/3`.
- Of every record, the seven laws hold iff the four equations hold as written, between numbers
  below 3.

So a record of which the laws hold is a choice of `z_1` and `z_2`. -/
def fixtureTwoSolved : Prop :=
  (∀ p ∈ fixtureTwoSolution, ∀ q ∈ p.2.terms, q.1 ∈ fixtureTwoFree) ∧
  (fixtureTwoFree ++ fixtureTwoSolution.map fun p => p.1).Nodup ∧
  (∀ i, i < 6 → i ∈ fixtureTwoFree ++ fixtureTwoSolution.map fun p => p.1) ∧
  (∀ a : Nat → Nat,
    fixtureTwo.Laws a ↔ ∀ p ∈ fixtureTwoSolution, EqMod 3 (a p.1) (p.2.eval a)) ∧
  ∀ a : Nat → Nat, fixtureTwo.IsRecord a →
    (fixtureTwo.Laws a ↔
      a 0 = (a 4 + a 5) % 3 ∧ a 1 = (2 * (a 4 + a 5)) % 3 ∧ a 2 = (2 * (a 4 + a 5)) % 3 ∧
        a 3 = (a 4 + a 5) % 3)

/-- **Fixture 2's admitted records** (calibration; ledger G1.rel, given S0.* and L.encoding;
proved in `CaseTyped.CentralLawCalibration`: `CentralLaws.fixtureTwoAdmitted_holds`;
H8-15d, l. 37; `reproduce.out`, l. 30): the compiled family of fixture 2 admits exactly 9 closed
values [Lean, as computed], of the 729 that have no reserved leaf, listed without repetition; and
at every
site the members of the guarded behaviour are, up to `≃_c`, the closed points of those 9 values,
one class each. *Admission* in the first clause; *`≃_c`-classes* in the second, which is #520's
classification through #530 and #535 and nothing new about the pole. -/
def fixtureTwoAdmitted : Prop :=
  ∃ L : List (Term signature), L.Nodup ∧ L.length = 9 ∧
    (∀ v, GuardAdmitted fixtureTwo.shape.sort (fixtureTwo.shape.guards fixtureTwo.constraints) v ↔
      v ∈ L) ∧
    ∀ o : StableSite,
      (∀ v ∈ L, guardedBehaviour fixtureTwo.shape.sort o
        (fixtureTwo.shape.guards fixtureTwo.constraints) (point o v)) ∧
      (∀ Φ, guardedBehaviour fixtureTwo.shape.sort o
          (fixtureTwo.shape.guards fixtureTwo.constraints) Φ →
        ∃ v ∈ L, EquivC (Location.single o fixtureTwo.shape.sort) Φ (point o v)) ∧
      ∀ v ∈ L, ∀ v' ∈ L,
        (EquivC (Location.single o fixtureTwo.shape.sort) (point o v) (point o v') ↔ v = v')

/-- **(T6) Fixture 2: the 67 against the 45, by explicit counting** (calibration; ledger G1.rel,
given S0.* and L.encoding; proved in `CaseTyped.CentralLawCalibration`:
`CentralLaws.fixtureTwoIncidence_holds`; the review of #535, item 9: "independently verify the
67/45 discrepancy with explicit incidence/normalization counting"; the reproduction's README,
ll. 47 and 51): the hand analysis of the brief of this module, [Lean] clause by clause.
- *The count*: the seven families have 67 instances; the cocycle, naturality and vertical
  families have 27 + 9 + 9 = 45, the functor, compositor naturality and associativity families
  9 + 3 + 1 = 13, and the horizontal family 9: 67 = 45 + 13 + 9.
- *Normalisation*: every instance of the functor, compositor naturality and associativity
  families is the zero form. The one 1-cell is the identity, so every `b` and every `t` is a
  literal zero; in the functor family the two `c` that remain are one slot with the coefficient
  zero, the 1-cell acting as the identity.
- *The cocycle family*: its instances with an identity among `h`, `k` and `l` are the zero form;
  they are 19 of the 27.
- *The naturality family*: its instance at `(θ, h)` is `c(h, θ) − c(θ, h)`, in `Z/3`; it is the
  zero form when `θ` or `h` is the identity, by normalisation, and when `θ = h`, by aliasing.
- *The horizontal family*: its instance at `(η, θ)` is the negative of the vertical instance at
  `(θ, η)`, in `Z/3`, and the two families have their instances at the same pairs.
- *So the three families have the satisfying records of all seven*: at every assignment the seven
  laws hold iff the cocycle, naturality and vertical laws do, and of every record the 67
  constraints hold iff those 45 do.
- *And the vertical law alone has them too* [Lean; not in the brief]: at
  every assignment the seven laws hold iff the vertical law does, so that the vertical family's 9
  instances have the satisfying records of all 67.

*That the three families' 45 instances are H8-15d's 45 is one reading of the note*: the note does
not say which families it counted, and its count is withdrawn (7343109274). What is proved is
this arithmetic and these equivalences, and no more: an equality of normal forms where the clause
says "is", and the same satisfying assignments where it says "have". -/
def fixtureTwoIncidence : Prop :=
  fixtureTwo.constraints.length = 67 ∧
  (fixtureTwo.cocycleForms ++ fixtureTwo.naturalityForms ++ fixtureTwo.verticalForms).length =
    45 ∧
  (fixtureTwo.functorForms ++ fixtureTwo.compositorForms ++
    fixtureTwo.associativityForms).length = 13 ∧
  fixtureTwo.horizontalForms.length = 9 ∧
  (∀ f ∈ fixtureTwo.functorForms ++ fixtureTwo.compositorForms ++ fixtureTwo.associativityForms,
    f.isZero 3 = true) ∧
  (∀ i ∈ fixtureTwo.cocycleIndices, i.1 = 0 ∨ i.2.1 = 0 ∨ i.2.2 = 0 →
    (fixtureTwo.cocycleForm i.1 i.2.1 i.2.2).isZero 3 = true) ∧
  (fixtureTwo.cocycleIndices.filter fun i =>
    decide (i.1 = 0 ∨ i.2.1 = 0 ∨ i.2.2 = 0)).length = 19 ∧
  (∀ i ∈ fixtureTwo.naturalityIndices,
    (fixtureTwo.naturalityForm i.1 i.2).normal 3 =
      (fixtureTwo.cForm i.2 i.1 - fixtureTwo.cForm i.1 i.2).normal 3) ∧
  (∀ i ∈ fixtureTwo.horizontalIndices,
    (i.2.1, i.1, i.2.2) ∈ fixtureTwo.verticalIndices ∧
      (fixtureTwo.horizontalForm i.1 i.2.1 i.2.2).normal 3 =
        (-(fixtureTwo.verticalForm i.2.1 i.1 i.2.2)).normal 3) ∧
  (∀ a : Nat → Nat, fixtureTwo.Laws a ↔
    fixtureTwo.CocycleLaw a ∧ fixtureTwo.NaturalityLaw a ∧ fixtureTwo.VerticalLaw a) ∧
  (∀ a : Nat → Nat, fixtureTwo.IsRecord a →
    ((∀ c ∈ fixtureTwo.constraints, c.Holds a) ↔
      ∀ c ∈ fixtureTwo.constraintsOf (fixtureTwo.cocycleForms ++ fixtureTwo.naturalityForms ++
        fixtureTwo.verticalForms), c.Holds a)) ∧
  ∀ a : Nat → Nat, fixtureTwo.Laws a ↔ fixtureTwo.VerticalLaw a

end CentralLaws

end TranscendentalSyntax.MLL.CaseTyped
