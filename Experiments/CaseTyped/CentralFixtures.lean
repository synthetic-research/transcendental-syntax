import Experiments.CaseTyped.CentralTables
import Experiments.CaseTyped.CentralRestriction
import Experiments.CaseTyped.Selectors

/-!
# R_c⁺: the central laws' fixtures that the reviews of #543 and #544 ask for, statement first

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the statement-first specification of the
fixtures and counts that the review of #544 (review 6172458328, items 3, 4, 5 and 6) and the review
of #543 (review 6172297401, items 4 and 7) ask for. Every fixture is a `def … : Prop`, stated here
before any proof, and since **proved**, each by its `_holds` theorem; none was found false. The
fixtures are proved in `CaseTyped.CentralFixtureCalibration`, which nothing imports; the one
statement about every modulus that is no fixture, `centralFixtures_doubleZeros`, in
`CaseTyped.CentralFixtureProofs`. One fixture is stated in the calibration itself, on tables
that are #544's calibration's: `CentralFixtures.fixtureTorsionCount`. Nothing is proved in this
module, and no existing module or statement changes.

**Three things are kept apart.**
- *What is supplied*: the new tables (`translation`, `symmetric`, `semidirect` and
  `secondObject`), the hand rows of three law families, two lookups and a shape, and lists of
  tuples. #540's central laws, #543's selectors and restriction, #544's interface and #530's
  encoding are used as they are.
- *What is checked*: #544's `WellFormed` and, apart, `StrictLaws` of the new tables, and #543's
  `Lookup.validate` of the two lookups. `StrictLaws` alone is no certificate of well-formedness,
  and well-formedness is no strict law: each fixture states both.
- *What is derived*: the generated forms at the hand rows, the counts, the meaning of the laws
  (solved forms, lists of satisfying records), and admission. The classification of members is
  not used: every count here is of admitted values, and nothing about `P_sh` is stated again.

**What it states, item by item.** The review of #544, item 6, "proposed constructions, not
checked results": these are its constructions, with the hand rows derived before any evaluation.
- *(a) The sign of the naturality law's two `c`* (`fixtureTranslationValid`,
  `fixtureTranslationCounts`, `fixtureTranslationSign`): `C3` with indiscrete 2-cells acting by
  translation on the pair groupoid on three points, at `m = 3`. At the eighteen naturality
  instances at `e ⇒ s` and `s ⇒ e` the generator reads the hand list of unknowns, and the
  instance's normal form is the hand form; at six of them the two `c` are two distinct
  coordinates, and the normal form keeps their difference with its sign.
- *(b) The order of composition* (`fixtureSymmetricValid`, `fixtureSymmetricCounts`,
  `fixtureSymmetricOrder`): `S3` with discrete 2-cells acting faithfully on `B(V4)`, the one-point
  groupoid of the Klein four-group. The composite of 1-cells depends on the order of its
  arguments, and at eight compositor naturality instances and eight associativity instances the
  generated forms are the hand forms.
  Then (`fixtureSemidirectValid`, `fixtureSemidirectCounts`, `fixtureSemidirectOrder`) a small
  strict 2-group whose horizontal composite depends on the order of its arguments at 2-cells
  that are no identity: the 1-cells `C2`, the 2-cells `C3 ⋊ C2`, acting on `BC3` by inversion. At
  the sixteen horizontal instances at pairs of such 2-cells the generated forms are the hand
  forms.
- *(c) `indiscrete m` admits exactly `m^3` values, for every `m > 0`* (`fixtureIndiscreteCount`;
  the review of #544, item 4).
- *(d) `torsion m` admits exactly `gcd(2, m)` values, for every `m > 0`* (the review of #544,
  item 5): its arithmetic, the numbers below `m` that `2x = 0` holds of in `Z/m`, is
  `centralFixtures_doubleZeros`; the fixture, on #544's calibration's tables, is
  `CentralFixtures.fixtureTorsionCount`, stated in the calibration.
- *(e) The defective tables' count* (`fixtureDefectiveCount`; the review of #544, item 3): their
  seven laws are a solved form with one free coordinate, and they admit exactly 3 values, where
  `indiscrete 3` admits 27.
- *(f) The restriction's image and fibres at (R3)'s fixture* (`fixtureNotConverseImage`; the
  review of #543, item 7): 9 records satisfy the restricted laws; the admitted values of fixture
  2 restricted to each are 3 at the three records `[s, 2s, 2s, s]` modulo 3, and none at the six
  others.
- *(g) The lifts at (R5)'s fixture* (`fixtureUnitCellLifts`; the same item): every record that
  satisfies the restricted laws is the restriction of exactly 9 admitted values of fixture 1,
  listed without repetition.
- *(h) A lookup with a missing tuple* (`fixturePartialBranch`; the review of #543, item 4): at
  fixture 1 with a second object, whose fibre is empty, the endpoint lookup with its rows cut to
  the tuples whose arrow lies over the 1-cell omits the four tuples at the new identity 1-cell;
  what its constraints compile to, and what it admits with the central laws.
- *(i) A valid lookup whose selected coordinate is a selector* (`fixtureSelectorAlias`; the same
  item): what its constraints forbid, and what it means.

**The numbers, and their standing.** [hand] is a hand analysis, this module's; a number is
[Lean] once its fixture's `_holds` theorem is proved, and every number below now is;
[computed] is a reference's. No reference has any of these tables, so no number of items 1 and
(h) is [computed]. The review recomputed the defective tables' 3 and `indiscrete 3`'s 27 (review
of #544, item 3), and the 9 records of (R3)'s restricted laws with the 3 of the form
`[s, 2s, 2s, s]` (review of #543, item 7): those four are the review's [computed], with a script
that is not in the repository.
- *(a)*: 54 coordinates and the instances by family, 81 of each family and 243 horizontal, in
  all 729 [hand]; the instances whose form is not zero and the largest scope [Lean;
  found by evaluation, after the hand rows were fixed].
- *(b)*: at `symmetric 3`, 49 coordinates and 64, 96, 24, 6, 144, 216 and 36 instances, in all
  586 [hand]; at `semidirect 3`, 11 coordinates and 27, 18, 18, 18, 12, 8 and 36 instances, in
  all 137 [hand]; the rest [Lean; found by evaluation].
- *(c), (d)*: `m^3` and `gcd(2, m)` [hand, the review's].
- *(e)*: the solved form [hand, from the evaluated forms], 3 and 27 [computed, the review's;
  found again by evaluating these definitions on the `3^10` assignments before they were stated].
- *(f)*: 9, 3 and the fibres of 3 [hand; the 9 and the 3 computed, the review's].
- *(g)*: 9 [hand; #543's (R5) proves existence and uniqueness at each value of two
  coordinates].
- *(h)*: 4 omitted tuples, 46 cylinders, 648 = 81 × 8 admitted values [hand].
- *(i)*: the forbidden assignments [hand].

**Source contract.** The reviews by id, with the lines of their bodies.
- The review of #544 (review 6172458328): item 6, l. 15: "The naturality c terms coincide in the
  nonidentity cases; the base and horizontal tables are symmetric, so those tests cannot
  discriminate the respective signs/order. Suggested separate targeted fixtures: C3 with
  indiscrete 2-cells and translation on the three-point pair groupoid. At θ:e⇒s, h:0→2, the two c
  reads are c(2→0,0→2) and c(1→0,0→1), genuinely distinct nonnormalised coordinates; use m=3. For
  noncommuting base composition a discrete-2-cell S3 base is a modest first fixture; to exercise
  order on nonidentity horizontal 2-cells too, use an appropriate small noncommutative
  action/2-groupoid (avoid a brute-force quartic validation of a huge indiscrete table). Keep the
  expected read lists independently hand-derived. These are proposed constructions, not checked
  results". Item 4, l. 11: "Thus the mathematical count m^3 for every positive m follows by
  taking residues of the solved expressions and the free tuple reconstruction. Export this count
  using the generic admitted_values_of_parametrisation from #543 once integrated". Item 5, l. 13:
  "the general positive-modulus count gcd(2,m) is a useful short follow-up". Item 3, l. 9:
  "Repeating the enumeration with the one defective arrow image gives 3 solutions … which remains
  unformalized as a Lean count".
- The review of #543 (review 6172297401): item 4, l. 11: "Add a partial-branch fixture with a
  missing well-range tuple due to fibre mismatch, and a selected coordinate genuinely aliasing a
  selector in a Valid lookup (current aliasedLookup also contains the forbidden output
  self-read)." Item 7, l. 17: "Independent small enumeration of the normalized C3 cocycle
  equations over all 81 four-coordinate assignments gives nine solutions, exactly three of the
  form [s,2s,2s,s] modulo 3 … Recommend exporting that exact image/fibre enumeration as a small
  follow-up, together with the nine-lift list or hom equivalence on admitted codes." Item 1, l. 5:
  "The extra validConstraint excludes precisely tuples without a listed row".
- H8-15 (#58 record 7342327667), §b, ll. 17, 20, 22, 23 and 24: the setting and the naturality,
  compositor naturality, associativity and horizontal laws, as #540 transcribes them, from which
  the hand rows are derived.
- `CaseTyped.CentralLaws` (#540), `CaseTyped.CentralTables` (#544), `CaseTyped.Selectors` and
  `CaseTyped.CentralRestriction` (#543): the tables, the generators and their readings, the
  validation and the strict laws, the lookups and the maps of tables, the fixtures
  `CentralTables.indiscrete` and `CentralTables.defective`, `CentralLaws.fixtureOne` and
  `CentralLaws.fixtureTwo`, `CentralRestriction.fixtureOneUnit` and
  `CentralRestriction.fixtureTwoTrivial`.

**What is not claimed.**
- Any proof in this module.
- That the new tables are more than `WellFormed` and `StrictLaws` say: that they present a
  strict 2-groupoid with a strict action is this presentation's reading, as in #544, and is
  compared with no formal definition. No bundled structure of validated tables, and no category
  of tables, is defined.
- That the hand rows are the only rows that matter: they are the rows that close the two blind
  spots that #544 found, and the other instances are counted, not written out.
- Any comparison with total pseudofunctors, with the reproduction's total system or with H8-13.
- Anything beyond the cyclic `Z/m`, which is called no field: no rank or nullity argument is
  used, and the reading as records over the group `Z/m` is for `m > 0`.
- That "distinct forms" means anything but distinct normal forms that are not zero; no count of
  distinct forms is stated here.
- That a lookup's rows are the tuples that an interpretation would call well-typed: a selector
  tuple with no row is rejected by supply, and no typing of tuples is checked against an
  interpretation. (h) states why its four tuples are omitted, from the tables; that is a fact
  about the tables, not a check that the lookup performs.
- Minimality of anything; anything about dependent or higher types, identity types or
  univalence.

**Choices made here,** where the sources leave something open.
- *The numbering*, as in #540 and #544: a 1-cell, 2-cell, point or arrow is a number; the arrow
  `x → y` of a pair groupoid on three points is `3x + y`; the 2-cell `u ⇒ u′` of an indiscrete
  hom groupoid on three 1-cells is `3u + u′`.
- *`S3` is the permutations `x ↦ εx + t` of `0`, `1` and `2`*: the 1-cell is `t` when `ε = 1`
  and `3 + t` when `ε = −1`, and `w` after `u` is the composite permutation. It acts on `B(V4)` by
  permuting the three arrows that are no identity as it permutes `0`, `1` and `2`; every such
  permutation is an automorphism of `V4`, and the action is faithful, so the strict laws fix the
  order of the table of composites, `A_(wu) = A_w A_u`.
- *Why `B(V4)` and not the pair groupoid on three points*: with that fibre the table has 117
  coordinates and 1395 instances, and the kernel's evaluation of its counts did not end within
  four and a half minutes, at 14 GB of memory; with `B(V4)` it has 49 and 586, below (a)'s 54
  and 729, whose evaluation takes under a minute. The brief asks that the tables stay within a
  few minutes of the kernel's evaluation.
- *The horizontal part of (b) is a 2-group of six 2-cells*: the brief's "small noncommutative
  action", a strict 2-group whose horizontal composite is the group `S3`, presented as `C3 ⋊ C2`.
  Its interchange law is a check over `6^4` quadruples, not over a large indiscrete table.
- *The rows of (a)* are all nine arrows at the two 2-cells `e ⇒ s` and `s ⇒ e`, as #544's rows
  were all arrows at its two such 2-cells; *the rows of (b)* are all four arrows at the two orders
  of one pair of 1-cells that do not commute, `1` and `3`, all eight triples of those two, and
  all sixteen pairs of 2-cells of the 2-group that are no identity.
- *(h) is not at fixture 1's own tables*, which have one object: there every arrow lies over the
  source of every 1-cell, and no in-range tuple can be omitted for that reason. Its tables are
  fixture 1's with a second object whose fibre is empty, `secondObject`: the review of #544
  (item 1) asks that no fibre be required to be inhabited. Their coordinates and constraints are
  fixture 1's, which the fixture states, so the endpoint shape is fixture 1's but for the size of
  the selector `u`.
- *(f) and (g) count admitted values*, the codes, of the unrestricted fixture: the fibre of the
  restriction over a record is a list of admitted values without repetition.

**Choice.** No declaration of this module uses `Classical.choice`: the definitions are
computations on lists and numbers, and the statements are `Prop`s.

**Ledger** (plan §4). Scope: base. Supplied here: nothing that is not data. Generated here,
stated here and proved in `CaseTyped.CentralFixtureProofs` (lean proved), not a target row,
since in the base scope target rows stand only in `CaseTyped.Targets`:
`centralFixtures_doubleZeros` (G1.rel, given L.encoding). Calibration: the tables, the hand
rows, the lists, the lookups and the shapes (L.encoding, the shapes S0.sorts; lean target, as
#540's fixture data), and the fixtures (G1.rel, given S0.* and L.encoding, the tables' validity
given L.encoding alone; lean proved), proved in `CaseTyped.CentralFixtureCalibration`.

**Imports.** `CaseTyped.CentralTables`, for the validation, the strict laws, the readings and
#544's fixtures, and through it `CaseTyped.CentralLaws`; `CaseTyped.CentralRestriction`, for the
maps of tables and #543's two restricted fixtures; `CaseTyped.Selectors`, for the lookups and the
endpoint shape. No proof module and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralFixtures

open CentralLaws CentralTables Selectors CentralRestriction

/-! ## 1 (a). The sign of the naturality law's two `c` (the review of #544, item 6) -/

/-- **`C3` with indiscrete 2-cells, acting by translation on the pair groupoid on three points**
(calibration; ledger L.encoding; the review of #544, review 6172458328, item 6: "C3 with
indiscrete 2-cells and translation on the three-point pair groupoid … use m=3"), at the modulus
`m`: one object; the 1-cells `e = 0`, `s = 1` and `s² = 2`, composed by addition in `C3`; one
2-cell for each ordered pair of 1-cells, `u ⇒ u′` being the number `3u + u′`, so that `e ⇒ s` is
`1`, `s ⇒ e` is `3`, and `0`, `4` and `8` are the identities; the vertical composite of `u ⇒ u′`
and `u′ ⇒ u″` is `u ⇒ u″`, and the horizontal composite of `w ⇒ w′` and `u ⇒ u′` is
`w + u ⇒ w′ + u′`. The fibre is the pair groupoid on the points `0`, `1` and `2`, the arrow
`x → y` being `3x + y`; the 1-cell `u` sends `x` to `x + u`, and the component of `u ⇒ u′` at `x`
is the one arrow from `x + u` to `x + u′`. The two composite tables of 2-cells and of arrows hold
the same formula at the pairs that are not composable; no law reads them there. -/
def translation (m : Nat) : Tables where
  modulus := m
  cells1 := 3
  cells2 := 9
  points := 3
  arrows := 9
  sources1 := [0, 0, 0]
  targets1 := [0, 0, 0]
  identities1 := [0]
  composites1 := [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
  sources2 := [0, 0, 0, 1, 1, 1, 2, 2, 2]
  targets2 := [0, 1, 2, 0, 1, 2, 0, 1, 2]
  identities2 := [0, 4, 8]
  verticals := [[0, 0, 0, 3, 3, 3, 6, 6, 6], [1, 1, 1, 4, 4, 4, 7, 7, 7],
    [2, 2, 2, 5, 5, 5, 8, 8, 8], [0, 0, 0, 3, 3, 3, 6, 6, 6], [1, 1, 1, 4, 4, 4, 7, 7, 7],
    [2, 2, 2, 5, 5, 5, 8, 8, 8], [0, 0, 0, 3, 3, 3, 6, 6, 6], [1, 1, 1, 4, 4, 4, 7, 7, 7],
    [2, 2, 2, 5, 5, 5, 8, 8, 8]]
  horizontals := [[0, 1, 2, 3, 4, 5, 6, 7, 8], [1, 2, 0, 4, 5, 3, 7, 8, 6],
    [2, 0, 1, 5, 3, 4, 8, 6, 7], [3, 4, 5, 6, 7, 8, 0, 1, 2], [4, 5, 3, 7, 8, 6, 1, 2, 0],
    [5, 3, 4, 8, 6, 7, 2, 0, 1], [6, 7, 8, 0, 1, 2, 3, 4, 5], [7, 8, 6, 1, 2, 0, 4, 5, 3],
    [8, 6, 7, 2, 0, 1, 5, 3, 4]]
  bases := [0, 0, 0]
  sources := [0, 0, 0, 1, 1, 1, 2, 2, 2]
  targets := [0, 1, 2, 0, 1, 2, 0, 1, 2]
  identities := [0, 4, 8]
  composites := [[0, 0, 0, 3, 3, 3, 6, 6, 6], [1, 1, 1, 4, 4, 4, 7, 7, 7],
    [2, 2, 2, 5, 5, 5, 8, 8, 8], [0, 0, 0, 3, 3, 3, 6, 6, 6], [1, 1, 1, 4, 4, 4, 7, 7, 7],
    [2, 2, 2, 5, 5, 5, 8, 8, 8], [0, 0, 0, 3, 3, 3, 6, 6, 6], [1, 1, 1, 4, 4, 4, 7, 7, 7],
    [2, 2, 2, 5, 5, 5, 8, 8, 8]]
  pointImages := [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
  arrowImages := [[0, 1, 2, 3, 4, 5, 6, 7, 8], [4, 5, 3, 7, 8, 6, 1, 2, 0],
    [8, 6, 7, 2, 0, 1, 5, 3, 4]]
  components := [[0, 4, 8], [1, 5, 6], [2, 3, 7], [3, 7, 2], [4, 8, 0], [5, 6, 1], [6, 1, 5],
    [7, 2, 3], [8, 0, 4]]

/-- **The coordinates of `translation`, written by hand** (calibration; ledger L.encoding): the
twelve composable pairs of arrows that are no identity, `k` first; `b_u(h)` for the two 1-cells
that are no identity and the six arrows that are no identity; `t_(w,u)(a)` for the four pairs of
1-cells that are no identity and the three points; and `z_θ(a)` for the six 2-cells that are no
identity and the three points: 12 + 12 + 12 + 18 = 54, in #540's order. [hand] -/
def translationCoordinates : List Unknown :=
  [.c 1 3, .c 1 6, .c 2 3, .c 2 6, .c 3 1, .c 3 7, .c 5 1, .c 5 7, .c 6 2, .c 6 5, .c 7 2,
    .c 7 5] ++
  ([1, 2].flatMap fun u => [1, 2, 3, 5, 6, 7].map fun h => Unknown.b u h) ++
  ([1, 2].flatMap fun w => [1, 2].flatMap fun u => (List.range 3).map fun a => Unknown.t w u a) ++
  ([1, 2, 3, 5, 6, 7].flatMap fun θ => (List.range 3).map fun a => Unknown.z θ a)

/-- **The naturality law at `e ⇒ s` and at `s ⇒ e`, written out by hand** (calibration; ledger
L.encoding; H8-15b, l. 20: "b_u'(h)−b_u(h)=zθ(b)−zθ(a)+c_y(α_b,Au h)−c_y(Au' h,α_a), h:a→b"): for
each of the two 2-cells and each of the nine arrows, the index `(θ, h)`; the six unknowns that the
equation names there, in its order, `b_u′(h)`, `b_u(h)`, `z_θ(b)`, `z_θ(a)`, `c(α_b, A_u h)` and
`c(A_u′ h, α_a)`; and the equation's left side less its right side on the 54 coordinates of
`translationCoordinates`, the normalised unknowns left out and nothing else simplified. [hand,
derived before any evaluation of the generator at these tables]

At `θ = e ⇒ s`, `u = e` and `u′ = s`, with components `α_x = (x → x + 1)`: for `h : x → y`,
`c(α_y, A_e h)` is `c(y → y + 1, x → y)` and `c(A_s h, α_x)` is `c(x + 1 → y + 1, x → x + 1)`. They
are one unknown when `y = x + 1`, and two coordinates when `y = x + 2`: at `0 → 2`, `1 → 0` and
`2 → 1`. At `0 → 2` they are the review's `c(2 → 0, 0 → 2)` and `c(1 → 0, 0 → 1)`.

At `θ = s ⇒ e`, `u = s` and `u′ = e`, with components `α_x = (x + 1 → x)`: the two `c` are one
unknown when `y = x + 2`, and two coordinates when `y = x + 1`: at `0 → 1`, `1 → 2` and `2 → 0`.

At an identity arrow every `b` and `c` is normalised, and the two `z` are one slot. -/
def translationNaturality : List ((Nat × Nat) × List Unknown × Form) :=
  [((1, 0), [.b 1 0, .b 0 0, .z 1 0, .z 1 0, .c 1 0, .c 4 1], ⟨[(36, -1), (36, 1)], 0⟩),
    ((1, 1), [.b 1 1, .b 0 1, .z 1 1, .z 1 0, .c 5 1, .c 5 1],
      ⟨[(12, 1), (37, -1), (36, 1), (6, -1), (6, 1)], 0⟩),
    ((1, 2), [.b 1 2, .b 0 2, .z 1 2, .z 1 0, .c 6 2, .c 3 1],
      ⟨[(13, 1), (38, -1), (36, 1), (8, -1), (4, 1)], 0⟩),
    ((1, 3), [.b 1 3, .b 0 3, .z 1 0, .z 1 1, .c 1 3, .c 7 5],
      ⟨[(14, 1), (36, -1), (37, 1), (0, -1), (11, 1)], 0⟩),
    ((1, 4), [.b 1 4, .b 0 4, .z 1 1, .z 1 1, .c 5 4, .c 8 5], ⟨[(37, -1), (37, 1)], 0⟩),
    ((1, 5), [.b 1 5, .b 0 5, .z 1 2, .z 1 1, .c 6 5, .c 6 5],
      ⟨[(15, 1), (38, -1), (37, 1), (9, -1), (9, 1)], 0⟩),
    ((1, 6), [.b 1 6, .b 0 6, .z 1 0, .z 1 2, .c 1 6, .c 1 6],
      ⟨[(16, 1), (36, -1), (38, 1), (1, -1), (1, 1)], 0⟩),
    ((1, 7), [.b 1 7, .b 0 7, .z 1 1, .z 1 2, .c 5 7, .c 2 6],
      ⟨[(17, 1), (37, -1), (38, 1), (7, -1), (3, 1)], 0⟩),
    ((1, 8), [.b 1 8, .b 0 8, .z 1 2, .z 1 2, .c 6 8, .c 0 6], ⟨[(38, -1), (38, 1)], 0⟩),
    ((3, 0), [.b 0 0, .b 1 0, .z 3 0, .z 3 0, .c 3 4, .c 0 3], ⟨[(42, -1), (42, 1)], 0⟩),
    ((3, 1), [.b 0 1, .b 1 1, .z 3 1, .z 3 0, .c 7 5, .c 1 3],
      ⟨[(12, -1), (43, -1), (42, 1), (11, -1), (0, 1)], 0⟩),
    ((3, 2), [.b 0 2, .b 1 2, .z 3 2, .z 3 0, .c 2 3, .c 2 3],
      ⟨[(13, -1), (44, -1), (42, 1), (2, -1), (2, 1)], 0⟩),
    ((3, 3), [.b 0 3, .b 1 3, .z 3 0, .z 3 1, .c 3 7, .c 3 7],
      ⟨[(14, -1), (42, -1), (43, 1), (5, -1), (5, 1)], 0⟩),
    ((3, 4), [.b 0 4, .b 1 4, .z 3 1, .z 3 1, .c 7 8, .c 4 7], ⟨[(43, -1), (43, 1)], 0⟩),
    ((3, 5), [.b 0 5, .b 1 5, .z 3 2, .z 3 1, .c 2 6, .c 5 7],
      ⟨[(15, -1), (44, -1), (43, 1), (3, -1), (7, 1)], 0⟩),
    ((3, 6), [.b 0 6, .b 1 6, .z 3 0, .z 3 2, .c 3 1, .c 6 2],
      ⟨[(16, -1), (42, -1), (44, 1), (4, -1), (8, 1)], 0⟩),
    ((3, 7), [.b 0 7, .b 1 7, .z 3 1, .z 3 2, .c 7 2, .c 7 2],
      ⟨[(17, -1), (43, -1), (44, 1), (10, -1), (10, 1)], 0⟩),
    ((3, 8), [.b 0 8, .b 1 8, .z 3 2, .z 3 2, .c 2 0, .c 8 2], ⟨[(44, -1), (44, 1)], 0⟩)]

/-- **(a) The translation tables are well-formed and satisfy the strict laws** (calibration;
ledger G1.rel, given L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixtureTranslationValid_holds`; the review of #544, item 6): at every modulus,
#544's two checks, apart: `WellFormed`, the lengths, the ranges and the incidence, and
`StrictLaws`, the six groups. *Checked*, by the kernel's evaluation of the two tests; neither is
a consequence of the other. -/
def fixtureTranslationValid : Prop :=
  ∀ m : Nat, WellFormed (translation m) ∧ StrictLaws (translation m)

/-- **(a) The translation tables, counted** (calibration; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixtureTranslationCounts_holds`): at `m = 3`, *equalities of lists and of
numbers*, each computed by the kernel. New numbers, with no reference.
- The coordinates are `translationCoordinates`, 54 [hand].
- The instances by family: 81 of each of the first six families and 243 horizontal ones, in all
  729 [hand].
- The instances whose form is not the zero form in `Z/3`, by family: 24, 24, 36, 36, 24, 24 and
  180, in all 348; and the largest scope, 7 [Lean; found by evaluation, after the hand rows
  were fixed].
  The 36 naturality instances are those at the six 2-cells that are no identity and the six
  arrows that are no identity [hand]. -/
def fixtureTranslationCounts : Prop :=
  (translation 3).coordinates = translationCoordinates ∧
  (translation 3).coordinates.length = 54 ∧
  (translation 3).instanceCounts = [81, 81, 81, 81, 81, 81, 243] ∧
  (translation 3).constraints.length = 729 ∧
  (translation 3).nonzeroCounts = [24, 24, 36, 36, 24, 24, 180] ∧
  (translation 3).largestScope = 7

/-- **(a) The sign of the naturality law's two `c`** (calibration; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixtureTranslationSign_holds`; the review of #544, item 6; H8-15b, l. 20): at
`translation 3`,
- the eighteen rows of `translationNaturality` are the instances at `e ⇒ s` and at `s ⇒ e`, the
  two 2-cells being from `e` to `s` and from `s` to `e`, each row a listed index;
- at each, *the generator reads the hand list of unknowns*, in the note's order, an equality of
  lists of unknowns; and *the instance's normal form is the hand form's*, an equality of normal
  forms in `Z/3`;
- of the twelve rows whose arrow is no identity, the two `c` of the equation, the unknowns at the
  places 4 and 5 of the list, differ at exactly six, `(e ⇒ s, 0 → 2)`, `(e ⇒ s, 1 → 0)`,
  `(e ⇒ s, 2 → 1)`, `(s ⇒ e, 0 → 1)`, `(s ⇒ e, 1 → 2)` and `(s ⇒ e, 2 → 0)`, and there they are two
  coordinates; at the six others they are one unknown, as at every such row of #544's example.
  At an identity arrow they are two unknowns, both normalised;
- at those six rows the normal form keeps their difference with its sign: the coefficient of
  `c(α_b, A_u h)` is `2`, that is `−1`, and that of `c(A_u′ h, α_a)` is `1` (the normal forms
  written out);
- and at `(e ⇒ s, 0 → 2)` the form with the two `c` exchanged has another normal form.

If a generated form disagreed with the hand form, that would be a finding about #540's reading
of the note. -/
def fixtureTranslationSign : Prop :=
  (translationNaturality.map fun p => p.1) =
    [1, 3].flatMap (fun θ => (List.range 9).map fun h => (θ, h)) ∧
  (translation 3).src2 1 = 0 ∧ (translation 3).tgt2 1 = 1 ∧ (translation 3).src2 3 = 1 ∧
  (translation 3).tgt2 3 = 0 ∧
  (∀ p ∈ translationNaturality, p.1 ∈ (translation 3).naturalityIndices ∧
    (naturalityReading (translation 3) p.1.1 p.1.2).unknowns = p.2.1 ∧
    ((translation 3).naturalityForm p.1.1 p.1.2).normal 3 = p.2.2.normal 3) ∧
  ((translationNaturality.filter fun p => !(translation 3).isIdent p.1.2 &&
    decide (p.2.1.getD 4 (.c 0 0) ≠ p.2.1.getD 5 (.c 0 0))).map fun p => p.1) =
      [(1, 2), (1, 3), (1, 7), (3, 1), (3, 5), (3, 6)] ∧
  (∀ p ∈ translationNaturality, (translation 3).isIdent p.1.2 = false →
    p.2.1.getD 4 (.c 0 0) ≠ p.2.1.getD 5 (.c 0 0) →
      p.2.1.getD 4 (.c 0 0) ∈ (translation 3).coordinates ∧
        p.2.1.getD 5 (.c 0 0) ∈ (translation 3).coordinates) ∧
  ((translation 3).naturalityForm 1 2).normal 3 =
    ⟨[(4, 1), (8, 2), (13, 1), (36, 1), (38, 2)], 0⟩ ∧
  ((translation 3).naturalityForm 1 3).normal 3 =
    ⟨[(0, 2), (11, 1), (14, 1), (36, 2), (37, 1)], 0⟩ ∧
  ((translation 3).naturalityForm 1 7).normal 3 =
    ⟨[(3, 1), (7, 2), (17, 1), (37, 2), (38, 1)], 0⟩ ∧
  ((translation 3).naturalityForm 3 1).normal 3 =
    ⟨[(0, 1), (11, 2), (12, 2), (42, 1), (43, 2)], 0⟩ ∧
  ((translation 3).naturalityForm 3 5).normal 3 =
    ⟨[(3, 2), (7, 1), (15, 2), (43, 1), (44, 2)], 0⟩ ∧
  ((translation 3).naturalityForm 3 6).normal 3 =
    ⟨[(4, 2), (8, 1), (16, 2), (42, 2), (44, 1)], 0⟩ ∧
  ((translation 3).naturalityForm 1 2).normal 3 ≠
    (⟨[(13, 1), (38, -1), (36, 1), (4, -1), (8, 1)], 0⟩ : Form).normal 3

/-! ## 1 (b). The order of composition (the review of #544, item 6) -/

/-- **`S3` with discrete 2-cells, acting faithfully on `B(V4)`** (calibration; ledger L.encoding;
the review of #544, item 6: "For noncommuting base composition a discrete-2-cell S3 base is a
modest first fixture"), at the modulus `m`: one object; the six 1-cells are the permutations
`x ↦ εx + t` of `0`, `1` and `2`, the number `t` for `ε = 1` and `3 + t` for `ε = −1`, so that
`0` is the identity, `1` and `2` are the rotations and `3`, `4` and `5` the reflections; `w` after
`u` is the composite permutation, so that `1` after `3` is `4` and `3` after `1` is `5`. The
2-cells are discrete, the identity of each 1-cell, numbered as it; their vertical composite is the
2-cell itself, and their horizontal composite the identity of the composite 1-cell. The fibre is
`B(V4)`: one point, and the four arrows of the Klein four-group, `0` the identity, composed by
`k ⊕ h`, the exclusive or of their bits; `σ` sends the arrow `h ≥ 1` to `σ(h − 1) + 1`, an
automorphism of `V4`, so that the action is faithful; and the component of the identity of `σ`
is the identity arrow. The vertical table holds the same formula at the pairs that are not
composable; no law reads it there. -/
def symmetric (m : Nat) : Tables where
  modulus := m
  cells1 := 6
  cells2 := 6
  points := 1
  arrows := 4
  sources1 := [0, 0, 0, 0, 0, 0]
  targets1 := [0, 0, 0, 0, 0, 0]
  identities1 := [0]
  composites1 := [[0, 1, 2, 3, 4, 5], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], [3, 5, 4, 0, 2, 1],
    [4, 3, 5, 1, 0, 2], [5, 4, 3, 2, 1, 0]]
  sources2 := [0, 1, 2, 3, 4, 5]
  targets2 := [0, 1, 2, 3, 4, 5]
  identities2 := [0, 1, 2, 3, 4, 5]
  verticals := [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5],
    [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]]
  horizontals := [[0, 1, 2, 3, 4, 5], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], [3, 5, 4, 0, 2, 1],
    [4, 3, 5, 1, 0, 2], [5, 4, 3, 2, 1, 0]]
  bases := [0]
  sources := [0, 0, 0, 0]
  targets := [0, 0, 0, 0]
  identities := [0]
  composites := [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]
  pointImages := [[0], [0], [0], [0], [0], [0]]
  arrowImages := [[0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 1, 3, 2], [0, 2, 1, 3],
    [0, 3, 2, 1]]
  components := [[0], [0], [0], [0], [0], [0]]

/-- **The coordinates of `symmetric`, written by hand** (calibration; ledger L.encoding): `c(k, h)`
for the nine pairs of arrows that are no identity, `k` first; `b_u(h)` for the five 1-cells that
are no identity and the three arrows that are no identity; and `t_(w,u)` at the point for the
twenty-five pairs of such 1-cells: 9 + 15 + 25 = 49, in #540's order. No `z`: every 2-cell is an
identity. So `b_u(h)` is the coordinate `9 + 3(u − 1) + (h − 1)`, and `t_(w,u)` at the point is
`24 + 5(w − 1) + (u − 1)`. [hand] -/
def symmetricCoordinates : List Unknown :=
  ([1, 2, 3].flatMap fun k => [1, 2, 3].map fun h => Unknown.c k h) ++
  ([1, 2, 3, 4, 5].flatMap fun u => [1, 2, 3].map fun h => Unknown.b u h) ++
  ([1, 2, 3, 4, 5].flatMap fun w => [1, 2, 3, 4, 5].map fun u => Unknown.t w u 0)

/-- **The compositor naturality law at `(1, 3)` and at `(3, 1)`, written out by hand**
(calibration; ledger L.encoding; H8-15b, l. 22: "b_wu(h)−b_u(h)−b_w(Au h)=t(w,u,a)−t(w,u,b)"): for
the two orders of the 1-cells `1` (`x ↦ x + 1`) and `3` (`x ↦ −x`), which do not commute, and each
of the four arrows, the index `(w, u, h)`; the five unknowns that the equation names there, in its
order, `b_wu(h)`, `b_u(h)`, `b_w(A_u h)`, `t_(w,u)(a)` and `t_(w,u)(b)` for `h : a → b`; and the
equation's left side less its right side on the 49 coordinates, the normalised unknowns left out
and nothing else simplified. [hand, derived before any evaluation of the generator at these
tables]

`wu` is `w` after `u`: `4` at `(1, 3)` and `5` at `(3, 1)`. So the first unknown is `b_4(h)` at
the first four rows and `b_5(h)` at the last four. With one point, the two `t` are one slot; at
the identity arrow every `b` is normalised. -/
def symmetricCompositor : List ((Nat × Nat × Nat) × List Unknown × Form) :=
  [((1, 3, 0), [.b 4 0, .b 3 0, .b 1 0, .t 1 3 0, .t 1 3 0], ⟨[(26, -1), (26, 1)], 0⟩),
    ((1, 3, 1), [.b 4 1, .b 3 1, .b 1 1, .t 1 3 0, .t 1 3 0],
      ⟨[(18, 1), (15, -1), (9, -1), (26, -1), (26, 1)], 0⟩),
    ((1, 3, 2), [.b 4 2, .b 3 2, .b 1 3, .t 1 3 0, .t 1 3 0],
      ⟨[(19, 1), (16, -1), (11, -1), (26, -1), (26, 1)], 0⟩),
    ((1, 3, 3), [.b 4 3, .b 3 3, .b 1 2, .t 1 3 0, .t 1 3 0],
      ⟨[(20, 1), (17, -1), (10, -1), (26, -1), (26, 1)], 0⟩),
    ((3, 1, 0), [.b 5 0, .b 1 0, .b 3 0, .t 3 1 0, .t 3 1 0], ⟨[(34, -1), (34, 1)], 0⟩),
    ((3, 1, 1), [.b 5 1, .b 1 1, .b 3 2, .t 3 1 0, .t 3 1 0],
      ⟨[(21, 1), (9, -1), (16, -1), (34, -1), (34, 1)], 0⟩),
    ((3, 1, 2), [.b 5 2, .b 1 2, .b 3 3, .t 3 1 0, .t 3 1 0],
      ⟨[(22, 1), (10, -1), (17, -1), (34, -1), (34, 1)], 0⟩),
    ((3, 1, 3), [.b 5 3, .b 1 3, .b 3 1, .t 3 1 0, .t 3 1 0],
      ⟨[(23, 1), (11, -1), (15, -1), (34, -1), (34, 1)], 0⟩)]

/-- **The associativity law at the triples of the 1-cells `1` and `3`, written out by hand**
(calibration; ledger L.encoding; H8-15b, l. 23: "t(w,u,a)+t(v,wu,a)=t(v,w,Au a)+t(vw,u,a)"): for
the eight triples `(v, w, u)` of `1` and `3`, at the point, the index `(v, w, u, 0)`; the four
unknowns that the equation names there, in its order, `t_(w,u)(a)`, `t_(v,wu)(a)`,
`t_(v,w)(A_u a)` and `t_(vw,u)(a)`; and the equation's left side less its right side on the 49
coordinates, the normalised unknowns left out. [hand, derived before any evaluation of the
generator at these tables]

`1` after `1` is `2`, `1` after `3` is `4`, `3` after `1` is `5`, and `3` after `3` is the
identity `0`, at which every `t` is normalised. At `(1, 3, 1)`, `wu` is `5` and `vw` is `4`; at
`(3, 1, 3)`, `wu` is `4` and `vw` is `5`. Read in the other order, each would be the other. -/
def symmetricAssociativity : List ((Nat × Nat × Nat × Nat) × List Unknown × Form) :=
  [((1, 1, 1, 0), [.t 1 1 0, .t 1 2 0, .t 1 1 0, .t 2 1 0],
      ⟨[(24, 1), (25, 1), (24, -1), (29, -1)], 0⟩),
    ((1, 1, 3, 0), [.t 1 3 0, .t 1 4 0, .t 1 1 0, .t 2 3 0],
      ⟨[(26, 1), (27, 1), (24, -1), (31, -1)], 0⟩),
    ((1, 3, 1, 0), [.t 3 1 0, .t 1 5 0, .t 1 3 0, .t 4 1 0],
      ⟨[(34, 1), (28, 1), (26, -1), (39, -1)], 0⟩),
    ((1, 3, 3, 0), [.t 3 3 0, .t 1 0 0, .t 1 3 0, .t 4 3 0], ⟨[(36, 1), (26, -1), (41, -1)], 0⟩),
    ((3, 1, 1, 0), [.t 1 1 0, .t 3 2 0, .t 3 1 0, .t 5 1 0],
      ⟨[(24, 1), (35, 1), (34, -1), (44, -1)], 0⟩),
    ((3, 1, 3, 0), [.t 1 3 0, .t 3 4 0, .t 3 1 0, .t 5 3 0],
      ⟨[(26, 1), (37, 1), (34, -1), (46, -1)], 0⟩),
    ((3, 3, 1, 0), [.t 3 1 0, .t 3 5 0, .t 3 3 0, .t 0 1 0], ⟨[(34, 1), (38, 1), (36, -1)], 0⟩),
    ((3, 3, 3, 0), [.t 3 3 0, .t 3 0 0, .t 3 3 0, .t 0 3 0], ⟨[(36, 1), (36, -1)], 0⟩)]

/-- **(b) The `S3` tables are well-formed and satisfy the strict laws** (calibration; ledger
G1.rel, given L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixtureSymmetricValid_holds`): at every modulus, `WellFormed` and, apart,
`StrictLaws`. *Checked*, by the kernel's evaluation of the two tests. The action being faithful,
`ActionStrict`'s clause `A_(wu) = A_w A_u` holds of the table of composites in this order, and
would fail of it with its arguments exchanged [hand; not stated]. -/
def fixtureSymmetricValid : Prop :=
  ∀ m : Nat, WellFormed (symmetric m) ∧ StrictLaws (symmetric m)

/-- **(b) The `S3` tables, counted** (calibration; ledger G1.rel, given S0.* and L.encoding;
proved in `CaseTyped.CentralFixtureCalibration`: `CentralFixtures.fixtureSymmetricCounts_holds`):
at `m = 3`, *equalities of lists and of numbers*, each computed by the kernel. New numbers, with
no reference.
- The coordinates are `symmetricCoordinates`, 49 [hand].
- The instances by family: 64, 96, 24, 6, 144, 216 and 36, in all 586 [hand].
- The instances whose form is not the zero form in `Z/3`, by family: 24, 45, 0, 0, 75, 122 and
  0, in all 266; and the largest scope, 5 [Lean; found by evaluation, after the hand rows
  were fixed].
  The naturality, vertical and horizontal instances are the zero form, every 2-cell being an
  identity [hand]: the horizontal composite is not reached at 2-cells that are no identity here,
  which is why `semidirect` follows. -/
def fixtureSymmetricCounts : Prop :=
  (symmetric 3).coordinates = symmetricCoordinates ∧
  (symmetric 3).coordinates.length = 49 ∧
  (symmetric 3).instanceCounts = [64, 96, 24, 6, 144, 216, 36] ∧
  (symmetric 3).constraints.length = 586 ∧
  (symmetric 3).nonzeroCounts = [24, 45, 0, 0, 75, 122, 0] ∧
  (symmetric 3).largestScope = 5

/-- **(b) The order of the composite of 1-cells** (calibration; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixtureSymmetricOrder_holds`; the review of #544, item 6; H8-15b, ll. 22 and 23):
at `symmetric 3`,
- *the composite depends on the order of its arguments*: `1` after `3` is `4`, and `3` after `1`
  is `5`, an equality of cells each;
- the eight rows of `symmetricCompositor` are the compositor naturality instances at `(1, 3)` and
  `(3, 1)`, at the four arrows, and the eight rows of `symmetricAssociativity` the associativity
  instances at the eight triples of `1` and `3`, at the point; each a listed index;
- at each, *the generator reads the hand list of unknowns*, an equality of lists of unknowns, and
  *the instance's normal form is the hand form's*, an equality of normal forms in `Z/3`;
- the hand lists read `b_4` at `(1, 3)` and `b_5` at `(3, 1)`, at the three arrows that are no
  identity, and `t_(1,5)`, `t_(4,1)`, `t_(3,4)` and `t_(5,3)` at `(1, 3, 1)` and `(3, 1, 3)`, all
  coordinates: so a generator that read the composite's arguments in the other order would read
  `b_5` for `b_4`, and the like, other coordinates.

If a generated form disagreed with the hand form, that would be a finding about #540's reading
of the note. -/
def fixtureSymmetricOrder : Prop :=
  (symmetric 3).comp1 1 3 = 4 ∧ (symmetric 3).comp1 3 1 = 5 ∧
  (symmetric 3).comp1 1 3 ≠ (symmetric 3).comp1 3 1 ∧
  (symmetricCompositor.map fun p => p.1) =
    [(1, 3), (3, 1)].flatMap (fun p => (List.range 4).map fun h => (p.1, p.2, h)) ∧
  (∀ p ∈ symmetricCompositor, p.1 ∈ (symmetric 3).compositorIndices ∧
    (compositorReading (symmetric 3) p.1.1 p.1.2.1 p.1.2.2).unknowns = p.2.1 ∧
    ((symmetric 3).compositorForm p.1.1 p.1.2.1 p.1.2.2).normal 3 = p.2.2.normal 3) ∧
  (symmetricAssociativity.map fun p => p.1) =
    [1, 3].flatMap (fun v => [1, 3].flatMap fun w => [1, 3].map fun u => (v, w, u, 0)) ∧
  (∀ p ∈ symmetricAssociativity, p.1 ∈ (symmetric 3).associativityIndices ∧
    (associativityReading (symmetric 3) p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2).unknowns = p.2.1 ∧
    ((symmetric 3).associativityForm p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2).normal 3 =
      p.2.2.normal 3) ∧
  (∀ h ∈ [1, 2, 3], (symmetric 3).isIdent h = false ∧
    Unknown.b 4 h ∈ (symmetric 3).coordinates ∧ Unknown.b 5 h ∈ (symmetric 3).coordinates) ∧
  Unknown.t 1 5 0 ∈ (symmetric 3).coordinates ∧ Unknown.t 1 4 0 ∈ (symmetric 3).coordinates ∧
  Unknown.t 4 1 0 ∈ (symmetric 3).coordinates ∧ Unknown.t 5 1 0 ∈ (symmetric 3).coordinates ∧
  Unknown.t 3 4 0 ∈ (symmetric 3).coordinates ∧ Unknown.t 3 5 0 ∈ (symmetric 3).coordinates ∧
  Unknown.t 5 3 0 ∈ (symmetric 3).coordinates ∧ Unknown.t 4 3 0 ∈ (symmetric 3).coordinates

/-- **A strict 2-group whose horizontal composite does not commute, acting on `BC3`**
(calibration; ledger L.encoding; the review of #544, item 6: "to exercise order on nonidentity
horizontal 2-cells too, use an appropriate small noncommutative action/2-groupoid"), at the
modulus `m`: one object; the 1-cells `e = 0` and `s = 1`, composed as `C2`; the 2-cells are the
pairs `(h, g)` of `h` in `C3` and a 1-cell `g`, numbered `3g + h`, each an automorphism of `g`;
the vertical composite of two automorphisms of `g` adds their `h`, and the horizontal composite is
`(h₁, g₁) * (h₂, g₂) = (h₁ + (−1)^g₁ h₂, g₁ + g₂)`, the group `C3 ⋊ C2`, which is `S3`. The fibre
is `BC3`: one point, and the three arrows of `C3`, composed by addition; `e` acts as the identity
and `s` as the inversion, and the component of `(h, g)` at the point is the arrow `h`. The
vertical table holds the same formula at the pairs that are not composable; no law reads it
there. -/
def semidirect (m : Nat) : Tables where
  modulus := m
  cells1 := 2
  cells2 := 6
  points := 1
  arrows := 3
  sources1 := [0, 0]
  targets1 := [0, 0]
  identities1 := [0]
  composites1 := [[0, 1], [1, 0]]
  sources2 := [0, 0, 0, 1, 1, 1]
  targets2 := [0, 0, 0, 1, 1, 1]
  identities2 := [0, 3]
  verticals := [[0, 1, 2, 3, 4, 5], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], [0, 1, 2, 3, 4, 5],
    [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4]]
  horizontals := [[0, 1, 2, 3, 4, 5], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], [3, 5, 4, 0, 2, 1],
    [4, 3, 5, 1, 0, 2], [5, 4, 3, 2, 1, 0]]
  bases := [0]
  sources := [0, 0, 0]
  targets := [0, 0, 0]
  identities := [0]
  composites := [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
  pointImages := [[0], [0]]
  arrowImages := [[0, 1, 2], [0, 2, 1]]
  components := [[0], [1], [2], [0], [1], [2]]

/-- **The coordinates of `semidirect`, written by hand** (calibration; ledger L.encoding): `c(k, h)`
for the four pairs of arrows that are no identity; `b_s(1)` and `b_s(2)`; `t_(s,s)` at the point;
and `z_θ` at the point for the four 2-cells that are no identity, `1`, `2`, `4` and `5`: 11, in
#540's order. [hand] -/
def semidirectCoordinates : List Unknown :=
  [.c 1 1, .c 1 2, .c 2 1, .c 2 2, .b 1 1, .b 1 2, .t 1 1 0, .z 1 0, .z 2 0, .z 4 0, .z 5 0]

/-- **The horizontal law at the pairs of 2-cells that are no identity, written out by hand**
(calibration; ledger L.encoding; H8-15b, l. 24: "let H=zη(Au' a)+zθ(a)+b_w(α_a)+c_z(β_(Au'
a),Aw α_a). Then H−t(w',u',a)=z_(η*θ)(a)−t(w,u,a)"): for the sixteen pairs `(η, θ)` of the
2-cells `1`, `2`, `4` and `5`, at the point, the index `(η, θ, 0)`; the seven unknowns that the
equation names there, in its order, `z_η(A_u′ a)`, `z_θ(a)`, `b_w(α_a)`, `c(β_(A_u′ a), A_w α_a)`,
`t(w′, u′, a)`, `z_(η*θ)(a)` and `t(w, u, a)`; and the equation's left side less its right side on
the 11 coordinates, the normalised unknowns left out and nothing else simplified. [hand, derived
before any evaluation of the generator at these tables]

The 2-cells are automorphisms, so `t(w′, u′, a)` and `t(w, u, a)` are one unknown. The horizontal
composite `η * θ` is read at `z_(η*θ)`: at `(4, 5)` it is `2`, and at `(5, 4)` it is `1`, both
2-cells that are no identity. -/
def semidirectHorizontal : List ((Nat × Nat × Nat) × List Unknown × Form) :=
  [((1, 1, 0), [.z 1 0, .z 1 0, .b 0 1, .c 1 1, .t 0 0 0, .z 2 0, .t 0 0 0],
      ⟨[(7, 1), (7, 1), (0, 1), (8, -1)], 0⟩),
    ((1, 2, 0), [.z 1 0, .z 2 0, .b 0 2, .c 1 2, .t 0 0 0, .z 0 0, .t 0 0 0],
      ⟨[(7, 1), (8, 1), (1, 1)], 0⟩),
    ((1, 4, 0), [.z 1 0, .z 4 0, .b 0 1, .c 1 1, .t 0 1 0, .z 5 0, .t 0 1 0],
      ⟨[(7, 1), (9, 1), (0, 1), (10, -1)], 0⟩),
    ((1, 5, 0), [.z 1 0, .z 5 0, .b 0 2, .c 1 2, .t 0 1 0, .z 3 0, .t 0 1 0],
      ⟨[(7, 1), (10, 1), (1, 1)], 0⟩),
    ((2, 1, 0), [.z 2 0, .z 1 0, .b 0 1, .c 2 1, .t 0 0 0, .z 0 0, .t 0 0 0],
      ⟨[(8, 1), (7, 1), (2, 1)], 0⟩),
    ((2, 2, 0), [.z 2 0, .z 2 0, .b 0 2, .c 2 2, .t 0 0 0, .z 1 0, .t 0 0 0],
      ⟨[(8, 1), (8, 1), (3, 1), (7, -1)], 0⟩),
    ((2, 4, 0), [.z 2 0, .z 4 0, .b 0 1, .c 2 1, .t 0 1 0, .z 3 0, .t 0 1 0],
      ⟨[(8, 1), (9, 1), (2, 1)], 0⟩),
    ((2, 5, 0), [.z 2 0, .z 5 0, .b 0 2, .c 2 2, .t 0 1 0, .z 4 0, .t 0 1 0],
      ⟨[(8, 1), (10, 1), (3, 1), (9, -1)], 0⟩),
    ((4, 1, 0), [.z 4 0, .z 1 0, .b 1 1, .c 1 2, .t 1 0 0, .z 3 0, .t 1 0 0],
      ⟨[(9, 1), (7, 1), (4, 1), (1, 1)], 0⟩),
    ((4, 2, 0), [.z 4 0, .z 2 0, .b 1 2, .c 1 1, .t 1 0 0, .z 5 0, .t 1 0 0],
      ⟨[(9, 1), (8, 1), (5, 1), (0, 1), (10, -1)], 0⟩),
    ((4, 4, 0), [.z 4 0, .z 4 0, .b 1 1, .c 1 2, .t 1 1 0, .z 0 0, .t 1 1 0],
      ⟨[(9, 1), (9, 1), (4, 1), (1, 1), (6, -1), (6, 1)], 0⟩),
    ((4, 5, 0), [.z 4 0, .z 5 0, .b 1 2, .c 1 1, .t 1 1 0, .z 2 0, .t 1 1 0],
      ⟨[(9, 1), (10, 1), (5, 1), (0, 1), (6, -1), (8, -1), (6, 1)], 0⟩),
    ((5, 1, 0), [.z 5 0, .z 1 0, .b 1 1, .c 2 2, .t 1 0 0, .z 4 0, .t 1 0 0],
      ⟨[(10, 1), (7, 1), (4, 1), (3, 1), (9, -1)], 0⟩),
    ((5, 2, 0), [.z 5 0, .z 2 0, .b 1 2, .c 2 1, .t 1 0 0, .z 3 0, .t 1 0 0],
      ⟨[(10, 1), (8, 1), (5, 1), (2, 1)], 0⟩),
    ((5, 4, 0), [.z 5 0, .z 4 0, .b 1 1, .c 2 2, .t 1 1 0, .z 1 0, .t 1 1 0],
      ⟨[(10, 1), (9, 1), (4, 1), (3, 1), (6, -1), (7, -1), (6, 1)], 0⟩),
    ((5, 5, 0), [.z 5 0, .z 5 0, .b 1 2, .c 2 1, .t 1 1 0, .z 0 0, .t 1 1 0],
      ⟨[(10, 1), (10, 1), (5, 1), (2, 1), (6, -1), (6, 1)], 0⟩)]

/-- **(b) The 2-group's tables are well-formed and satisfy the strict laws** (calibration; ledger
G1.rel, given L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixtureSemidirectValid_holds`): at every modulus, `WellFormed` and, apart,
`StrictLaws`, interchange included. *Checked*, by the kernel's evaluation of the two tests. The
components being the 2-cells' `h`, `ComponentsStrict`'s clause on the horizontal composite holds
of the horizontal table in this order, and would fail of it with its arguments exchanged, at `4`
and `5` [hand; not stated]. -/
def fixtureSemidirectValid : Prop :=
  ∀ m : Nat, WellFormed (semidirect m) ∧ StrictLaws (semidirect m)

/-- **(b) The 2-group's tables, counted** (calibration; ledger G1.rel, given S0.* and
L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixtureSemidirectCounts_holds`): at `m = 3`, *equalities of lists and of
numbers*, each computed by the kernel. New numbers, with no reference.
- The coordinates are `semidirectCoordinates`, 11 [hand].
- The instances by family: 27, 18, 18, 18, 12, 8 and 36, in all 137 [hand].
- The instances whose form is not the zero form in `Z/3`, by family: 8, 4, 4, 8, 2, 0 and 24, in
  all 50; and the largest scope, 5 [Lean; found by evaluation, after the hand rows were
  fixed]. -/
def fixtureSemidirectCounts : Prop :=
  (semidirect 3).coordinates = semidirectCoordinates ∧
  (semidirect 3).coordinates.length = 11 ∧
  (semidirect 3).instanceCounts = [27, 18, 18, 18, 12, 8, 36] ∧
  (semidirect 3).constraints.length = 137 ∧
  (semidirect 3).nonzeroCounts = [8, 4, 4, 8, 2, 0, 24] ∧
  (semidirect 3).largestScope = 5

/-- **(b) The order of the horizontal composite, at 2-cells that are no identity** (calibration;
ledger G1.rel, given S0.* and L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixtureSemidirectOrder_holds`; the review of #544, item 6; H8-15b, l. 24): at
`semidirect 3`,
- *the horizontal composite depends on the order of its arguments* at the two 2-cells `4` and
  `5` of `s`, which are no identity: `4 * 5` is `2` and `5 * 4` is `1`, both 2-cells that are no
  identity, and both read at a coordinate `z`;
- the composite of 1-cells does not: `C2` is abelian;
- the sixteen rows of `semidirectHorizontal` are the horizontal instances at the pairs of 2-cells
  that are no identity, at the point, each a listed index;
- at each, *the generator reads the hand list of unknowns*, an equality of lists of unknowns, and
  *the instance's normal form is the hand form's*, an equality of normal forms in `Z/3`.

If a generated form disagreed with the hand form, that would be a finding about #540's reading
of the note. -/
def fixtureSemidirectOrder : Prop :=
  (semidirect 3).hcomp 4 5 = 2 ∧ (semidirect 3).hcomp 5 4 = 1 ∧
  (semidirect 3).hcomp 4 5 ≠ (semidirect 3).hcomp 5 4 ∧
  Unknown.z 2 0 ∈ (semidirect 3).coordinates ∧ Unknown.z 1 0 ∈ (semidirect 3).coordinates ∧
  (semidirect 3).comp1 0 1 = (semidirect 3).comp1 1 0 ∧
  (semidirectHorizontal.map fun p => p.1) =
    [1, 2, 4, 5].flatMap (fun η => [1, 2, 4, 5].map fun θ => (η, θ, 0)) ∧
  (∀ p ∈ semidirectHorizontal, p.1 ∈ (semidirect 3).horizontalIndices ∧
    (horizontalReading (semidirect 3) p.1.1 p.1.2.1 p.1.2.2).unknowns = p.2.1 ∧
    ((semidirect 3).horizontalForm p.1.1 p.1.2.1 p.1.2.2).normal 3 = p.2.2.normal 3)

/-! ## 2. Counts that the review of #544 asks to be in Lean -/

/-- **(c) The example admits exactly `m^3` values, for every `m > 0`** (calibration; ledger G1.rel,
given S0.* and L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixtureIndiscreteCount_holds`; the review of #544, item 4: "the mathematical
count m^3 for every positive m follows by taking residues of the solved expressions and the free
tuple reconstruction. Export this count using the generic admitted_values_of_parametrisation from
#543"): for every positive modulus, the compiled family of `CentralTables.indiscrete m` admits
exactly `m^3` closed values, listed without repetition. *An equality of counts of admitted
values*; no pole. #544 proved the count at `m = 3` and the solved form at every modulus; this is
the count at every positive one, through #543's `Selectors.admitted_values_of_parametrisation`.
At `m = 0` there is no record (#544's `CentralTables.fixtureModulusZero`), so `m > 0` is
asked. -/
def fixtureIndiscreteCount : Prop :=
  ∀ m : Nat, 0 < m → ∃ L : List (Term signature), L.Nodup ∧ L.length = m ^ 3 ∧
    ∀ v, GuardAdmitted (indiscrete m).shape.sort
      ((indiscrete m).shape.guards (indiscrete m).constraints) v ↔ v ∈ L

/-- **The defective tables' free coordinate** (calibration; ledger L.encoding): `z_(e⇒s)(a)`. -/
def defectiveFree : List Nat := [6]

/-- **The defective tables' solved form** (calibration; ledger L.encoding): each other coordinate,
with the affine form of the free one that it equals in `Z/3`. With `ζ = z_(e⇒s)(a)`: the two `c`,
`b_s(ab)` and `b_s(ba)` are `0`; `t_(s,s)(a) = t_(s,s)(b) = 2ζ`; `z_(e⇒s)(b) = ζ`; and
`z_(s⇒e)(a) = z_(s⇒e)(b) = 2ζ`. [hand, solved from the evaluated forms of the defective tables] -/
def defectiveSolution : List (Nat × Form) :=
  [(0, .zero), (1, .zero), (2, .zero), (3, .zero), (4, ⟨[(6, 2)], 0⟩), (5, ⟨[(6, 2)], 0⟩),
    (7, .coord 6), (8, ⟨[(6, 2)], 0⟩), (9, ⟨[(6, 2)], 0⟩)]

/-- **(e) The defective tables have 3 satisfying records, where the example has 27**
(calibration; ledger G1.rel, given S0.* and L.encoding; proved in
`CaseTyped.CentralFixtureCalibration`: `CentralFixtures.fixtureDefectiveCount_holds`; the review
of #544, item 3: "Repeating the enumeration with the one defective arrow image gives 3
solutions"): at #544's `CentralTables.defective`,
- the solved form reads the free coordinate only, and the free and the solved coordinates are the
  ten, each once;
- at every assignment, the seven laws hold iff each solved coordinate equals its affine form of
  the free one, in `Z/3`: *equations in `Z/3`* on both sides;
- *the compiled family admits exactly 3 values*, listed without repetition;
- and the example's, `indiscrete 3`'s, admits exactly 27.

*Equalities of counts of admitted values* in the last two clauses; no pole. No inclusion between
the two systems' admitted values is stated: a defect can strengthen a constraint as well as lose
a term (#544's `CentralTables.fixtureDefectiveReads`). -/
def fixtureDefectiveCount : Prop :=
  (∀ p ∈ defectiveSolution, ∀ q ∈ p.2.terms, q.1 ∈ defectiveFree) ∧
  (defectiveFree ++ defectiveSolution.map fun p => p.1).Nodup ∧
  (∀ i, i < 10 → i ∈ defectiveFree ++ defectiveSolution.map fun p => p.1) ∧
  (∀ a : Nat → Nat,
    defective.Laws a ↔ ∀ p ∈ defectiveSolution, EqMod 3 (a p.1) (p.2.eval a)) ∧
  (∃ L : List (Term signature), L.Nodup ∧ L.length = 3 ∧
    ∀ v, GuardAdmitted defective.shape.sort (defective.shape.guards defective.constraints) v ↔
      v ∈ L) ∧
  ∃ L : List (Term signature), L.Nodup ∧ L.length = 27 ∧
    ∀ v, GuardAdmitted (indiscrete 3).shape.sort
      ((indiscrete 3).shape.guards (indiscrete 3).constraints) v ↔ v ∈ L

end CentralFixtures

/-- **(d) The numbers below `m` that `2x = 0` holds of in `Z/m` are `gcd(2, m)`** (generated;
ledger G1.rel, given L.encoding; proved in `CaseTyped.CentralFixtureProofs`:
`centralFixtures_doubleZeros_holds`; the review of #544, item 5: "the general positive-modulus
count gcd(2,m) is a useful short follow-up"): for every positive modulus `m`, they are listed
without repetition, and there are `gcd(2, m)` of them: `0`, and `m / 2` when `m` is even. *An
equality of counts*, a statement about every modulus and about no table; the count at the tables
`torsion m`, whose laws are `2z = 0` (#544's `CentralTables.torsion_laws_iff`), is
`CentralFixtures.fixtureTorsionCount`, in the calibration. [hand: they are the elements of order
dividing 2 in the group `Z/m`.] -/
def centralFixtures_doubleZeros : Prop :=
  ∀ m : Nat, 0 < m → ∃ L : List Nat, L.Nodup ∧ L.length = Nat.gcd 2 m ∧
    ∀ x : Nat, x ∈ L ↔ x < m ∧ CentralLaws.EqMod m (2 * (x : Int)) 0

namespace CentralFixtures

open CentralLaws CentralTables Selectors CentralRestriction

/-! ## 3. The restriction's image and fibres (the review of #543, item 7) -/

/-- **The nine records that satisfy the laws of fixture 2 restricted to its identity 2-cell**
(calibration; ledger L.encoding): the values of `c(1, 1)`, `c(1, 2)`, `c(2, 1)` and `c(2, 2)`, in
lexicographic order. [hand: the normalised 2-cocycles of `C3` with values in `Z/3`, the three
coboundaries `a·(2, 1, 1, 2)` and their sums with `b·(0, 1, 1, 1)`] -/
def notConverseSolutions : List (List Nat) :=
  [[0, 0, 0, 0], [0, 1, 1, 1], [0, 2, 2, 2], [1, 0, 0, 2], [1, 1, 1, 0], [1, 2, 2, 1],
    [2, 0, 0, 1], [2, 1, 1, 2], [2, 2, 2, 0]]

/-- **The records of the form `[s, 2s, 2s, s]` modulo 3** (calibration; ledger L.encoding; the
review of #543, item 7: "exactly three of the form [s,2s,2s,s] modulo 3"): for `s` below 3. -/
def notConverseImage : List (List Nat) := (List.range 3).map fun s => [s, 2 * s % 3, 2 * s % 3, s]

/-- **(f) The image and the fibres of the restriction at (R3)'s fixture** (calibration; ledger
G1.rel, given S0.* and L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixtureNotConverseImage_holds`; the review of #543, item 7: "Recommend exporting
that exact image/fibre enumeration as a small follow-up"): with `Δ` fixture 2 restricted to its
identity 2-cell (#543's `CentralRestriction.fixtureTwoTrivial`), `Γ` fixture 2 and the identity
map of tables,
- *9 records satisfy `Δ`'s laws*: a record of `Δ` satisfies them iff its four values are one of
  `notConverseSolutions`, listed without repetition; and `Δ`'s compiled family admits exactly 9
  values;
- *the image is 3 of them*, those of the form `[s, 2s, 2s, s]` modulo 3: a solution is the
  restriction of a record of `Γ` that satisfies `Γ`'s laws iff it is one of the three;
- *the fibres*: for each of the nine, the admitted values of `Γ` whose records restrict to it are
  listed without repetition, 3 for each of the three in the image and none for the six others.

An equality of lists of tuples and of counts of admitted values; no pole. The record
`[1, 1, 1, 0]` of (R3) is one of the six. [hand reading: the image is the coboundaries, and the
nine solutions modulo the image are `H²(C3; Z/3)`, of order 3; no cohomology is formalised] -/
def fixtureNotConverseImage : Prop :=
  notConverseSolutions.Nodup ∧ notConverseSolutions.length = 9 ∧
  (∀ b : Nat → Nat, fixtureTwoTrivial.IsRecord b →
    (fixtureTwoTrivial.Laws b ↔ [b 0, b 1, b 2, b 3] ∈ notConverseSolutions)) ∧
  (∃ L : List (Term signature), L.Nodup ∧ L.length = 9 ∧
    ∀ v, GuardAdmitted fixtureTwoTrivial.shape.sort
      (fixtureTwoTrivial.shape.guards fixtureTwoTrivial.constraints) v ↔ v ∈ L) ∧
  notConverseImage = [[0, 0, 0, 0], [1, 2, 2, 1], [2, 1, 1, 2]] ∧
  (notConverseSolutions.filter fun t => decide (t ∈ notConverseImage)) = notConverseImage ∧
  (∀ t ∈ notConverseSolutions,
    (∃ a : Nat → Nat, fixtureTwo.IsRecord a ∧ fixtureTwo.Laws a ∧
      ∀ j, j < 4 →
        readThrough (TableMap.identity.reindex fixtureTwoTrivial fixtureTwo) a j = t.getD j 0) ↔
      t ∈ notConverseImage) ∧
  ∀ t ∈ notConverseSolutions, ∃ L : List (Term signature), L.Nodup ∧
    L.length = (if t ∈ notConverseImage then 3 else 0) ∧
    ∀ v, (GuardAdmitted fixtureTwo.shape.sort (fixtureTwo.shape.guards fixtureTwo.constraints) v ∧
        ∃ a : Nat → Nat, v = fixtureTwo.shape.value a ∧ fixtureTwo.IsRecord a ∧
          ∀ j, j < 4 →
            readThrough (TableMap.identity.reindex fixtureTwoTrivial fixtureTwo) a j =
              t.getD j 0) ↔
      v ∈ L

/-- **(g) The nine lifts at (R5)'s fixture, as a list of admitted values** (calibration; ledger
G1.rel, given S0.* and L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixtureUnitCellLifts_holds`; the review of #543, item 7: "together with the
nine-lift list or hom equivalence on admitted codes"): with `Δ` fixture 1 restricted to its unit
1-cell (#543's `CentralRestriction.fixtureOneUnit`) and `Γ` fixture 1, for every record of `Δ`
that satisfies `Δ`'s laws, the admitted values of `Γ` whose records restrict to it are listed
without repetition, and there are 9 of them. *A count of admitted values*, each fibre of the
restriction on admitted codes; no pole. #543's (R5) proves that a lift exists and is unique at
each value of `b_s(ab)` and `t_(s,s)(a)`; this is the list. -/
def fixtureUnitCellLifts : Prop :=
  ∀ b : Nat → Nat, fixtureOneUnit.IsRecord b → fixtureOneUnit.Laws b →
    ∃ L : List (Term signature), L.Nodup ∧ L.length = 9 ∧
      ∀ v, (GuardAdmitted fixtureOne.shape.sort (fixtureOne.shape.guards fixtureOne.constraints)
          v ∧ ∃ a : Nat → Nat, v = fixtureOne.shape.value a ∧ fixtureOne.IsRecord a ∧
            ∀ j, j < 6 →
              readThrough (TableMap.identity.reindex fixtureOneUnit fixtureOne) a j = b j) ↔
        v ∈ L

/-! ## 4. Two lookup fixtures (the review of #543, item 4) -/

/-- **Fixture 1 with a second object, whose fibre is empty** (calibration; ledger L.encoding; the
review of #543, item 4: "a partial-branch fixture with a missing well-range tuple due to fibre
mismatch"): #540's `CentralLaws.fixtureOne`, with a second object, its identity 1-cell `2` and the
identity 2-cell `6` of that 1-cell, and no point over it. Every entry at the old cells is fixture
1's; the new rows and columns hold `0` where nothing is composable, and the identities where
they are. So every arrow lies over the first object, and none over the source of the 1-cell
`2`. -/
def secondObject : Tables where
  modulus := 3
  cells1 := 3
  cells2 := 7
  points := 2
  arrows := 4
  sources1 := [0, 0, 1]
  targets1 := [0, 0, 1]
  identities1 := [0, 2]
  composites1 := [[0, 1, 0], [1, 0, 0], [0, 0, 2]]
  sources2 := [0, 0, 0, 1, 1, 1, 2]
  targets2 := [0, 0, 0, 1, 1, 1, 2]
  identities2 := [0, 3, 6]
  verticals := [[0, 1, 2, 0, 0, 0, 0], [1, 2, 0, 0, 0, 0, 0], [2, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 3, 4, 5, 0], [0, 0, 0, 4, 5, 3, 0], [0, 0, 0, 5, 3, 4, 0], [0, 0, 0, 0, 0, 0, 6]]
  horizontals := [[0, 1, 2, 3, 4, 5, 0], [1, 2, 0, 4, 5, 3, 0], [2, 0, 1, 5, 3, 4, 0],
    [3, 4, 5, 0, 1, 2, 0], [4, 5, 3, 1, 2, 0, 0], [5, 3, 4, 2, 0, 1, 0], [0, 0, 0, 0, 0, 0, 6]]
  bases := [0, 0]
  sources := [0, 0, 1, 1]
  targets := [0, 1, 0, 1]
  identities := [0, 3]
  composites := [[0, 0, 2, 2], [1, 1, 3, 3], [0, 0, 2, 2], [1, 1, 3, 3]]
  pointImages := [[0, 1], [1, 0], [0, 0]]
  arrowImages := [[0, 1, 2, 3], [3, 2, 1, 0], [0, 0, 0, 0]]
  components := [[0, 3], [0, 3], [0, 3], [3, 0], [3, 0], [3, 0], [0, 0]]

/-- **The endpoint shape of `secondObject`** (calibration; ledger S0.sorts): #543's
`Selectors.endpointShape`: the record's coordinates, then `u` with three allowed values, `a` and
`d` with two, and `q` with three. -/
def partialShape : RecordShape := endpointShape secondObject

/-- **The lookup `q = b_u(h : a → d)` with the rows whose arrow lies over the 1-cell**
(calibration; ledger L.encoding; the review of #543, item 4, "a partial-branch fixture"): #543's
`Selectors.endpointLookup` at `secondObject`, the arrow `a → d` being `2a + d`, with its rows cut
to the selector tuples whose arrow lies over the source of the 1-cell. The table is supplied:
the omitted tuples are rejected by supply, by the constraint on the selectors. -/
def partialLookup : Lookup where
  selectors := (endpointLookup secondObject fun a d => 2 * a + d).selectors
  output := (endpointLookup secondObject fun a d => 2 * a + d).output
  rows := (endpointLookup secondObject fun a d => 2 * a + d).rows.filter fun r =>
    secondObject.arrowOver (r.tuple.getD 0 0) (2 * r.tuple.getD 1 0 + r.tuple.getD 2 0)

/-- **(h) A lookup that omits in-range tuples because of a fibre mismatch** (calibration; ledger
G1.rel, given S0.* and L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixturePartialBranch_holds`; the review of #543, item 4: "Add a partial-branch
fixture with a missing well-range tuple due to fibre mismatch"): at `secondObject`, with the shape
`partialShape` and the lookup `partialLookup`,
- *the tables*: their coordinates and their generated constraints are fixture 1's; they have two
  objects, the 1-cell `2` is at the second, which no point lies over; and they are well-formed
  and satisfy the strict laws, apart;
- *the lookup*: the shape's sizes, and its rows, fixture 1's eight; it is valid for the shape;
- *the omitted tuples, and why*: of the twelve selector tuples in range, the four at `u = 2` have
  no row, and at each the arrow `2a + d` does not lie over the source of the 1-cell `2`;
- *what its constraints compile to*: the rows' scopes and numbers of forbidden assignments, 24;
  the constraint on the selectors forbids exactly the four omitted tuples; and the lookup's
  constraints alone compile to 18 reserve cylinders, the 24 and the 4;
- *what it admits*, with the central laws: exactly 648 values, `81 × 8`, listed without
  repetition, and no admitted record has `u = 2`.

Equalities of lists, constraints and counts, and a count of admitted values; no pole. A selector
tuple with no row is rejected by supply: the fibre mismatch is a fact about the tables, which the
lookup does not check. -/
def fixturePartialBranch : Prop :=
  secondObject.coordinates = fixtureOne.coordinates ∧
  secondObject.constraints = fixtureOne.constraints ∧
  objects secondObject = 2 ∧ secondObject.src1 2 = 1 ∧ secondObject.isIdent1 2 = true ∧
  (∀ p, p < secondObject.points → secondObject.over p = 0) ∧
  (WellFormed secondObject ∧ StrictLaws secondObject) ∧
  partialShape.sizes = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3] ∧
  partialLookup = ⟨[14, 15, 16], 17,
    [⟨[0, 0, 0], .const 0⟩, ⟨[0, 0, 1], .const 0⟩, ⟨[0, 1, 0], .const 0⟩, ⟨[0, 1, 1], .const 0⟩,
      ⟨[1, 0, 0], .const 0⟩, ⟨[1, 0, 1], .coord 2⟩, ⟨[1, 1, 0], .coord 3⟩,
      ⟨[1, 1, 1], .const 0⟩]⟩ ∧
  partialLookup.validate partialShape = true ∧
  ((partialShape.assignments partialLookup.selectors).filter fun s =>
    decide (s ∉ partialLookup.rows.map Row.tuple)) = [[2, 0, 0], [2, 0, 1], [2, 1, 0], [2, 1, 1]] ∧
  (∀ a d, a < 2 → d < 2 → secondObject.arrowOver 2 (2 * a + d) = false) ∧
  ((partialLookup.constraints partialShape).map fun c =>
    (c.scope, (partialShape.forbidden c).length)) =
      [([14, 15, 16, 17], 2), ([14, 15, 16, 17], 2), ([14, 15, 16, 17], 2),
        ([14, 15, 16, 17], 2), ([14, 15, 16, 17], 2), ([14, 15, 16, 17, 2], 6),
        ([14, 15, 16, 17, 3], 6), ([14, 15, 16, 17], 2), ([14, 15, 16], 4)] ∧
  partialShape.forbidden (partialLookup.validConstraint partialShape) =
    [[2, 0, 0], [2, 0, 1], [2, 1, 0], [2, 1, 1]] ∧
  (partialShape.compile (partialLookup.constraints partialShape)).length = 18 + 24 + 4 ∧
  (∃ A : List (Term signature), A.Nodup ∧ A.length = 648 ∧
    ∀ v, GuardAdmitted partialShape.sort
      (partialShape.guards (secondObject.constraints ++ partialLookup.constraints partialShape))
        v ↔ v ∈ A) ∧
  648 = 81 * 8 ∧
  ∀ a : Nat → Nat, partialLookup.Admits partialShape secondObject.constraints a → a 14 ≠ 2

/-- **Three fields `u`, `q` and `x`, with three allowed values each** (calibration; ledger
S0.sorts). -/
def aliasShape : RecordShape := .fields (.prod (.comb 3) (.prod (.comb 3) (.comb 3)))

/-- **A valid lookup whose selected coordinate is a selector** (calibration; ledger L.encoding; the
review of #543, item 4: "a selected coordinate genuinely aliasing a selector in a Valid lookup
(current aliasedLookup also contains the forbidden output self-read)"): the selector `u`, the
output `q`; at `u = 0` the output is the selector `u` itself, at `u = 1` the coordinate `x`, and
at `u = 2` the constant `1`. No row selects the output. -/
def selectorLookup : Lookup := ⟨[0], 1, [⟨[0], .coord 0⟩, ⟨[1], .coord 2⟩, ⟨[2], .const 1⟩]⟩

/-- **(i) A valid lookup whose selected coordinate is a selector** (calibration; ledger G1.rel,
given S0.* and L.encoding; proved in `CaseTyped.CentralFixtureCalibration`:
`CentralFixtures.fixtureSelectorAlias_holds`; the review of #543, item 4), on the three fields,
*equalities of lists*, each computed by the kernel, and one equivalence:
- *checked*: `Selectors.Lookup.validate` accepts the lookup;
- a row selects the coordinate of a selector: the row at `u = 0` selects `u`. Its slots are `u`,
  `q`, `u`, and its scope `u`, `q`: *aliasing comes first*, one slot for the selector;
- *what its constraints forbid*: the row at `u = 0` forbids `(0, 1)` and `(0, 2)`, those where
  `q` is not `u`; the row at `u = 1` the six assignments where `q` is not `x`; the row at `u = 2`
  the two where `q` is not `1`; and the constraint on the selectors nothing, every tuple having a
  row;
- *what it means*: a record with `u` in range is in the lookup's graph iff `q = u` at `u = 0`,
  `q = x` at `u = 1`, and `q = 1` at `u = 2`.

Unlike #543's `Selectors.aliasedLookup`, which also has a row that selects the output itself and
whose selector has more values than the output, this lookup is valid. -/
def fixtureSelectorAlias : Prop :=
  selectorLookup.validate aliasShape = true ∧
  (∃ r ∈ selectorLookup.rows, ∃ i ∈ selectorLookup.selectors, r.value = .coord i) ∧
  selectorLookup.slots ⟨[0], .coord 0⟩ = [0, 1, 0] ∧
  selectorLookup.rowScope ⟨[0], .coord 0⟩ = [0, 1] ∧
  ((selectorLookup.constraints aliasShape).map fun c => (c.scope, aliasShape.forbidden c)) =
    [([0, 1], [[0, 1], [0, 2]]),
      ([0, 1, 2], [[1, 0, 1], [1, 0, 2], [1, 1, 0], [1, 1, 2], [1, 2, 0], [1, 2, 1]]),
      ([0, 1], [[2, 0], [2, 2]]), ([0], [])] ∧
  Selectors.aliasedLookup.validate Selectors.regressionShape = false ∧
  ∀ a : Nat → Nat, a 0 < 3 →
    (selectorLookup.InGraph a ↔
      (a 0 = 0 ∧ a 1 = a 0) ∨ (a 0 = 1 ∧ a 1 = a 2) ∨ (a 0 = 2 ∧ a 1 = 1))

end CentralFixtures

end TranscendentalSyntax.MLL.CaseTyped
