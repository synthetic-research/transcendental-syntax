import Experiments.CaseTyped.CutDischarge
import Experiments.LocalisedStellar.CategoryData

/-!
# R_c⁺: the finite category of total-function tables, with empty carriers (the specification)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the specification of the step that three
reviews name next, each after approving the work it builds on: the review of #512 (review
6149883564, item 8), the review of #517 (review 6154361203, item 8) and the review of #522 (review
6157090838, item 6). It is the finite category of total-function tables that H3c.2 describes (#58
record 7327471280, l. 21), with empty carriers: an explicit grammar of tables, an explicit equality,
composition by H3c's selected execution, units, associativity, the initial object's universal
property, the comparison with finite sets, the category as data, conservativity on the overlap with
the base, and the contrast between the empty constellation at inhabited sorts and the arrow out of
the empty carrier. Statement first: this module holds the definitions and every target as a
`def … : Prop`, with no proof but those a definition needs. The proofs are
`CaseTyped.TableCategoryProofs`'s, where a statement `X` is proved as `X_holds`, and the fixtures
`CaseTyped.TableCategoryCalibration`'s. The list of statements below, and each statement's
docstring, mark the ones that are proved.

**What it defines.**
- *A carrier* (`TableCarrier`; supplied): an explicit finite set of plain closed terms, a list with
  no repetition, possibly empty (`emptyCarrier`). It is not a sort, and no sort is asked of its
  elements: they are called values only at the carrier of a generated type
  (`TableCarrier.IsValuesOf`).
- *A table arrow `X → Y`* (`IsTableArrow`; supplied): a list of rows of plain closed terms whose
  inputs are the elements of `X`, each once and in any order, and whose outputs are in `Y`: a total
  function from `X` to `Y`, given by its rows. Its constellation is #504's `rowTable` of its rows.
  With `X` empty it is the empty table, whose constellation is the empty constellation.
- *The explicit equality* (`TableEq`; supplied): the same pairs, so the same function. On table
  arrows it is the equality of rows up to their order (`tableEqRowOrder`). Its classes are the
  hom-types (`TableArrowRep`, `tableSetoid`, `TableHom`, `TableHom.ofRep`).
- *The identity table* (`idTable`), and *a table of the composite function* (`IsCompositeTable`).
- *Composition* is by H3c's selected execution, #512's `SelectedCompositeExecution` of the two row
  tables; no new definition.
- *How a constellation is read as a table* (`PresentsTable`; supplied): its occurrences correspond
  one to one to the rows, each star a variant of the row's star.
- *The function of a table arrow between positions* (`TableFunction`), for the comparison with
  finite sets, and *the carrier of a generated type* (`TableCarrier.IsValuesOf`), for the overlap
  with the base.

**What it states.** Each is a target; one marked proved has its proof in
`CaseTyped.TableCategoryProofs`. All eleven are proved.
- *The explicit equality and the order of the rows* (`tableEqRowOrder`; proved,
  `tableEqRowOrder_holds`): two table arrows `X → Y` are equal iff one is the other with its rows
  in another order.
- *What presenting identifies* (`tablePresentation`; proved, `tablePresentation_holds`): a row
  table presents its rows; a constellation that presents a table arrow presents exactly the table
  arrows equal to it; the empty constellation presents the empty table only; and two constellations
  that present one table differ by the indices of their stars and by a variant of each star.
- *Closure* (`tableClosure`; proved, `tableClosure_holds`): for table arrows `F : X → Y` and
  `G : Y → Z`, the composite function has a table, and every selected composite of `rowTable F`
  then `rowTable G` presents exactly the table arrows `X → Z` of the composite function. With an
  empty `X` it is the empty constellation, by absorption.
- *Existence, apart* (`tableCompositeExists`; proved, `tableCompositeExists_holds`): a selected
  composite exists under `HMGU`; with an empty table it exists with no `HMGU`; and one of the two
  tables is empty exactly when the source is. The statement takes `HMGU` in its first clause, at a
  nonempty source. It is not necessary there: `CaseTyped.TableCategoryProofs` proves that clause
  with no hypothesis on unifiers (`tableCompositeExistsUnconditional_holds`, the review of #528's
  follow-up), and this statement, kept as it was, is its corollary.
- *Units* (`tableUnits`; proved, `tableUnits_holds`): the identity table is a table arrow, and
  every selected composite with it, on either side of `F`, presents `F`, and only tables equal to
  `F`.
- *Associativity* (`tableAssoc`; proved, `tableAssoc_holds`), in the explicit equality, for every
  execution of each side and every table read off it.
- *The initial object* (`tableInitial`; proved, `tableInitial_holds`): the empty table is a table
  arrow from the empty carrier to every carrier, every such arrow is equal to it, and no table
  arrow goes from a nonempty carrier to the empty one.
- *The comparison with finite sets* (`tableComparison`; proved, `tableComparison_holds`): the
  positions of a carrier number its elements, each once; a table arrow has exactly one function
  between positions; two table arrows are equal iff their functions are; every function is a table
  arrow's; identities go to identities and composites, by selected execution, to composite
  functions; and every finite size, zero included, is a carrier's.
- *The category, bundled* (`tableCategoryBundled`; proved, `tableCategoryBundled_holds`): under
  `HMGU`, a `LocalisedStellar.CategoryData` on the carriers and the classes of table arrows, whose
  identities are the identity tables' classes, whose composition every selected composite computes,
  and in which the empty carrier is initial. The hypothesis is not needed:
  `CaseTyped.TableCategoryProofs` proves the same statement with none
  (`tableCategoryBundledUnconditional_holds`), by a record that is equal to this one for every proof
  of `HMGU` (`tableCategoryAgrees_holds`).
- *Conservativity on the overlap with the base* (`tableConservative`; proved,
  `tableConservative_holds`): when `X` and `Y` are all the closed values of two generated types,
  each inhabited, a table arrow's row table is a case-defined arrow whose relation is the table's
  pairs; the explicit equality is `≃_c` on those row tables; every case-defined arrow is `≃_c` to
  one; and the selected composites of two such row tables are their composites.
- *The contrast* (`tableEmptyContrast`; proved, `tableEmptyContrast_holds`): the empty table's
  constellation is the empty constellation, which at inhabited generated types is no member of
  `⊢ A^⊥, B`, is `≃_c` to no case-defined arrow and is no table arrow out of the carrier of `A`,
  while it is the one table arrow out of the empty carrier.

**Source contract.**
- The review of #512 (review 6149883564), item 8: "Next prove the finite total-function table
  category including empty carriers by selected execution, with explicit grammar/quotient,
  identities, associativity and FinSet comparison. Empty-factor absorption is not an initial
  hom-set theorem for unrestricted sequent membership or an extension of EquivC".
- The review of #517 (review 6154361203), item 8: "Then H3c finite total-function table category
  with empty carriers, selected-execution closure, identity, associativity and initial object in an
  explicit table quotient, not the unrestricted raw EquivC quotient. Typed boundary obligations
  remain open (blank counterexample); keep role X and supplied selection visible. No extension of
  D1-b to empty sorts, no C3/B1.5 closure, no dependent-formation claim".
- The review of #522 (review 6157090838), item 6: "Next: finite total-function table category
  allowing empty carriers, explicit table equality/quotient, selected-execution closure, units,
  associativity and initial-object universal property. No extension of unrestricted raw EquivC or
  D1-b to empty sorts. Internal empty-type formation and typed boundary obligations remain
  separate; eventually justify the supplied selection through interaction/observation rather than
  treating it as foundationally generated"; and item 3: "Source inhabitation is essential; do not
  confuse an empty constellation at inhabited sorts with a function out of an empty carrier".
- The H3c record, #58 comment 7327471280 (its body, line by line): H3c.2, l. 19 ("the result is
  precisely the closed table of partial-function composition up to presentation. For total
  functions this is total, including empty source") and l. 21 ("This gives the operational
  composition rule for finite closed tables including the empty table … identities and
  associativity follow from the exact table graph and the representation of all functions. At the
  table presentation quotient (or chosen canonical tables), this gives the finite-set category
  including initial object; full comparison to the old EquivC quotient for the *extended signature*
  needs a separate proof, not inferred from #496's generated-only D1-b. The empty-domain table is
  unique by the table grammar, NOT by unrestricted sequent membership"); H3c.3, l. 27 ("all raw
  sequent members modulo unchanged EquivC cannot be the initial hom-set. An operational selection
  rule does not repair arrow formation by itself. Preserve membership, comparison equality and
  table grammar as separate layers"); the exit list, l. 49 (item 3: "Extend finite table
  comparison … No universal EquivC extension claim before proof").
- #512's `CaseTyped.CutDischarge` for the selected execution and the closed tables, and #498's
  `CaseTyped.ArrowCategory` for the shape of a bundled category under `HMGU`.

**What is not claimed.**
- No extension of `EquivC` or of D1-b to empty sorts: the explicit equality is the tables', and
  `≃_c` enters only in `tableConservative` and `tableEmptyContrast`, at generated types, each of
  which has a closed value.
- No initial object among sequent members, and no hom-set theorem for unrestricted membership: the
  initial object is the empty carrier of this grammar, and the arrow out of it is unique among
  table arrows, not among the members of a sequent (H3c.2, l. 21; H3c.3, l. 27).
- No internal empty type and no type formation: a carrier is a list of plain closed terms, not a
  sort, and no sort of the regime is made empty. Nothing about the typed boundary obligations,
  which stay open (`CaseTyped.CutDischargeCalibration`'s blank bystander).
- That the selection is justified by interaction: `IsSelectedExecution` is #512's supplied rule
  (S0.exec), read here in its composite form. Nothing here derives it from the pole.
- That a selected composite is itself a row table: it presents one. Associativity composes the row
  table of a table read off the first composite; a selected composite whose factor is the first
  composite itself, not a row table, is not stated here.
- Tables of partial functions or of relations, a comparison with H3c.2's "finite codes" (sorts with
  an empty base), products, coproducts or other limits of the table category beyond its initial
  object, and a closure of C3 or of B1.5.
- No change to Gate 0, to a target of `CaseTyped.Targets`, to `EquivC`, `PSh` or
  `SelectedCompositeExecution`, or to the statement of an existing theorem: every declaration here
  is new.

**Choices made here.**
- *A carrier is a list with no repetition*, of plain ground terms, with no sort asked, as
  `ClosedRows` asks none. A list makes finiteness explicit; no repetition makes the identity table
  the list of the rows `(v, v)`, one row for each element, and makes the positions number the
  elements, each once, so that `Fin |X|` is the carrier's finite set, with no decision of equality
  between terms, which the library's terms do not have. Two lists of the same elements in another
  order are two carriers, two objects, as two generated types with as many values are two objects
  in #498; that they are isomorphic is not stated. The record's "finite codes of cardinalities n≥0
  (one empty base plus finite sums/unit)" (H3c.2, l. 21) are not used: they would make a sort
  empty.
- *A table arrow is its list of rows*, in any order, the inputs a permutation of the carrier
  (`List.Perm`): "one row for each element". Its outputs' membership in `Y` is asked row by row.
- *The explicit equality is the same pairs*, stated on lists. It is the equality of table arrows
  only: a list that repeats a row has the same pairs as the list that does not, and is no table
  arrow.
- *Presenting* is an index bijection from the occurrences to the rows' positions, with
  `RawStar.Variant` between each star and its row's star `[+i(c), −o(d)]` (`groundStar`): what
  `IsSelectedExecution` leaves free, the index of each star, the order of its rays and the names of
  its variables, of which a closed row has none. The order of the rows is free too.
- *Functions between finite sets* are functions between positions, `Fin |X| → Fin |Y|`: FinSet
  enters as an oracle, as in #498, a finite set being some `Fin n`, here with `n = 0` allowed.
- *The cut's atom* is any `b`: each statement is at every atom.
- *The bundled category is under `HMGU`.* The statements fit `LocalisedStellar.CategoryData` but
  for a total composition: closure says what every selected composite presents, and a selected
  composite of two nonempty tables exists under `HMGU`. So the record is stated under `HMGU`, its
  composition a function that every selected composite computes, as #498's `CaseHom.comp` is; it is
  stated through an identification of its objects with the carriers and of its arrows with the
  classes of table arrows, so that no equation between types is asked. Since the review of #528's
  follow-up a selected composite is known to exist with no hypothesis, and the record is built with
  none (`CaseTyped.TableCategoryProofs`' `tableCategoryUnconditional`); the statements here are
  kept as they were.
- *The overlap with the base* is read at #498's fixed typing `arrowTyping A B`, for generated
  types, each of which has a closed value (`sortInhabited_gen`), with `X` and `Y` listing all the
  closed values of `A` and of `B` in any order.
- *The ledger* files the grammar as supplied: the carriers under S0.pres, the table arrows under
  S0.sequent, the explicit equality under S0.interface and the reading of a constellation under
  S0.exec, beside the supplied selection; the closed vocabulary has no id of their own.

**Choice.** `Classical.choice` is used by the statements that mention a selected composite, through
`SelectedCompositeExecution` (the cut union's relocations and `freezeRay`, as in
`CaseTyped.CutDischarge`): `tableClosure`, `tableCompositeExists`, `tableUnits`, `tableAssoc`,
`tableComparison`, `tableCategoryBundled` and `tableConservative`. Choice-free: `TableCarrier` and
its three fields, `emptyCarrier`, `IsTableArrow`, `TableEq`, `idTable`, `IsCompositeTable`,
`PresentsTable`, `TableFunction`, `TableArrowRep`, `tableSetoid`, `TableHom`, `TableHom.ofRep`,
`TableCarrier.IsValuesOf`, `tableEqRowOrder`, `tablePresentation`, `tableInitial` and
`tableEmptyContrast`: 20 of this module's 27 public declarations.

**Ledger** (plan §4). Scope: base. Supplied here: `TableCarrier` with its fields (S0.pres),
`IsTableArrow` (S0.sequent), `TableEq` (S0.interface) and `PresentsTable` (S0.exec), the table
grammar, its equality and its reading, with the H3c record. Support: `emptyCarrier` and
`TableCarrier.IsValuesOf` (S0.pres), `idTable` and `IsCompositeTable` (S0.sequent),
`TableArrowRep`, `tableSetoid`, `TableHom` and `TableHom.ofRep` (G1.comp) and `TableFunction`
(G1.cmor). Generated here, each a statement, a target until `CaseTyped.TableCategoryProofs` proves
it, as it now does each: `tableEqRowOrder`, `tablePresentation`, `tableInitial` and
`tableEmptyContrast` (G1.comp, given S0.*); `tableClosure`, `tableUnits` and `tableAssoc` (G1.comp,
given S0.*, S1.wire); `tableCompositeExists` and `tableCategoryBundled` (G1.comp, given S0.*,
S1.wire, L.hMGU); `tableComparison` (G1.cmor, given S0.*, S1.wire); and `tableConservative`
(G1.eqc, given S0.*, S1.wire). The selection is #512's `IsSelectedExecution` (supplied, S0.exec),
and each row that rests on it gives S0.* with S1.wire.

**Imports.** `CaseTyped.CutDischarge`, for the closed tables and the selected execution
(`rowTable`, `SelectedCompositeExecution`); through it `CaseTyped.Realisation` (`groundStar`),
`CaseTyped.Targets` (`arrowTyping`, `CompositeExecution`, `rootSite`), `CaseTyped.Execution`
(`HMGU`), `CaseTyped.Behaviours` (`CaseArrow`, `EquivC`, `arrowSequent`, `arrowLocation`),
`CaseTyped.Constellations` (`ArrowRel`), `CaseTyped.Sorts` (`IsValue`, `genSignature`) and the
library's `IndexBijection`, `RawStar.Variant`, `PlainTerm`, `Term.Ground` and
`emptyConstellation`. `LocalisedStellar.CategoryData`, for the record `CategoryData`.
`CaseTyped.TableCategoryProofs` imports this module, and `CaseTyped.TableCategoryCalibration`
through it; no foundation module does.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The grammar: carriers, table arrows and the explicit equality -/

/-- **A carrier** (supplied; ledger S0.pres; #58 record 7327471280, H3c.2, l. 21; the review of
#522, item 6: "finite total-function table category allowing empty carriers"): an explicit finite
set of plain closed terms, as a list with no repetition. It may be empty (`emptyCarrier`). It is
not a sort: no sort is asked of its elements, as `ClosedRows` asks none of a table's entries, so
the elements need not be all the values of a sort, nor values of one sort. They are called values
only at the carrier of a generated type (`TableCarrier.IsValuesOf`).

Why a list with no repetition. A list makes the set finite and explicit, with no finiteness
predicate. With no repetition, the identity table is the list of the rows `(v, v)`, one row for each
element (`idTable`), and the positions `Fin elems.length` number the elements, each once, so a
function between carriers is a function between positions (`TableFunction`); neither needs a
decision of equality between terms, which the library's terms do not have. The order of the list
is part of the carrier: two lists of the same elements in another order are two carriers. -/
structure TableCarrier where
  /-- The elements, listed. -/
  elems : List (Term signature)
  /-- Each element is a plain closed term: plain and ground. -/
  closed : ∀ v ∈ elems, PlainTerm v ∧ Term.Ground v
  /-- No element is listed twice. -/
  nodup : elems.Nodup

/-- **The empty carrier** (support; ledger S0.pres): the carrier with no element. It is the values
of no generated type, each of which has a value (`sortInhabited_gen`); no sort is made empty. -/
def emptyCarrier : TableCarrier := ⟨[], fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩

/-- **A table arrow `X → Y`** (supplied; ledger S0.sequent; #58 record 7327471280, H3c.2, l. 19:
"the closed table of partial-function composition … For total functions this is total, including
empty source"): a list of rows `(c, d)` whose inputs are the elements of `X`, each once, in any
order, and whose outputs are in `Y`. So it is a total function from `X` to `Y`, given by its closed
rows: one row for each element of `X`, with its output in `Y`. Its constellation is `rowTable F`,
one star `[+i(c), −o(d)]` for each row. With `X` empty it is the empty table `[]`, whose
constellation is the empty constellation (`tableInitial`). The rows are closed because the
carriers' elements are. -/
def IsTableArrow (X Y : TableCarrier) (F : List (Term signature × Term signature)) : Prop :=
  (F.map Prod.fst).Perm X.elems ∧ ∀ r ∈ F, r.2 ∈ Y.elems

/-- **The explicit equality of two table arrows** (supplied; ledger S0.interface; the review of
#517, item 8: "an explicit table quotient, not the unrestricted raw EquivC quotient"): the same
pairs, so the same function. It reads the rows only: no test, no pole and no sort. On two table
arrows `X → Y` it holds iff one is the other with its rows in another order (`tableEqRowOrder`). It
is the equality of table arrows only: a list that repeats a row has the same pairs as the list
that does not, and is no table arrow. -/
def TableEq (F F' : List (Term signature × Term signature)) : Prop :=
  ∀ x y, (x, y) ∈ F ↔ (x, y) ∈ F'

/-- **The identity table of a carrier** (support; ledger S0.sequent): the row `(v, v)` for each
element `v`, in the carrier's order. With `X` empty it is the empty table. -/
def idTable (X : TableCarrier) : List (Term signature × Term signature) :=
  X.elems.map fun v => (v, v)

/-- **`H` is a table of the composite function of `F` then `G`** (support; ledger S0.sequent; #58
record 7327471280, H3c.2, l. 19: "the closed table of partial-function composition"): its pairs are
the pairs `(x, z)` with `(x, y)` in `F` and `(y, z)` in `G` for some `y`. It names the function that
closure compares a selected composite with; it defines no composition, which is by selected
execution. Any two such tables are `TableEq`. -/
def IsCompositeTable (F G H : List (Term signature × Term signature)) : Prop :=
  ∀ x z, (x, z) ∈ H ↔ ∃ y, (x, y) ∈ F ∧ (y, z) ∈ G

/-! ## Reading a constellation as a table -/

/-- **`E` presents the table `H`** (supplied; ledger S0.exec; #58 record 7327471280, H3c.2, l. 19:
"up to presentation", and l. 21: "At the table presentation quotient"): the occurrences of `E`
correspond one to one to the rows of `H`, each star a variant (`RawStar.Variant`) of its row's star
`[+i(c), −o(d)]` (`groundStar`). A selected composite is a constellation, not a list of rows, and
`IsSelectedExecution` fixes each of its stars only up to a variant, at an index it does not fix;
this is the reading of such a constellation as a table.

What it identifies: the indices at which the stars of `E` occur, the order of the two rays of each
star, the names of its variables, of which a closed row has none, and the order of the rows of `H`.
It does not identify two functions: a constellation that presents a table arrow presents exactly
the table arrows `TableEq` to it (`tablePresentation`). -/
def PresentsTable (E : RawConstellation signature)
    (H : List (Term signature × Term signature)) : Prop :=
  ∃ e : IndexBijection E.Occurrence (Fin H.length),
    ∀ o, (E.starAt o).Variant (groundStar (H.get (e.forward o)).1 (H.get (e.forward o)).2)

/-! ## The comparison's oracle, the hom-types and the carriers of the base -/

/-- **`φ` is the function of the table `F`, between the positions of `X` and of `Y`** (support;
ledger G1.cmor): the row of the `i`-th element of `X` has the `φ i`-th element of `Y` as output.
FinSet enters the comparison through it, as an oracle: the finite set of a carrier is the type
`Fin elems.length` of its positions, empty for the empty carrier, and a function between finite
sets is a function between them. -/
def TableFunction (X Y : TableCarrier) (F : List (Term signature × Term signature))
    (φ : Fin X.elems.length → Fin Y.elems.length) : Prop :=
  ∀ i, (X.elems.get i, Y.elems.get (φ i)) ∈ F

/-- **The representatives of the arrows `X → Y`** (support; ledger G1.comp): the lists of rows that
are table arrows `X → Y`. -/
abbrev TableArrowRep (X Y : TableCarrier) : Type :=
  {F : List (Term signature × Term signature) // IsTableArrow X Y F}

/-- **The explicit equality on the representatives** (support; ledger G1.comp): `TableEq`, an
equivalence relation. -/
def tableSetoid (X Y : TableCarrier) : Setoid (TableArrowRep X Y) where
  r F F' := TableEq F.1 F'.1
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h x y => (h x y).symm, fun h h' x y => (h x y).trans (h' x y)⟩

/-- **The hom-type of the table category** (support; ledger G1.comp; the review of #517, item 8:
"an explicit table quotient"): the classes of the table arrows `X → Y` under the explicit
equality. -/
def TableHom (X Y : TableCarrier) : Type := Quotient (tableSetoid X Y)

/-- **The class of a table arrow** (support; ledger G1.comp). -/
def TableHom.ofRep {X Y : TableCarrier} (F : TableArrowRep X Y) : TableHom X Y :=
  Quotient.mk (tableSetoid X Y) F

/-- **`X` is the carrier of the generated type `A`** (support; ledger S0.pres): its elements are
exactly the closed values of `A`, in any order. Every generated type has such a carrier, and it is
nonempty (`tableConservative`). The overlap of the table category with the base is at these
carriers. -/
def TableCarrier.IsValuesOf (X : TableCarrier) (A : CaseSort genSignature.Base) : Prop :=
  ∀ v, v ∈ X.elems ↔ IsValue genSignature A v

/-! ## The targets -/

/-- **The statement: the explicit equality is the equality of rows up to their order** (target,
proved in `CaseTyped.TableCategoryProofs`: `tableEqRowOrder_holds`; ledger G1.comp, given S0.*; the
review of #522, item 6: "explicit table equality/quotient"): two table arrows `X → Y` have the same
pairs iff one is a permutation of the other (`List.Perm`). So the classes of the explicit equality
are the table arrows up to the order of their rows, and nothing else is identified. -/
def tableEqRowOrder : Prop :=
  ∀ (X Y : TableCarrier) (F F' : List (Term signature × Term signature)),
    IsTableArrow X Y F → IsTableArrow X Y F' → (TableEq F F' ↔ F.Perm F')

/-- **The statement: what presenting identifies** (target, proved in
`CaseTyped.TableCategoryProofs`: `tablePresentation_holds`; ledger G1.comp, given S0.*; #58 record
7327471280, H3c.2, l. 21: "At the table presentation quotient"):
- a row table presents its rows;
- a constellation that presents a table arrow `H : X → Y` presents a table arrow `H' : X → Y` iff
  `H'` is equal to `H` in the explicit equality: it presents one function, in every order of its
  rows;
- the empty constellation presents the empty table, and no other list;
- two constellations that present one table correspond occurrence by occurrence, each star a
  variant of its counterpart: they differ by the indices of their stars, the order of each star's
  rays and the names of its variables. -/
def tablePresentation : Prop :=
  (∀ F : List (Term signature × Term signature), PresentsTable (rowTable F) F) ∧
  (∀ (X Y : TableCarrier) (E : RawConstellation signature)
      (H H' : List (Term signature × Term signature)),
    IsTableArrow X Y H → IsTableArrow X Y H' → PresentsTable E H →
      (PresentsTable E H' ↔ TableEq H H')) ∧
  (∀ H : List (Term signature × Term signature),
    PresentsTable (emptyConstellation signature) H ↔ H = []) ∧
  ∀ (E E' : RawConstellation signature) (H : List (Term signature × Term signature)),
    PresentsTable E H → PresentsTable E' H →
      ∃ e : IndexBijection E.Occurrence E'.Occurrence,
        ∀ o, (E.starAt o).Variant (E'.starAt (e.forward o))

/-- **The statement: closure, the selected composites of two table arrows present the composite
function** (target, proved in `CaseTyped.TableCategoryProofs`: `tableClosure_holds`; ledger G1.comp,
given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec); the review of
#517, item 8: "selected-execution closure"; #58 record 7327471280, H3c.2, l. 19: "the result is
precisely the closed table of partial-function composition up to presentation. For total functions
this is total, including empty source"): for table arrows `F : X → Y` and `G : Y → Z`, at any atom
of the cut,
- the composite function has a table: some table arrow `X → Z` is a table of the composite function
  (`IsCompositeTable`), a fact about lists of rows, with no execution;
- every selected composite `E` of `rowTable F` then `rowTable G` (`SelectedCompositeExecution`)
  presents exactly the table arrows `X → Z` of the composite function: `E` presents `H` iff `H` is
  a table arrow `X → Z` and a table of the composite function, for every list `H`;
- with `X` empty, `E` is the empty constellation, by #512's empty-factor absorption.

For every `E`, with every representative and principal solution that `IsSelectedExecution` admits.
That a selected composite exists is `tableCompositeExists`. -/
def tableClosure : Prop :=
  ∀ (b : Nat) (X Y Z : TableCarrier) (F G : List (Term signature × Term signature)),
    IsTableArrow X Y F → IsTableArrow Y Z G →
    (∃ H, IsTableArrow X Z H ∧ IsCompositeTable F G H) ∧
    ∀ E, SelectedCompositeExecution b (rowTable F) (rowTable G) E →
      (∀ H, PresentsTable E H ↔ IsTableArrow X Z H ∧ IsCompositeTable F G H) ∧
      (X.elems = [] → E = emptyConstellation signature)

/-- **The statement: existence, apart, and where `HMGU` is used** (target, proved in
`CaseTyped.TableCategoryProofs`: `tableCompositeExists_holds`; ledger G1.comp, given S0.*, S1.wire,
L.hMGU, with the supplied selection `IsSelectedExecution` (S0.exec); the review of #522, item 5:
"Keep existence conditional on HMGU only for nonempty M"; #58 record 7327471280, H3c.2, l. 19:
"Under HMGU every finite table cut has an ordinary execution … Restrict it to get
selected-execution existence"): for table arrows `F : X → Y` and `G : Y → Z`, at any atom of the
cut,
- with principal unifiers (`HMGU`), a selected composite of `rowTable F` then `rowTable G` exists;
- with an empty table, `F` or `G`, one exists with no hypothesis on unifiers: the empty
  constellation;
- one of the two tables is empty exactly when the source `X` is empty.

So the statement takes `HMGU` exactly when the source is nonempty, where both tables have a row
and the selected composite has a star for each element of `X`. `HMGU` is not necessary there:
`CaseTyped.TableCategoryProofs`' `tableCompositeExistsUnconditional_holds` proves the first clause
with no hypothesis on unifiers (the review of #528, item 3), the principal solutions of a cut of
closed tables being given explicitly; this statement, kept as it was, is its corollary. -/
def tableCompositeExists : Prop :=
  ∀ (b : Nat) (X Y Z : TableCarrier) (F G : List (Term signature × Term signature)),
    IsTableArrow X Y F → IsTableArrow Y Z G →
    (HMGU → ∃ E, SelectedCompositeExecution b (rowTable F) (rowTable G) E) ∧
    ((F = [] ∨ G = []) → ∃ E, SelectedCompositeExecution b (rowTable F) (rowTable G) E) ∧
    ((F = [] ∨ G = []) ↔ X.elems = [])

/-- **The statement: units** (target, proved in `CaseTyped.TableCategoryProofs`: `tableUnits_holds`;
ledger G1.comp, given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec);
the review of #522, item 6: "units"): the identity table of a carrier is a table arrow from it to
itself, and for a table arrow `F : X → Y`, at any atom of the cut,
- every selected composite of the identity table of `X` then `F` presents `F`, and every list it
  presents is equal to `F` in the explicit equality;
- every selected composite of `F` then the identity table of `Y` presents `F`, and every list it
  presents is equal to `F` in the explicit equality.

The equality proved is the explicit table equality, of every table read off every execution. -/
def tableUnits : Prop :=
  ∀ X : TableCarrier, IsTableArrow X X (idTable X) ∧
    ∀ (b : Nat) (Y : TableCarrier) (F : List (Term signature × Term signature)),
      IsTableArrow X Y F →
      (∀ E, SelectedCompositeExecution b (rowTable (idTable X)) (rowTable F) E →
        PresentsTable E F ∧ ∀ H, PresentsTable E H → TableEq H F) ∧
      ∀ E, SelectedCompositeExecution b (rowTable F) (rowTable (idTable Y)) E →
        PresentsTable E F ∧ ∀ H, PresentsTable E H → TableEq H F

/-- **The statement: associativity** (target, proved in `CaseTyped.TableCategoryProofs`:
`tableAssoc_holds`; ledger G1.comp, given S0.*, S1.wire, with the supplied selection
`IsSelectedExecution` (S0.exec); the review of #522, item 6: "associativity"): for table arrows
`F : W → X`, `G : X → Y` and `H : Y → Z`, cut at the atoms `b` and `c` as in `compositionAssoc`,
- on one side, any selected composite `E₁` of `F` then `G`, any table `K₁` that it presents, any
  selected composite `E₂` of `K₁` then `H`, and any table `L` that it presents;
- on the other, any selected composite `E₃` of `G` then `H`, any table `K₂` that it presents, any
  selected composite `E₄` of `F` then `K₂`, and any table `L'` that it presents;

then `L` and `L'` are table arrows `W → Z`, equal in the explicit equality. So the equality proved
is the explicit table equality, for every execution of each side. The second cut of each side is of
the row table of a table read off the first composite, since the arrows of this category are
tables; the cut of the first composite itself, a constellation that is not a row table, is not
stated. -/
def tableAssoc : Prop :=
  ∀ (b c : Nat) (W X Y Z : TableCarrier) (F G H : List (Term signature × Term signature)),
    IsTableArrow W X F → IsTableArrow X Y G → IsTableArrow Y Z H →
    ∀ (E₁ E₂ E₃ E₄ : RawConstellation signature)
      (K₁ K₂ L L' : List (Term signature × Term signature)),
      SelectedCompositeExecution b (rowTable F) (rowTable G) E₁ → PresentsTable E₁ K₁ →
      SelectedCompositeExecution c (rowTable K₁) (rowTable H) E₂ → PresentsTable E₂ L →
      SelectedCompositeExecution c (rowTable G) (rowTable H) E₃ → PresentsTable E₃ K₂ →
      SelectedCompositeExecution b (rowTable F) (rowTable K₂) E₄ → PresentsTable E₄ L' →
      IsTableArrow W Z L ∧ IsTableArrow W Z L' ∧ TableEq L L'

/-- **The statement: the empty carrier is initial** (target, proved in
`CaseTyped.TableCategoryProofs`: `tableInitial_holds`; ledger G1.comp, given S0.*; the review of
#522, item 6: "initial-object universal property"; #58 record 7327471280, H3c.2, l. 21: "The
empty-domain table is unique by the table grammar, NOT by unrestricted sequent membership"):
- the empty table's constellation is the empty constellation;
- a carrier with no element is the empty carrier;
- for every carrier `Y`, the empty table is a table arrow from the empty carrier to `Y`, and every
  table arrow from the empty carrier to `Y` is equal to it in the explicit equality: one arrow,
  and one only;
- no table arrow goes from a nonempty carrier to the empty one.

The uniqueness is among table arrows, in the explicit equality. Nothing is claimed about the
members of a sequent, about `≃_c`, or about a sort with no value. -/
def tableInitial : Prop :=
  rowTable ([] : List (Term signature × Term signature)) = emptyConstellation signature ∧
  (∀ X : TableCarrier, X.elems = [] → X = emptyCarrier) ∧
  ∀ Y : TableCarrier,
    IsTableArrow emptyCarrier Y [] ∧
    (∀ F, IsTableArrow emptyCarrier Y F → TableEq F []) ∧
    ∀ (X : TableCarrier) (F : List (Term signature × Term signature)),
      X.elems ≠ [] → ¬ IsTableArrow X emptyCarrier F

/-- **The statement: the comparison with finite sets** (target, proved in
`CaseTyped.TableCategoryProofs`: `tableComparison_holds`; ledger G1.cmor, given S0.*, S1.wire, with
the supplied selection `IsSelectedExecution` (S0.exec); the review of #512, item 8: "FinSet
comparison"; #58 record 7327471280, H3c.2, l. 21: "this gives the finite-set category including
initial object"). FinSet is supplied, as an oracle: a finite set is some `Fin n`, with `n = 0`
allowed, and a function is a function between such types.
1. *Objects*: the positions of a carrier number its elements, each once.
2. *Arrows*: a table arrow `X → Y` has exactly one function between the positions
   (`TableFunction`).
3. *Well defined, and faithful*: two table arrows are equal in the explicit equality iff their
   functions are equal.
4. *Full*: every function between the positions is a table arrow's.
5. *Identities*: the identity table's function is the identity.
6. *Composition*: for table arrows `F : X → Y` and `G : Y → Z` with functions `φ` and `ψ`, every
   table that a selected composite of `F` then `G` presents has the function `ψ ∘ φ`; composition
   itself is selected execution.
7. *Every finite size is a carrier's*, zero included.

So table arrows up to the explicit equality correspond one to one to the functions between the
positions, compatibly with composition and identities (2–6), and every finite set `Fin n`, `n ≥ 0`,
is the set of positions of a carrier (7). These are the clauses of a full, faithful and essentially
surjective comparison; no equivalence of categories is stated as one theorem, and no isomorphism
of categories is asserted. Clause 6 quantifies over every selected composite; that one exists is
`tableCompositeExists`. -/
def tableComparison : Prop :=
  (∀ X : TableCarrier, (∀ i j : Fin X.elems.length, X.elems.get i = X.elems.get j → i = j) ∧
    ∀ v, v ∈ X.elems ↔ ∃ i : Fin X.elems.length, X.elems.get i = v) ∧
  (∀ (X Y : TableCarrier) (F : List (Term signature × Term signature)), IsTableArrow X Y F →
    ∃ φ, TableFunction X Y F φ ∧ ∀ φ', TableFunction X Y F φ' → φ' = φ) ∧
  (∀ (X Y : TableCarrier) (F F' : List (Term signature × Term signature))
      (φ φ' : Fin X.elems.length → Fin Y.elems.length),
    IsTableArrow X Y F → IsTableArrow X Y F' → TableFunction X Y F φ →
      TableFunction X Y F' φ' → (TableEq F F' ↔ φ = φ')) ∧
  (∀ (X Y : TableCarrier) (φ : Fin X.elems.length → Fin Y.elems.length),
    ∃ F, IsTableArrow X Y F ∧ TableFunction X Y F φ) ∧
  (∀ X : TableCarrier, TableFunction X X (idTable X) fun i => i) ∧
  (∀ (b : Nat) (X Y Z : TableCarrier) (F G : List (Term signature × Term signature))
      (φ : Fin X.elems.length → Fin Y.elems.length)
      (ψ : Fin Y.elems.length → Fin Z.elems.length),
    IsTableArrow X Y F → IsTableArrow Y Z G → TableFunction X Y F φ → TableFunction Y Z G ψ →
    ∀ (E : RawConstellation signature) (H : List (Term signature × Term signature)),
      SelectedCompositeExecution b (rowTable F) (rowTable G) E → PresentsTable E H →
        TableFunction X Z H fun i => ψ (φ i)) ∧
  ∀ n : Nat, ∃ X : TableCarrier, X.elems.length = n

/-- **The statement: the table category, bundled as data, under `HMGU`** (target, proved in
`CaseTyped.TableCategoryProofs`: `tableCategoryBundled_holds`, by the record `tableCategory`; ledger
G1.comp, given S0.*, S1.wire, L.hMGU, with the supplied selection `IsSelectedExecution` (S0.exec);
the review of #512, item 8; the review of #498 for the bundled form): with principal unifiers,
there is a category as data (`LocalisedStellar.CategoryData`), with a map `obj` from the carriers
to its objects and maps `hom` from the classes of table arrows (`TableHom`) to its arrows, such that
- `obj` is a bijection, and each `hom` is: its objects are the carriers and its arrows the classes
  of table arrows under the explicit equality;
- its identity at `X` is the class of the identity table;
- its composition is computed by every selected composite: for table arrows `F : X → Y` and
  `G : Y → Z`, every selected composite `E` of their row tables, at any atom, and every table arrow
  `H : X → Z` that `E` presents, the composite of the classes of `F` and of `G` is the class of
  `H`;
- the empty carrier is initial: it has exactly one arrow to every object.

The unit laws and associativity are the record's fields, equations of classes. What the statements
above lack for a record with no hypothesis is a total composition: a selected composite of two
nonempty tables exists under `HMGU` (`tableCompositeExists`), so the record is stated under it, as
#498's `CaseHom.comp` takes it. With an empty source no unifier is needed, and the composite is
the empty table's class whatever was chosen. The hypothesis is not needed at a nonempty source
either (the review of #528's follow-up): `CaseTyped.TableCategoryProofs`'
`tableCategoryBundledUnconditional_holds` is this statement with no `HMGU`, of which this one, kept
as it was, is a consequence. -/
def tableCategoryBundled : Prop :=
  HMGU → ∃ (𝒞 : LocalisedStellar.CategoryData) (obj : TableCarrier → 𝒞.Obj)
      (hom : (X Y : TableCarrier) → TableHom X Y → 𝒞.Hom (obj X) (obj Y)),
    ((∀ X X', obj X = obj X' → X = X') ∧ ∀ O : 𝒞.Obj, ∃ X, obj X = O) ∧
    (∀ X Y, (∀ f f', hom X Y f = hom X Y f' → f = f') ∧
      ∀ g : 𝒞.Hom (obj X) (obj Y), ∃ f, hom X Y f = g) ∧
    (∀ (X : TableCarrier) (h : IsTableArrow X X (idTable X)),
      𝒞.id (obj X) = hom X X (TableHom.ofRep ⟨idTable X, h⟩)) ∧
    (∀ (b : Nat) (X Y Z : TableCarrier) (F : TableArrowRep X Y) (G : TableArrowRep Y Z)
        (E : RawConstellation signature) (H : TableArrowRep X Z),
      SelectedCompositeExecution b (rowTable F.1) (rowTable G.1) E → PresentsTable E H.1 →
        𝒞.comp (hom Y Z (TableHom.ofRep G)) (hom X Y (TableHom.ofRep F)) =
          hom X Z (TableHom.ofRep H)) ∧
    ∀ Y : TableCarrier, ∃ f : 𝒞.Hom (obj emptyCarrier) (obj Y),
      ∀ f' : 𝒞.Hom (obj emptyCarrier) (obj Y), f' = f

/-- **The statement: conservativity on the overlap with the base** (target, proved in
`CaseTyped.TableCategoryProofs`: `tableConservative_holds`; ledger G1.eqc, given S0.*, S1.wire, with
the supplied selection `IsSelectedExecution` (S0.exec); #58 record 7327471280, H3c.2, l. 21: "full
comparison to the old EquivC quotient for the *extended signature* needs a separate proof, not
inferred from #496's generated-only D1-b"). The overlap is at the carriers of the generated types
(`TableCarrier.IsValuesOf`), each of which has a closed value, read at #498's typing
`arrowTyping A B`.
- Every generated type has a carrier.
- For carriers `X` of `A` and `Y` of `B`: `X` is nonempty; the row table of a table arrow `X → Y`
  is a case-defined arrow `A → B` (`CaseArrow`), and its relation is the table's pairs; two table
  arrows are equal in the explicit equality iff their row tables are `≃_c`; and every case-defined
  arrow `A → B` is `≃_c` to the row table of a table arrow `X → Y`.
- For a carrier `X` of `A`, a carrier `Y` of `B` and table arrows `X → Y` and `Y → Z`, the selected
  composites of their row tables are their composites (`CompositeExecution`), by #512's nonempty
  conservativity.

D1-b is used at the generated types only, each inhabited: nothing is claimed of `≃_c` at a sort
with no value, and the explicit equality of table arrows between other carriers, the empty one
among them, is not compared with `≃_c`. -/
def tableConservative : Prop :=
  (∀ A : CaseSort genSignature.Base, ∃ X : TableCarrier, X.IsValuesOf A) ∧
  (∀ (A B : CaseSort genSignature.Base) (X Y : TableCarrier), X.IsValuesOf A → Y.IsValuesOf B →
    X.elems ≠ [] ∧
    (∀ F, IsTableArrow X Y F →
      CaseArrow (arrowTyping A B) 0 1 (rowTable F) ∧
      ∀ x y, ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0)
        (rootSite 1) (rowTable F) x y ↔ (x, y) ∈ F) ∧
    (∀ F F', IsTableArrow X Y F → IsTableArrow X Y F' →
      (TableEq F F' ↔
        EquivC (arrowLocation (arrowTyping A B) 0 1) (rowTable F) (rowTable F'))) ∧
    ∀ f, CaseArrow (arrowTyping A B) 0 1 f →
      ∃ F, IsTableArrow X Y F ∧ EquivC (arrowLocation (arrowTyping A B) 0 1) f (rowTable F)) ∧
  ∀ (A B : CaseSort genSignature.Base) (X Y Z : TableCarrier)
      (F G : List (Term signature × Term signature)),
    X.IsValuesOf A → Y.IsValuesOf B → IsTableArrow X Y F → IsTableArrow Y Z G →
    ∀ (b : Nat) (E : RawConstellation signature),
      SelectedCompositeExecution b (rowTable F) (rowTable G) E ↔
        CompositeExecution b (rowTable F) (rowTable G) E

/-- **The statement: the contrast, one constellation in two readings** (target, proved in
`CaseTyped.TableCategoryProofs`: `tableEmptyContrast_holds`; ledger G1.comp, given S0.*; the review
of #522, item 3: "Source inhabitation is essential; do not confuse an empty constellation at
inhabited sorts with a function out of an empty carrier"; the review of #510, P2: "An empty
constellation at an inhabited sort is not an empty mathematical type"):
- the empty table's constellation is the empty constellation;
- at generated types `A` and `B`, each inhabited, the empty constellation is no member of
  `⊢ A^⊥, B`, is `≃_c` to no case-defined arrow `A → B` (#522 has both), and, as the empty table,
  is no table arrow out of a carrier of `A`;
- as a table arrow, it is the arrow out of the empty carrier: for every carrier `Y` the empty table
  is a table arrow from the empty carrier to `Y`, and the only one.

These are two statements about one constellation: the first is about an arrow between inhabited
sorts, the second about the arrow out of a carrier with no element, which is the carrier of no
generated type. -/
def tableEmptyContrast : Prop :=
  rowTable ([] : List (Term signature × Term signature)) = emptyConstellation signature ∧
  (∀ (A B : CaseSort genSignature.Base) (X Y : TableCarrier), X.IsValuesOf A →
    ¬ arrowSequent (arrowTyping A B) 0 1 (emptyConstellation signature) ∧
    (¬ ∃ f, CaseArrow (arrowTyping A B) 0 1 f ∧
      EquivC (arrowLocation (arrowTyping A B) 0 1) (emptyConstellation signature) f) ∧
    ¬ IsTableArrow X Y []) ∧
  ∀ Y : TableCarrier, IsTableArrow emptyCarrier Y [] ∧
    ∀ F, IsTableArrow emptyCarrier Y F → F = []

end TranscendentalSyntax.MLL.CaseTyped
