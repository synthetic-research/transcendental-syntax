import Experiments.CaseTyped.TableCategoryProofs

/-!
# R_c⁺: the table category's comparisons, bundled (the specification)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the specification of the second follow-up of the
user's review of #528 (review 6164388961, item 5): the comparison of the finite category of
total-function tables (`CaseTyped.TableCategory`, `CaseTyped.TableCategoryProofs`) with finite
sets, as maps on the hom-types, and the inclusion of #498's category of case-defined arrows into
it, through the carriers of values. #528's comparison (`tableComparison`) is at the level of
statements about a table's function; here the comparison is two maps between the hom-types and the
functions between positions, inverse to each other and functorial, and the inclusion is a map on
the hom-types, full, faithful and functorial. Statement first: this module holds the maps and
every target as a `def … : Prop`, with no proof but those a definition needs. The proofs are
`CaseTyped.TableComparisonProofs`'s, where a statement `X` is proved as `X_holds` and the two
comparisons are bundled as `LocalisedStellar.FullyFaithfulTransfer` records. The list of statements
below, and each statement's docstring, mark the ones that are proved.

**What it defines.**
- *The table of a function between positions* (`tableOfFunction`): for
  `φ : Fin |X| → Fin |Y|`, the rows `(xᵢ, y_{φ i})` in the order of `X`. It is a table arrow
  `X → Y` whose function is `φ` (`tableOfFunction_spec`), computed with no choice.
- *The function of a table arrow* (`TableArrowRep.toFunction`), chosen: a table arrow has exactly
  one function between positions (`exists_tableFunction`, `TableFunction.unique`), and reading it
  off the rows needs a decision of equality between terms, which the library's terms do not have.
- *The two maps on the hom-types* (`TableHom.toFunction`, `TableHom.ofFunction`): a class of table
  arrows goes to its representatives' function, the same for all of them
  (`tableEq_iff_tableFunction_eq`), and a function to the class of its table.
- *The table arrow of a case-defined arrow* (`TableArrowRep.ofCaseArrow`), chosen: at carriers `X`
  of `A` and `Y` of `B`, a table arrow `X → Y` whose row table is `≃_c` to the arrow
  (`exists_tableArrow_equivC`; `TableArrowRep.equivC_ofCaseArrow`).
- *The inclusion on the hom-types* (`TableHom.ofCaseHom`): a `≃_c`-class of case-defined arrows
  `A → B` goes to the class of the table arrows of its representatives, the same for all of them,
  by D1-b at the two generated types (`tableEq_iff_equivC`).

**What it states.** Each is a target; one marked proved has its proof in
`CaseTyped.TableComparisonProofs`. All four are proved.
- *The hom correspondence* (`tableHomFunctions`; proved, `tableHomFunctions_holds`):
  `TableHom.toFunction` and `TableHom.ofFunction` are inverse to each other, and they are the
  reading of a table through `TableFunction`: the function of a class is the function of each of
  its tables.
- *It is functorial* (`tableHomFunctorial`; proved, `tableHomFunctorial_holds`): the identity
  class goes to the identity function and the composite, by selected execution with no hypothesis
  on unifiers (`TableHom.compose`), to the composite function; and back, the identity function to
  the identity class and a composite function to the composite class.
- *What a fully faithful transfer needs* (`tableFunctionComparison`; proved,
  `tableFunctionComparison_holds`): on each hom-type the map to functions is injective and
  surjective, and every finite cardinality, zero included, is the number of positions of a
  carrier.
- *The inclusion of #498's category* (`tableCaseInclusion`; proved, `tableCaseInclusion_holds`):
  at carriers of the values of generated types, `TableHom.ofCaseHom` sends the class of `f` to the
  class of `F` exactly when `f ≃_c rowTable F`; it is injective and surjective on each hom-type;
  it sends the identity class to the identity table's class and #498's composite, under `HMGU`, to
  the composite by selected execution; and it commutes with the two comparisons with finite sets,
  #498's `CaseHom.toFun` and `TableHom.toFunction`.

**Source contract.**
- The review of #528 (review 6164388961), item 5: "The comparison is at theorem level: add a
  noncomputable hom equivalence TableHom X Y ≃ (Fin |X| → Fin |Y|), then a bundled
  functor/equivalence to skeletal FinSet … A full faithful inclusion of the old CaseHom category
  via valuesCarrier, with composition preservation, is a valuable next bundled theorem"; and its
  cautions there: "Selected=ordinary conservativity requires both source/middle carriers inhabited
  (Z need not itself be generated). Do not describe the extension as a conservative extension of
  the internal signature or all sequent members"; and item 7: "Bundle comparison maps and old
  overlap as above".
- #528's statements and their proofs: `tableComparison_holds` (`TableFunction`,
  `exists_tableFunction`, `TableFunction.unique`, `tableEq_iff_tableFunction_eq`,
  `exists_tableArrow_of_function`, `tableFunction_idTable`) and `tableConservative_holds`
  (`caseArrow_rowTable`, `tableEq_iff_equivC`, `exists_tableArrow_equivC`), with #512's
  `selectedConservativeNonempty_holds` behind its last clause.
- #498's bundled category (`CaseTyped.ArrowCategory`: `CaseHom`, `CaseHom.comp`, `CaseHom.id`,
  `CaseHom.toFun`), and `LocalisedStellar.CategoryData`'s `FullyFaithfulTransfer`, the record that
  the proofs bundle the two comparisons in.
- The H3c record, #58 comment 7327471280, H3c.2, l. 21: "At the table presentation quotient (or
  chosen canonical tables), this gives the finite-set category including initial object; full
  comparison to the old EquivC quotient for the *extended signature* needs a separate proof".

**What is not claimed.**
- No equivalence of categories as one bundled statement: the base has no such notion.
  `LocalisedStellar.CategoryData` has `FullyFaithfulTransfer`, a fully faithful functor between
  categories reindexed on a type of indices; the comparison with finite sets is one, onto every
  object of its target, and no functor back, no natural isomorphism and no adjunction is stated.
- Nothing about `≃_c` at a carrier that is not the values of a generated type: the inclusion is
  stated at `TableCarrier.IsValuesOf` only, where D1-b applies, each generated type having a closed
  value. The empty carrier and the carriers of plain closed terms of mixed sorts are objects of
  the table category that the inclusion does not reach.
- No conservative extension of the signature or of a sequent's members: the inclusion is of #498's
  category of `≃_c`-classes of case-defined arrows at the fixed typing, and the agreement with the
  base is at the carriers of generated types.
- No internal empty type, no initial object among a sequent's members and no type formation: the
  empty carrier is supplied data of the table grammar, and that it is initial is derived from the
  grammar (`tableInitial_holds`), not from the pole.
- No comparison with the restricted arrows of the constraint compiler, and nothing about the star
  counts of ordinary execution.
- That the function of a table arrow is computed: `TableArrowRep.toFunction` and
  `TableArrowRep.ofCaseArrow` are chosen, and so is every composite.
- No change to Gate 0, to a target of `CaseTyped.Targets`, to `EquivC`, `PSh`,
  `IsSelectedExecution` or `SelectedCompositeExecution`, or to the statement of an existing
  theorem: every declaration here is new.

**Choices made here.**
- *The finite set of a carrier is the type of its positions*, `Fin |X|`, as in #528: a function
  between finite sets is a function between positions, and the comparison's category is the
  category of the functions `Fin m → Fin n`, which `CaseTyped.TableComparisonProofs` defines, the
  base having none.
- *The comparison is two maps and two laws*, with no `Equiv` record: the library has no Mathlib.
- *The map back is computed*: `tableOfFunction` lists the rows in the carrier's order, by
  `List.ofFn`, so choice enters the comparison with functions through `TableArrowRep.toFunction`
  only. The inclusion of #498's category chooses too, in `TableArrowRep.ofCaseArrow`.
- *Functoriality is stated for the composition with no hypothesis* (`TableHom.compose`, the first
  follow-up of the review of #528). For `TableHom.comp hMGU` it follows, the two being equal
  (`TableHom.comp_eq_compose`).
- *The inclusion is stated at any carriers of the values*, `X` of `A` and `Y` of `B`
  (`TableCarrier.IsValuesOf`), in any order of their elements; a choice of a carrier for each type
  makes it a functor (`CaseTyped.TableComparisonProofs`' `tableCaseTransfer`, with
  `valuesCarrier` as one choice). It takes `HMGU` exactly where #498's composition does: in its
  composition clause, through `CaseHom.comp hMGU`. The table side takes none.
- *The ledger* files the two comparisons under G1.cmor, as #528's `tableComparison` is.

**Choice.** `Classical.choice` is used by `TableArrowRep.toFunction`,
`TableArrowRep.toFunction_spec` and `TableHom.toFunction`, which choose a table arrow's function
(`Classical.choose`); by
`TableArrowRep.ofCaseArrow`, `TableArrowRep.equivC_ofCaseArrow` and `TableHom.ofCaseHom`, which
choose a table arrow and go through D1-b; and by the four statements, which mention them (and, for
`tableHomFunctorial` and `tableCaseInclusion`, a selected composite). Choice-free:
`tableOfFunction`, `tableOfFunction_spec`, `TableArrowRep.ofFunction` and `TableHom.ofFunction`: 4
of this module's 14 public declarations.

**Ledger** (plan §4). Scope: base. Supplied here: nothing; the grammar is
`CaseTyped.TableCategory`'s. Support (G1.cmor): the maps `tableOfFunction`,
`TableArrowRep.toFunction`, `TableArrowRep.ofFunction`, `TableHom.toFunction`,
`TableHom.ofFunction`, `TableArrowRep.ofCaseArrow` and `TableHom.ofCaseHom`, and the three lemmas
that their definitions need, `tableOfFunction_spec`, `TableArrowRep.toFunction_spec` and
`TableArrowRep.equivC_ofCaseArrow` (proved). Generated here, each a statement, a target until
`CaseTyped.TableComparisonProofs` proves it, as it now does each: `tableHomFunctions` and
`tableFunctionComparison` (G1.cmor, given S0.*); `tableHomFunctorial` (G1.cmor, given S0.*,
S1.wire, the selection being #512's supplied `IsSelectedExecution`); and `tableCaseInclusion`
(G1.cmor, given S0.*, S1.wire, L.hMGU, which #498's composition takes).

**Imports.** `CaseTyped.TableCategoryProofs`, for the table category (`TableHom`,
`TableArrowRep`, `TableHom.id`, `TableHom.compose`, `TableFunction`, `exists_tableFunction`,
`tableEq_iff_tableFunction_eq`, `tableEq_iff_equivC`, `exists_tableArrow_equivC`); through it
`CaseTyped.TableCategory` (the grammar), `CaseTyped.ArrowCategory` (`CaseArrowRep`, `CaseHom`,
`CaseHom.ofRep`, `CaseHom.id`, `CaseHom.comp`, `CaseHom.toFun`), `CaseTyped.CutDischarge`
(`rowTable`), `CaseTyped.Behaviours` (`EquivC`, `arrowLocation`), `CaseTyped.Execution` (`HMGU`)
and `CaseTyped.Sorts` (`IsValue`, `genSignature`). `CaseTyped.TableComparisonProofs` imports this
module; no foundation module does.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The two maps between table arrows and functions between positions -/

section Maps

variable {X Y : TableCarrier}

/-- **The table of a function between positions** (support; ledger G1.cmor): the rows
`(xᵢ, y_{φ i})`, one for each position `i` of `X`, in the order of `X`. Computed, by `List.ofFn`:
no equality of terms is decided, and nothing is chosen. -/
def tableOfFunction (X Y : TableCarrier) (φ : Fin X.elems.length → Fin Y.elems.length) :
    List (Term signature × Term signature) :=
  List.ofFn fun i => (X.elems.get i, Y.elems.get (φ i))

/-- **The table of a function is a table arrow, and the function is its function** (support;
ledger G1.cmor): its inputs are the elements of `X`, in order, its outputs are in `Y`, and the row
of the `i`-th element of `X` has the `φ i`-th element of `Y` as output. What
`TableHom.ofFunction`'s definition needs. No choice. -/
theorem tableOfFunction_spec (X Y : TableCarrier)
    (φ : Fin X.elems.length → Fin Y.elems.length) :
    IsTableArrow X Y (tableOfFunction X Y φ) ∧ TableFunction X Y (tableOfFunction X Y φ) φ := by
  refine ⟨⟨?_, fun r hr => ?_⟩, fun i => List.mem_ofFn.mpr ⟨i, rfl⟩⟩
  · have e : (tableOfFunction X Y φ).map Prod.fst = X.elems := by
      unfold tableOfFunction
      rw [List.map_ofFn]
      exact List.ofFn_getElem
    rw [e]
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact List.getElem_mem _

namespace TableArrowRep

/-- **The function of a table arrow, chosen** (support; ledger G1.cmor): a table arrow `X → Y` has
a function between positions (`exists_tableFunction`), and exactly one (`TableFunction.unique`);
it is taken by `Classical.choose`. Reading it off the rows would decide equality between terms,
which the library's terms do not have: this is where choice enters the comparison. -/
noncomputable def toFunction (F : TableArrowRep X Y) : Fin X.elems.length → Fin Y.elems.length :=
  Classical.choose (exists_tableFunction F.2)

/-- **The chosen function is the table arrow's function** (support; ledger G1.cmor). -/
theorem toFunction_spec (F : TableArrowRep X Y) : TableFunction X Y F.1 F.toFunction :=
  Classical.choose_spec (exists_tableFunction F.2)

/-- **The table arrow of a function, as a representative** (support; ledger G1.cmor):
`tableOfFunction`, a table arrow by `tableOfFunction_spec`. No choice. -/
def ofFunction (φ : Fin X.elems.length → Fin Y.elems.length) : TableArrowRep X Y :=
  ⟨tableOfFunction X Y φ, (tableOfFunction_spec X Y φ).1⟩

end TableArrowRep

namespace TableHom

/-- **The comparison on the hom-types: a class of table arrows goes to its function between
positions** (support; ledger G1.cmor; the review of #528, item 5: "add a noncomputable hom
equivalence TableHom X Y ≃ (Fin |X| → Fin |Y|)"): the function of any representative
(`TableArrowRep.toFunction`), the same for table arrows equal in the explicit equality
(`tableEq_iff_tableFunction_eq`). -/
noncomputable def toFunction : TableHom X Y → Fin X.elems.length → Fin Y.elems.length :=
  Quotient.lift TableArrowRep.toFunction fun F F' h =>
    (tableEq_iff_tableFunction_eq F.2 F'.2 F.toFunction_spec F'.toFunction_spec).mp h

/-- **The comparison back: a function between positions goes to the class of its table** (support;
ledger G1.cmor): the class of `tableOfFunction`. No choice. -/
def ofFunction (φ : Fin X.elems.length → Fin Y.elems.length) : TableHom X Y :=
  ofRep (TableArrowRep.ofFunction φ)

end TableHom

end Maps

/-! ## The inclusion of the case-defined arrows, on the hom-types -/

section Inclusion

variable {A B : CaseSort genSignature.Base} {X Y : TableCarrier}

/-- **The table arrow of a case-defined arrow, chosen** (support; ledger G1.cmor): for carriers `X`
of `A` and `Y` of `B`, a case-defined arrow `f : A → B` is `≃_c` to the row table of a table arrow
`X → Y` (`exists_tableArrow_equivC`); one is taken, by `Classical.choose`. Any two are equal in the
explicit equality (`tableEq_iff_equivC`). -/
noncomputable def TableArrowRep.ofCaseArrow (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B)
    (f : CaseArrowRep A B) : TableArrowRep X Y :=
  ⟨Classical.choose (exists_tableArrow_equivC hX hY f.2),
    (Classical.choose_spec (exists_tableArrow_equivC hX hY f.2)).1⟩

/-- **A case-defined arrow is `≃_c` to the row table of its table arrow** (support; ledger
G1.cmor). -/
theorem TableArrowRep.equivC_ofCaseArrow (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B)
    (f : CaseArrowRep A B) :
    EquivC (arrowLocation (arrowTyping A B) 0 1) f.1
      (rowTable (TableArrowRep.ofCaseArrow hX hY f).1) :=
  (Classical.choose_spec (exists_tableArrow_equivC hX hY f.2)).2

/-- **The inclusion on the hom-types: a class of case-defined arrows goes to the class of its
table arrows** (support; ledger G1.cmor; the review of #528, item 5: "A full faithful inclusion of
the old CaseHom category via valuesCarrier"): for carriers `X` of `A` and `Y` of `B`, the class of
`f` goes to the class of a table arrow whose row table is `≃_c` to `f`
(`TableArrowRep.ofCaseArrow`), the same for `≃_c` arrows: the two row tables are then `≃_c`, so
the two table arrows are equal in the explicit equality, by D1-b at `A` and `B`
(`tableEq_iff_equivC`). -/
noncomputable def TableHom.ofCaseHom (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B) :
    CaseHom A B → TableHom X Y :=
  Quotient.lift (fun f => TableHom.ofRep (TableArrowRep.ofCaseArrow hX hY f)) fun f g hfg =>
    Quotient.sound (s := tableSetoid X Y)
      ((tableEq_iff_equivC hX hY (TableArrowRep.ofCaseArrow hX hY f).2
        (TableArrowRep.ofCaseArrow hX hY g).2).mpr
        (EquivC.trans (EquivC.symm (TableArrowRep.equivC_ofCaseArrow hX hY f))
          (EquivC.trans hfg (TableArrowRep.equivC_ofCaseArrow hX hY g))))

end Inclusion

/-! ## The targets -/

/-- **The statement: the hom correspondence, two maps inverse to each other** (target, proved in
`CaseTyped.TableComparisonProofs`: `tableHomFunctions_holds`; ledger G1.cmor, given S0.*; the
review of #528, item 5: "add a noncomputable hom equivalence TableHom X Y ≃ (Fin |X| → Fin |Y|)"):
for carriers `X` and `Y`,
- a class of table arrows is the class of its function's table:
  `ofFunction (toFunction f) = f`;
- a function between positions is the function of its table's class:
  `toFunction (ofFunction φ) = φ`;
- the function of the class of a table arrow `F` is `F`'s function (`TableFunction`), so the map is
  #528's reading of a table, and `φ` is the function of `F` exactly when `F`'s class goes to `φ`,
  and exactly when `φ` goes to `F`'s class.

So `TableHom X Y` and the functions `Fin |X| → Fin |Y|` correspond one to one, by maps and not
only by statements. The equality of classes is the explicit equality of table arrows (`TableEq`),
and the equality of functions is Lean's. No selected composite enters. -/
def tableHomFunctions : Prop :=
  ∀ X Y : TableCarrier,
    (∀ f : TableHom X Y, TableHom.ofFunction (TableHom.toFunction f) = f) ∧
    (∀ φ : Fin X.elems.length → Fin Y.elems.length,
      TableHom.toFunction (TableHom.ofFunction φ) = φ) ∧
    ∀ (F : TableArrowRep X Y) (φ : Fin X.elems.length → Fin Y.elems.length),
      (TableFunction X Y F.1 φ ↔ TableHom.toFunction (TableHom.ofRep F) = φ) ∧
      (TableFunction X Y F.1 φ ↔ TableHom.ofFunction φ = TableHom.ofRep F)

/-- **The statement: the hom correspondence is functorial** (target, proved in
`CaseTyped.TableComparisonProofs`: `tableHomFunctorial_holds`; ledger G1.cmor, given S0.*, S1.wire,
with the supplied selection `IsSelectedExecution` (S0.exec); the review of #528, item 5: "then a
bundled functor/equivalence to skeletal FinSet"):
- the identity class goes to the identity function;
- the composite of two classes, by selected execution with no hypothesis on unifiers
  (`TableHom.compose`), goes to the composite function;
- back, the identity function goes to the identity class, and a composite function to the composite
  class.

With no `HMGU`, by the first follow-up of the review of #528; for `TableHom.comp hMGU` the same
holds, the two compositions being equal (`TableHom.comp_eq_compose`). The equalities are of
functions between positions and of classes of table arrows. -/
def tableHomFunctorial : Prop :=
  (∀ X : TableCarrier, TableHom.toFunction (TableHom.id X) = fun i => i) ∧
  (∀ (X Y Z : TableCarrier) (f : TableHom X Y) (g : TableHom Y Z),
    TableHom.toFunction (TableHom.compose f g) =
      fun i => TableHom.toFunction g (TableHom.toFunction f i)) ∧
  (∀ X : TableCarrier, TableHom.ofFunction (fun i : Fin X.elems.length => i) = TableHom.id X) ∧
  ∀ (X Y Z : TableCarrier) (φ : Fin X.elems.length → Fin Y.elems.length)
      (ψ : Fin Y.elems.length → Fin Z.elems.length),
    TableHom.ofFunction (fun i => ψ (φ i)) =
      TableHom.compose (TableHom.ofFunction φ) (TableHom.ofFunction ψ)

/-- **The statement: what a fully faithful transfer to the functions between finite sets needs**
(target, proved in `CaseTyped.TableComparisonProofs`: `tableFunctionComparison_holds`, with the
record `tableFunctionTransfer`; ledger G1.cmor, given S0.*; the review of #528, item 5: "a bundled
functor/equivalence to skeletal FinSet"): on each hom-type the map `TableHom.toFunction` is
injective and surjective, the `inj` and `surj` of `LocalisedStellar.FullyFaithfulTransfer`, whose
`map_id` and `map_comp` are `tableHomFunctorial`'s first two clauses; and on objects it is onto:
every finite cardinality, zero included, is the number of positions of a carrier.
`CaseTyped.TableComparisonProofs` bundles them as a record, with the category of the functions
`Fin m → Fin n` that it defines. No equivalence of categories is stated as one theorem. -/
def tableFunctionComparison : Prop :=
  (∀ X Y : TableCarrier,
    (∀ f f' : TableHom X Y, TableHom.toFunction f = TableHom.toFunction f' → f = f') ∧
    ∀ φ : Fin X.elems.length → Fin Y.elems.length, ∃ f : TableHom X Y,
      TableHom.toFunction f = φ) ∧
  ∀ n : Nat, ∃ X : TableCarrier, X.elems.length = n

/-- **The statement: the inclusion of #498's category of case-defined arrows, through the carriers
of values** (target, proved in `CaseTyped.TableComparisonProofs`: `tableCaseInclusion_holds`, with
the record `tableCaseTransfer`; ledger G1.cmor, given S0.*, S1.wire, L.hMGU, with the supplied
selection `IsSelectedExecution` (S0.exec); the review of #528, item 5: "A full faithful inclusion
of the old CaseHom category via valuesCarrier, with composition preservation, is a valuable next
bundled theorem"). On objects a generated type goes to a carrier of its values
(`TableCarrier.IsValuesOf`); on arrows `TableHom.ofCaseHom` sends a `≃_c`-class of case-defined
arrows to a class of table arrows. For generated types `A`, `B`, `C` and carriers `X` of `A`, `Y`
of `B` and `Z` of `C`:
1. *What it is*: the class of `f` goes to the class of a table arrow `F` exactly when `f` is `≃_c`
   to `rowTable F`; so the class of a table arrow's row table, a case-defined arrow, goes to that
   table arrow's class.
2. *Faithful*: it is injective on `CaseHom A B`.
3. *Full*: it is surjective onto `TableHom X Y`.
4. *Identities*: the class of the identity `[+i(x), −o(x)]` at `A` goes to the class of the
   identity table of `X`.
5. *Composition*: under `HMGU`, which #498's composition takes, the composite `CaseHom.comp hMGU`
   of two classes goes to the composite of their images by selected execution
   (`TableHom.compose`), which takes none.
6. *It commutes with the comparisons with finite sets*: the function between positions of the
   image of `f` is #498's `CaseHom.toFun f`, read at the positions' elements.

Its ground is #528's conservativity on the overlap (`tableConservative_holds`), with #512's
`selectedConservativeNonempty_holds` behind the selected composites being the composites. It
depends on the carrier taken for each type, here any carrier of its values, in any order, and on
`HMGU` in clause 5 only. The equalities are of classes: `≃_c` on the case-defined arrows, at
generated types, each inhabited, and the explicit equality on the table arrows. Nothing is claimed
at a carrier that is not the values of a generated type, the empty carrier among them. -/
def tableCaseInclusion : Prop :=
  (∀ (A B : CaseSort genSignature.Base) (X Y : TableCarrier) (hX : X.IsValuesOf A)
      (hY : Y.IsValuesOf B),
    (∀ (f : CaseArrowRep A B) (F : TableArrowRep X Y),
      TableHom.ofCaseHom hX hY (CaseHom.ofRep f) = TableHom.ofRep F ↔
        EquivC (arrowLocation (arrowTyping A B) 0 1) f.1 (rowTable F.1)) ∧
    (∀ (F : TableArrowRep X Y) (h : CaseArrow (arrowTyping A B) 0 1 (rowTable F.1)),
      TableHom.ofCaseHom hX hY (CaseHom.ofRep ⟨rowTable F.1, h⟩) = TableHom.ofRep F) ∧
    (∀ f f' : CaseHom A B,
      TableHom.ofCaseHom hX hY f = TableHom.ofCaseHom hX hY f' → f = f') ∧
    (∀ t : TableHom X Y, ∃ f : CaseHom A B, TableHom.ofCaseHom hX hY f = t) ∧
    ∀ (f : CaseHom A B) (i : Fin X.elems.length) (hx : IsValue genSignature A (X.elems.get i)),
      Y.elems.get (TableHom.toFunction (TableHom.ofCaseHom hX hY f) i) =
        (CaseHom.toFun f ⟨X.elems.get i, hx⟩).1) ∧
  (∀ (A : CaseSort genSignature.Base) (X : TableCarrier) (hX : X.IsValuesOf A),
    TableHom.ofCaseHom hX hX (CaseHom.id A) = TableHom.id X) ∧
  ∀ (hMGU : HMGU) (A B C : CaseSort genSignature.Base) (X Y Z : TableCarrier)
      (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B) (hZ : Z.IsValuesOf C) (f : CaseHom A B)
      (g : CaseHom B C),
    TableHom.ofCaseHom hX hZ (CaseHom.comp hMGU f g) =
      TableHom.compose (TableHom.ofCaseHom hX hY f) (TableHom.ofCaseHom hY hZ g)

end TranscendentalSyntax.MLL.CaseTyped
