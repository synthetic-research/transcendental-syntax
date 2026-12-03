import Experiments.CaseTyped.TableComparison

/-!
# R_c⁺: the table category's comparisons, bundled (the proofs)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the four statements of
`CaseTyped.TableComparison`, the specification of the second follow-up of the user's review of #528
(review 6164388961, item 5), each `X` as `X_holds`, and bundles the two comparisons as
`LocalisedStellar.FullyFaithfulTransfer` records: the comparison of the finite category of
total-function tables with the functions between finite sets, and the inclusion of #498's category
of case-defined arrows through the carriers of values. No statement is changed.

**What it proves.**
- *The hom correspondence* (`tableHomFunctions_holds`): the function of the class of a table arrow
  is that table arrow's function (`TableHom.toFunction_ofRep`, `TableHom.toFunction_eq_iff`); the
  class of a function's table has that function (`TableHom.toFunction_ofFunction`), and a class is
  the class of its function's table (`TableHom.ofFunction_toFunction`,
  `TableHom.ofFunction_eq_iff`). So the two maps are inverse to each other, and the map to
  functions is injective (`TableHom.toFunction_injective`).
- *It is functorial* (`tableHomFunctorial_holds`): the identity class goes to the identity function
  (`TableHom.toFunction_id`, by `tableFunction_idTable`), and the composite by selected execution,
  with no hypothesis on unifiers, to the composite function (`TableHom.toFunction_compose`, by
  #528's `tableComparison_holds` on the chosen composite); and back
  (`TableHom.ofFunction_id`, `TableHom.ofFunction_comp`). For the composition under `HMGU` the same
  holds (`TableHom.toFunction_comp`), the two compositions being equal.
- *What a fully faithful transfer needs* (`tableFunctionComparison_holds`): the map to functions is
  injective and surjective on each hom-type, and every finite cardinality, zero included, is a
  carrier's (`exists_tableCarrier_length`).
- *The comparison with finite sets, bundled* (`tableFunctionTransfer`): a
  `LocalisedStellar.FullyFaithfulTransfer` from the table category with no hypothesis
  (`tableCategoryUnconditional`) to the category of the functions between the finite sets `Fin n`
  (`tableFunctionCategory`, defined here: the base has none), indexed by the carriers, a carrier
  going to the number of its positions. On objects it is onto: every `n`, zero included
  (`tableFunctionTransfer_onto`).
- *The inclusion of #498's category* (`tableCaseInclusion_holds`): at carriers `X` of the values of
  `A` and `Y` of `B`, the class of `f` goes to the class of `F` exactly when `f ≃_c rowTable F`
  (`TableHom.ofCaseHom_eq_iff`), so the class of a table arrow's row table goes to that table
  arrow's class (`TableHom.ofCaseHom_rowTable`); the map is injective and surjective
  (`TableHom.ofCaseHom_injective`, `TableHom.ofCaseHom_surjective`); it sends the identity class to
  the identity table's class (`TableHom.ofCaseHom_id`) and #498's composite, under `HMGU`, to the
  composite by selected execution (`TableHom.ofCaseHom_comp`); and it commutes with the two
  comparisons with finite sets (`TableHom.ofCaseHom_toFunction`).
- *The inclusion, bundled* (`tableCaseTransfer`): for a carrier of the values of each generated
  type, a `LocalisedStellar.FullyFaithfulTransfer` from #498's `caseArrowCategory hMGU` to the
  table category with no hypothesis, indexed by the generated types; `tableValuesTransfer` is the
  one at `valuesCarrier`. Each object it reaches is a carrier of values, so it is nonempty
  (`tableCaseTransfer_obj`): the inclusion does not reach the empty carrier.

**Source contract.**
- The statements, and the review they come from, are `CaseTyped.TableComparison`'s: the review of
  #528 (review 6164388961), item 5 ("add a noncomputable hom equivalence TableHom X Y ≃ (Fin |X|
  → Fin |Y|), then a bundled functor/equivalence to skeletal FinSet … A full faithful inclusion of
  the old CaseHom category via valuesCarrier, with composition preservation"), and item 7 ("Bundle
  comparison maps and old overlap as above").
- For the proofs: #528's `tableComparison_holds` (its clauses on a table's function, the identity
  table and the tables read off a selected composite) and `tableConservative_holds` (the selected
  composites of two row tables at carriers of values are their composites, by #512's
  `selectedConservativeNonempty_holds`), with `caseArrow_rowTable` and `tableEq_iff_equivC`; #498's
  Lemma A, congruence and D1-b at the fixed typing (`composite_arrowTyping`,
  `composite_congr_arrowTyping`, `equivC_iff_arrowRel_arrowTyping`, `arrowRel_identity`); and
  `LocalisedStellar.CategoryData`'s `FullyFaithfulTransfer` ("a fully faithful functor between the
  categories reindexed on `I`").

**What is not claimed.** What `CaseTyped.TableComparison` does not claim. No equivalence of
categories as one bundled statement: the base has no such notion, and a
`FullyFaithfulTransfer` is a fully faithful functor between the categories reindexed on its
indices, here the carriers and the generated types, with no functor back and no natural
isomorphism. Nothing about `≃_c` at a carrier that is not the values of a generated type: the
inclusion is at `TableCarrier.IsValuesOf`, and it reaches neither the empty carrier nor a carrier
of terms of mixed sorts. No conservative extension of the signature or of a sequent's members, no
internal empty type, no initial object among a sequent's members, no type formation, and no
comparison with the restricted arrows of the constraint compiler. `tableFunctionCategory` is the
category of the functions `Fin m → Fin n` and nothing more: no finite limits or colimits of it are
stated, and no transfer of the table category's initial object through it. No definition of
Gate 0, no target of `CaseTyped.Targets`, no `EquivC`, `PSh`, `IsSelectedExecution` or
`SelectedCompositeExecution`, and no statement of an existing theorem is changed: every
declaration here is new.

**Choices made here.**
- *The category of functions between finite sets is defined here* (`tableFunctionCategory`): its
  objects are the naturals, its arrows `m → n` the functions `Fin m → Fin n`, with Lean's
  composition and identities; its laws hold by `rfl`. The base has no such category:
  `LocalisedStellar.CategoryData` holds the record and its adapters, and #498 compares with FinSet
  through the value sets of the generated types. It is named for the comparison whose target it
  is.
- *The comparison's source is the category with no hypothesis*, `tableCategoryUnconditional`. For
  every `hMGU` it is `tableCategory hMGU` (`tableCategoryAgrees_holds`), so nothing is lost.
- *The inclusion takes a carrier for each generated type as a parameter*, with the proof that it
  lists the type's values; `valuesCarrier`, in `genValues`' order, is one choice
  (`tableValuesTransfer`). Its source is `caseArrowCategory hMGU`, so it takes `HMGU` as #498's
  category does; of its fields only `map_comp` uses it.
- *Composition is preserved through conservativity*: the selected composite that the table side
  chose is an ordinary composite of the two row tables, which is `≃_c` to #498's chosen composite
  by its congruence, and to the row table of the table read off it by D1-b, both being
  case-defined arrows with the relation `R_g ∘ R_f`.

**Choice.** `Classical.choice` is used by 28 of this module's 29 public declarations: all but
`tableFunctionCategory`, whose data are computed. The comparison's lemmas use it through
`TableArrowRep.toFunction`, which chooses a table arrow's function, the two about the map back
among them, whose proofs go through it, and, for those about composition, through the selected
composite; the inclusion's through `TableArrowRep.ofCaseArrow`, D1-b and, for composition, #498's
chosen composite and the selected composite; the three records through the maps they bundle.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, with the H3c record:
- `tableHomFunctions_holds`, `tableFunctionComparison_holds`, `TableHom.ofFunction_toFunction`,
  `TableHom.toFunction_ofFunction`, `TableHom.toFunction_injective`, `TableHom.toFunction_id`,
  `TableHom.ofFunction_id`, `tableFunctionTransfer_onto`, `TableHom.ofCaseHom_eq_iff`,
  `TableHom.ofCaseHom_rowTable`, `TableHom.ofCaseHom_injective`, `TableHom.ofCaseHom_surjective`,
  `TableHom.ofCaseHom_id`, `TableHom.ofCaseHom_toFunction` and `tableCaseTransfer_obj` (G1.cmor,
  given S0.*);
- `tableHomFunctorial_holds`, `TableHom.toFunction_compose` and `TableHom.ofFunction_comp`
  (G1.cmor, given S0.*, S1.wire);
- `tableCaseInclusion_holds`, `TableHom.ofCaseHom_comp` and `TableHom.toFunction_comp` (G1.cmor,
  given S0.*, S1.wire, L.hMGU).

Support (G1.cmor): `TableHom.toFunction_ofRep`, `TableHom.toFunction_eq_iff`,
`TableHom.ofFunction_eq_iff`, `TableHom.ofCaseHom_ofRep` and `tableFunctionCategory`; and, with
the given ids of what they bundle, `tableFunctionTransfer` (given S0.*, S1.wire) and
`tableCaseTransfer` and `tableValuesTransfer` (given S0.*, S1.wire, L.hMGU).

**Imports.** `CaseTyped.TableComparison`, for the specification and its maps; through it
`CaseTyped.TableCategoryProofs` (`tableComparison_holds`, `tableConservative_holds`,
`tableClosure_holds`, `caseArrow_rowTable`, `tableEq_iff_equivC`, `tableEq_iff_tableFunction_eq`,
`TableFunction.unique`, `tableFunction_idTable`, `mem_idTable`, `isTableArrow_idTable`,
`exists_tableCarrier_length`, `valuesCarrier`, `valuesCarrier_isValuesOf`,
`TableCarrier.IsValuesOf.ne_nil`, `TableHom.compose`, `TableArrowRep.compose_spec`,
`TableHom.comp_eq_compose`, `tableCategoryUnconditional`), `CaseTyped.ArrowCategory`
(`CaseHom`, `CaseHom.comp`, `CaseHom.toFun`, `CaseArrowRep.comp_spec`, `CaseArrowRep.toFun_eq_iff`,
`composite_arrowTyping`, `composite_congr_arrowTyping`, `equivC_iff_arrowRel_arrowTyping`,
`arrowRel_identity`, `caseArrowCategory`), `CaseTyped.Composition` (`idArrow_eq_listStar`) and
`LocalisedStellar.CategoryData` (`CategoryData`, `FullyFaithfulTransfer`). It imports no
calibration module, and no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The hom correspondence: table arrows and functions between positions -/

section Functions

variable {X Y Z : TableCarrier}

namespace TableHom

/-- **The function of the class of a table arrow is the chosen function of that table arrow**
(support; ledger G1.cmor): by definition. -/
theorem toFunction_ofRep (F : TableArrowRep X Y) : toFunction (ofRep F) = F.toFunction :=
  rfl

/-- **The class of a table arrow goes to `φ` exactly when `φ` is the table arrow's function**
(support; ledger G1.cmor): the chosen function is a function of the table
(`TableArrowRep.toFunction_spec`), and a table arrow has one only (`TableFunction.unique`). So the
map on the hom-types is #528's reading of a table through `TableFunction`. -/
theorem toFunction_eq_iff (F : TableArrowRep X Y) (φ : Fin X.elems.length → Fin Y.elems.length) :
    toFunction (ofRep F) = φ ↔ TableFunction X Y F.1 φ :=
  ⟨fun h => h ▸ F.toFunction_spec, fun h => TableFunction.unique h F.toFunction_spec F.2⟩

/-- **A class of table arrows is the class of its function's table** (generated; ledger G1.cmor,
given S0.*; the review of #528, item 5): the first law of the correspondence. A table arrow and the
table of its function have one function, so they are equal in the explicit equality
(`tableEq_iff_tableFunction_eq`). -/
theorem ofFunction_toFunction (f : TableHom X Y) : ofFunction (toFunction f) = f :=
  Quotient.inductionOn f fun F => Quotient.sound (s := tableSetoid X Y)
    ((tableEq_iff_tableFunction_eq (tableOfFunction_spec X Y F.toFunction).1 F.2
      (tableOfFunction_spec X Y F.toFunction).2 F.toFunction_spec).mpr rfl)

/-- **A function between positions is the function of its table's class** (generated; ledger
G1.cmor, given S0.*; the review of #528, item 5): the second law of the correspondence, by
`tableOfFunction_spec`. -/
theorem toFunction_ofFunction (φ : Fin X.elems.length → Fin Y.elems.length) :
    toFunction (ofFunction φ) = φ :=
  (toFunction_eq_iff (TableArrowRep.ofFunction φ) φ).mpr (tableOfFunction_spec X Y φ).2

/-- **A function goes to the class of a table arrow exactly when it is that table arrow's
function** (support; ledger G1.cmor): the two laws, with `toFunction_eq_iff`. -/
theorem ofFunction_eq_iff (F : TableArrowRep X Y) (φ : Fin X.elems.length → Fin Y.elems.length) :
    ofFunction φ = ofRep F ↔ TableFunction X Y F.1 φ := by
  constructor
  · intro h
    have h' := congrArg toFunction h
    rw [toFunction_ofFunction] at h'
    exact (toFunction_eq_iff F φ).mp h'.symm
  · intro h
    rw [← (toFunction_eq_iff F φ).mpr h, ofFunction_toFunction]

/-- **The comparison is faithful: injective on the hom-types** (generated; ledger G1.cmor, given
S0.*): it has a left inverse (`ofFunction_toFunction`). -/
theorem toFunction_injective {f f' : TableHom X Y} (h : toFunction f = toFunction f') :
    f = f' := by
  rw [← ofFunction_toFunction f, ← ofFunction_toFunction f', h]

/-- **The comparison keeps identities** (generated; ledger G1.cmor, given S0.*): the identity
table's function is the identity (`tableFunction_idTable`). -/
theorem toFunction_id (X : TableCarrier) : toFunction (id X) = fun i => i :=
  (toFunction_eq_iff (TableArrowRep.id X) _).mpr (tableFunction_idTable X)

/-- **The comparison keeps composition, with no hypothesis on unifiers** (generated; ledger
G1.cmor, given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec)): the
function of `compose f g` is that of `f` followed by that of `g`. The chosen composite is a table
arrow presented by a selected composite of two representatives (`TableArrowRep.compose_spec`), and
every table read off a selected composite has the composite of the factors' functions (#528's
`tableComparison_holds`, its composition clause). Composition itself stays selected execution;
this equation is a theorem about its classes. -/
theorem toFunction_compose (f : TableHom X Y) (g : TableHom Y Z) :
    toFunction (compose f g) = fun i => toFunction g (toFunction f i) :=
  Quotient.inductionOn₂ f g fun F G => by
    obtain ⟨E, hE, hH⟩ := TableArrowRep.compose_spec F G
    exact (toFunction_eq_iff (TableArrowRep.compose F G) _).mpr
      (tableComparison_holds.2.2.2.2.2.1 1 X Y Z F.1 G.1 F.toFunction G.toFunction F.2 G.2
        F.toFunction_spec G.toFunction_spec E _ hE hH)

/-- **The comparison keeps the composition under `HMGU` too** (generated; ledger G1.cmor, given
S0.*, S1.wire, L.hMGU): `TableHom.comp hMGU` is `TableHom.compose`
(`TableHom.comp_eq_compose`). -/
theorem toFunction_comp (hMGU : HMGU) (f : TableHom X Y) (g : TableHom Y Z) :
    toFunction (comp hMGU f g) = fun i => toFunction g (toFunction f i) := by
  rw [comp_eq_compose, toFunction_compose]

/-- **The identity function goes back to the identity class** (generated; ledger G1.cmor, given
S0.*): by `toFunction_id` and injectivity. No choice in the statement's maps; the proof goes
through the chosen function. -/
theorem ofFunction_id (X : TableCarrier) :
    ofFunction (fun i : Fin X.elems.length => i) = id X :=
  toFunction_injective ((toFunction_ofFunction _).trans (toFunction_id X).symm)

/-- **A composite function goes back to the composite class** (generated; ledger G1.cmor, given
S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec)): the class of the table
of `ψ ∘ φ` is the composite, by selected execution, of the classes of the tables of `φ` and of
`ψ`; by `toFunction_compose` and injectivity. -/
theorem ofFunction_comp (φ : Fin X.elems.length → Fin Y.elems.length)
    (ψ : Fin Y.elems.length → Fin Z.elems.length) :
    ofFunction (fun i => ψ (φ i)) = compose (ofFunction φ) (ofFunction ψ) :=
  toFunction_injective (by
    rw [toFunction_ofFunction, toFunction_compose, toFunction_ofFunction, toFunction_ofFunction])

end TableHom

end Functions

/-- **`tableHomFunctions`, proved** (generated; ledger G1.cmor, given S0.*; the review of #528,
item 5: "add a noncomputable hom equivalence TableHom X Y ≃ (Fin |X| → Fin |Y|)"): the two laws
(`TableHom.ofFunction_toFunction`, `TableHom.toFunction_ofFunction`) and the reading through
`TableFunction` (`TableHom.toFunction_eq_iff`, `TableHom.ofFunction_eq_iff`). Choice enters through
the chosen function of a table arrow, and nowhere else. -/
theorem tableHomFunctions_holds : tableHomFunctions := fun _ _ =>
  ⟨TableHom.ofFunction_toFunction, TableHom.toFunction_ofFunction, fun F φ =>
    ⟨(TableHom.toFunction_eq_iff F φ).symm, (TableHom.ofFunction_eq_iff F φ).symm⟩⟩

/-- **`tableHomFunctorial`, proved** (generated; ledger G1.cmor, given S0.*, S1.wire, with the
supplied selection `IsSelectedExecution` (S0.exec); the review of #528, item 5):
`TableHom.toFunction_id`, `TableHom.toFunction_compose`, `TableHom.ofFunction_id` and
`TableHom.ofFunction_comp`. No `HMGU`. -/
theorem tableHomFunctorial_holds : tableHomFunctorial :=
  ⟨TableHom.toFunction_id, fun _ _ _ f g => TableHom.toFunction_compose f g,
    TableHom.ofFunction_id, fun _ _ _ φ ψ => TableHom.ofFunction_comp φ ψ⟩

/-- **`tableFunctionComparison`, proved** (generated; ledger G1.cmor, given S0.*; the review of
#528, item 5): the map to functions is injective (`TableHom.toFunction_injective`) and surjective,
a function being the function of its table's class (`TableHom.toFunction_ofFunction`); and every
finite cardinality, zero included, is a carrier's (`exists_tableCarrier_length`). -/
theorem tableFunctionComparison_holds : tableFunctionComparison :=
  ⟨fun _ _ => ⟨fun _ _ h => TableHom.toFunction_injective h,
    fun φ => ⟨TableHom.ofFunction φ, TableHom.toFunction_ofFunction φ⟩⟩,
    exists_tableCarrier_length⟩

/-! ## The comparison with finite sets, bundled

The category of the functions between the finite sets `Fin n`, as data, and the comparison as a
fully faithful transfer onto its objects. -/

/-- **The category of the functions between the finite sets `Fin n`** (support; ledger G1.cmor;
the review of #528, item 5: "skeletal FinSet"): its objects are the naturals, zero included, its
arrows `m → n` the functions `Fin m → Fin n`, with the composition and the identities of functions;
the laws hold by definition. Defined here, the base having no such category; named for the table
category's comparison, whose target it is. No choice. -/
def tableFunctionCategory : LocalisedStellar.CategoryData where
  Obj := Nat
  Hom m n := Fin m → Fin n
  comp g f := fun i => g (f i)
  id _ := fun i => i
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- **The comparison with finite sets, as a fully faithful transfer** (support; ledger G1.cmor,
given S0.*, S1.wire; the review of #528, item 5: "then a bundled functor/equivalence to skeletal
FinSet"): from the table category with no hypothesis (`tableCategoryUnconditional`) to the category
of the functions between the `Fin n` (`tableFunctionCategory`), indexed by the carriers: a carrier
goes to itself and to the number of its positions, and a class of table arrows to its function
between positions (`TableHom.toFunction`). It is faithful and full
(`TableHom.toFunction_injective`, `TableHom.toFunction_ofFunction`) and keeps composition and
identities (`TableHom.toFunction_compose`, `TableHom.toFunction_id`). A fully faithful functor
between the categories reindexed on the carriers; no equivalence of categories is stated. No
`HMGU`. -/
noncomputable def tableFunctionTransfer :
    LocalisedStellar.FullyFaithfulTransfer tableCategoryUnconditional tableFunctionCategory where
  I := TableCarrier
  a X := X
  b X := X.elems.length
  F _ _ := TableHom.toFunction
  inj _ _ _ _ h := TableHom.toFunction_injective h
  surj _ _ φ := ⟨TableHom.ofFunction φ, TableHom.toFunction_ofFunction φ⟩
  map_comp _ _ _ g f := TableHom.toFunction_compose f g
  map_id X := TableHom.toFunction_id X

/-- **The comparison is onto the objects: every finite cardinality, zero included** (generated;
ledger G1.cmor, given S0.*): every object `n` of the category of functions is the image of a
carrier, the empty carrier for `0` (`exists_tableCarrier_length`). With fullness and faithfulness,
these are the clauses of an equivalence with the category of the functions between the `Fin n`;
the equivalence is not stated as one theorem. -/
theorem tableFunctionTransfer_onto (n : Nat) : ∃ X : TableCarrier, tableFunctionTransfer.b X = n :=
  exists_tableCarrier_length n

/-! ## The inclusion of the case-defined arrows

At carriers `X` of the values of `A` and `Y` of `B`, a class of case-defined arrows `A → B` goes to
the class of a table arrow whose row table is `≃_c` to its arrows. -/

section Inclusion

variable {A B C : CaseSort genSignature.Base} {X Y Z : TableCarrier}

namespace TableHom

/-- **The image of the class of a case-defined arrow is the class of its chosen table arrow**
(support; ledger G1.cmor): by definition. -/
theorem ofCaseHom_ofRep (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B) (f : CaseArrowRep A B) :
    ofCaseHom hX hY (CaseHom.ofRep f) = ofRep (TableArrowRep.ofCaseArrow hX hY f) :=
  rfl

/-- **The class of `f` goes to the class of `F` exactly when `f ≃_c rowTable F`** (generated;
ledger G1.cmor, given S0.*; the review of #528, item 5): `f` is `≃_c` to the row table of its
chosen table arrow (`TableArrowRep.equivC_ofCaseArrow`), and two table arrows are equal in the
explicit equality iff their row tables are `≃_c`, by D1-b at `A` and `B` (`tableEq_iff_equivC`).
So the inclusion does not depend on the table arrow chosen. -/
theorem ofCaseHom_eq_iff (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B) (f : CaseArrowRep A B)
    (F : TableArrowRep X Y) :
    ofCaseHom hX hY (CaseHom.ofRep f) = ofRep F ↔
      EquivC (arrowLocation (arrowTyping A B) 0 1) f.1 (rowTable F.1) := by
  have h₀ := TableArrowRep.equivC_ofCaseArrow hX hY f
  rw [ofCaseHom_ofRep, ofRep_eq_ofRep_iff,
    tableEq_iff_equivC hX hY (TableArrowRep.ofCaseArrow hX hY f).2 F.2]
  exact ⟨fun h => EquivC.trans h₀ h, fun h => EquivC.trans (EquivC.symm h₀) h⟩

/-- **The class of a table arrow's row table goes to that table arrow's class** (generated; ledger
G1.cmor, given S0.*): the row table of a table arrow between carriers of values is a case-defined
arrow (`caseArrow_rowTable`), `≃_c` to itself. -/
theorem ofCaseHom_rowTable (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B) (F : TableArrowRep X Y)
    (h : CaseArrow (arrowTyping A B) 0 1 (rowTable F.1)) :
    ofCaseHom hX hY (CaseHom.ofRep ⟨rowTable F.1, h⟩) = ofRep F :=
  (ofCaseHom_eq_iff hX hY ⟨rowTable F.1, h⟩ F).mpr fun _ _ => Iff.rfl

/-- **The inclusion is faithful: injective on the hom-types** (generated; ledger G1.cmor, given
S0.*): two case-defined arrows with one image are both `≃_c` to one row table, so to one
another. -/
theorem ofCaseHom_injective (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B) {f f' : CaseHom A B}
    (h : ofCaseHom hX hY f = ofCaseHom hX hY f') : f = f' := by
  revert h
  refine Quotient.inductionOn₂ f f' fun g g' h => Quotient.sound (s := caseArrowSetoid A B) ?_
  have h' : ofCaseHom hX hY (CaseHom.ofRep g) = ofRep (TableArrowRep.ofCaseArrow hX hY g') := h
  exact EquivC.trans ((ofCaseHom_eq_iff hX hY g _).mp h')
    (EquivC.symm (TableArrowRep.equivC_ofCaseArrow hX hY g'))

/-- **The inclusion is full: surjective on the hom-types** (generated; ledger G1.cmor, given
S0.*): the class of a table arrow `X → Y` is the image of the class of its row table, a
case-defined arrow `A → B` (`caseArrow_rowTable`). -/
theorem ofCaseHom_surjective (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B) (t : TableHom X Y) :
    ∃ f : CaseHom A B, ofCaseHom hX hY f = t :=
  Quotient.inductionOn t fun F =>
    ⟨CaseHom.ofRep ⟨rowTable F.1, (caseArrow_rowTable hX hY F.2).1⟩, ofCaseHom_rowTable hX hY F _⟩

/-- **The inclusion keeps identities** (generated; ledger G1.cmor, given S0.*): the identity
`[+i(x), −o(x)]` at `A` is `≃_c` to the row table of the identity table of a carrier of `A`'s
values. Both are case-defined arrows `A → A`, the first relating each value to itself
(`arrowRel_identity`) and the second having the identity table's pairs (`caseArrow_rowTable`,
`mem_idTable`), so D1-b applies (`equivC_iff_arrowRel_arrowTyping`). -/
theorem ofCaseHom_id (hX : X.IsValuesOf A) : ofCaseHom hX hX (CaseHom.id A) = id X := by
  refine (ofCaseHom_eq_iff hX hX (CaseArrowRep.id A) (TableArrowRep.id X)).mpr ?_
  obtain ⟨hc, hrel⟩ := caseArrow_rowTable hX hX (isTableArrow_idTable X)
  refine (equivC_iff_arrowRel_arrowTyping (CaseArrowRep.id A).2 hc).mpr fun x y => ?_
  rw [hrel, mem_idTable]
  refine (arrowRel_identity idArrow_eq_listStar A x y).trans ?_
  exact ⟨fun ⟨e, hv⟩ => ⟨(hX x).mpr hv, e.symm⟩, fun ⟨hx, e⟩ => ⟨e.symm, (hX x).mp hx⟩⟩

/-- **The inclusion keeps composition, under `HMGU` where #498's composition takes it**
(generated; ledger G1.cmor, given S0.*, S1.wire, L.hMGU, with the supplied selection
`IsSelectedExecution` (S0.exec); the review of #528, item 5: "with composition preservation"): the
image of #498's composite `CaseHom.comp hMGU f g` is the composite, by selected execution, of the
images of `f` and of `g`. For representatives `f'` and `g'` with table arrows `F` and `G`: the
selected composite `E'` that the table side chose is an ordinary composite of `rowTable F` and
`rowTable G`, both carriers having an element (`tableConservative_holds`, by #512's
`selectedConservativeNonempty_holds`); #498's chosen composite of `f'` and `g'` is `≃_c` to it, by
congruence (`composite_congr_arrowTyping`); and `E'` is `≃_c` to the row table of the table `H`
read off it, both being case-defined arrows `A → C` with the relation `R_G ∘ R_F`
(`composite_arrowTyping`, `caseArrow_rowTable`, `tableClosure_holds`), by D1-b at `A` and `C`. The
table side takes no hypothesis on unifiers. -/
theorem ofCaseHom_comp (hMGU : HMGU) (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B)
    (hZ : Z.IsValuesOf C) (f : CaseHom A B) (g : CaseHom B C) :
    ofCaseHom hX hZ (CaseHom.comp hMGU f g) =
      compose (ofCaseHom hX hY f) (ofCaseHom hY hZ g) :=
  Quotient.inductionOn₂ f g fun f' g' => by
    obtain ⟨hcF, hrelF⟩ := caseArrow_rowTable hX hY (TableArrowRep.ofCaseArrow hX hY f').2
    obtain ⟨hcG, hrelG⟩ := caseArrow_rowTable hY hZ (TableArrowRep.ofCaseArrow hY hZ g').2
    obtain ⟨E', hE', hH⟩ := TableArrowRep.compose_spec (TableArrowRep.ofCaseArrow hX hY f')
      (TableArrowRep.ofCaseArrow hY hZ g')
    -- the selected composite is an ordinary composite, and its table is the composite's
    have hEc := (tableConservative_holds.2.2 A B X Y Z _ _ hX hY
      (TableArrowRep.ofCaseArrow hX hY f').2 (TableArrowRep.ofCaseArrow hY hZ g').2 1 E').mp hE'
    have hcomp := ((((tableClosure_holds 1 X Y Z _ _ (TableArrowRep.ofCaseArrow hX hY f').2
      (TableArrowRep.ofCaseArrow hY hZ g').2).2 E' hE').1 _).mp hH).2
    obtain ⟨hcE, hrelE⟩ := composite_arrowTyping hcF hcG hEc
    obtain ⟨hcH, hrelH⟩ := caseArrow_rowTable hX hZ (TableArrowRep.compose
      (TableArrowRep.ofCaseArrow hX hY f') (TableArrowRep.ofCaseArrow hY hZ g')).2
    have h₁ : EquivC (arrowLocation (arrowTyping A C) 0 1) (CaseArrowRep.comp hMGU f' g').1 E' :=
      composite_congr_arrowTyping f'.2 hcF g'.2 hcG (TableArrowRep.equivC_ofCaseArrow hX hY f')
        (TableArrowRep.equivC_ofCaseArrow hY hZ g') (CaseArrowRep.comp_spec hMGU f' g') hEc
    have h₂ : EquivC (arrowLocation (arrowTyping A C) 0 1) E'
        (rowTable (TableArrowRep.compose (TableArrowRep.ofCaseArrow hX hY f')
          (TableArrowRep.ofCaseArrow hY hZ g')).1) :=
      (equivC_iff_arrowRel_arrowTyping hcE hcH).mpr fun x z => by
        rw [hrelE, hrelH, hcomp x z]
        exact ⟨fun ⟨y, h₁, h₂⟩ => ⟨y, (hrelF x y).mp h₁, (hrelG y z).mp h₂⟩,
          fun ⟨y, h₁, h₂⟩ => ⟨y, (hrelF x y).mpr h₁, (hrelG y z).mpr h₂⟩⟩
    exact (ofCaseHom_eq_iff hX hZ (CaseArrowRep.comp hMGU f' g') _).mpr (EquivC.trans h₁ h₂)

/-- **The inclusion commutes with the two comparisons with finite sets** (generated; ledger
G1.cmor, given S0.*): for a class `f` of case-defined arrows and a position `i` of `X`, the element
of `Y` at the position that the image's function gives is the value that #498's `CaseHom.toFun f`
gives at the `i`-th element of `X`. The relation of a representative is the pairs of its table
arrow, by D1-b (`equivC_iff_arrowRel_arrowTyping`, `caseArrow_rowTable`), and #498's function is
read off that relation (`CaseArrowRep.toFun_eq_iff`). -/
theorem ofCaseHom_toFunction (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B) (f : CaseHom A B)
    (i : Fin X.elems.length) (hx : IsValue genSignature A (X.elems.get i)) :
    Y.elems.get (toFunction (ofCaseHom hX hY f) i) = (CaseHom.toFun f ⟨X.elems.get i, hx⟩).1 :=
  Quotient.inductionOn f fun f' => by
    obtain ⟨hcF, hrelF⟩ := caseArrow_rowTable hX hY (TableArrowRep.ofCaseArrow hX hY f').2
    have hrel := ((equivC_iff_arrowRel_arrowTyping f'.2 hcF).mp
      (TableArrowRep.equivC_ofCaseArrow hX hY f') _ _).mpr
        ((hrelF _ _).mpr ((TableArrowRep.ofCaseArrow hX hY f').toFunction_spec i))
    have hy : IsValue genSignature B
        (Y.elems.get ((TableArrowRep.ofCaseArrow hX hY f').toFunction i)) :=
      (hY _).mp (List.getElem_mem _)
    exact (congrArg Subtype.val ((f'.toFun_eq_iff ⟨X.elems.get i, hx⟩ ⟨_, hy⟩).mpr hrel)).symm

end TableHom

end Inclusion

/-- **`tableCaseInclusion`, proved** (generated; ledger G1.cmor, given S0.*, S1.wire, L.hMGU, with
the supplied selection `IsSelectedExecution` (S0.exec); the review of #528, item 5: "A full
faithful inclusion of the old CaseHom category via valuesCarrier, with composition preservation"):
what the inclusion is (`TableHom.ofCaseHom_eq_iff`, `TableHom.ofCaseHom_rowTable`), faithful and
full (`TableHom.ofCaseHom_injective`, `TableHom.ofCaseHom_surjective`), compatible with the
comparisons with finite sets (`TableHom.ofCaseHom_toFunction`), identities
(`TableHom.ofCaseHom_id`) and composition (`TableHom.ofCaseHom_comp`). `HMGU` is used in the last
clause only, through #498's `CaseHom.comp`. -/
theorem tableCaseInclusion_holds : tableCaseInclusion :=
  ⟨fun _ _ _ _ hX hY => ⟨fun f F => TableHom.ofCaseHom_eq_iff hX hY f F,
      fun F h => TableHom.ofCaseHom_rowTable hX hY F h,
      fun _ _ h => TableHom.ofCaseHom_injective hX hY h, TableHom.ofCaseHom_surjective hX hY,
      fun f i hx => TableHom.ofCaseHom_toFunction hX hY f i hx⟩,
    fun _ _ hX => TableHom.ofCaseHom_id hX,
    fun hMGU _ _ _ _ _ _ hX hY hZ f g => TableHom.ofCaseHom_comp hMGU hX hY hZ f g⟩

/-! ## The inclusion, bundled -/

/-- **The inclusion of #498's category of case-defined arrows, as a fully faithful transfer**
(support; ledger G1.cmor, given S0.*, S1.wire, L.hMGU; the review of #528, item 5: "A full faithful
inclusion of the old CaseHom category via valuesCarrier, with composition preservation, is a
valuable next bundled theorem"): for a carrier `car A` of the values of each generated type `A`,
from #498's bundled category `caseArrowCategory hMGU` to the table category with no hypothesis
(`tableCategoryUnconditional`), indexed by the generated types: `A` goes to itself and to
`car A`, and a `≃_c`-class of case-defined arrows to the class of its table arrows
(`TableHom.ofCaseHom`). It depends on the carriers `car`, any carriers of the values, and on
`HMGU`, which #498's category takes for its composition; the table category takes none. A fully
faithful functor between the categories reindexed on the generated types; it does not reach the
empty carrier (`tableCaseTransfer_obj`). -/
noncomputable def tableCaseTransfer (hMGU : HMGU)
    (car : CaseSort genSignature.Base → TableCarrier) (hcar : ∀ A, (car A).IsValuesOf A) :
    LocalisedStellar.FullyFaithfulTransfer (caseArrowCategory hMGU) tableCategoryUnconditional where
  I := CaseSort genSignature.Base
  a A := A
  b := car
  F A B := TableHom.ofCaseHom (hcar A) (hcar B)
  inj A B _ _ h := TableHom.ofCaseHom_injective (hcar A) (hcar B) h
  surj A B := TableHom.ofCaseHom_surjective (hcar A) (hcar B)
  map_comp A B C g f := TableHom.ofCaseHom_comp hMGU (hcar A) (hcar B) (hcar C) f g
  map_id A := TableHom.ofCaseHom_id (hcar A)

/-- **The objects that the inclusion reaches are carriers of values, each nonempty** (generated;
ledger G1.cmor, given S0.*): the image of a generated type `A` lists the values of `A`, and has an
element, `A` having a closed value (`TableCarrier.IsValuesOf.ne_nil`). So the empty carrier, the
initial object of the table category, is the image of no generated type. -/
theorem tableCaseTransfer_obj (hMGU : HMGU) (car : CaseSort genSignature.Base → TableCarrier)
    (hcar : ∀ A, (car A).IsValuesOf A) (A : CaseSort genSignature.Base) :
    ((tableCaseTransfer hMGU car hcar).b A).IsValuesOf A ∧
      ((tableCaseTransfer hMGU car hcar).b A).elems ≠ [] :=
  ⟨hcar A, (hcar A).ne_nil⟩

/-- **The inclusion through `valuesCarrier`** (support; ledger G1.cmor, given S0.*, S1.wire,
L.hMGU; the review of #528, item 5: "via valuesCarrier"): `tableCaseTransfer` at the carrier of
each generated type that lists its values in `genValues`' order. -/
noncomputable def tableValuesTransfer (hMGU : HMGU) :
    LocalisedStellar.FullyFaithfulTransfer (caseArrowCategory hMGU) tableCategoryUnconditional :=
  tableCaseTransfer hMGU valuesCarrier valuesCarrier_isValuesOf

end TranscendentalSyntax.MLL.CaseTyped
