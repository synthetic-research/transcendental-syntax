import Experiments.CaseTyped.TableCategory
import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.ContextSelected

/-!
# R_c⁺: the finite category of total-function tables, with empty carriers (the proofs)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the statements of
`CaseTyped.TableCategory`, the specification of the finite category of total-function tables with
empty carriers that the reviews of #512, #517 and #522 name next (review 6149883564, item 8;
review 6154361203, item 8; review 6157090838, item 6). Each statement `X` of the specification is
proved here as `X_holds`, in the specification's order, and all eleven are proved. No statement is
changed. Composition is by H3c's selected execution, #512's supplied rule. The fixtures are in
`CaseTyped.TableCategoryCalibration`. It also holds the first follow-up of the review of #528
(review 6164388961, items 3 and 7): a selected composite of two table arrows exists with no
hypothesis on unifiers, so the table category is built with none
(`tableCompositeExistsUnconditional`, `tableCategoryAgrees` and `tableCategoryBundledUnconditional`,
each stated here before its proof, the specification's code being kept as it is).

**What it proves.**
- *The explicit equality and the order of the rows* (`tableEqRowOrder_holds`): two table arrows
  `X → Y` have the same pairs iff one is a permutation of the other (`tableEq_iff_perm`), each
  repeating no row. With it the grammar's facts: a table arrow is total and functional, has one
  row for each element of its source, has closed rows, and is empty iff its source is
  (`IsTableArrow.total`, `IsTableArrow.functional`, `IsTableArrow.length_eq`,
  `IsTableArrow.closedRows`, `IsTableArrow.eq_nil_iff`); and the composite function of two table
  arrows has a table (`exists_compositeTable`), with no execution.
- *What presenting identifies* (`tablePresentation_holds`): a row table presents its rows
  (`presentsTable_rowTable`); a constellation that presents a table arrow presents exactly the
  table arrows equal to it (`PresentsTable.of_tableEq`, `mem_of_presentsTable`); the empty
  constellation presents the empty table only (`presentsTable_empty_iff`); and two constellations
  that present one table correspond occurrence by occurrence, each star a variant of its
  counterpart. A star with the two ground rays `+i(c)` and `−o(d)`, in either order, is a variant
  of the row's star `[+i(c), −o(d)]` (`variant_groundStar_of_rays`), and of no other row's
  (`eq_of_variant_groundStar`).
- *Closure* (`tableClosure_holds`): for table arrows `F : X → Y` and `G : Y → Z`, every selected
  composite `E` of `rowTable F` then `rowTable G` has, at its occurrences, the rows of the composite
  function, each once (`tableComposite_rows`, from #512's `selectedExecutionConserves_holds`); so
  `E` presents a list `H` iff `H` is a table arrow `X → Z` and a table of the composite function.
  With `X` empty, `E` is the empty constellation, by #512's `selectedEmptyAbsorbs_holds`.
- *Existence, apart, with no hypothesis on unifiers* (`tableCompositeExistsUnconditional_holds`, of
  the statement `tableCompositeExistsUnconditional`; the review of #528, item 3): a selected
  composite of the row tables of two table arrows exists, whether the source is empty or not. It is
  `CaseTyped.CutDischarge`'s `tableSelectedExecutionExistsUnconditional_holds`, at R00's root
  relocations: the equations of a cut of closed tables have a principal solution that is given
  explicitly, the wire's variable sent to the closed middle value. `tableCompositeExists_holds` is
  its corollary: the specification's statement keeps `HMGU` in its first clause, and no clause of
  its proof uses it; with an empty table the selected composite is the empty constellation; and one
  of the two tables is empty exactly when the source is.
- *Units* (`tableUnits_holds`): the identity table is a table arrow (`isTableArrow_idTable`), and
  every selected composite of it with `F`, on either side, presents `F`, and only tables equal to
  `F` in the explicit equality (`isCompositeTable_idTable_left`, `isCompositeTable_idTable_right`,
  with closure).
- *Associativity* (`tableAssoc_holds`), in the explicit equality, for every execution of each side
  and every table read off it: closure, four times, and the associativity of relational
  composition on the tables' pairs.
- *The initial object* (`tableInitial_holds`): the empty table is the one table arrow out of the
  empty carrier (`isTableArrow_nil`, `IsTableArrow.eq_nil_iff`), its constellation is the empty
  constellation (`rowTable_nil`), a carrier with no element is the empty carrier
  (`TableCarrier.eq_emptyCarrier`), and no table arrow goes from a nonempty carrier to the empty
  one (`IsTableArrow.source_eq_nil`).
- *The comparison with finite sets* (`tableComparison_holds`), FinSet an oracle, a finite set being
  the type of a carrier's positions: the positions number the elements, each once
  (`TableCarrier.get_injective`, `TableCarrier.mem_iff_get`); a table arrow has exactly one
  function between positions (`exists_tableFunction`, `TableFunction.unique`); two table arrows
  are equal in the explicit equality iff their functions are (`tableEq_iff_tableFunction_eq`);
  every function is a table arrow's (`exists_tableArrow_of_function`); the identity table's
  function is the identity (`tableFunction_idTable`); every table that a selected composite
  presents has the composite of the factors' functions, by closure; and every finite size, zero
  included, is a carrier's (`exists_tableCarrier_length`, by the carriers of the generated types,
  `valuesCarrier`, at #498's `sizedType`).
- *The category, bundled* (`tableCategoryBundled_holds`), under `HMGU`: the record
  `tableCategory hMGU`, a `LocalisedStellar.CategoryData` on the carriers and the classes of table
  arrows (`TableHom`). Its identity is the identity table's class (`TableHom.id`). Its composition
  (`TableHom.comp`) chooses a table arrow presented by a selected composite of two
  representatives' row tables (`exists_presented_composite`, `TableArrowRep.comp`), and is well
  defined because tables read off selected composites of equal factors are equal
  (`tableEq_of_presented`); every selected composite, at any atom, and every table arrow that it
  presents compute the composite class (`TableHom.comp_ofRep`). The unit laws and associativity are
  equations of classes (`TableHom.id_comp`, `TableHom.comp_id`, `TableHom.comp_assoc`), and the
  empty carrier has exactly one arrow to every object (`TableHom.eq_ofRep_nil`), with no unifier.
- *The category, with no hypothesis* (the review of #528, item 3): the composition by selected
  execution is defined with no `HMGU` (`tablePresentedCompositeExists`, `TableArrowRep.compose`,
  `TableHom.compose`), every selected composite computes it (`TableHom.compose_ofRep`), and it has
  the same laws (`TableHom.id_compose`, `TableHom.compose_id`, `TableHom.compose_assoc`). The
  record is `tableCategoryUnconditional`. For every `hMGU` the record `tableCategory hMGU` is equal
  to it, the same objects, arrows, identities and composition (`tableCategoryAgrees_holds`, by
  `TableHom.comp_eq_compose`); and the bundled statement holds with no hypothesis
  (`tableCategoryBundledUnconditional_holds`), `tableCategoryBundled` being its consequence.
- *Conservativity on the overlap with the base* (`tableConservative_holds`), at the carriers of
  generated types, each of which has a closed value: every generated type has a carrier
  (`valuesCarrier`), nonempty (`TableCarrier.IsValuesOf.ne_nil`); the row table of a table arrow
  between two such carriers is #495's ground split of its inputs (`rowTable_eq_groundSplit`), so a
  case-defined arrow whose relation is the table's pairs (`caseArrow_rowTable`); the explicit
  equality is `≃_c` on these row tables, by D1-b (`tableEq_iff_equivC`); every case-defined arrow
  is `≃_c` to one (`exists_tableArrow_equivC`); and their selected composites are their composites
  (#512's `selectedConservativeNonempty_holds`).
- *The contrast* (`tableEmptyContrast_holds`): the empty table's constellation is the empty
  constellation; at generated types it is no member of `⊢ A^⊥, B` (#522's
  `not_arrowSequent_empty`), is `≃_c` to no case-defined arrow, and is no table arrow out of a
  carrier of `A`; and it is the one table arrow out of the empty carrier.

**Source contract.**
- The statements, and the reviews and the record they come from, are
  `CaseTyped.TableCategory`'s: the review of #512 (review 6149883564), item 8; the review of #517
  (review 6154361203), item 8; the review of #522 (review 6157090838), items 3 and 6; the H3c
  record, #58 comment 7327471280, H3c.2, ll. 19 and 21, and H3c.3, l. 27.
- For closure, H3c.2, l. 19: "every selected execution has exactly one occurrence for each
  compatible pair, whose output is the two ground external rays, irrespective of principal
  solution and variant … For finite closed tables of partial *functions* with distinct guards,
  compatible pairs have distinct first guards, hence the result is precisely the closed table of
  partial-function composition up to presentation. For total functions this is total, including
  empty source". Its first sentence is #512's `selectedExecutionConserves_holds`
  (`CaseTyped.CutDischarge`); the rest is proved here, for total functions.
- For the bundled category, #498's quotient interface (`CaseTyped.ArrowCategory`: `CaseHom`,
  `CaseHom.comp`, `CaseHom.comp_ofRep`), whose shape `TableHom`'s follows; for conservativity,
  #498's `caseArrow_groundSplit_values`, the ground split of `genValues A`, of which
  `caseArrow_rowTable` is the form for the inputs in a table's order.
- For existence with no hypothesis, the review of #528 (review 6164388961): item 3 ("Wording
  correction (nonblocking): 'HMGU is needed exactly when source nonempty' should mean 'the present
  general existence proof invokes HMGU only in the nonempty case', not logical necessity. No theorem
  proves HMGU necessary for nonempty closed-table cuts; explicit principal solutions for ground
  paths may remove the global hypothesis. The abstract table category can already be built with
  relational/table composition without HMGU; the operational agreement with supplied executions is
  the additional goal") and item 7 ("Consider local ground unifier existence before adding a second
  execution abstraction").

**What is not claimed.** What `CaseTyped.TableCategory` does not claim: no extension of `EquivC`
or of D1-b to empty sorts (D1-b is used in `tableEq_iff_equivC` and `exists_tableArrow_equivC`
only, at generated types, each with a closed value), no initial object among sequent members and
no hom-set theorem for unrestricted membership, no internal empty type, nothing about the typed
boundary obligations, and no justification of the supplied selection. Closure is for table arrows,
tables of total functions: nothing is proved here about tables of partial functions or of
relations, whose selected composites `selectedExecutionConserves_holds` describes pair by pair.
Nor is the cut of a selected composite itself treated here: a selected composite presents a table,
and the next cut is of that table's row table, which #512's conservation covers; the composite's
own stars have their two rays in either order, at indices that the execution does not fix
(`CaseTyped.TableRawComposites`, the review of #528's third follow-up, treats that cut). No
definition of Gate 0, no target of `CaseTyped.Targets`, no `EquivC`, `PSh` or
`SelectedCompositeExecution`, and no statement of an existing theorem is changed: every
declaration here is new. The follow-up of the review of #528 shows that the table category needs no
`HMGU`, and nothing more: nothing about `HMGU` outside the cuts of closed tables, nothing about a
cut of row tables with variables, and no second notion of execution, the composites being #512's
selected composites. The composition of `tableCategoryUnconditional` still chooses a selected
composite and a table read off it; it is not computable, and no canonical composite is claimed.

**Choices made here.**
- *The rows of a selected composite* (`tableComposite_rows`) are read through #512's key, the
  compatible pair of an occurrence: the row is the first row's input with the second row's output.
  Its four clauses are what closure uses: the star's two rays, the pair of rows behind it, coverage
  of every such pair, and one occurrence for each input.
- *A presentation is built from rows* (`presentsTable_of_rows`): a row at each occurrence, the
  rows those of the table, each once. The position of an occurrence's row in the table is chosen,
  the library's terms having no decidable equality.
- *The bundled composition takes `HMGU`*, as #498's `CaseHom.comp` does, and cuts at the atom
  `1`, as #498 does; `TableHom.comp_ofRep` is at every atom. The chosen representative is a table
  arrow presented by a selected composite, so two choices are made, the composite and the table;
  neither is seen on the classes.
- *The category with no hypothesis is a second record*, `tableCategoryUnconditional`, beside
  `tableCategory hMGU`, whose statement and data are kept: `tableCategoryAgrees` says that the two
  are one, by Lean's equality of records, for every `hMGU`. Its composition is by selected
  execution, as `TableHom.comp`'s is, not by the relational composite of the tables' pairs, which
  needs no execution: that every selected composite computes it is `TableHom.compose_ofRep`.
  `tableCompositeExists_holds` is proved again, from the unconditional statement; its statement is
  the specification's, unchanged.
- *The carrier of a generated type* (`valuesCarrier`) lists its values in `genValues`' order; the
  statements about the overlap are for any carrier with those elements, in any order.
- *The generic list lemmas* stay here, each with one consumer: `perm_of_nodup_of_mem_iff`,
  `exists_indexBijection_of_mem_iff` and `exists_rows_of_forall_mem`. The library's
  `LocalisedStellar.nodup_of_map` and `ProofStructure.inj_of_nodup_map` are used as they stand.

**Choice.** `Classical.choice` is used by 40 of this module's 87 public declarations:
- `presentsTable_of_rows`, which chooses the position of each occurrence's row and the inverse of
  the correspondence (`IndexBijection.ofBijective`);
- the declarations that mention a selected composite, through `SelectedCompositeExecution` (the
  cut union's relocations and `freezeRay`, as in `CaseTyped.CutDischarge`): `tableComposite_rows`,
  `tableClosure_holds`, `tableCompositeExists_holds`, `tableUnits_holds`, `tableAssoc_holds`,
  `tableComparison_holds`, in its composition clause only, `tableEq_of_presented`,
  `exists_presented_composite` and `tableConservative_holds`;
- the bundled composition, which also chooses its representative (`Classical.choose`):
  `TableArrowRep.comp`, `TableArrowRep.comp_spec`, `TableHom.comp`, `TableHom.comp_ofRep`,
  `TableHom.id_comp`, `TableHom.comp_id`, `TableHom.comp_assoc`, `tableCategory` and
  `tableCategoryBundled_holds`;
- the sixteen declarations of the review of #528's follow-up, each of which mentions a selected
  composite: the statements `tableCompositeExistsUnconditional`, `tableCategoryAgrees` and
  `tableCategoryBundledUnconditional` with their `_holds` proofs,
  `tablePresentedCompositeExists`, and the composition with no hypothesis, which chooses its
  representative as `TableArrowRep.comp` does: `TableArrowRep.compose`,
  `TableArrowRep.compose_spec`, `TableHom.compose`, `TableHom.compose_ofRep`,
  `TableHom.id_compose`, `TableHom.compose_id`, `TableHom.compose_assoc`,
  `TableHom.comp_eq_compose` and `tableCategoryUnconditional`. No `HMGU` is assumed: the principal
  solutions are `CaseTyped.CutDischarge`'s explicit ones, of which the execution's constructor
  chooses one for each diagram;
- `rowTable_eq_groundSplit`, which reads a map of terms off the rows (`exists_fun_of_forall_mem`,
  deciding equality of terms classically), and with it, IC6 and D1-b, `caseArrow_rowTable`,
  `tableEq_iff_equivC` and `exists_tableArrow_equivC`;
- `tableEmptyContrast_holds`, through `not_arrowSequent_empty` (D1-a with IC6).

Choice-free, the other 47: the three list lemmas; the grammar's lemmas
(`IsTableArrow.nodup_inputs`, `IsTableArrow.nodup`, `IsTableArrow.input_mem`,
`IsTableArrow.output_mem`, `IsTableArrow.total`, `IsTableArrow.functional`,
`IsTableArrow.length_eq`, `IsTableArrow.closedRows`, `IsTableArrow.eq_nil_iff`,
`IsTableArrow.source_eq_nil`, `tableEq_iff_perm`, `exists_compositeTable`) and
`tableEqRowOrder_holds`; the presentation's (`eq_of_variant_groundStar`,
`variant_groundStar_of_rays`, `presentsTable_rowTable`, `presentsTable_empty_iff`,
`mem_of_presentsTable`, `PresentsTable.of_tableEq`) and `tablePresentation_holds`; the units'
lemmas (`mem_idTable`, `isTableArrow_idTable`, `isCompositeTable_idTable_left`,
`isCompositeTable_idTable_right`); the initial object's (`rowTable_nil`,
`TableCarrier.eq_emptyCarrier`, `isTableArrow_nil`) and `tableInitial_holds`; the comparison's
(`TableCarrier.get_injective`, `TableCarrier.mem_iff_get`, `TableFunction.mem_iff`,
`TableFunction.unique`, `exists_tableFunction`, `tableEq_iff_tableFunction_eq`,
`exists_tableArrow_of_function`, `tableFunction_idTable`, `valuesCarrier`,
`valuesCarrier_isValuesOf`, `exists_tableCarrier_length`); of the bundled interface,
`TableArrowRep.id`, `TableHom.id`, `TableHom.ofRep_eq_ofRep_iff` and `TableHom.eq_ofRep_nil`; and
`TableCarrier.IsValuesOf.ne_nil`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing; the grammar is
`CaseTyped.TableCategory`'s, and the selection is #512's `IsSelectedExecution` (supplied, S0.exec).
Generated here, with the H3c record:
- `tableEqRowOrder_holds`, `tablePresentation_holds`, `tableInitial_holds`,
  `tableEmptyContrast_holds` and `TableHom.eq_ofRep_nil` (G1.comp, given S0.*);
- `tableComposite_rows`, `tableClosure_holds`, `tableUnits_holds`, `tableAssoc_holds` and
  `tableEq_of_presented` (G1.comp, given S0.*, S1.wire);
- `tableCompositeExists_holds`, `exists_presented_composite`, `TableHom.comp_ofRep`,
  `TableHom.id_comp`, `TableHom.comp_id`, `TableHom.comp_assoc` and `tableCategoryBundled_holds`
  (G1.comp, given S0.*, S1.wire, L.hMGU, which their statements take);
- the review of #528's follow-up: the statements `tableCompositeExistsUnconditional` and
  `tableCategoryBundledUnconditional` with their `_holds` proofs,
  `tablePresentedCompositeExists`, `TableHom.compose_ofRep`, `TableHom.id_compose`,
  `TableHom.compose_id` and `TableHom.compose_assoc` (G1.comp, given S0.*, S1.wire, with no L.hMGU:
  they take none); and the statement `tableCategoryAgrees` with its `_holds` proof and
  `TableHom.comp_eq_compose` (G1.comp, given S0.*, S1.wire, L.hMGU: they compare with the
  composition under `HMGU`);
- `tableComparison_holds` (G1.cmor, given S0.*, S1.wire), `caseArrow_rowTable` and
  `exists_tableArrow_equivC` (G1.cmor, given S0.*);
- `tableEq_iff_equivC` (G1.eqc, given S0.*) and `tableConservative_holds` (G1.eqc, given S0.*,
  S1.wire).

Support: the grammar's lemmas, the units' and the initial object's, and `rowTable_eq_groundSplit`
(S0.sequent; `tableEq_iff_perm` S0.interface; `TableCarrier.eq_emptyCarrier` S0.pres); the
presentation's lemmas (S0.exec); the comparison's lemmas on functions (G1.cmor) and on carriers
(S0.pres: `TableCarrier.get_injective`, `TableCarrier.mem_iff_get`, `valuesCarrier`,
`valuesCarrier_isValuesOf`, `exists_tableCarrier_length`, `TableCarrier.IsValuesOf.ne_nil`); the
bundled interface's definitions and lemmas (G1.comp: `TableArrowRep.id`, `TableHom.id` and
`TableHom.ofRep_eq_ofRep_iff`; and, given S0.*, S1.wire and L.hMGU, since they use the selection
and `HMGU`, `TableArrowRep.comp`, `TableArrowRep.comp_spec`, `TableHom.comp` and `tableCategory`;
and, given S0.* and S1.wire only, `TableArrowRep.compose`, `TableArrowRep.compose_spec`,
`TableHom.compose` and `tableCategoryUnconditional`); and the three list lemmas (no item).

**Imports.** `CaseTyped.TableCategory`, for the specification; `CaseTyped.ArrowCategory`, for
#498's sized types (`sizedType`, `length_genValues_sizedType`), D1-b at the fixed typing
(`equivC_iff_arrowRel_arrowTyping`), `valueFunction_arrowRel` and `exists_fun_of_forall_mem`;
`CaseTyped.ContextSelected`, for #522's `not_arrowSequent_empty`. Through them
`CaseTyped.CutDischarge` (`rowTable`, `ClosedRows`, `occurs_rowTable`, `rowTable_apply`,
`ClosedRows.plainArrowShape`, `SelectedCompositeExecution`, `selectedExecutionConserves_holds`,
`selectedEmptyAbsorbs_holds`, `tableSelectedExecutionExistsUnconditional_holds`,
`selectedConservativeNonempty_holds`), `CaseTyped.Composition` (`compositeRelocations_root`),
`CaseTyped.Members` (`equivC_caseArrow_iff_arrowSequent_functional`), `CaseTyped.Realisation`
(`groundStar`, `groundSplit`, `groundSplit_eq_some`, `arrowShape_groundSplit`,
`rcShaped_groundSplit`, `arrowRel_groundSplit_iff`), `CaseTyped.DeterminacyCriterion`
(`arrowSequent_iff_exhaustiveAt`), `CaseTyped.ArrowRelations` (`exhaustiveAt_iff_arrowRel`),
`CaseTyped.CoPoints` (`genValue`, `isValue_genValue`), `CaseTyped.PointBiorthogonals` (`genValues`,
`mem_genValues_iff`, `genValues_nodup`, `instanceSet_value_iff`), `CaseTyped.Grounding`
(`ground_of_isValue`, `InTWith.exists_of_hasVar`), `CaseTyped.Sorts` (`exists_fin_family`,
`eq_nil_of_forall_not_mem`, `unitTerm`, `InTWith.plainTerm`, `InTWith.mono`),
`LocalisedStellar.GNetCells` (`nodup_of_map`), `LocalisedStellar.CategoryData` (the record), the
localised model's `siteRay_inj` and `rename_siteRay`, and the library's
`ProofStructure.inj_of_nodup_map`, `IndexBijection.ofTwo`, `IndexBijection.ofBijective`,
`starAt_of_eq_some`, `not_occurs_empty`, `Term.rename_eq_subst`, `Term.subst_of_ground` and
`RawStar.Variant`'s lemmas. It imports no calibration module; `CaseTyped.TableCategoryCalibration`,
`CaseTyped.TableComparison`, the specification of the bundled comparisons, and
`CaseTyped.TableRawComposites`, the raw continuation, import it, and through the second its
proofs, `CaseTyped.TableComparisonProofs`; no foundation module does.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Lists: permutations of lists with no repetition, and rows with distinct inputs -/

section Lists

/-- **Two lists with no repetition and the same members are permutations of one another** (support;
ledger `-`): by induction on the first, splitting the second at the first's head
(`List.append_of_mem`, `List.perm_middle`). The library's `List.perm_ext_iff_of_nodup` states it
with `Classical.choice`; this proof uses none. -/
theorem perm_of_nodup_of_mem_iff {α : Type} : ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup →
    (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁.Perm l₂
  | [], l₂, _, _, h => by
      have : l₂ = [] := eq_nil_of_forall_not_mem fun a ha => List.not_mem_nil ((h a).mpr ha)
      rw [this]
  | a :: t, l₂, h₁, h₂, h => by
      obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem ((h a).mp List.mem_cons_self)
      have ht := List.nodup_cons.mp h₁
      have hs := List.nodup_cons.mp (List.perm_middle.nodup h₂)
      refine List.perm_cons_append_cons a (perm_of_nodup_of_mem_iff ht.2 hs.2 fun c => ?_)
      constructor
      · intro hc
        have hc' := (h c).mp (List.mem_cons_of_mem a hc)
        rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp hc') with rfl | hc''
        · exact absurd hc ht.1
        · exact hc''
      · intro hc
        have hc' := (h c).mpr (List.perm_middle.mem_iff.mpr (List.mem_cons_of_mem a hc))
        rcases List.mem_cons.mp hc' with rfl | hc''
        · exact absurd hc hs.1
        · exact hc''

/-- **The positions of two lists with no repetition and the same members correspond** (support;
ledger `-`): a bijection of positions that keeps the entries. Each way is a finite choice of a
position (`exists_fin_family`), and the two are inverse because no entry is repeated. No choice. -/
theorem exists_indexBijection_of_mem_iff {α : Type} {l l' : List α} (hl : l.Nodup)
    (hl' : l'.Nodup) (h : ∀ a, a ∈ l ↔ a ∈ l') :
    ∃ σ : IndexBijection (Fin l.length) (Fin l'.length), ∀ i, l'.get (σ.forward i) = l.get i := by
  obtain ⟨f, hf⟩ := exists_fin_family
    (P := fun (i : Fin l.length) (j : Fin l'.length) => l'.get j = l.get i) fun i => by
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp ((h _).mp (List.getElem_mem i.isLt))
      exact ⟨⟨j, hj⟩, e⟩
  obtain ⟨g, hg⟩ := exists_fin_family
    (P := fun (j : Fin l'.length) (i : Fin l.length) => l.get i = l'.get j) fun j => by
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp ((h _).mpr (List.getElem_mem j.isLt))
      exact ⟨⟨i, hi⟩, e⟩
  exact ⟨⟨f, g, fun i => Fin.ext ((List.Nodup.getElem_inj hl).mp ((hg (f i)).trans (hf i))),
    fun j => Fin.ext ((List.Nodup.getElem_inj hl').mp ((hf (g j)).trans (hg j)))⟩, hf⟩

/-- **Finite choice, into lists of rows** (support; ledger `-`): a relation total on a list is read
as a list of rows with those inputs, in order. By induction on the list, with no choice: the rows
are a list, not a map of terms, so no equality of terms is decided (`exists_fun_of_forall_mem`, in
`CaseTyped.ArrowCategory`, reads a map and decides it classically). -/
theorem exists_rows_of_forall_mem {α β : Type} {P : α → β → Prop} : ∀ {l : List α},
    (∀ x ∈ l, ∃ y, P x y) → ∃ F : List (α × β), F.map Prod.fst = l ∧ ∀ r ∈ F, P r.1 r.2
  | [], _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
  | x :: l, h => by
      obtain ⟨y, hy⟩ := h x List.mem_cons_self
      obtain ⟨F, hF, hP⟩ := exists_rows_of_forall_mem fun z hz => h z (List.mem_cons_of_mem x hz)
      refine ⟨(x, y) :: F, by rw [List.map_cons, hF], fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hy
      · exact hP r hr'

end Lists

/-! ## The grammar: a table arrow is a total function, given by its rows -/

section Grammar

variable {X Y Z : TableCarrier} {F F' G H : List (Term signature × Term signature)}

/-- **The inputs of a table arrow are distinct** (support; ledger S0.sequent). -/
theorem IsTableArrow.nodup_inputs (hF : IsTableArrow X Y F) : (F.map Prod.fst).Nodup :=
  hF.1.nodup_iff.mpr X.nodup

/-- **A table arrow repeats no row** (support; ledger S0.sequent). -/
theorem IsTableArrow.nodup (hF : IsTableArrow X Y F) : F.Nodup :=
  LocalisedStellar.nodup_of_map hF.nodup_inputs

/-- **The input of a row of a table arrow `X → Y` is in `X`** (support; ledger S0.sequent). -/
theorem IsTableArrow.input_mem (hF : IsTableArrow X Y F) {x y : Term signature}
    (h : (x, y) ∈ F) : x ∈ X.elems :=
  hF.1.mem_iff.mp (List.mem_map.mpr ⟨(x, y), h, rfl⟩)

/-- **The output of a row of a table arrow `X → Y` is in `Y`** (support; ledger S0.sequent). -/
theorem IsTableArrow.output_mem (hF : IsTableArrow X Y F) {x y : Term signature}
    (h : (x, y) ∈ F) : y ∈ Y.elems :=
  hF.2 (x, y) h

/-- **A table arrow is total: every element of `X` has a row** (support; ledger S0.sequent). -/
theorem IsTableArrow.total (hF : IsTableArrow X Y F) {x : Term signature} (hx : x ∈ X.elems) :
    ∃ y, (x, y) ∈ F := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (hF.1.mem_iff.mpr hx)
  exact ⟨r.2, hr⟩

/-- **A table arrow is a function: an input has one output** (support; ledger S0.sequent). -/
theorem IsTableArrow.functional (hF : IsTableArrow X Y F) {x y y' : Term signature}
    (h : (x, y) ∈ F) (h' : (x, y') ∈ F) : y = y' :=
  congrArg Prod.snd (ProofStructure.inj_of_nodup_map hF.nodup_inputs h h' rfl)

/-- **A table arrow has one row for each element of its source** (support; ledger S0.sequent). -/
theorem IsTableArrow.length_eq (hF : IsTableArrow X Y F) : F.length = X.elems.length := by
  have h := hF.1.length_eq
  rwa [List.length_map] at h

/-- **The rows of a table arrow are closed** (support; ledger S0.sequent): the carriers' elements
are plain and ground. So its row table is a factor of H3c's fragment
(`ClosedRows.plainArrowShape`). -/
theorem IsTableArrow.closedRows (hF : IsTableArrow X Y F) : ClosedRows F :=
  fun r hr => ⟨X.closed r.1 (hF.input_mem (y := r.2) hr), Y.closed r.2 (hF.2 r hr)⟩

/-- **A table arrow is the empty table iff its source is empty** (support; ledger S0.sequent). -/
theorem IsTableArrow.eq_nil_iff (hF : IsTableArrow X Y F) : F = [] ↔ X.elems = [] := by
  constructor
  · rintro rfl
    exact (hF.1.nil_eq).symm
  · intro h
    have h1 := hF.1
    rw [h] at h1
    exact List.map_eq_nil_iff.mp h1.eq_nil

/-- **A table arrow into an empty carrier has an empty source** (support; ledger S0.sequent): a row
would have its output in the target. -/
theorem IsTableArrow.source_eq_nil (hF : IsTableArrow X Y F) (hY : Y.elems = []) :
    X.elems = [] :=
  hF.eq_nil_iff.mp (eq_nil_of_forall_not_mem fun r hr =>
    List.not_mem_nil (hY ▸ hF.2 r hr))

/-- **The explicit equality of two table arrows is the equality of their rows up to order**
(support; ledger S0.interface): each repeats no row, so the same pairs make a permutation
(`perm_of_nodup_of_mem_iff`). No choice. -/
theorem tableEq_iff_perm (hF : IsTableArrow X Y F) (hF' : IsTableArrow X Y F') :
    TableEq F F' ↔ F.Perm F' :=
  ⟨fun h => perm_of_nodup_of_mem_iff hF.nodup hF'.nodup fun r => h r.1 r.2,
    fun h _ _ => h.mem_iff⟩

/-- **The composite function of two table arrows has a table** (support; ledger S0.sequent): for
`F : X → Y` and `G : Y → Z`, a table arrow `X → Z` whose pairs are the composite's
(`IsCompositeTable`), with `F`'s inputs in `F`'s order: each row `(x, y)` of `F` gives the row
`(x, z)` with `(y, z)` the row of `G` at `y`. A fact about lists of rows: no execution, and no
choice (`exists_rows_of_forall_mem`). -/
theorem exists_compositeTable (hF : IsTableArrow X Y F) (hG : IsTableArrow Y Z G) :
    ∃ H, IsTableArrow X Z H ∧ IsCompositeTable F G H := by
  obtain ⟨K, hK, hP⟩ := exists_rows_of_forall_mem (l := F)
    (P := fun r z => (r.2, z) ∈ G) fun r hr => hG.total (hF.2 r hr)
  -- `K` pairs each row of `F` with its output through `G`
  refine ⟨K.map fun p => (p.1.1, p.2), ⟨?_, fun r hr => ?_⟩, fun x z => ⟨fun h => ?_, ?_⟩⟩
  · rw [List.map_map]
    have e : (K.map (Prod.fst ∘ fun p : (Term signature × Term signature) × Term signature =>
        (p.1.1, p.2))) = (K.map Prod.fst).map Prod.fst := by
      rw [List.map_map]
      rfl
    rw [e, hK]
    exact hF.1
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact hG.2 (p.1.2, p.2) (hP p hp)
  · obtain ⟨p, hp, e⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hpF : p.1 ∈ F := hK ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
    exact ⟨p.1.2, hpF, hP p hp⟩
  · rintro ⟨y, hxy, hyz⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.mp (hK ▸ hxy : (x, y) ∈ K.map Prod.fst)
    refine List.mem_map.mpr ⟨p, hp, ?_⟩
    have h1 : (y, p.2) ∈ G := by
      have h1 := hP p hp
      rw [e] at h1
      exact h1
    have hz : p.2 = z := hG.functional h1 hyz
    rw [e, hz]

end Grammar

/-- **`tableEqRowOrder`, proved** (generated; ledger G1.comp, given S0.*; the review of #522, item
6: "explicit table equality/quotient"): `tableEq_iff_perm`. No choice. -/
theorem tableEqRowOrder_holds : tableEqRowOrder :=
  fun _ _ _ _ hF hF' => tableEq_iff_perm hF hF'

/-! ## Reading a constellation as a table

A row's star `[+i(c), −o(d)]` (`groundStar`) against a star with the two ground rays `+i(c)` and
`−o(d)`, in either order: the second is a variant of the first, and of no other row's star. Then
presentations from a row at each occurrence, and what presenting identifies
(`tablePresentation_holds`). -/

section Presentation

variable {X Y : TableCarrier} {E E' : RawConstellation signature}
  {H H' : List (Term signature × Term signature)}

/-- **A star with the ground rays `+i(c)` and `−o(d)` is a variant of the row's star
`[+i(c'), −o(d')]` only for the row `(c, d)`** (support; ledger S0.exec): a variant renames
variables, of which a ground ray has none, and reindexes the rays, which keeps each ray's sign and
site (`LocalisedStellar.siteRay_inj`). So a presented row is determined by its star. No choice. -/
theorem eq_of_variant_groundStar {s : RawStar signature} {c d c' d' : Term signature}
    (hc : Term.Ground c) (hd : Term.Ground d)
    (h₀ : ∃ i, s.2 i = LocalisedStellar.siteRay true (rootSite 0) c)
    (h₁ : ∃ i, s.2 i = LocalisedStellar.siteRay false (rootSite 1) d)
    (h : s.Variant (groundStar c' d')) : c' = c ∧ d' = d := by
  obtain ⟨π, ρ, hρ⟩ := h
  obtain ⟨i₀, hi₀⟩ := h₀
  obtain ⟨i₁, hi₁⟩ := h₁
  have e₀ := hρ i₀
  rw [hi₀, LocalisedStellar.rename_siteRay, Term.rename_eq_subst, Term.subst_of_ground hc] at e₀
  have e₁ := hρ i₁
  rw [hi₁, LocalisedStellar.rename_siteRay, Term.rename_eq_subst, Term.subst_of_ground hd] at e₁
  constructor
  · revert e₀
    show _ = (if (π.forward i₀).val = 0 then _ else _) → _
    split
    · intro e
      exact ((LocalisedStellar.siteRay_inj e).2.2).symm
    · intro e
      exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
  · revert e₁
    show _ = (if (π.forward i₁).val = 0 then _ else _) → _
    split
    · intro e
      exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
    · intro e
      exact ((LocalisedStellar.siteRay_inj e).2.2).symm

/-- **A star that is the two rays `+i(c)` and `−o(d)`, in either order, is a variant of the row's
star `[+i(c), −o(d)]`** (support; ledger S0.exec): the two rays differ in sign, so they are at the
star's two positions, and the reindexing that puts the `+` ray first, with no renaming, carries
the star to `groundStar c d`. This is what `IsSelectedExecution` leaves free in a star of a
selected composite of closed tables (`selectedExecutionConserves_holds`). No choice. -/
theorem variant_groundStar_of_rays {s : RawStar signature} {c d : Term signature}
    (hsize : s.1 = 2) (h₀ : ∃ i, s.2 i = LocalisedStellar.siteRay true (rootSite 0) c)
    (h₁ : ∃ i, s.2 i = LocalisedStellar.siteRay false (rootSite 1) d) :
    s.Variant (groundStar c d) := by
  obtain ⟨n, star⟩ := s
  dsimp only at hsize
  subst hsize
  obtain ⟨i₀, hi₀⟩ := h₀
  obtain ⟨i₁, hi₁⟩ := h₁
  dsimp only at hi₀ hi₁
  have hne : i₀ ≠ i₁ := fun e => by
    rw [e, hi₁] at hi₀
    exact absurd (LocalisedStellar.siteRay_inj hi₀).1 (by decide)
  have hcover : ∀ x : Fin 2, x = i₀ ∨ x = i₁ := fun x => by
    have hv : i₀.val ≠ i₁.val := fun e => hne (Fin.ext e)
    have hb₀ : i₀.val < 2 := i₀.isLt
    have hb₁ : i₁.val < 2 := i₁.isLt
    by_cases hx : x.val = i₀.val
    · exact .inl (Fin.ext hx)
    · exact .inr (Fin.ext (by omega))
  refine RawStar.Variant.symm ⟨IndexBijection.ofTwo i₀ i₁ hne hcover,
    VariablePermutation.identity, fun w => ?_⟩
  show Term.rename id (if w.val = 0 then LocalisedStellar.siteRay true (rootSite 0) c
    else LocalisedStellar.siteRay false (rootSite 1) d) = star (if w.val = 0 then i₀ else i₁)
  rw [Term.rename_id]
  by_cases hw : w.val = 0
  · rw [ite_eq_left hw, ite_eq_left hw, hi₀]
  · rw [ite_eq_right hw, ite_eq_right hw, hi₁]

/-- **A constellation presents a table when each occurrence has a row of it, star for row**
(support; ledger S0.exec): given a row at each occurrence, the star there a variant of the row's
star, the rows those of `H`, each row of `H` at some occurrence and at one only, and `H` with no
repetition, the occurrences correspond one to one to the positions of `H`. The position of an
occurrence's row is chosen (`Classical.choose`), the library's terms having no decidable equality,
and the correspondence is a bijection with a chosen inverse (`IndexBijection.ofBijective`). -/
theorem presentsTable_of_rows (row : E.Occurrence → Term signature × Term signature)
    (hvar : ∀ o, (E.starAt o).Variant (groundStar (row o).1 (row o).2))
    (hmem : ∀ o, row o ∈ H) (hsurj : ∀ r ∈ H, ∃ o, row o = r)
    (hinj : ∀ o o', row o = row o' → o = o') (hH : H.Nodup) : PresentsTable E H := by
  have hidx : ∀ o, ∃ i : Fin H.length, H.get i = row o := fun o => by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp (hmem o)
    exact ⟨⟨i, hi⟩, e⟩
  let f : E.Occurrence → Fin H.length := fun o => Classical.choose (hidx o)
  have hf : ∀ o, H.get (f o) = row o := fun o => Classical.choose_spec (hidx o)
  have finj : Function.Injective f := fun o o' h =>
    hinj o o' ((hf o).symm.trans ((congrArg H.get h).trans (hf o')))
  have fsurj : ∀ i, ∃ o, f o = i := fun i => by
    obtain ⟨o, ho⟩ := hsurj (H.get i) (List.getElem_mem i.isLt)
    exact ⟨o, Fin.ext ((List.Nodup.getElem_inj hH).mp ((hf o).trans ho))⟩
  refine ⟨IndexBijection.ofBijective f finj fsurj, fun o => ?_⟩
  show (E.starAt o).Variant (groundStar (H.get (f o)).1 (H.get (f o)).2)
  rw [hf o]
  exact hvar o

/-- **A row table presents its rows** (support; ledger S0.exec): its star at `k` is the star of
the `k`-th row (`rowTable_apply`), and its occurrences are the positions of the rows
(`occurs_rowTable`). No choice. -/
theorem presentsTable_rowTable (F : List (Term signature × Term signature)) :
    PresentsTable (rowTable F) F := by
  refine ⟨⟨fun o => ⟨o.val, occurs_rowTable.mp o.property⟩,
    fun i => ⟨i.val, occurs_rowTable.mpr i.isLt⟩, fun _ => rfl, fun _ => rfl⟩, fun o => ?_⟩
  have hk : o.val < F.length := occurs_rowTable.mp o.property
  have hs : rowTable F o.val = some (groundStar F[o.val].1 F[o.val].2) := by
    rw [rowTable_apply, List.getElem?_eq_getElem hk]
    rfl
  rw [starAt_of_eq_some hs]
  exact RawStar.Variant.refl _

/-- **The empty constellation presents the empty table, and no other list** (support; ledger
S0.exec): it has no occurrence, and a presented table has as many rows as the constellation has
occurrences. No choice. -/
theorem presentsTable_empty_iff :
    PresentsTable (emptyConstellation signature) H ↔ H = [] := by
  constructor
  · rintro ⟨e, -⟩
    cases H with
    | nil => rfl
    | cons r t =>
        exact absurd (e.backward ⟨0, Nat.succ_pos _⟩).property
          (not_occurs_empty signature _)
  · rintro rfl
    exact ⟨⟨fun o => absurd o.property (not_occurs_empty signature _), fun i => i.elim0,
      fun o => absurd o.property (not_occurs_empty signature _), fun i => i.elim0⟩,
      fun o => absurd o.property (not_occurs_empty signature _)⟩

/-- **The rows of a presented table with ground rows are rows of every table that the
constellation presents** (support; ledger S0.exec): at each occurrence the two presentations give
two rows' stars that are variants of one star, so of one another, and a ground row's star is a
variant of no other row's (`eq_of_variant_groundStar`). No choice. -/
theorem mem_of_presentsTable (hE : PresentsTable E H) (hE' : PresentsTable E H')
    (hH : ∀ r ∈ H, Term.Ground r.1 ∧ Term.Ground r.2) : ∀ r ∈ H, r ∈ H' := by
  obtain ⟨e, hvar⟩ := hE
  obtain ⟨e', hvar'⟩ := hE'
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have h := hvar (e.backward ⟨i, hi⟩)
  rw [e.rightInv] at h
  have h' := h.symm.trans (hvar' (e.backward ⟨i, hi⟩))
  have hg := hH _ (List.getElem_mem hi)
  obtain ⟨e₁, e₂⟩ := eq_of_variant_groundStar (s := groundStar (H[i]).1 (H[i]).2) hg.1 hg.2
    ⟨⟨0, Nat.zero_lt_two⟩, rfl⟩ ⟨⟨1, Nat.one_lt_two⟩, rfl⟩ h'
  have : H'.get (e'.forward (e.backward ⟨i, hi⟩)) = H[i] := Prod.ext e₁ e₂
  rw [← this]
  exact List.getElem_mem _

/-- **Presenting does not see the order of the rows** (support; ledger S0.exec): a constellation
that presents a table arrow `H` presents every table arrow with the same pairs, the positions of
the two tables corresponding row for row (`exists_indexBijection_of_mem_iff`). No choice. -/
theorem PresentsTable.of_tableEq (hH : IsTableArrow X Y H) (hH' : IsTableArrow X Y H')
    (hE : PresentsTable E H) (heq : TableEq H H') : PresentsTable E H' := by
  obtain ⟨e, hvar⟩ := hE
  obtain ⟨σ, hσ⟩ := exists_indexBijection_of_mem_iff hH.nodup hH'.nodup fun r => heq r.1 r.2
  refine ⟨e.trans σ, fun o => ?_⟩
  show (E.starAt o).Variant (groundStar (H'.get (σ.forward (e.forward o))).1
    (H'.get (σ.forward (e.forward o))).2)
  rw [hσ]
  exact hvar o

end Presentation

/-- **`tablePresentation`, proved** (generated; ledger G1.comp, given S0.*; #58 record 7327471280,
H3c.2, l. 21: "At the table presentation quotient"): a row table presents its rows
(`presentsTable_rowTable`); a constellation that presents a table arrow presents exactly the table
arrows equal to it (`PresentsTable.of_tableEq`, and `mem_of_presentsTable` both ways, a table
arrow's rows being ground); the empty constellation presents the empty table only
(`presentsTable_empty_iff`); and two presentations of one table compose to a correspondence of
occurrences with variant stars. No choice. -/
theorem tablePresentation_holds : tablePresentation := by
  refine ⟨presentsTable_rowTable, fun X Y E H H' hH hH' hE => ⟨fun hE' x y => ?_, fun heq =>
    hE.of_tableEq hH hH' heq⟩, fun H => presentsTable_empty_iff, ?_⟩
  · have g : ∀ {K : List (Term signature × Term signature)}, IsTableArrow X Y K →
        ∀ r ∈ K, Term.Ground r.1 ∧ Term.Ground r.2 := fun hK r hr =>
      ⟨(hK.closedRows r hr).1.2, (hK.closedRows r hr).2.2⟩
    exact ⟨mem_of_presentsTable hE hE' (g hH) (x, y),
      mem_of_presentsTable hE' hE (g hH') (x, y)⟩
  · rintro E E' H ⟨e, hvar⟩ ⟨e', hvar'⟩
    refine ⟨e.trans e'.symm, fun o => ?_⟩
    have h' := hvar' (e'.backward (e.forward o))
    rw [e'.rightInv] at h'
    exact (hvar o).trans h'.symm

/-! ## Closure: the selected composites of two table arrows present the composite function

#512's conservation (`selectedExecutionConserves_holds`) gives every selected execution of a cut
of closed tables one star for each compatible pair of rows, the two ground external rays. Between
table arrows `F : X → Y` and `G : Y → Z` the compatible pairs are the rows of `F`, each with the one
row of `G` at its output, so the stars are the rows of the composite function, each once. -/

section Closure

variable {X Y Z : TableCarrier} {F G : List (Term signature × Term signature)} {b : Nat}
  {E : RawConstellation signature}

/-- **The rows of a selected composite of two table arrows** (generated; ledger G1.comp, given
S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec); #58 record 7327471280,
H3c.2, l. 19: "every selected execution has exactly one occurrence for each compatible pair, whose
output is the two ground external rays"): for table arrows `F : X → Y` and `G : Y → Z` and a
selected composite `E` of their row tables, a row `(x, z)` at each occurrence of `E`, such that
- the star there has exactly two rays, `+i(x)` and `−o(z)`;
- `(x, y)` is a row of `F` and `(y, z)` a row of `G`, for some `y`;
- every such pair of rows is at some occurrence;
- and two occurrences with one input are one.

From #512's `selectedExecutionConserves_holds`, whose key names the compatible pair of an
occurrence; a table arrow's inputs are distinct, so the pair is determined by the row of `F`. With
choice, through the selected composite. -/
theorem tableComposite_rows (hF : IsTableArrow X Y F) (hG : IsTableArrow Y Z G)
    (hE : SelectedCompositeExecution b (rowTable F) (rowTable G) E) :
    ∃ row : E.Occurrence → Term signature × Term signature,
      (∀ o, (E.starAt o).1 = 2 ∧
        (∃ i, (E.starAt o).2 i = LocalisedStellar.siteRay true (rootSite 0) (row o).1) ∧
        ∃ i, (E.starAt o).2 i = LocalisedStellar.siteRay false (rootSite 1) (row o).2) ∧
      (∀ o, ∃ y, ((row o).1, y) ∈ F ∧ (y, (row o).2) ∈ G) ∧
      (∀ x y z, (x, y) ∈ F → (y, z) ∈ G → ∃ o, row o = (x, z)) ∧
      ∀ o o', (row o).1 = (row o').1 → o = o' := by
  obtain ⟨ρ₀, ρ₁, hρ, hsel⟩ := hE
  obtain ⟨key, hinj, hQ, hstar⟩ :=
    (selectedExecutionConserves_holds b ρ₀ ρ₁ F G hρ hF.closedRows hG.closedRows).2 E hsel
  let row : E.Occurrence → Term signature × Term signature := fun o =>
    (((F[(key o).1]?).map Prod.fst).getD unitTerm, ((G[(key o).2]?).map Prod.snd).getD unitTerm)
  -- the two rows at an occurrence's key, compatible, with the star's rays
  have hrow : ∀ o, ∃ r r', F[(key o).1]? = some r ∧ G[(key o).2]? = some r' ∧ r.2 = r'.1 ∧
      row o = (r.1, r'.2) ∧ (E.starAt o).1 = 2 ∧
      (∃ i, (E.starAt o).2 i = LocalisedStellar.siteRay true (rootSite 0) r.1) ∧
      ∃ i, (E.starAt o).2 i = LocalisedStellar.siteRay false (rootSite 1) r'.2 := fun o => by
    obtain ⟨r, r', hk, hj, hsize, h₀, h₁⟩ := hstar o
    obtain ⟨r₁, r₁', hk₁, hj₁, hrr⟩ := (hQ (key o).1 (key o).2).mpr ⟨o, rfl⟩
    obtain rfl := Option.some.inj (hk.symm.trans hk₁)
    obtain rfl := Option.some.inj (hj.symm.trans hj₁)
    refine ⟨r, r', hk, hj, hrr, ?_, hsize, h₀, h₁⟩
    show (((F[(key o).1]?).map Prod.fst).getD unitTerm,
      ((G[(key o).2]?).map Prod.snd).getD unitTerm) = (r.1, r'.2)
    rw [hk, hj]
    rfl
  refine ⟨row, fun o => ?_, fun o => ?_, fun x y z hxy hyz => ?_, fun o o' h => ?_⟩
  · obtain ⟨r, r', -, -, -, e, hsize, h₀, h₁⟩ := hrow o
    rw [e]
    exact ⟨hsize, h₀, h₁⟩
  · obtain ⟨r, r', hk, hj, hrr, e, -⟩ := hrow o
    rw [e]
    exact ⟨r.2, List.mem_of_getElem? hk, by rw [hrr]; exact List.mem_of_getElem? hj⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hxy
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hyz
    obtain ⟨o, ho⟩ := (hQ k j).mp ⟨(x, y), (y, z), hk, hj, rfl⟩
    obtain ⟨r, r', hk', hj', -, e, -⟩ := hrow o
    rw [ho] at hk' hj'
    obtain rfl := Option.some.inj (hk.symm.trans hk')
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    exact ⟨o, e⟩
  · obtain ⟨r, r', hk, hj, hrr, e, -⟩ := hrow o
    obtain ⟨s, s', hk', hj', hss, e', -⟩ := hrow o'
    rw [e, e'] at h
    have hrs : r = s := ProofStructure.inj_of_nodup_map hF.nodup_inputs (List.mem_of_getElem? hk)
      (List.mem_of_getElem? hk') h
    have hr's' : r' = s' := ProofStructure.inj_of_nodup_map hG.nodup_inputs
      (List.mem_of_getElem? hj) (List.mem_of_getElem? hj') (by rw [← hrr, ← hss, hrs])
    have hk1 : (key o).1 = (key o').1 :=
      (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hk).1 hF.nodup).mp
        (by rw [hk, hk', hrs])
    have hk2 : (key o).2 = (key o').2 :=
      (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hj).1 hG.nodup).mp
        (by rw [hj, hj', hr's'])
    exact hinj o o' (Prod.ext hk1 hk2)

end Closure

/-- **`tableClosure`, proved** (generated; ledger G1.comp, given S0.*, S1.wire, with the supplied
selection `IsSelectedExecution` (S0.exec); the review of #517, item 8: "selected-execution
closure"; #58 record 7327471280, H3c.2, l. 19): the composite function has a table
(`exists_compositeTable`); a selected composite has the rows of the composite function at its
occurrences, each once (`tableComposite_rows`), so it presents every table arrow `X → Z` of the
composite function (`presentsTable_of_rows`, `variant_groundStar_of_rays`), and a list that it
presents has those rows at its positions (`eq_of_variant_groundStar`), so is such a table arrow;
with `X` empty, `F` is the empty table and #512's absorption applies
(`selectedEmptyAbsorbs_holds`). With choice, through the selected composite. -/
theorem tableClosure_holds : tableClosure := by
  intro b X Y Z F G hF hG
  refine ⟨exists_compositeTable hF hG, fun E hE => ⟨fun H => ?_, fun hX => ?_⟩⟩
  · obtain ⟨row, hstar, hmid, hcov, hinj⟩ := tableComposite_rows hF hG hE
    have hground : ∀ o, Term.Ground (row o).1 ∧ Term.Ground (row o).2 := fun o => by
      obtain ⟨y, hy, hy'⟩ := hmid o
      exact ⟨(X.closed _ (hF.input_mem hy)).2, (Z.closed _ (hG.output_mem hy')).2⟩
    constructor
    · rintro ⟨e, hvar⟩
      -- each row of `H` is the row of its occurrence
      have hrow : ∀ o, H.get (e.forward o) = row o := fun o => by
        obtain ⟨-, h₀, h₁⟩ := hstar o
        obtain ⟨e₁, e₂⟩ := eq_of_variant_groundStar (hground o).1 (hground o).2 h₀ h₁ (hvar o)
        exact Prod.ext e₁ e₂
      have hget : ∀ (i : Nat) (hi : i < H.length), H[i] = row (e.backward ⟨i, hi⟩) :=
        fun i hi => by
          rw [← hrow, e.rightInv]
          rfl
      have hmem : ∀ r, r ∈ H ↔ ∃ o, row o = r := fun r => by
        constructor
        · intro hr
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
          exact ⟨e.backward ⟨i, hi⟩, (hget i hi).symm⟩
        · rintro ⟨o, rfl⟩
          rw [← hrow]
          exact List.getElem_mem _
      have hcomp : IsCompositeTable F G H := fun x z => by
        rw [hmem]
        constructor
        · rintro ⟨o, ho⟩
          obtain ⟨y, hy, hy'⟩ := hmid o
          rw [ho] at hy hy'
          exact ⟨y, hy, hy'⟩
        · rintro ⟨y, hy, hy'⟩
          exact hcov x y z hy hy'
      refine ⟨⟨perm_of_nodup_of_mem_iff ?_ X.nodup fun x => ⟨fun hx => ?_, fun hx => ?_⟩,
        fun r hr => ?_⟩, hcomp⟩
      · refine List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun i j hi hj hij h => ?_)
        rw [hget i hi, hget j hj] at h
        have := e.backward_injective (hinj _ _ h)
        exact absurd (congrArg Fin.val this) (Nat.ne_of_lt hij)
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        obtain ⟨o, rfl⟩ := (hmem r).mp hr
        obtain ⟨y, hy, -⟩ := hmid o
        exact hF.input_mem hy
      · obtain ⟨y, hy⟩ := hF.total hx
        obtain ⟨z, hz⟩ := hG.total (hF.output_mem hy)
        exact List.mem_map.mpr ⟨(x, z), (hcomp x z).mpr ⟨y, hy, hz⟩, rfl⟩
      · obtain ⟨o, rfl⟩ := (hmem r).mp hr
        obtain ⟨y, -, hy'⟩ := hmid o
        exact hG.output_mem hy'
    · rintro ⟨hH, hcomp⟩
      refine presentsTable_of_rows row
        (fun o => variant_groundStar_of_rays (hstar o).1 (hstar o).2.1 (hstar o).2.2)
        (fun o => ?_) (fun r hr => ?_) (fun o o' h => hinj o o' (congrArg Prod.fst h)) hH.nodup
      · obtain ⟨y, hy, hy'⟩ := hmid o
        exact (hcomp _ _).mpr ⟨y, hy, hy'⟩
      · obtain ⟨y, hy, hy'⟩ := (hcomp r.1 r.2).mp hr
        exact hcov r.1 y r.2 hy hy'
  · have hFnil := hF.eq_nil_iff.mpr hX
    subst hFnil
    exact ((selectedEmptyAbsorbs_holds b _ _ hF.closedRows.plainArrowShape
      hG.closedRows.plainArrowShape
      (.inl fun k hk => Nat.not_lt_zero _ (occurs_rowTable.mp hk))).2 E).mp hE

/-! ## Existence, apart

A selected composite of two table arrows exists, with no hypothesis on unifiers
(`tableCompositeExistsUnconditional_holds`, the review of #528's follow-up): the equations of a cut
of closed tables are between the wire's variable and closed payloads, and their principal solution
is given explicitly (`CaseTyped.CutDischarge`'s `tableCutPrincipal_holds`). So the specification's
statement, which takes `HMGU` in its first clause, is a corollary. With an empty table the selected
composite is the empty constellation, by #512's absorption. And one of two composable table arrows
is the empty table exactly when the source is empty. -/

/-- **The statement: a selected composite of two table arrows exists, with no hypothesis on
unifiers** (the review of #528, review 6164388961, item 3: "No theorem proves HMGU necessary for
nonempty closed-table cuts; explicit principal solutions for ground paths may remove the global
hypothesis"; stated before its proof, `tableCompositeExistsUnconditional_holds`; ledger G1.comp,
given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec)): for table arrows
`F : X → Y` and `G : Y → Z`, at any atom of the cut, a selected composite of `rowTable F` then
`rowTable G` exists. It is `tableCompositeExists`' first clause with no `HMGU`: whether the source
is empty or not, no hypothesis on unifiers is taken. -/
def tableCompositeExistsUnconditional : Prop :=
  ∀ (b : Nat) (X Y Z : TableCarrier) (F G : List (Term signature × Term signature)),
    IsTableArrow X Y F → IsTableArrow Y Z G →
    ∃ E, SelectedCompositeExecution b (rowTable F) (rowTable G) E

/-- **`tableCompositeExistsUnconditional`, proved** (generated; ledger G1.comp, given S0.*,
S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec); the review of #528, item 3):
`CaseTyped.CutDischarge`'s `tableSelectedExecutionExistsUnconditional_holds` at R00's root
relocations (`compositeRelocations_root`), the row tables of table arrows being closed tables
(`IsTableArrow.closedRows`). The principal solutions are given explicitly, the wire's variable sent
to the closed middle value (`tableCutPrincipal_holds`); no `HMGU`. With choice, through the selected
composite. -/
theorem tableCompositeExistsUnconditional_holds : tableCompositeExistsUnconditional := by
  intro b X Y Z F G hF hG
  obtain ⟨E, hE⟩ := tableSelectedExecutionExistsUnconditional_holds b _ _ F G
    compositeRelocations_root hF.closedRows hG.closedRows
  exact ⟨E, _, _, compositeRelocations_root, hE⟩

/-- **`tableCompositeExists`, proved** (generated; ledger G1.comp, given S0.*, S1.wire, L.hMGU,
with the supplied selection `IsSelectedExecution` (S0.exec); the review of #522, item 5: "Keep
existence conditional on HMGU only for nonempty M"; #58 record 7327471280, H3c.2, l. 19): its first
clause is `tableCompositeExistsUnconditional_holds`, with the hypothesis `HMGU` unused (the review
of #528's follow-up; it was #512's `selectedExecutionExists_holds`, under `HMGU`); with an empty
table, the empty constellation is a selected composite (`selectedEmptyAbsorbs_holds`); and `F` is
empty iff `X` is (`IsTableArrow.eq_nil_iff`), while an empty `G` has an empty source `Y`, which
leaves `F` no output (`IsTableArrow.source_eq_nil`). The statement is unchanged, and no clause of
its proof uses `HMGU` now. With choice, through the selected composite. -/
theorem tableCompositeExists_holds : tableCompositeExists := by
  intro b X Y Z F G hF hG
  have hnil : ∀ {K : List (Term signature × Term signature)}, K = [] →
      ∀ k, ¬ Occurs (rowTable K) k := fun e k hk => by
    have h := occurs_rowTable.mp hk
    rw [e] at h
    exact Nat.not_lt_zero _ h
  refine ⟨fun _ => tableCompositeExistsUnconditional_holds b X Y Z F G hF hG, fun h => ?_,
    fun h => ?_, fun hX => .inl (hF.eq_nil_iff.mpr hX)⟩
  · exact ⟨_, ((selectedEmptyAbsorbs_holds b _ _ hF.closedRows.plainArrowShape
      hG.closedRows.plainArrowShape (h.imp hnil hnil)).2 _).mpr rfl⟩
  · rcases h with h | h
    · exact hF.eq_nil_iff.mp h
    · exact hF.source_eq_nil (hG.eq_nil_iff.mp h)

/-! ## Units

The identity table of a carrier, the row `(v, v)` for each element, is a table arrow, and a table
of the composite function of the identity table with `F`, on either side, is a table with `F`'s
pairs. So by closure every selected composite presents `F`, and only tables equal to `F`. -/

section Units

variable {X Y : TableCarrier} {F H : List (Term signature × Term signature)}

/-- **The pairs of the identity table** (support; ledger S0.sequent): `(x, x)` for `x` in the
carrier. No choice. -/
theorem mem_idTable {x y : Term signature} : (x, y) ∈ idTable X ↔ x ∈ X.elems ∧ y = x := by
  unfold idTable
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hv, rfl⟩
  · rintro ⟨hx, e⟩
    exact ⟨x, hx, by rw [e]⟩

/-- **The identity table is a table arrow from a carrier to itself** (support; ledger S0.sequent):
its inputs are the carrier's elements, in the carrier's order, and each output is its input. No
choice. -/
theorem isTableArrow_idTable (X : TableCarrier) : IsTableArrow X X (idTable X) := by
  refine ⟨?_, fun r hr => ?_⟩
  · have e : (idTable X).map Prod.fst = X.elems := by
      unfold idTable
      rw [List.map_map]
      exact List.map_id X.elems
    rw [e]
  · have h := (mem_idTable (x := r.1) (y := r.2)).mp hr
    rw [h.2]
    exact h.1

/-- **A table of the composite of the identity table then `F` is a table with `F`'s pairs**
(support; ledger S0.sequent): an input of `F` is in the source. No choice. -/
theorem isCompositeTable_idTable_left (hF : IsTableArrow X Y F) :
    IsCompositeTable (idTable X) F H ↔ TableEq H F := by
  have key : ∀ x z, (∃ y, (x, y) ∈ idTable X ∧ (y, z) ∈ F) ↔ (x, z) ∈ F := fun x z =>
    ⟨fun ⟨y, hy, hyz⟩ => by rw [(mem_idTable.mp hy).2] at hyz; exact hyz,
      fun h => ⟨x, mem_idTable.mpr ⟨hF.input_mem h, rfl⟩, h⟩⟩
  exact ⟨fun h x z => (h x z).trans (key x z), fun h x z => (h x z).trans (key x z).symm⟩

/-- **A table of the composite of `F` then the identity table is a table with `F`'s pairs**
(support; ledger S0.sequent): an output of `F` is in the target. No choice. -/
theorem isCompositeTable_idTable_right (hF : IsTableArrow X Y F) :
    IsCompositeTable F (idTable Y) H ↔ TableEq H F := by
  have key : ∀ x z, (∃ y, (x, y) ∈ F ∧ (y, z) ∈ idTable Y) ↔ (x, z) ∈ F := fun x z =>
    ⟨fun ⟨y, hxy, hy⟩ => by rw [(mem_idTable.mp hy).2]; exact hxy,
      fun h => ⟨z, h, mem_idTable.mpr ⟨hF.output_mem h, rfl⟩⟩⟩
  exact ⟨fun h x z => (h x z).trans (key x z), fun h x z => (h x z).trans (key x z).symm⟩

end Units

/-- **`tableUnits`, proved** (generated; ledger G1.comp, given S0.*, S1.wire, with the supplied
selection `IsSelectedExecution` (S0.exec); the review of #522, item 6: "units"): the identity
table is a table arrow (`isTableArrow_idTable`); by closure (`tableClosure_holds`) a selected
composite of it with `F`, on either side, presents exactly the table arrows of the composite
function, which are the table arrows with `F`'s pairs (`isCompositeTable_idTable_left`,
`isCompositeTable_idTable_right`), `F` among them. The equality is the explicit table equality.
With choice, through the selected composite. -/
theorem tableUnits_holds : tableUnits := by
  intro X
  refine ⟨isTableArrow_idTable X, fun b Y F hF => ⟨fun E hE => ?_, fun E hE => ?_⟩⟩
  · have hcl := ((tableClosure_holds b X X Y (idTable X) F (isTableArrow_idTable X) hF).2 E hE).1
    exact ⟨(hcl F).mpr ⟨hF, (isCompositeTable_idTable_left hF).mpr fun _ _ => Iff.rfl⟩,
      fun H hH => (isCompositeTable_idTable_left hF).mp ((hcl H).mp hH).2⟩
  · have hcl := ((tableClosure_holds b X Y Y F (idTable Y) hF (isTableArrow_idTable Y)).2 E hE).1
    exact ⟨(hcl F).mpr ⟨hF, (isCompositeTable_idTable_right hF).mpr fun _ _ => Iff.rfl⟩,
      fun H hH => (isCompositeTable_idTable_right hF).mp ((hcl H).mp hH).2⟩

/-! ## Associativity

By closure each table read off a selected composite is a table arrow of the composite function, so
the tables read off the two bracketings have the pairs of one relational composite. -/

/-- **`tableAssoc`, proved** (generated; ledger G1.comp, given S0.*, S1.wire, with the supplied
selection `IsSelectedExecution` (S0.exec); the review of #522, item 6: "associativity"): closure
(`tableClosure_holds`), four times. `K₁` is a table arrow `W → Y` of `G ∘ F` and `L` one of
`H ∘ K₁`; `K₂` is a table arrow `X → Z` of `H ∘ G` and `L'` one of `K₂ ∘ F`; and the two relational
composites have the same pairs. The equality is the explicit table equality, for every execution
of each side and every table read off it. With choice, through the selected composites. -/
theorem tableAssoc_holds : tableAssoc := by
  intro b c W X Y Z F G H hF hG hH E₁ E₂ E₃ E₄ K₁ K₂ L L' hE₁ hK₁ hE₂ hL hE₃ hK₂ hE₄ hL'
  obtain ⟨hK₁a, hK₁c⟩ := (((tableClosure_holds b W X Y F G hF hG).2 E₁ hE₁).1 K₁).mp hK₁
  obtain ⟨hLa, hLc⟩ := (((tableClosure_holds c W Y Z K₁ H hK₁a hH).2 E₂ hE₂).1 L).mp hL
  obtain ⟨hK₂a, hK₂c⟩ := (((tableClosure_holds c X Y Z G H hG hH).2 E₃ hE₃).1 K₂).mp hK₂
  obtain ⟨hL'a, hL'c⟩ := (((tableClosure_holds b W X Z F K₂ hF hK₂a).2 E₄ hE₄).1 L').mp hL'
  refine ⟨hLa, hL'a, fun w z => ?_⟩
  rw [hLc w z, hL'c w z]
  constructor
  · rintro ⟨y, hwy, hyz⟩
    obtain ⟨x, hwx, hxy⟩ := (hK₁c w y).mp hwy
    exact ⟨x, hwx, (hK₂c x z).mpr ⟨y, hxy, hyz⟩⟩
  · rintro ⟨x, hwx, hxz⟩
    obtain ⟨y, hxy, hyz⟩ := (hK₂c x z).mp hxz
    exact ⟨y, (hK₁c w y).mpr ⟨x, hwx, hxy⟩, hyz⟩

/-! ## The initial object

The empty table is the one table arrow out of the empty carrier, and no table arrow goes from a
nonempty carrier to the empty one: facts about lists of rows, with no execution, no pole and no
sort. -/

section Initial

/-- **The empty table's constellation is the empty constellation** (support; ledger S0.sequent):
a row table has a star for each row. No choice. -/
theorem rowTable_nil :
    rowTable ([] : List (Term signature × Term signature)) = emptyConstellation signature :=
  rfl

/-- **A carrier with no element is the empty carrier** (support; ledger S0.pres). No choice. -/
theorem TableCarrier.eq_emptyCarrier {X : TableCarrier} (h : X.elems = []) : X = emptyCarrier := by
  obtain ⟨elems, closed, nodup⟩ := X
  dsimp only at h
  subst h
  rfl

/-- **The empty table is a table arrow from the empty carrier to every carrier** (support; ledger
S0.sequent). No choice. -/
theorem isTableArrow_nil (Y : TableCarrier) : IsTableArrow emptyCarrier Y [] :=
  ⟨List.Perm.refl _, fun _ h => absurd h List.not_mem_nil⟩

end Initial

/-- **`tableInitial`, proved** (generated; ledger G1.comp, given S0.*; the review of #522, item 6:
"initial-object universal property"; #58 record 7327471280, H3c.2, l. 21: "The empty-domain table
is unique by the table grammar, NOT by unrestricted sequent membership"): the empty table's
constellation is the empty constellation (`rowTable_nil`); a carrier with no element is the empty
carrier (`TableCarrier.eq_emptyCarrier`); the empty table is a table arrow out of the empty carrier
(`isTableArrow_nil`), and a table arrow out of it is the empty table (`IsTableArrow.eq_nil_iff`),
so equal to it; and a table arrow into the empty carrier has an empty source
(`IsTableArrow.source_eq_nil`). No choice. -/
theorem tableInitial_holds : tableInitial := by
  refine ⟨rowTable_nil, fun X h => X.eq_emptyCarrier h, fun Y => ⟨isTableArrow_nil Y,
    fun F hF => ?_, fun X F hX hF => hX (hF.source_eq_nil rfl)⟩⟩
  rw [hF.eq_nil_iff.mpr rfl]
  exact fun _ _ => Iff.rfl

/-! ## The comparison with finite sets

FinSet is the comparison's oracle: the finite set of a carrier is the type of its positions,
`Fin elems.length`, and a function between finite sets is a function between positions. A table
arrow has exactly one such function (`TableFunction`), every such function has a table arrow, and
two table arrows are equal in the explicit equality iff their functions are equal. -/

section Comparison

variable {X Y : TableCarrier} {F F' : List (Term signature × Term signature)}
  {φ φ' : Fin X.elems.length → Fin Y.elems.length}

/-- **The positions of a carrier number its elements, each once** (support; ledger S0.pres): no
element is listed twice. No choice. -/
theorem TableCarrier.get_injective (X : TableCarrier) {i j : Fin X.elems.length}
    (h : X.elems.get i = X.elems.get j) : i = j :=
  Fin.ext ((List.Nodup.getElem_inj X.nodup).mp h)

/-- **An element of a carrier is at a position** (support; ledger S0.pres). No choice. -/
theorem TableCarrier.mem_iff_get (X : TableCarrier) {v : Term signature} :
    v ∈ X.elems ↔ ∃ i : Fin X.elems.length, X.elems.get i = v :=
  ⟨fun h => let ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h; ⟨⟨i, hi⟩, e⟩,
    fun ⟨i, e⟩ => e ▸ List.getElem_mem i.isLt⟩

/-- **The pairs of a table arrow, through its function** (support; ledger G1.cmor): `(x, y)` is a
row iff `x` is at some position `i` and `y` at the position `φ i`. No choice. -/
theorem TableFunction.mem_iff (hφ : TableFunction X Y F φ) (hF : IsTableArrow X Y F)
    {x y : Term signature} :
    (x, y) ∈ F ↔ ∃ i, X.elems.get i = x ∧ Y.elems.get (φ i) = y := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := X.mem_iff_get.mp (hF.input_mem h)
    exact ⟨i, rfl, hF.functional (hφ i) h⟩
  · rintro ⟨i, rfl, rfl⟩
    exact hφ i

/-- **A table arrow has at most one function** (support; ledger G1.cmor): a row's output is
determined by its input, and a position of `Y` by its element. No choice. -/
theorem TableFunction.unique (hφ : TableFunction X Y F φ) (hφ' : TableFunction X Y F φ')
    (hF : IsTableArrow X Y F) : φ' = φ :=
  funext fun i => Y.get_injective (hF.functional (hφ' i) (hφ i))

/-- **A table arrow has a function** (support; ledger G1.cmor): the position of each row's output,
by a finite choice over the positions of `X` (`exists_fin_family`). No choice. -/
theorem exists_tableFunction (hF : IsTableArrow X Y F) : ∃ φ, TableFunction X Y F φ :=
  exists_fin_family (P := fun (i : Fin X.elems.length) (j : Fin Y.elems.length) =>
      (X.elems.get i, Y.elems.get j) ∈ F) fun i => by
    obtain ⟨y, hy⟩ := hF.total (List.getElem_mem i.isLt)
    obtain ⟨j, rfl⟩ := Y.mem_iff_get.mp (hF.output_mem hy)
    exact ⟨j, hy⟩

/-- **Two table arrows are equal in the explicit equality iff their functions are equal** (support;
ledger G1.cmor): the comparison is well defined and faithful. No choice. -/
theorem tableEq_iff_tableFunction_eq (hF : IsTableArrow X Y F) (hF' : IsTableArrow X Y F')
    (hφ : TableFunction X Y F φ) (hφ' : TableFunction X Y F' φ') : TableEq F F' ↔ φ = φ' := by
  constructor
  · intro h
    exact TableFunction.unique hφ' (fun i => (h _ _).mp (hφ i)) hF'
  · rintro rfl x y
    rw [hφ.mem_iff hF, hφ'.mem_iff hF']

/-- **Every function between the positions is a table arrow's** (support; ledger G1.cmor): the
rows `(x, φ(x))` in the order of `X` (`exists_rows_of_forall_mem`); the comparison is full. No
choice. -/
theorem exists_tableArrow_of_function (X Y : TableCarrier)
    (φ : Fin X.elems.length → Fin Y.elems.length) :
    ∃ F, IsTableArrow X Y F ∧ TableFunction X Y F φ := by
  obtain ⟨F, hF, hP⟩ := exists_rows_of_forall_mem (l := X.elems)
    (P := fun x y => ∃ i, X.elems.get i = x ∧ Y.elems.get (φ i) = y) fun x hx => by
      obtain ⟨i, rfl⟩ := X.mem_iff_get.mp hx
      exact ⟨_, i, rfl, rfl⟩
  refine ⟨F, ⟨by rw [hF], fun r hr => ?_⟩, fun i => ?_⟩
  · obtain ⟨i, -, e⟩ := hP r hr
    rw [← e]
    exact List.getElem_mem _
  · have hi : X.elems.get i ∈ F.map Prod.fst := by
      rw [hF]
      exact List.getElem_mem i.isLt
    obtain ⟨r, hr, e⟩ := List.mem_map.mp hi
    obtain ⟨i', e₁, e₂⟩ := hP r hr
    obtain rfl : i' = i := X.get_injective (e₁.trans e)
    have hr' : r = (X.elems.get i', Y.elems.get (φ i')) := Prod.ext e₁.symm e₂.symm
    rw [← hr']
    exact hr

/-- **The identity table's function is the identity** (support; ledger G1.cmor). No choice. -/
theorem tableFunction_idTable (X : TableCarrier) : TableFunction X X (idTable X) fun i => i :=
  fun i => mem_idTable.mpr ⟨List.getElem_mem i.isLt, rfl⟩

/-- **The carrier of a generated type** (support; ledger S0.pres): its closed values, in
`genValues`' order. They are plain and ground (`InTWith.plainTerm`, `ground_of_isValue`), with no
repetition (`genValues_nodup`), and it is nonempty, a generated type having a value. -/
def valuesCarrier (A : CaseSort genSignature.Base) : TableCarrier :=
  ⟨genValues A, fun _ hv => ⟨InTWith.plainTerm (mem_genValues_iff.mp hv),
    ground_of_isValue (mem_genValues_iff.mp hv)⟩, genValues_nodup A⟩

/-- **It is the carrier of its type** (support; ledger S0.pres): `mem_genValues_iff`. No choice. -/
theorem valuesCarrier_isValuesOf (A : CaseSort genSignature.Base) :
    (valuesCarrier A).IsValuesOf A :=
  fun _ => mem_genValues_iff

/-- **Every finite size is a carrier's, zero included** (support; ledger S0.pres): the empty carrier
for `0`, and for `k + 1` the carrier of #498's `N_{k+1}` (`sizedType`), with `k + 1` values. No
choice. -/
theorem exists_tableCarrier_length : ∀ n : Nat, ∃ X : TableCarrier, X.elems.length = n
  | 0 => ⟨emptyCarrier, rfl⟩
  | k + 1 => ⟨valuesCarrier (sizedType k), length_genValues_sizedType k⟩

end Comparison

/-- **`tableComparison`, proved** (generated; ledger G1.cmor, given S0.*, S1.wire, with the supplied
selection `IsSelectedExecution` (S0.exec); the review of #512, item 8: "FinSet comparison"; #58
record 7327471280, H3c.2, l. 21: "this gives the finite-set category including initial object"):
the positions number a carrier's elements (`TableCarrier.get_injective`,
`TableCarrier.mem_iff_get`); a table arrow has exactly one function (`exists_tableFunction`,
`TableFunction.unique`); two table arrows are equal iff their functions are
(`tableEq_iff_tableFunction_eq`); every function is a table arrow's
(`exists_tableArrow_of_function`); the identity table's function is the identity
(`tableFunction_idTable`); every table that a selected composite presents is a table of the
composite function (`tableClosure_holds`), so its function is the composite of the factors'; and
every finite size is a carrier's (`exists_tableCarrier_length`). With choice in the composition
clause only, through the selected composite. -/
theorem tableComparison_holds : tableComparison := by
  refine ⟨fun X => ⟨fun _ _ h => X.get_injective h, fun _ => X.mem_iff_get⟩,
    fun X Y F hF => ?_, fun X Y F F' φ φ' hF hF' hφ hφ' =>
      tableEq_iff_tableFunction_eq hF hF' hφ hφ', exists_tableArrow_of_function,
    tableFunction_idTable, fun b X Y Z F G φ ψ hF hG hφ hψ E H hE hH i => ?_,
    exists_tableCarrier_length⟩
  · obtain ⟨φ, hφ⟩ := exists_tableFunction hF
    exact ⟨φ, hφ, fun φ' hφ' => TableFunction.unique hφ hφ' hF⟩
  · exact ((((tableClosure_holds b X Y Z F G hF hG).2 E hE).1 H).mp hH).2 _ _ |>.mpr
      ⟨_, hφ i, hψ (φ i)⟩

/-! ## The bundled category, under `HMGU`

The quotient interface, as #498's `CaseHom` has it for the case-defined arrows: the hom-types are
the specification's `TableHom`, the classes of table arrows under the explicit equality.
Composition takes `HMGU` as an explicit argument and composes by selected execution: it chooses a
selected composite of the row tables of two representatives and a table arrow that it presents
(`exists_presented_composite`, `TableArrowRep.comp`), and it is well defined because every table
read off every selected composite of equal factors is equal (`tableEq_of_presented`). The chosen
composite is the only choice made: every actual selected composite, at any atom, and every table
arrow that it presents compute the same class (`TableHom.comp_ofRep`). The laws are equations of
classes, and the record is `tableCategory`. -/

section Bundled

variable {W X Y Z : TableCarrier}

/-- **Tables read off selected composites of equal factors are equal** (generated; ledger G1.comp,
given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec)): for table arrows
`F`, `F'` from `X` to `Y` and `G`, `G'` from `Y` to `Z`, equal in the explicit equality pair by
pair, every list presented by a selected composite of `F` then `G`, at any atom, is equal to every
list presented by a selected composite of `F'` then `G'`, at any atom: each is a table of its
composite function (`tableClosure_holds`), and the two composite functions have the same pairs. So
composition by selected execution is well defined on the classes, and does not depend on the
execution, on the table read off it, or on the cut's atom. -/
theorem tableEq_of_presented {F F' G G' H H' : List (Term signature × Term signature)}
    (hF : IsTableArrow X Y F) (hF' : IsTableArrow X Y F') (hG : IsTableArrow Y Z G)
    (hG' : IsTableArrow Y Z G') (hFF : TableEq F F') (hGG : TableEq G G') {b b' : Nat}
    {E E' : RawConstellation signature}
    (hE : SelectedCompositeExecution b (rowTable F) (rowTable G) E) (hH : PresentsTable E H)
    (hE' : SelectedCompositeExecution b' (rowTable F') (rowTable G') E')
    (hH' : PresentsTable E' H') : TableEq H H' := by
  have hc := ((((tableClosure_holds b X Y Z F G hF hG).2 E hE).1 H).mp hH).2
  have hc' := ((((tableClosure_holds b' X Y Z F' G' hF' hG').2 E' hE').1 H').mp hH').2
  intro x z
  rw [hc x z, hc' x z]
  exact ⟨fun ⟨y, h₁, h₂⟩ => ⟨y, (hFF x y).mp h₁, (hGG y z).mp h₂⟩,
    fun ⟨y, h₁, h₂⟩ => ⟨y, (hFF x y).mpr h₁, (hGG y z).mpr h₂⟩⟩

/-- **With principal unifiers, some selected composite of two table arrows presents a table arrow**
(generated; ledger G1.comp, given S0.*, S1.wire, L.hMGU, with the supplied selection
`IsSelectedExecution` (S0.exec)): a selected composite exists (`tableCompositeExists_holds`), at
the atom `1`, as #498 cuts, and it presents the composite function's table
(`tableClosure_holds`). -/
theorem exists_presented_composite (hMGU : HMGU) (F : TableArrowRep X Y)
    (G : TableArrowRep Y Z) :
    ∃ H : TableArrowRep X Z, ∃ E, SelectedCompositeExecution 1 (rowTable F.1) (rowTable G.1) E ∧
      PresentsTable E H.1 := by
  obtain ⟨E, hE⟩ := (tableCompositeExists_holds 1 X Y Z F.1 G.1 F.2 G.2).1 hMGU
  obtain ⟨⟨H, hH, hc⟩, hcl⟩ := tableClosure_holds 1 X Y Z F.1 G.1 F.2 G.2
  exact ⟨⟨H, hH⟩, E, hE, ((hcl E hE).1 H).mpr ⟨hH, hc⟩⟩

namespace TableArrowRep

/-- **The identity table, as a representative** (support; ledger G1.comp). No choice. -/
def id (X : TableCarrier) : TableArrowRep X X :=
  ⟨idTable X, isTableArrow_idTable X⟩

/-- **A composite by selected execution, chosen** (support; ledger G1.comp, given S0.*, S1.wire and
L.hMGU): with principal unifiers some selected composite of the two row tables presents a table
arrow (`exists_presented_composite`); one such table arrow is chosen, by `Classical.choose`. `F`
comes first: this is `G ∘ F`. -/
noncomputable def comp (hMGU : HMGU) (F : TableArrowRep X Y) (G : TableArrowRep Y Z) :
    TableArrowRep X Z :=
  Classical.choose (exists_presented_composite hMGU F G)

/-- **The chosen composite is presented by a selected composite of the row tables** (support;
ledger G1.comp, given S0.*, S1.wire and L.hMGU). -/
theorem comp_spec (hMGU : HMGU) (F : TableArrowRep X Y) (G : TableArrowRep Y Z) :
    ∃ E, SelectedCompositeExecution 1 (rowTable F.1) (rowTable G.1) E ∧
      PresentsTable E (comp hMGU F G).1 :=
  Classical.choose_spec (exists_presented_composite hMGU F G)

end TableArrowRep

namespace TableHom

/-- **Two table arrows have one class exactly when they are equal in the explicit equality**
(support; ledger G1.comp). -/
theorem ofRep_eq_ofRep_iff {F F' : TableArrowRep X Y} :
    ofRep F = ofRep F' ↔ TableEq F.1 F'.1 :=
  ⟨fun h => Quotient.exact (s := tableSetoid X Y) h,
    fun h => Quotient.sound (s := tableSetoid X Y) h⟩

/-- **The identity class at `X`**, that of the identity table (support; ledger G1.comp). -/
def id (X : TableCarrier) : TableHom X X :=
  ofRep (TableArrowRep.id X)

/-- **Composition on the classes, by selected execution, with principal unifiers** (support; ledger
G1.comp, given S0.*, S1.wire and L.hMGU): the class of the chosen table arrow presented by a
selected composite of two representatives' row tables (`TableArrowRep.comp`), the same for all
representatives (`tableEq_of_presented`). `f` comes first, as in `SelectedCompositeExecution`: this
is `g ∘ f`. -/
noncomputable def comp (hMGU : HMGU) : TableHom X Y → TableHom Y Z → TableHom X Z :=
  Quotient.lift₂ (fun F G => ofRep (TableArrowRep.comp hMGU F G)) fun F G F' G' hF hG => by
    obtain ⟨E, hE, hH⟩ := TableArrowRep.comp_spec hMGU F G
    obtain ⟨E', hE', hH'⟩ := TableArrowRep.comp_spec hMGU F' G'
    exact Quotient.sound (tableEq_of_presented F.2 F'.2 G.2 G'.2 hF hG hE hH hE' hH')

/-- **Every selected composite computes the composite class** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU, with the supplied selection `IsSelectedExecution` (S0.exec)): for table
arrows `F` and `G`, every selected composite `E` of their row tables, at any atom, and every table
arrow `H` that `E` presents, the class `comp hMGU [F] [G]` is the class of `H`, whichever composite
and table `comp` chose (`tableEq_of_presented`). So the choice of a representative composite is
invisible on the classes. -/
theorem comp_ofRep (hMGU : HMGU) (F : TableArrowRep X Y) (G : TableArrowRep Y Z) {b : Nat}
    {E : RawConstellation signature} {H : TableArrowRep X Z}
    (hE : SelectedCompositeExecution b (rowTable F.1) (rowTable G.1) E)
    (hH : PresentsTable E H.1) : comp hMGU (ofRep F) (ofRep G) = ofRep H := by
  obtain ⟨E₀, hE₀, hH₀⟩ := TableArrowRep.comp_spec hMGU F G
  exact Quotient.sound (tableEq_of_presented F.2 F.2 G.2 G.2 (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) hE₀ hH₀ hE hH)

/-- **The identity is a left unit, as an equation of classes** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU): `tableUnits_holds`, on the chosen composite. -/
theorem id_comp (hMGU : HMGU) (f : TableHom X Y) : comp hMGU (id X) f = f :=
  Quotient.inductionOn f fun F => by
    obtain ⟨E, hE, hH⟩ := TableArrowRep.comp_spec hMGU (TableArrowRep.id X) F
    exact Quotient.sound ((((tableUnits_holds X).2 1 Y F.1 F.2).1 E hE).2 _ hH)

/-- **The identity is a right unit, as an equation of classes** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU): `tableUnits_holds`, on the chosen composite. -/
theorem comp_id (hMGU : HMGU) (f : TableHom X Y) : comp hMGU f (id Y) = f :=
  Quotient.inductionOn f fun F => by
    obtain ⟨E, hE, hH⟩ := TableArrowRep.comp_spec hMGU F (TableArrowRep.id Y)
    exact Quotient.sound ((((tableUnits_holds X).2 1 Y F.1 F.2).2 E hE).2 _ hH)

/-- **Composition is associative, as an equation of classes** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU): `tableAssoc_holds`, on the four chosen composites. -/
theorem comp_assoc (hMGU : HMGU) (f : TableHom W X) (g : TableHom X Y) (h : TableHom Y Z) :
    comp hMGU (comp hMGU f g) h = comp hMGU f (comp hMGU g h) :=
  Quotient.inductionOn₃ f g h fun F G H => by
    obtain ⟨E₁, hE₁, hK₁⟩ := TableArrowRep.comp_spec hMGU F G
    obtain ⟨E₂, hE₂, hL⟩ := TableArrowRep.comp_spec hMGU (TableArrowRep.comp hMGU F G) H
    obtain ⟨E₃, hE₃, hK₂⟩ := TableArrowRep.comp_spec hMGU G H
    obtain ⟨E₄, hE₄, hL'⟩ := TableArrowRep.comp_spec hMGU F (TableArrowRep.comp hMGU G H)
    exact Quotient.sound (tableAssoc_holds 1 1 W X Y Z F.1 G.1 H.1 F.2 G.2 H.2 E₁ E₂ E₃ E₄ _ _ _ _
      hE₁ hK₁ hE₂ hL hE₃ hK₂ hE₄ hL').2.2

/-- **There is exactly one class of table arrows out of the empty carrier** (generated; ledger
G1.comp, given S0.*): the empty table's, by `tableInitial_holds`. No unifier is asked. -/
theorem eq_ofRep_nil (Y : TableCarrier) (f : TableHom emptyCarrier Y) :
    f = ofRep ⟨[], isTableArrow_nil Y⟩ :=
  Quotient.inductionOn f fun F =>
    Quotient.sound (s := tableSetoid emptyCarrier Y) ((tableInitial_holds.2.2 Y).2.1 F.1 F.2)

end TableHom

/-- **The table category, as data, with principal unifiers** (support; ledger G1.comp, given S0.*,
S1.wire and L.hMGU; the review of #512, item 8): the record `LocalisedStellar.CategoryData` whose
objects are the carriers, whose arrows `X → Y` are the classes of table arrows under the explicit
equality (`TableHom`), whose identities are the identity tables' classes (`TableHom.id`), and whose
composition is by selected execution (`TableHom.comp`: the record's `comp g f` is
`TableHom.comp hMGU f g`). Its unit laws and associativity are `TableHom.comp_id`,
`TableHom.id_comp` and `TableHom.comp_assoc`. `HMGU` is its one hypothesis, for the existence of a
selected composite of two nonempty tables; it is not used out of the empty carrier
(`TableHom.eq_ofRep_nil`). -/
noncomputable def tableCategory (hMGU : HMGU) : LocalisedStellar.CategoryData where
  Obj := TableCarrier
  Hom := TableHom
  comp g f := TableHom.comp hMGU f g
  id := TableHom.id
  id_comp f := TableHom.comp_id hMGU f
  comp_id f := TableHom.id_comp hMGU f
  assoc h g f := (TableHom.comp_assoc hMGU f g h).symm

end Bundled

/-- **`tableCategoryBundled`, proved** (generated; ledger G1.comp, given S0.*, S1.wire, L.hMGU, with
the supplied selection `IsSelectedExecution` (S0.exec); the review of #512, item 8): the record
`tableCategory hMGU`, with the identity maps as the identification of its objects with the carriers
and of its arrows with the classes of table arrows. Its identity at `X` is the class of the
identity table, by definition; its composition is computed by every selected composite
(`TableHom.comp_ofRep`); and the empty carrier has exactly one arrow to every object
(`TableHom.eq_ofRep_nil`). With choice, through the selected composite and the chosen
representative. -/
theorem tableCategoryBundled_holds : tableCategoryBundled := fun hMGU =>
  ⟨tableCategory hMGU, fun X => X, fun _ _ f => f,
    ⟨fun _ _ h => h, fun O => ⟨O, rfl⟩⟩,
    fun _ _ => ⟨fun _ _ h => h, fun g => ⟨g, rfl⟩⟩,
    fun _ _ => rfl,
    fun _ _ _ _ F G _ _ hE hH => TableHom.comp_ofRep hMGU F G hE hH,
    fun Y => ⟨TableHom.ofRep ⟨[], isTableArrow_nil Y⟩, TableHom.eq_ofRep_nil Y⟩⟩

/-! ## The category, with no hypothesis on unifiers (review of #528)

The user's review of #528 (review 6164388961, item 3) notes that `HMGU` entered the table category
only through the existence of a selected composite of two nonempty tables, and that explicit
principal solutions may remove it. They do (`tableCompositeExistsUnconditional_holds`). So the
composition by selected execution is defined with no hypothesis (`TableArrowRep.compose`,
`TableHom.compose`), with the same laws, and the record `tableCategoryUnconditional` has the data
of `tableCategory hMGU`: for every `hMGU` the two are equal (`tableCategoryAgrees_holds`). -/

section Unconditional

variable {W X Y Z : TableCarrier}

/-- **Some selected composite of two table arrows presents a table arrow, with no hypothesis on
unifiers** (generated; ledger G1.comp, given S0.*, S1.wire, with the supplied selection
`IsSelectedExecution` (S0.exec)): `exists_presented_composite` with no `HMGU`. A selected composite
exists (`tableCompositeExistsUnconditional_holds`), at the atom `1`, as #498 cuts, and it presents
the composite function's table (`tableClosure_holds`). -/
theorem tablePresentedCompositeExists (F : TableArrowRep X Y) (G : TableArrowRep Y Z) :
    ∃ H : TableArrowRep X Z, ∃ E, SelectedCompositeExecution 1 (rowTable F.1) (rowTable G.1) E ∧
      PresentsTable E H.1 := by
  obtain ⟨E, hE⟩ := tableCompositeExistsUnconditional_holds 1 X Y Z F.1 G.1 F.2 G.2
  obtain ⟨⟨H, hH, hc⟩, hcl⟩ := tableClosure_holds 1 X Y Z F.1 G.1 F.2 G.2
  exact ⟨⟨H, hH⟩, E, hE, ((hcl E hE).1 H).mpr ⟨hH, hc⟩⟩

namespace TableArrowRep

/-- **A composite by selected execution, chosen, with no hypothesis on unifiers** (support; ledger
G1.comp, given S0.*, S1.wire): some selected composite of the two row tables presents a table arrow
(`tablePresentedCompositeExists`); one such table arrow is chosen, by `Classical.choose`.
`TableArrowRep.comp` with no `HMGU`. `F` comes first: this is `G ∘ F`. -/
noncomputable def compose (F : TableArrowRep X Y) (G : TableArrowRep Y Z) : TableArrowRep X Z :=
  Classical.choose (tablePresentedCompositeExists F G)

/-- **The chosen composite is presented by a selected composite of the row tables** (support;
ledger G1.comp, given S0.*, S1.wire). -/
theorem compose_spec (F : TableArrowRep X Y) (G : TableArrowRep Y Z) :
    ∃ E, SelectedCompositeExecution 1 (rowTable F.1) (rowTable G.1) E ∧
      PresentsTable E (compose F G).1 :=
  Classical.choose_spec (tablePresentedCompositeExists F G)

end TableArrowRep

namespace TableHom

/-- **Composition on the classes, by selected execution, with no hypothesis on unifiers** (support;
ledger G1.comp, given S0.*, S1.wire): the class of the chosen table arrow presented by a selected
composite of two representatives' row tables (`TableArrowRep.compose`), the same for all
representatives (`tableEq_of_presented`). `TableHom.comp` with no `HMGU`, and equal to it for every
`hMGU` (`TableHom.comp_eq_compose`). `f` comes first: this is `g ∘ f`. -/
noncomputable def compose : TableHom X Y → TableHom Y Z → TableHom X Z :=
  Quotient.lift₂ (fun F G => ofRep (TableArrowRep.compose F G)) fun F G F' G' hF hG => by
    obtain ⟨E, hE, hH⟩ := TableArrowRep.compose_spec F G
    obtain ⟨E', hE', hH'⟩ := TableArrowRep.compose_spec F' G'
    exact Quotient.sound (tableEq_of_presented F.2 F'.2 G.2 G'.2 hF hG hE hH hE' hH')

/-- **Every selected composite computes the composite class** (generated; ledger G1.comp, given
S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec)): for table arrows `F`
and `G`, every selected composite `E` of their row tables, at any atom, and every table arrow `H`
that `E` presents, the class `compose [F] [G]` is the class of `H`, whichever composite and table
`compose` chose (`tableEq_of_presented`). `TableHom.comp_ofRep` with no `HMGU`. -/
theorem compose_ofRep (F : TableArrowRep X Y) (G : TableArrowRep Y Z) {b : Nat}
    {E : RawConstellation signature} {H : TableArrowRep X Z}
    (hE : SelectedCompositeExecution b (rowTable F.1) (rowTable G.1) E)
    (hH : PresentsTable E H.1) : compose (ofRep F) (ofRep G) = ofRep H := by
  obtain ⟨E₀, hE₀, hH₀⟩ := TableArrowRep.compose_spec F G
  exact Quotient.sound (tableEq_of_presented F.2 F.2 G.2 G.2 (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) hE₀ hH₀ hE hH)

/-- **The identity is a left unit, with no hypothesis on unifiers** (generated; ledger G1.comp,
given S0.*, S1.wire): `tableUnits_holds`, on the chosen composite. -/
theorem id_compose (f : TableHom X Y) : compose (id X) f = f :=
  Quotient.inductionOn f fun F => by
    obtain ⟨E, hE, hH⟩ := TableArrowRep.compose_spec (TableArrowRep.id X) F
    exact Quotient.sound ((((tableUnits_holds X).2 1 Y F.1 F.2).1 E hE).2 _ hH)

/-- **The identity is a right unit, with no hypothesis on unifiers** (generated; ledger G1.comp,
given S0.*, S1.wire): `tableUnits_holds`, on the chosen composite. -/
theorem compose_id (f : TableHom X Y) : compose f (id Y) = f :=
  Quotient.inductionOn f fun F => by
    obtain ⟨E, hE, hH⟩ := TableArrowRep.compose_spec F (TableArrowRep.id Y)
    exact Quotient.sound ((((tableUnits_holds X).2 1 Y F.1 F.2).2 E hE).2 _ hH)

/-- **Composition is associative, with no hypothesis on unifiers** (generated; ledger G1.comp,
given S0.*, S1.wire): `tableAssoc_holds`, on the four chosen composites. -/
theorem compose_assoc (f : TableHom W X) (g : TableHom X Y) (h : TableHom Y Z) :
    compose (compose f g) h = compose f (compose g h) :=
  Quotient.inductionOn₃ f g h fun F G H => by
    obtain ⟨E₁, hE₁, hK₁⟩ := TableArrowRep.compose_spec F G
    obtain ⟨E₂, hE₂, hL⟩ := TableArrowRep.compose_spec (TableArrowRep.compose F G) H
    obtain ⟨E₃, hE₃, hK₂⟩ := TableArrowRep.compose_spec G H
    obtain ⟨E₄, hE₄, hL'⟩ := TableArrowRep.compose_spec F (TableArrowRep.compose G H)
    exact Quotient.sound (tableAssoc_holds 1 1 W X Y Z F.1 G.1 H.1 F.2 G.2 H.2 E₁ E₂ E₃ E₄ _ _ _ _
      hE₁ hK₁ hE₂ hL hE₃ hK₂ hE₄ hL').2.2

/-- **With principal unifiers, the composition is the same** (generated; ledger G1.comp, given
S0.*, S1.wire, L.hMGU): for every `hMGU`, `comp hMGU f g = compose f g`. The selected composite
that `compose` chose computes the class that `comp hMGU` chose (`TableHom.comp_ofRep`), so the
hypothesis changes nothing on the classes. -/
theorem comp_eq_compose (hMGU : HMGU) (f : TableHom X Y) (g : TableHom Y Z) :
    comp hMGU f g = compose f g :=
  Quotient.inductionOn₂ f g fun F G => by
    obtain ⟨E, hE, hH⟩ := TableArrowRep.compose_spec F G
    exact comp_ofRep hMGU F G hE hH

end TableHom

/-- **The table category, as data, with no hypothesis** (support; ledger G1.comp, given S0.*,
S1.wire; the review of #528, item 3): the record `LocalisedStellar.CategoryData` whose objects are
the carriers, whose arrows `X → Y` are the classes of table arrows under the explicit equality
(`TableHom`), whose identities are the identity tables' classes (`TableHom.id`), and whose
composition is by selected execution (`TableHom.compose`: the record's `comp g f` is
`TableHom.compose f g`). Its unit laws and associativity are `TableHom.compose_id`,
`TableHom.id_compose` and `TableHom.compose_assoc`. It is `tableCategory hMGU` with no `hMGU`, and
equal to it for every `hMGU` (`tableCategoryAgrees_holds`). The composition still chooses a
selected composite and a table read off it; neither is seen on the classes. -/
noncomputable def tableCategoryUnconditional : LocalisedStellar.CategoryData where
  Obj := TableCarrier
  Hom := TableHom
  comp g f := TableHom.compose f g
  id := TableHom.id
  id_comp f := TableHom.compose_id f
  comp_id f := TableHom.id_compose f
  assoc h g f := (TableHom.compose_assoc f g h).symm

end Unconditional

/-- **The statement: the category with no hypothesis is the category under `HMGU`** (the review of
#528, review 6164388961, item 3; stated before its proof, `tableCategoryAgrees_holds`; ledger
G1.comp, given S0.*, S1.wire, L.hMGU): for every `hMGU`,
- the record `tableCategory hMGU` is the record `tableCategoryUnconditional`: the same objects, the
  carriers; the same arrows, the classes of table arrows under the explicit equality; the same
  identities, the identity tables' classes; the same composition; and so the same laws;
- on the classes, `TableHom.comp hMGU f g = TableHom.compose f g`.

The equality is Lean's equality of records. So `HMGU` was a hypothesis of the existence proof, not
of the category: nothing in `tableCategory hMGU` depends on which proof of `HMGU` is given, nor on
there being one. -/
def tableCategoryAgrees : Prop :=
  ∀ hMGU : HMGU, tableCategory hMGU = tableCategoryUnconditional ∧
    ∀ (X Y Z : TableCarrier) (f : TableHom X Y) (g : TableHom Y Z),
      TableHom.comp hMGU f g = TableHom.compose f g

/-- **`tableCategoryAgrees`, proved** (generated; ledger G1.comp, given S0.*, S1.wire, L.hMGU; the
review of #528, item 3): the two compositions are equal on the classes
(`TableHom.comp_eq_compose`), the other data are the same by definition, and the laws are
propositions. With choice, through the chosen composites. -/
theorem tableCategoryAgrees_holds : tableCategoryAgrees := fun hMGU => by
  have hc : (fun {X Y Z : TableCarrier} (g : TableHom Y Z) (f : TableHom X Y) =>
      TableHom.comp hMGU f g) = fun {X Y Z : TableCarrier} (g : TableHom Y Z)
        (f : TableHom X Y) => TableHom.compose f g := by
    funext X Y Z g f
    exact TableHom.comp_eq_compose hMGU f g
  refine ⟨?_, fun _ _ _ f g => TableHom.comp_eq_compose hMGU f g⟩
  unfold tableCategory tableCategoryUnconditional
  congr 1

/-- **The statement: the table category, bundled as data, with no hypothesis** (the review of #528,
review 6164388961, item 3; stated before its proof, `tableCategoryBundledUnconditional_holds`;
ledger G1.comp, given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec)):
`tableCategoryBundled` with no `HMGU`. There is a category as data
(`LocalisedStellar.CategoryData`), with a map `obj` from the carriers to its objects and maps `hom`
from the classes of table arrows (`TableHom`) to its arrows, such that
- `obj` is a bijection, and each `hom` is;
- its identity at `X` is the class of the identity table;
- its composition is computed by every selected composite: for table arrows `F : X → Y` and
  `G : Y → Z`, every selected composite `E` of their row tables, at any atom, and every table arrow
  `H : X → Z` that `E` presents, the composite of the classes of `F` and of `G` is the class of
  `H`;
- the empty carrier is initial: it has exactly one arrow to every object.

`tableCategoryBundled` is its consequence, the hypothesis unused. -/
def tableCategoryBundledUnconditional : Prop :=
  ∃ (𝒞 : LocalisedStellar.CategoryData) (obj : TableCarrier → 𝒞.Obj)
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

/-- **`tableCategoryBundledUnconditional`, proved** (generated; ledger G1.comp, given S0.*,
S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec); the review of #528, item 3):
the record `tableCategoryUnconditional`, with the identity maps as the identification of its
objects with the carriers and of its arrows with the classes of table arrows. Its identity at `X`
is the class of the identity table, by definition; its composition is computed by every selected
composite (`TableHom.compose_ofRep`); and the empty carrier has exactly one arrow to every object
(`TableHom.eq_ofRep_nil`). No `HMGU`. With choice, through the selected composite and the chosen
representative. -/
theorem tableCategoryBundledUnconditional_holds : tableCategoryBundledUnconditional :=
  ⟨tableCategoryUnconditional, fun X => X, fun _ _ f => f,
    ⟨fun _ _ h => h, fun O => ⟨O, rfl⟩⟩,
    fun _ _ => ⟨fun _ _ h => h, fun g => ⟨g, rfl⟩⟩,
    fun _ _ => rfl,
    fun _ _ _ _ F G _ _ hE hH => TableHom.compose_ofRep F G hE hH,
    fun Y => ⟨TableHom.ofRep ⟨[], isTableArrow_nil Y⟩, TableHom.eq_ofRep_nil Y⟩⟩

/-! ## Conservativity on the overlap with the base

At the carriers of two generated types `A` and `B`, each of which has a closed value, the row
table of a table arrow is #495's ground split of its inputs, with the row's output at each input.
So it is a case-defined arrow, as #498's ground split of `genValues A` is, and its relation is the
table's pairs; D1-b, at these inhabited types, then makes the explicit equality `≃_c`. -/

section Conservative

variable {A B : CaseSort genSignature.Base} {X Y : TableCarrier}
  {F F' : List (Term signature × Term signature)}

/-- **The row table of a table arrow is the ground split of its inputs** (support; ledger
S0.sequent): for some map `u` of terms with `u c = d` at each row `(c, d)`, `rowTable F` is
`groundSplit (F.map Prod.fst) u`, the star `[+i(c), −o(u c)]` at the position of `c`. The map is
read off the rows by `exists_fun_of_forall_mem`, which decides equality of terms classically:
`Classical.choice`. -/
theorem rowTable_eq_groundSplit (hF : IsTableArrow X Y F) :
    ∃ u : Term signature → Term signature, (∀ r ∈ F, u r.1 = r.2) ∧
      rowTable F = groundSplit (F.map Prod.fst) u := by
  obtain ⟨u, hu⟩ := exists_fun_of_forall_mem (l := F.map Prod.fst)
    (P := fun x y => (x, y) ∈ F) fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact ⟨r.2, hr⟩
  have hu' : ∀ r ∈ F, u r.1 = r.2 := fun r hr =>
    hF.functional (hu r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)) hr
  refine ⟨u, hu', ?_⟩
  unfold rowTable groundSplit
  rw [List.map_map]
  refine congrArg RawConstellation.ofList (List.map_congr_left fun r hr => ?_)
  show groundStar r.1 r.2 = groundStar r.1 (u r.1)
  rw [hu' r hr]

/-- **A carrier of a generated type is nonempty** (support; ledger S0.pres): the type has a closed
value (`isValue_genValue`). No choice. -/
theorem TableCarrier.IsValuesOf.ne_nil (hX : X.IsValuesOf A) : X.elems ≠ [] := fun h => by
  have hx := (hX (genValue A)).mpr (isValue_genValue A)
  rw [h] at hx
  exact List.not_mem_nil hx

/-- **The row table of a table arrow between the carriers of two generated types is a
case-defined arrow, and its relation is the table's pairs** (generated; ledger G1.cmor, given S0.*;
TFb report l. 127, "every function is a ground split"; DT report §1.5, l. 222): for carriers `X` of
`A` and `Y` of `B` and a table arrow `F : X → Y`, at #498's typing `arrowTyping A B`. Its row table
is the ground split of its inputs with closed outputs (`rowTable_eq_groundSplit`), R_c-shaped
(`rcShaped_groundSplit`: the inputs are distinct closed values of `A`, and there is one, `A` having
a value), determinate, having no variable, and a member, being exhaustive at `A` (IC6 on
R_c-shaped arrows, `arrowSequent_iff_exhaustiveAt`): its inputs are all the values of `A`. Its
relation relates `x` to `y` exactly when `(x, y)` is a row (`arrowRel_groundSplit_iff`,
`instanceSet_value_iff`). This is `caseArrow_groundSplit_values` (#498), for the inputs in the
table's order instead of `genValues`'. With choice. -/
theorem caseArrow_rowTable (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B)
    (hF : IsTableArrow X Y F) :
    CaseArrow (arrowTyping A B) 0 1 (rowTable F) ∧ ∀ x y,
      ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1)
        (rowTable F) x y ↔ (x, y) ∈ F := by
  obtain ⟨u, hu, e⟩ := rowTable_eq_groundSplit hF
  rw [e]
  have h0 : arrowTyping A B 0 = some A := rfl
  have h1 : arrowTyping A B 1 = some B := rfl
  have hdomA : ∀ c ∈ F.map Prod.fst, IsValue genSignature A c := fun c hc =>
    (hX c).mp (hF.1.mem_iff.mp hc)
  have huB : ∀ c ∈ F.map Prod.fst, IsValue genSignature B (u c) := fun c hc => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    rw [hu r hr]
    exact (hY _).mp (hF.2 r hr)
  have hdom : ∀ c ∈ F.map Prod.fst, IsValue genSignature A c ∧
      InT genSignature ((fun _ => fun _ => none) c) B (u c) := fun c hc =>
    ⟨hdomA c hc, InTWith.mono (fun _ _ h => h.elim) (huB c hc)⟩
  have hne : F.map Prod.fst ≠ [] := fun h =>
    hX.ne_nil (hF.eq_nil_iff.mp (List.map_eq_nil_iff.mp h))
  have hshaped := rcShaped_groundSplit h0 h1 hne hF.nodup_inputs hdom
  have hrel : ∀ x y, ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0)
      (rootSite 1) (groundSplit (F.map Prod.fst) u) x y ↔ (x, y) ∈ F := fun x y => by
    rw [arrowRel_groundSplit_iff h0 h1 hdom]
    constructor
    · rintro ⟨hx, hinst⟩
      have hy := (instanceSet_value_iff (huB x hx)).mp hinst
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      rw [hy, hu r hr]
      exact hr
    · intro h
      have hx : x ∈ F.map Prod.fst := List.mem_map.mpr ⟨(x, y), h, rfl⟩
      exact ⟨hx, (instanceSet_value_iff (huB x hx)).mpr (hu (x, y) h).symm⟩
  refine ⟨⟨⟨hshaped, ?_⟩, ?_⟩, hrel⟩
  · intro k s hs Γ _ x τ i _ hxi
    exfalso
    obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
    have hcd := List.mem_of_getElem? hc
    revert hxi
    show ((if i.val = 0 then LocalisedStellar.siteRay true (rootSite 0) c
      else LocalisedStellar.siteRay false (rootSite 1) (u c) : Term signature)).HasVar x → False
    split
    · intro hxi
      obtain ⟨_, hx⟩ := hxi
      exact (InTWith.exists_of_hasVar (hdomA c hcd) hx).elim fun _ h => h
    · intro hxi
      obtain ⟨_, hx⟩ := hxi
      exact (InTWith.exists_of_hasVar (huB c hcd) hx).elim fun _ h => h
  · exact (arrowSequent_iff_exhaustiveAt h0 h1 hshaped).mpr
      ((exhaustiveAt_iff_arrowRel arrowShape_groundSplit).mpr fun c hc => by
        obtain ⟨y, hy⟩ := hF.total ((hX c).mpr hc)
        exact ⟨y, (hrel c y).mpr hy⟩)

/-- **On the overlap, the explicit equality is `≃_c`** (generated; ledger G1.eqc, given S0.*; #58
record 7327471280, H3c.2, l. 21: "full comparison to the old EquivC quotient … needs a separate
proof"): for carriers `X` of `A` and `Y` of `B` and table arrows `F`, `F'` from `X` to `Y`, the two
have the same pairs iff their row tables are `≃_c` at `⊢ A^⊥, B`. D1-b at #498's typing
(`equivC_iff_arrowRel_arrowTyping`) makes `≃_c` of the two case-defined arrows the equality of
their relations, which are the tables' pairs (`caseArrow_rowTable`). D1-b is used here, at
generated types, each with a closed value, and nowhere else. With choice. -/
theorem tableEq_iff_equivC (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B)
    (hF : IsTableArrow X Y F) (hF' : IsTableArrow X Y F') :
    TableEq F F' ↔
      EquivC (arrowLocation (arrowTyping A B) 0 1) (rowTable F) (rowTable F') := by
  obtain ⟨hc, hrel⟩ := caseArrow_rowTable hX hY hF
  obtain ⟨hc', hrel'⟩ := caseArrow_rowTable hX hY hF'
  rw [equivC_iff_arrowRel_arrowTyping hc hc']
  exact ⟨fun h x y => (hrel x y).trans ((h x y).trans (hrel' x y).symm),
    fun h x y => (hrel x y).symm.trans ((h x y).trans (hrel' x y))⟩

/-- **On the overlap, every case-defined arrow is `≃_c` to a row table** (generated; ledger G1.cmor,
given S0.*): for carriers `X` of `A` and `Y` of `B`, a case-defined arrow `f : A → B` has a table
arrow `F : X → Y` with `f ≃_c rowTable F`. The relation of `f` is a function `V_A → V_B`
(`valueFunction_arrowRel`), read as a list of rows on `X` (`exists_rows_of_forall_mem`); the row
table of that list has the same relation (`caseArrow_rowTable`), so D1-b applies
(`equivC_iff_arrowRel_arrowTyping`). With choice. -/
theorem exists_tableArrow_equivC (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B)
    {f : RawConstellation signature} (hf : CaseArrow (arrowTyping A B) 0 1 f) :
    ∃ F, IsTableArrow X Y F ∧
      EquivC (arrowLocation (arrowTyping A B) 0 1) f (rowTable F) := by
  have hR := valueFunction_arrowRel hf
  obtain ⟨F, hFX, hP⟩ := exists_rows_of_forall_mem (l := X.elems)
    (P := ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) f)
    fun x hx => hR.2.1 x ((hX x).mp hx)
  have hF : IsTableArrow X Y F :=
    ⟨by rw [hFX], fun r hr => (hY _).mpr (hR.1 _ _ (hP r hr)).2⟩
  obtain ⟨hc, hrel⟩ := caseArrow_rowTable hX hY hF
  refine ⟨F, hF, (equivC_iff_arrowRel_arrowTyping hf hc).mpr fun x y => ?_⟩
  rw [hrel]
  constructor
  · intro h
    obtain ⟨y', hy'⟩ := hF.total ((hX x).mpr (hR.1 x y h).1)
    rw [hR.2.2 x y y' h (hP _ hy')]
    exact hy'
  · intro h
    exact hP _ h

end Conservative

/-- **`tableConservative`, proved** (generated; ledger G1.eqc, given S0.*, S1.wire, with the
supplied selection `IsSelectedExecution` (S0.exec); #58 record 7327471280, H3c.2, l. 21): every
generated type has a carrier (`valuesCarrier`), nonempty (`TableCarrier.IsValuesOf.ne_nil`); at
such carriers a table arrow's row table is a case-defined arrow whose relation is the table's pairs
(`caseArrow_rowTable`), the explicit equality is `≃_c` (`tableEq_iff_equivC`), and every
case-defined arrow is `≃_c` to a row table (`exists_tableArrow_equivC`); and the selected
composites of two such row tables are their composites, both tables having a row (#512's
`selectedConservativeNonempty_holds`). D1-b is used at the generated types only, each inhabited.
With choice. -/
theorem tableConservative_holds : tableConservative := by
  refine ⟨fun A => ⟨valuesCarrier A, valuesCarrier_isValuesOf A⟩,
    fun A B X Y hX hY => ⟨hX.ne_nil, fun F hF => caseArrow_rowTable hX hY hF,
      fun F F' hF hF' => tableEq_iff_equivC hX hY hF hF',
      fun f hf => exists_tableArrow_equivC hX hY hf⟩,
    fun A B X Y Z F G hX hY hF hG b E => ?_⟩
  have hne : ∀ {V W : TableCarrier} {K : List (Term signature × Term signature)},
      IsTableArrow V W K → V.elems ≠ [] → ∃ k, Occurs (rowTable K) k := fun hK hV =>
    ⟨0, occurs_rowTable.mpr (List.length_pos_iff.mpr fun h => hV (hK.eq_nil_iff.mp h))⟩
  exact (selectedConservativeNonempty_holds b _ _ hF.closedRows.plainArrowShape
    hG.closedRows.plainArrowShape (hne hF hX.ne_nil) (hne hG hY.ne_nil)).2 E

/-! ## The contrast: one constellation in two readings

The empty constellation is the empty table's constellation. Between inhabited generated types it
is no arrow: no member of `⊢ A^⊥, B`, `≃_c` to no case-defined arrow (#522), and no table arrow out
of a carrier of `A`. It is the table arrow out of the empty carrier, which is the carrier of no
generated type. -/

/-- **`tableEmptyContrast`, proved** (generated; ledger G1.comp, given S0.*; the review of #522,
item 3: "Source inhabitation is essential; do not confuse an empty constellation at inhabited sorts
with a function out of an empty carrier"): the empty table's constellation is the empty
constellation (`rowTable_nil`); at generated types it is no member (#522's
`not_arrowSequent_empty`, which takes a closed value of `A`), so `≃_c` to no case-defined arrow,
`≃_c` to one making a member (`equivC_caseArrow_iff_arrowSequent_functional`); and the empty table
is no table arrow out of a carrier of `A`, which is nonempty
(`TableCarrier.IsValuesOf.ne_nil`); while out of the empty carrier it is the table arrow, and the
only one (`isTableArrow_nil`, `IsTableArrow.eq_nil_iff`). With choice, through
`not_arrowSequent_empty` (D1-a with IC6). -/
theorem tableEmptyContrast_holds : tableEmptyContrast := by
  refine ⟨rowTable_nil, fun A B X Y hX => ⟨?_, fun h => ?_, fun h => ?_⟩,
    fun Y => ⟨isTableArrow_nil Y, fun F hF => hF.eq_nil_iff.mpr rfl⟩⟩
  · exact not_arrowSequent_empty (κ := arrowTyping A B) (g := 0) (b := 1) rfl rfl
  · exact not_arrowSequent_empty (κ := arrowTyping A B) (g := 0) (b := 1) rfl rfl
      ((equivC_caseArrow_iff_arrowSequent_functional (κ := arrowTyping A B) (a := 0) (b := 1)
        rfl rfl).mp h).1
  · exact hX.ne_nil (h.eq_nil_iff.mp rfl)

end TranscendentalSyntax.MLL.CaseTyped
