import Experiments.CaseTyped.Naturals.GeneratedEmbedding
import Experiments.CaseTyped.TableCategoryProofs

/-!
# R_c⁺ with N: a calibration of composition through the embedding, at three sorts

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration that the review of #542 asks
of the embedding of the generated types' category in the category at N
(`CaseTyped.Naturals.GeneratedEmbedding`), review 6171532939, item 8 (iii): "add a mixed-sort
composition calibration through the embedding (e.g. nonidentity finite arrows with repeated output
values)". Two arrows of the generated types, at three different sorts, are composed by an actual
execution that is exhibited, and the composite is followed through the embedding.

**The fixture.** With `a = inl ⋆` and `b = inr ⋆`, the two values of `2 = 1 + 1`:
- *the sorts*: `2 + 1` (`generatedEmbeddingCalSource`), `2` (`generatedEmbeddingCalMiddle`) and
  `2 × 2` (`generatedEmbeddingCalTarget`): a sum of a sum, a sum and a product, with three, two
  and four closed values;
- *the first arrow*, `2 + 1 → 2`: `inl a ↦ a`, `inl b ↦ a`, `inr ⋆ ↦ b`, the side of the sum
  (`generatedEmbeddingCalFirstTable`); it repeats the output `a`;
- *the second arrow*, `2 → 2 × 2`: `a ↦ (a, b)`, `b ↦ (b, a)`
  (`generatedEmbeddingCalSecondTable`); two of the four values of `2 × 2` are no output;
- *the composite*, `2 + 1 → 2 × 2`: `inl a ↦ (a, b)`, `inl b ↦ (a, b)`, `inr ⋆ ↦ (b, a)`
  (`generatedEmbeddingCalCompositeTable`); it repeats the output `(a, b)`.

Each constellation is the row table of its list of rows, one star `[+i(c), −o(d)]` for each row
`(c, d)` (`CaseTyped.CutDischarge`'s `rowTable`): `generatedEmbeddingCalFirst`,
`generatedEmbeddingCalSecond` and `generatedEmbeddingCalComposite`.

**What it proves.**
- *Three different sorts, so no identity* (`generatedEmbeddingCal_sorts`): the three sorts are
  pairwise distinct, and so are their lifts in N's signature. An identity is an arrow from a sort
  to itself: neither arrow is one.
- *The same constellations are case-defined arrows on both sides*
  (`generatedEmbeddingCal_caseArrow`): each of the three is a case-defined arrow between the
  generated types, and between their lifts in N's signature.
- *The relations, written out on the values* (`generatedEmbeddingCalFirst_rel`,
  `generatedEmbeddingCalSecond_rel`, `generatedEmbeddingCalComposite_rel`): at the generated types
  and at their lifts, the same relation, the rows of the table.
- *Repeated outputs* (`generatedEmbeddingCal_repeats`): the first arrow sends two distinct closed
  values to `a`, and the composite sends them to `(a, b)`.
- *The composite is an actual execution, exhibited* (`generatedEmbeddingCal_compositeExecution`):
  `CompositeExecution 1 generatedEmbeddingCalFirst generatedEmbeddingCalSecond
  generatedEmbeddingCalComposite`, with no `HMGU`. Its relation is the relational composite
  (`generatedEmbeddingCalComposite_rel_comp`), read off the three tables.
- *The embedding on the three classes* (`generatedEmbeddingCal_lift`): at every proof of the two
  statements that it reads, the embedding sends the class of each constellation between the
  generated types to the class of the same constellation between the lifted sorts.
- *Composition through the embedding, under `HMGU`* (`generatedEmbeddingCal_comp`): the composite
  of the two classes between the generated types is the class of the exhibited execution; so is,
  at N, the composite of the two classes between the lifted sorts; so the composite at N of the
  two images is the image of the composite; and the same equation for the bundled transfer
  `arrowQuotientGeneratedTransfer hMGU`, both sides being the class of the exhibited execution.

**Which equality each statement is about.** The sorts: equality of sorts. Case-defined arrows:
the same constellation satisfies the two predicates. Relations: equalities of relations between
closed terms, written as iffs. The execution: `CompositeExecution`, a proposition about three
constellations that mentions no signature. The embedding and composition: equalities of
`≃_c`-classes, in `CaseHom` and in `NatHom`. `≃_c` is the equality of the classes, not the finer
contextual equality of the contexts with pairing.

**Where `HMGU` is.** Only in `generatedEmbeddingCal_comp`, through the formation of the composite
on classes (`CaseHom.comp hMGU`, `NatHom.comp hMGU`, and the two categories of the transfer). The
execution is supplied: `CaseHom.comp_ofRep` and `NatHom.comp_ofRep` read the class of the composite
off any execution of the cut, and the one execution `generatedEmbeddingCalComposite` serves both,
`CompositeExecution` mentioning no signature. No other statement takes `HMGU`.

**How the execution is exhibited.** The cut of two row tables of closed tables has a selected
execution with no hypothesis on unifiers (#536's `tableCompositeExistsUnconditional_holds`, its
principal solutions being explicit), which presents the table of the composite function
(`tableClosure_holds`); the row table of that table presents it too (`presentsTable_rowTable`), so
the two constellations correspond star by star, each star a variant of its counterpart
(`tablePresentation_holds`); `IsExecution` admits every such re-indexing
(`generatedEmbeddingCalExecution_of_variants`); and at the carriers of generated types the
selected executions are the executions (`tableConservative_holds`). So the row table of a table of
the composite function is itself a composite by execution
(`generatedEmbeddingCalRowTable_compositeExecution`): the statement names the constellation, and
no execution is chosen in it.

**Source contract.** The review of #542 (6171532939), item 8 (iii), quoted above, and item 5, on
the embedding's composition law: "uses the actual chosen source cut as a target cut (the execution
predicate is signature-independent), and the target all-witness comp_ofRep law".
`CaseTyped.Naturals.GeneratedEmbeddingTargets`, for the embedding. #536's table category
(`CaseTyped.TableCategory`, `CaseTyped.TableCategoryProofs`), for the row tables, their
case-defined arrows and their executions; the review of #528, item 7, for its many-to-one fixture
on one sort (`CaseTyped.TableCategoryCalibration`'s `Fixtures.tableManyToOne`: the constant
`inl ⋆` then the swap, on `2`), of which this is the form at three sorts.

**What is not claimed.**
- *Anything beyond this fixture*: one pair of arrows. The general statements are
  `CaseTyped.Naturals.GeneratedEmbedding`'s.
- *That the exhibited execution is the one that `CaseHom.comp` or `NatHom.comp` chooses*: every
  execution of the cut has the composite's class, and the statements are about classes.
- *Anything about arrows from or to `N`*, an equivalence of categories or an inverse functor;
  products, a terminal object or coproducts at N or at the owner, though `2 × 2` is a sort here:
  no universal property is used or stated; a natural-number object, recursion, or anything about
  dependent or higher types, identity types or univalence.
- *That composites exist with no `HMGU`* in general: the execution exists here because the
  factors are row tables of closed tables.

**Choices made here.**
- *The arrows are row tables*, #536's presentation of a function between carriers, at the carriers
  of the three generated types in `genValues`' order (`valuesCarrier`), so that their case-defined
  arrows, relations and executions are that module's theorems.
- *The composite is the row table of the composite's table*, in the order of the first table's
  rows: a choice of presentation, one among the executions of the cut.
- *The two helpers are stated generally*, for any re-indexing and for any table arrows at carriers
  of generated types; they stay here, having one consumer.
- *The embedding is read as the map `arrowQuotientLift`*, at every proof of the two statements
  that it reads, and as the bundled transfer, whose map on arrows it is. The two clauses for the
  transfer are the clause for the map, read through the transfer's record and the two
  categories' compositions, which are those by definition; every other step is by the public
  lemmas of the two categories (`CaseHom.comp_ofRep`, `NatHom.comp_ofRep`) and of the embedding
  (`arrowQuotientGeneratedEmbedding_holds`).

**Choice.** No `Classical.choice`: the data (`generatedEmbeddingCalSource`,
`generatedEmbeddingCalMiddle`, `generatedEmbeddingCalTarget`, the three tables and the three
constellations), `generatedEmbeddingCal_sorts`, the three `…_isTableArrow` lemmas and
`generatedEmbeddingCalCompositeTable_isComposite`. Every other declaration uses it:
`generatedEmbeddingCalExecution_of_variants`, `generatedEmbeddingCalRowTable_compositeExecution`
and `generatedEmbeddingCal_compositeExecution` mention `IsExecution` and the cut union's
relocations; `generatedEmbeddingCal_caseArrow`, the three `…_rel` theorems,
`generatedEmbeddingCal_repeats` and `generatedEmbeddingCalComposite_rel_comp` rest on IC6
(`caseArrow_rowTable`); the six representatives carry those membership proofs; and
`generatedEmbeddingCal_lift` and `generatedEmbeddingCal_comp` are about their classes, the second
through `CompositeExecution` and the chosen composite too.

**Ledger** (plan §4). Scope: naturals. Calibration: the data and the theorems on them (G3.PM;
`generatedEmbeddingCal_comp` given S0.*, S1.wire, L.hMGU and S3.N; the others given S0.*, S1.wire
and S3.N, or S0.* and S3.N where no cut enters). Support, proved:
`generatedEmbeddingCalExecution_of_variants` (S0.exec),
`generatedEmbeddingCalRowTable_compositeExecution` (G1.comp, given S0.* and S1.wire), the three
`…_isTableArrow` lemmas and `generatedEmbeddingCalCompositeTable_isComposite` (S0.sequent).
Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.Naturals.GeneratedEmbedding`, for the embedding
(`arrowQuotientLiftArrows_at`, `arrowQuotientRel_liftGen_iff`,
`arrowQuotientLiftGenSort_injective`, `arrowQuotientGeneratedEmbedding_holds`,
`arrowQuotientGeneratedTransfer`), and through it `CaseTyped.ArrowCategory` (`CaseHom`,
`CaseHom.comp_ofRep`), `CaseTyped.Naturals.Category` (`NatHom`, `NatHom.comp_ofRep`) and
`CaseTyped.Naturals.GeneratedEmbeddingTargets` (`arrowQuotientLift`).
`CaseTyped.TableCategoryProofs`, for #536's table category (`valuesCarrier`,
`valuesCarrier_isValuesOf`, `caseArrow_rowTable`, `presentsTable_rowTable`,
`tableCompositeExistsUnconditional_holds`, `tableClosure_holds`, `tablePresentation_holds`,
`tableConservative_holds`), and through it `CaseTyped.CutDischarge` (`rowTable`) and
`CaseTyped.Exactness` (`inlTerm_ne_inrTerm`, `inlTerm_inj`). It is a calibration module: no module
imports it, and it imports no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The execution of a cut of row tables, exhibited

Two lemmas with no fixture in them: an execution re-indexed star by star, each star replaced by a
variant, is an execution; so the row table of a table of the composite function of two table
arrows, at carriers of generated types, is a composite by execution, with no hypothesis on
unifiers. -/

/-- **An execution, re-indexed and with a variant of each star, is an execution** (support; ledger
S0.exec): if `E` is an execution of `X` and the occurrences of `E'` correspond one to one to those
of `E`, each star of `E'` a variant of its counterpart, then `E'` is an execution of `X`, with the
same representatives and the same principal solutions. `IsExecution` fixes a constellation up to
the indices of its stars and a variant of each. With choice, through `IsExecution`'s output
stars. -/
theorem generatedEmbeddingCalExecution_of_variants {R : LinkRelation} {Lcut : StableSite → Prop}
    {X E E' : RawConstellation signature} (e : IndexBijection E'.Occurrence E.Occurrence)
    (hv : ∀ o, (E'.starAt o).Variant (E.starAt (e.forward o))) (h : IsExecution R Lcut X E) :
    IsExecution R Lcut X E' := by
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := h
  refine ⟨fun o => rep (e.forward o), fun o => hcs _, fun o o' hoo => ?_, fun δ hδ => ?_,
    fun o => ?_⟩
  · have h' := congrArg e.backward (hiso _ _ hoo)
    rwa [e.leftInv, e.leftInv] at h'
  · obtain ⟨o, ho⟩ := hcov δ hδ
    refine ⟨e.backward o, ?_⟩
    show δ.IsoRel (rep (e.forward (e.backward o)))
    rw [e.rightInv]
    exact ho
  · obtain ⟨u, hu⟩ := hvar (e.forward o)
    exact ⟨u, (hv o).trans hu⟩

/-- **The row table of a table of the composite function is a composite by execution, with no
hypothesis on unifiers** (support; ledger G1.comp, given S0.* and S1.wire; the review of #528,
item 3, for the existence: "explicit principal solutions for ground paths may remove the global
hypothesis"): for table arrows `F : X → Y` and `G : Y → Z`, `X` and `Y` the carriers of generated
types, and a table arrow `H : X → Z` that is a table of the composite function, `rowTable H` is a
composite of `rowTable F` then `rowTable G` (`CompositeExecution`), at any atom of the cut. Some
selected composite exists with no `HMGU` (`tableCompositeExistsUnconditional_holds`); it presents
`H` (`tableClosure_holds`), as `rowTable H` does (`presentsTable_rowTable`), so the two correspond
star by star up to variants (`tablePresentation_holds`); it is a composite, the carriers being
those of generated types (`tableConservative_holds`); and so is its re-indexing
(`generatedEmbeddingCalExecution_of_variants`). The statement names the execution: none is chosen
in it. -/
theorem generatedEmbeddingCalRowTable_compositeExecution {A B : CaseSort genSignature.Base}
    {X Y Z : TableCarrier} {F G H : List (Term signature × Term signature)}
    (hX : X.IsValuesOf A) (hY : Y.IsValuesOf B) (hF : IsTableArrow X Y F)
    (hG : IsTableArrow Y Z G) (hH : IsTableArrow X Z H) (hc : IsCompositeTable F G H) (b : Nat) :
    CompositeExecution b (rowTable F) (rowTable G) (rowTable H) := by
  obtain ⟨E₀, hE₀⟩ := tableCompositeExistsUnconditional_holds b X Y Z F G hF hG
  have hp₀ : PresentsTable E₀ H :=
    (((tableClosure_holds b X Y Z F G hF hG).2 E₀ hE₀).1 H).mpr ⟨hH, hc⟩
  obtain ⟨e, he⟩ := tablePresentation_holds.2.2.2 (rowTable H) E₀ H (presentsTable_rowTable H) hp₀
  obtain ⟨ρ₀, ρ₁, hρ, hex⟩ :=
    (tableConservative_holds.2.2 A B X Y Z F G hX hY hF hG b E₀).mp hE₀
  exact ⟨ρ₀, ρ₁, hρ, generatedEmbeddingCalExecution_of_variants e he hex⟩

/-! ## The data -/

/-- **The source, `2 + 1`** (calibration; ledger G3.PM): a sum of a sum; its closed values are
`inl (inl ⋆)`, `inl (inr ⋆)` and `inr ⋆`. -/
def generatedEmbeddingCalSource : CaseSort genSignature.Base := .sum (.sum .one .one) .one

/-- **The middle sort, `2 = 1 + 1`** (calibration; ledger G3.PM): its closed values are
`a = inl ⋆` and `b = inr ⋆`. -/
def generatedEmbeddingCalMiddle : CaseSort genSignature.Base := .sum .one .one

/-- **The target, `2 × 2`** (calibration; ledger G3.PM): a product; its closed values are the four
pairs of `a` and `b`. -/
def generatedEmbeddingCalTarget : CaseSort genSignature.Base :=
  .prod (.sum .one .one) (.sum .one .one)

/-- **The table of the first arrow, `2 + 1 → 2`** (calibration; ledger G3.PM; the review of #542,
6171532939, item 8 (iii): "nonidentity finite arrows with repeated output values"): the rows
`(inl a, a)`, `(inl b, a)` and `(inr ⋆, b)`, the side of the sum. Two rows have the output `a`. -/
def generatedEmbeddingCalFirstTable : List (Term signature × Term signature) :=
  [(inlTerm (inlTerm unitTerm), inlTerm unitTerm), (inlTerm (inrTerm unitTerm), inlTerm unitTerm),
    (inrTerm unitTerm, inrTerm unitTerm)]

/-- **The table of the second arrow, `2 → 2 × 2`** (calibration; ledger G3.PM): the rows
`(a, (a, b))` and `(b, (b, a))`. -/
def generatedEmbeddingCalSecondTable : List (Term signature × Term signature) :=
  [(inlTerm unitTerm, pairTerm (inlTerm unitTerm) (inrTerm unitTerm)),
    (inrTerm unitTerm, pairTerm (inrTerm unitTerm) (inlTerm unitTerm))]

/-- **The table of the composite, `2 + 1 → 2 × 2`** (calibration; ledger G3.PM): the rows
`(inl a, (a, b))`, `(inl b, (a, b))` and `(inr ⋆, (b, a))`, in the order of the first table's
rows. Two rows have the output `(a, b)`. -/
def generatedEmbeddingCalCompositeTable : List (Term signature × Term signature) :=
  [(inlTerm (inlTerm unitTerm), pairTerm (inlTerm unitTerm) (inrTerm unitTerm)),
    (inlTerm (inrTerm unitTerm), pairTerm (inlTerm unitTerm) (inrTerm unitTerm)),
    (inrTerm unitTerm, pairTerm (inrTerm unitTerm) (inlTerm unitTerm))]

/-- **The first arrow, as a constellation** (calibration; ledger G3.PM): the row table of its
table, the three stars `[+i(inl a), −o(a)]`, `[+i(inl b), −o(a)]` and `[+i(inr ⋆), −o(b)]`. -/
def generatedEmbeddingCalFirst : RawConstellation signature :=
  rowTable generatedEmbeddingCalFirstTable

/-- **The second arrow, as a constellation** (calibration; ledger G3.PM): the row table of its
table, the two stars `[+i(a), −o((a, b))]` and `[+i(b), −o((b, a))]`. -/
def generatedEmbeddingCalSecond : RawConstellation signature :=
  rowTable generatedEmbeddingCalSecondTable

/-- **The composite, as a constellation** (calibration; ledger G3.PM): the row table of its table,
the three stars `[+i(inl a), −o((a, b))]`, `[+i(inl b), −o((a, b))]` and
`[+i(inr ⋆), −o((b, a))]`. The execution that `generatedEmbeddingCal_compositeExecution`
exhibits. -/
def generatedEmbeddingCalComposite : RawConstellation signature :=
  rowTable generatedEmbeddingCalCompositeTable

/-! ## The tables -/

/-- **The first table is a table arrow from the carrier of `2 + 1` to the carrier of `2`**
(support; ledger S0.sequent): its inputs are the closed values of `2 + 1`, in `genValues`' order,
and its outputs are closed values of `2`. No choice. -/
theorem generatedEmbeddingCalFirstTable_isTableArrow :
    IsTableArrow (valuesCarrier generatedEmbeddingCalSource)
      (valuesCarrier generatedEmbeddingCalMiddle) generatedEmbeddingCalFirstTable := by
  refine ⟨List.Perm.refl _, fun r hr => mem_genValues_iff.mpr ?_⟩
  simp only [generatedEmbeddingCalFirstTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inl .unit
  · exact .inl .unit
  · exact .inr .unit

/-- **The second table is a table arrow from the carrier of `2` to the carrier of `2 × 2`**
(support; ledger S0.sequent). No choice. -/
theorem generatedEmbeddingCalSecondTable_isTableArrow :
    IsTableArrow (valuesCarrier generatedEmbeddingCalMiddle)
      (valuesCarrier generatedEmbeddingCalTarget) generatedEmbeddingCalSecondTable := by
  refine ⟨List.Perm.refl _, fun r hr => mem_genValues_iff.mpr ?_⟩
  simp only [generatedEmbeddingCalSecondTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .pair (.inl .unit) (.inr .unit)
  · exact .pair (.inr .unit) (.inl .unit)

/-- **The composite's table is a table arrow from the carrier of `2 + 1` to the carrier of
`2 × 2`** (support; ledger S0.sequent). No choice. -/
theorem generatedEmbeddingCalCompositeTable_isTableArrow :
    IsTableArrow (valuesCarrier generatedEmbeddingCalSource)
      (valuesCarrier generatedEmbeddingCalTarget) generatedEmbeddingCalCompositeTable := by
  refine ⟨List.Perm.refl _, fun r hr => mem_genValues_iff.mpr ?_⟩
  simp only [generatedEmbeddingCalCompositeTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .pair (.inl .unit) (.inr .unit)
  · exact .pair (.inl .unit) (.inr .unit)
  · exact .pair (.inr .unit) (.inl .unit)

/-- **The composite's table is a table of the composite function of the two tables** (support;
ledger S0.sequent): `(x, z)` is a row of it exactly when `(x, y)` is a row of the first and
`(y, z)` a row of the second, for some `y`. The two rows of the first table with the output `a`
go through the one row of the second with the input `a`; `a` and `b` are distinct
(`inlTerm_ne_inrTerm`). No choice. -/
theorem generatedEmbeddingCalCompositeTable_isComposite :
    IsCompositeTable generatedEmbeddingCalFirstTable generatedEmbeddingCalSecondTable
      generatedEmbeddingCalCompositeTable := by
  intro x z
  simp only [generatedEmbeddingCalFirstTable, generatedEmbeddingCalSecondTable,
    generatedEmbeddingCalCompositeTable, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨inlTerm unitTerm, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨inlTerm unitTerm, .inr (.inl ⟨rfl, rfl⟩), .inl ⟨rfl, rfl⟩⟩
    · exact ⟨inrTerm unitTerm, .inr (.inr ⟨rfl, rfl⟩), .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hyz with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact absurd h inlTerm_ne_inrTerm
    · rcases hyz with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact absurd h inlTerm_ne_inrTerm
    · rcases hyz with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd h.symm inlTerm_ne_inrTerm
      · exact .inr (.inr ⟨rfl, rfl⟩)

/-! ## Three sorts, three case-defined arrows, their relations -/

/-- **Three different sorts, and three different lifts** (calibration; ledger G3.PM, given S0.* and
S3.N; the review of #542, 6171532939, item 8 (iii): "mixed-sort … nonidentity"): `2 + 1`, `2` and
`2 × 2` are pairwise distinct generated types, and their lifts are pairwise distinct sorts of N's
signature, the lift being injective (`arrowQuotientLiftGenSort_injective`). So neither arrow of
the fixture, nor its composite, is an arrow from a sort to itself: none is an identity. Equalities
of sorts. No choice. -/
theorem generatedEmbeddingCal_sorts :
    (generatedEmbeddingCalSource ≠ generatedEmbeddingCalMiddle ∧
      generatedEmbeddingCalMiddle ≠ generatedEmbeddingCalTarget ∧
      generatedEmbeddingCalSource ≠ generatedEmbeddingCalTarget) ∧
    liftGenSort natSignature generatedEmbeddingCalSource ≠
      liftGenSort natSignature generatedEmbeddingCalMiddle ∧
    liftGenSort natSignature generatedEmbeddingCalMiddle ≠
      liftGenSort natSignature generatedEmbeddingCalTarget ∧
    liftGenSort natSignature generatedEmbeddingCalSource ≠
      liftGenSort natSignature generatedEmbeddingCalTarget := by
  have h₁ : generatedEmbeddingCalSource ≠ generatedEmbeddingCalMiddle := by
    intro h
    cases h
  have h₂ : generatedEmbeddingCalMiddle ≠ generatedEmbeddingCalTarget := by
    intro h
    cases h
  have h₃ : generatedEmbeddingCalSource ≠ generatedEmbeddingCalTarget := by
    intro h
    cases h
  exact ⟨⟨h₁, h₂, h₃⟩, fun h => h₁ (arrowQuotientLiftGenSort_injective h),
    fun h => h₂ (arrowQuotientLiftGenSort_injective h),
    fun h => h₃ (arrowQuotientLiftGenSort_injective h)⟩

/-- **The three constellations are case-defined arrows between the generated types, and the same
constellations are case-defined arrows between their lifts at N** (calibration; ledger G3.PM,
given S0.* and S3.N; IK report l. 445, "the same hom-sets"): the row table of a table arrow
between the carriers of two generated types is a case-defined arrow (#536's
`caseArrow_rowTable`), and a case-defined arrow between two generated types is one between their
lifts (`arrowQuotientLiftArrows_at`). The same constellation satisfies the two predicates: no
constellation is changed by the embedding. With choice, through IC6. -/
theorem generatedEmbeddingCal_caseArrow :
    (CaseArrow (arrowTyping generatedEmbeddingCalSource generatedEmbeddingCalMiddle) 0 1
        generatedEmbeddingCalFirst ∧
      CaseArrow (natArrowTyping (liftGenSort natSignature generatedEmbeddingCalSource)
        (liftGenSort natSignature generatedEmbeddingCalMiddle)) 0 1 generatedEmbeddingCalFirst) ∧
    (CaseArrow (arrowTyping generatedEmbeddingCalMiddle generatedEmbeddingCalTarget) 0 1
        generatedEmbeddingCalSecond ∧
      CaseArrow (natArrowTyping (liftGenSort natSignature generatedEmbeddingCalMiddle)
        (liftGenSort natSignature generatedEmbeddingCalTarget)) 0 1 generatedEmbeddingCalSecond) ∧
    CaseArrow (arrowTyping generatedEmbeddingCalSource generatedEmbeddingCalTarget) 0 1
        generatedEmbeddingCalComposite ∧
      CaseArrow (natArrowTyping (liftGenSort natSignature generatedEmbeddingCalSource)
        (liftGenSort natSignature generatedEmbeddingCalTarget)) 0 1
        generatedEmbeddingCalComposite := by
  have hf := (caseArrow_rowTable (valuesCarrier_isValuesOf _) (valuesCarrier_isValuesOf _)
    generatedEmbeddingCalFirstTable_isTableArrow).1
  have hg := (caseArrow_rowTable (valuesCarrier_isValuesOf _) (valuesCarrier_isValuesOf _)
    generatedEmbeddingCalSecondTable_isTableArrow).1
  have hE := (caseArrow_rowTable (valuesCarrier_isValuesOf _) (valuesCarrier_isValuesOf _)
    generatedEmbeddingCalCompositeTable_isTableArrow).1
  exact ⟨⟨hf, (arrowQuotientLiftArrows_at natSignature _ _ _).mpr hf⟩,
    ⟨hg, (arrowQuotientLiftArrows_at natSignature _ _ _).mpr hg⟩,
    hE, (arrowQuotientLiftArrows_at natSignature _ _ _).mpr hE⟩

/-- **The first arrow's relation, written out on the values, on both sides** (calibration; ledger
G3.PM, given S0.* and S3.N): between the generated types and between their lifts at N, the
constellation relates `inl a` to `a`, `inl b` to `a` and `inr ⋆` to `b`, and nothing else
(`caseArrow_rowTable`, `arrowQuotientRel_liftGen_iff`). Two equalities of relations between closed
terms; the relation is the same on both sides. With choice, through IC6. -/
theorem generatedEmbeddingCalFirst_rel (x y : Term signature) :
    (ArrowRel genSignature
        (arrowLocation (arrowTyping generatedEmbeddingCalSource generatedEmbeddingCalMiddle) 0 1)
        (rootSite 0) (rootSite 1) generatedEmbeddingCalFirst x y ↔
      (x = inlTerm (inlTerm unitTerm) ∧ y = inlTerm unitTerm) ∨
        (x = inlTerm (inrTerm unitTerm) ∧ y = inlTerm unitTerm) ∨
        (x = inrTerm unitTerm ∧ y = inrTerm unitTerm)) ∧
    (natArrowRel (liftGenSort natSignature generatedEmbeddingCalSource)
        (liftGenSort natSignature generatedEmbeddingCalMiddle) generatedEmbeddingCalFirst x y ↔
      (x = inlTerm (inlTerm unitTerm) ∧ y = inlTerm unitTerm) ∨
        (x = inlTerm (inrTerm unitTerm) ∧ y = inlTerm unitTerm) ∨
        (x = inrTerm unitTerm ∧ y = inrTerm unitTerm)) := by
  have h := (caseArrow_rowTable (valuesCarrier_isValuesOf _) (valuesCarrier_isValuesOf _)
    generatedEmbeddingCalFirstTable_isTableArrow).2 x y
  simp only [generatedEmbeddingCalFirstTable, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  exact ⟨h, (arrowQuotientRel_liftGen_iff _ _ _ x y).trans h⟩

/-- **The second arrow's relation, written out on the values, on both sides** (calibration; ledger
G3.PM, given S0.* and S3.N): it relates `a` to `(a, b)` and `b` to `(b, a)`, and nothing else.
Two equalities of relations between closed terms. With choice, through IC6. -/
theorem generatedEmbeddingCalSecond_rel (y z : Term signature) :
    (ArrowRel genSignature
        (arrowLocation (arrowTyping generatedEmbeddingCalMiddle generatedEmbeddingCalTarget) 0 1)
        (rootSite 0) (rootSite 1) generatedEmbeddingCalSecond y z ↔
      (y = inlTerm unitTerm ∧ z = pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∨
        (y = inrTerm unitTerm ∧ z = pairTerm (inrTerm unitTerm) (inlTerm unitTerm))) ∧
    (natArrowRel (liftGenSort natSignature generatedEmbeddingCalMiddle)
        (liftGenSort natSignature generatedEmbeddingCalTarget) generatedEmbeddingCalSecond y z ↔
      (y = inlTerm unitTerm ∧ z = pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∨
        (y = inrTerm unitTerm ∧ z = pairTerm (inrTerm unitTerm) (inlTerm unitTerm))) := by
  have h := (caseArrow_rowTable (valuesCarrier_isValuesOf _) (valuesCarrier_isValuesOf _)
    generatedEmbeddingCalSecondTable_isTableArrow).2 y z
  simp only [generatedEmbeddingCalSecondTable, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  exact ⟨h, (arrowQuotientRel_liftGen_iff _ _ _ y z).trans h⟩

/-- **The composite's relation, written out on the values, on both sides** (calibration; ledger
G3.PM, given S0.* and S3.N): the exhibited execution relates `inl a` to `(a, b)`, `inl b` to
`(a, b)` and `inr ⋆` to `(b, a)`, and nothing else. Two equalities of relations between closed
terms. With choice, through IC6. -/
theorem generatedEmbeddingCalComposite_rel (x z : Term signature) :
    (ArrowRel genSignature
        (arrowLocation (arrowTyping generatedEmbeddingCalSource generatedEmbeddingCalTarget) 0 1)
        (rootSite 0) (rootSite 1) generatedEmbeddingCalComposite x z ↔
      (x = inlTerm (inlTerm unitTerm) ∧ z = pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∨
        (x = inlTerm (inrTerm unitTerm) ∧ z = pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∨
        (x = inrTerm unitTerm ∧ z = pairTerm (inrTerm unitTerm) (inlTerm unitTerm))) ∧
    (natArrowRel (liftGenSort natSignature generatedEmbeddingCalSource)
        (liftGenSort natSignature generatedEmbeddingCalTarget) generatedEmbeddingCalComposite x z ↔
      (x = inlTerm (inlTerm unitTerm) ∧ z = pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∨
        (x = inlTerm (inrTerm unitTerm) ∧ z = pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∨
        (x = inrTerm unitTerm ∧ z = pairTerm (inrTerm unitTerm) (inlTerm unitTerm))) := by
  have h := (caseArrow_rowTable (valuesCarrier_isValuesOf _) (valuesCarrier_isValuesOf _)
    generatedEmbeddingCalCompositeTable_isTableArrow).2 x z
  simp only [generatedEmbeddingCalCompositeTable, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  exact ⟨h, (arrowQuotientRel_liftGen_iff _ _ _ x z).trans h⟩

/-- **Repeated output values** (calibration; ledger G3.PM, given S0.* and S3.N; the review of
#542, 6171532939, item 8 (iii): "with repeated output values"): `inl a` and `inl b` are two
distinct closed values of `2 + 1` (`inlTerm_inj`, `inlTerm_ne_inrTerm`); the first arrow relates
both to `a`, and the composite relates both to `(a, b)`. So neither is injective on the closed
values. On the relations between the generated types. With choice, through IC6. -/
theorem generatedEmbeddingCal_repeats :
    inlTerm (inlTerm unitTerm) ≠ inlTerm (inrTerm unitTerm) ∧
    (ArrowRel genSignature
        (arrowLocation (arrowTyping generatedEmbeddingCalSource generatedEmbeddingCalMiddle) 0 1)
        (rootSite 0) (rootSite 1) generatedEmbeddingCalFirst (inlTerm (inlTerm unitTerm))
        (inlTerm unitTerm) ∧
      ArrowRel genSignature
        (arrowLocation (arrowTyping generatedEmbeddingCalSource generatedEmbeddingCalMiddle) 0 1)
        (rootSite 0) (rootSite 1) generatedEmbeddingCalFirst (inlTerm (inrTerm unitTerm))
        (inlTerm unitTerm)) ∧
    ArrowRel genSignature
        (arrowLocation (arrowTyping generatedEmbeddingCalSource generatedEmbeddingCalTarget) 0 1)
        (rootSite 0) (rootSite 1) generatedEmbeddingCalComposite (inlTerm (inlTerm unitTerm))
        (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∧
      ArrowRel genSignature
        (arrowLocation (arrowTyping generatedEmbeddingCalSource generatedEmbeddingCalTarget) 0 1)
        (rootSite 0) (rootSite 1) generatedEmbeddingCalComposite (inlTerm (inrTerm unitTerm))
        (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) :=
  ⟨fun h => inlTerm_ne_inrTerm (inlTerm_inj h),
    ⟨(generatedEmbeddingCalFirst_rel _ _).1.mpr (.inl ⟨rfl, rfl⟩),
      (generatedEmbeddingCalFirst_rel _ _).1.mpr (.inr (.inl ⟨rfl, rfl⟩))⟩,
    (generatedEmbeddingCalComposite_rel _ _).1.mpr (.inl ⟨rfl, rfl⟩),
    (generatedEmbeddingCalComposite_rel _ _).1.mpr (.inr (.inl ⟨rfl, rfl⟩))⟩

/-! ## The composite, by an actual execution -/

/-- **The composite is an actual execution of the cut of the two arrows, exhibited** (calibration;
ledger G3.PM, given S0.*, S1.wire and S3.N; the review of #542, 6171532939, item 8 (iii)):
`generatedEmbeddingCalComposite` is a composite of `generatedEmbeddingCalFirst` then
`generatedEmbeddingCalSecond` by execution (`CompositeExecution`), cut at the atom `1`, as the two
categories compose. The row table of a table of the composite function of two table arrows is a
composite (`generatedEmbeddingCalRowTable_compositeExecution`,
`generatedEmbeddingCalCompositeTable_isComposite`). **No `HMGU`**, and no execution is chosen: the
statement names the three constellations. `CompositeExecution` mentions no signature, so this one
proposition is about the cut between the generated types and about the cut between their lifts at
N. -/
theorem generatedEmbeddingCal_compositeExecution :
    CompositeExecution 1 generatedEmbeddingCalFirst generatedEmbeddingCalSecond
      generatedEmbeddingCalComposite :=
  generatedEmbeddingCalRowTable_compositeExecution (valuesCarrier_isValuesOf _)
    (valuesCarrier_isValuesOf _) generatedEmbeddingCalFirstTable_isTableArrow
    generatedEmbeddingCalSecondTable_isTableArrow generatedEmbeddingCalCompositeTable_isTableArrow
    generatedEmbeddingCalCompositeTable_isComposite 1

/-- **The composite's relation is the relational composite of the two arrows' relations, on both
sides** (calibration; ledger G3.PM, given S0.* and S3.N): read off the three relations written
out (`generatedEmbeddingCalFirst_rel`, `generatedEmbeddingCalSecond_rel`,
`generatedEmbeddingCalComposite_rel`), with no appeal to Lemma A, which gives the same for every
execution of the cut. Two equalities of relations between closed terms, between the generated
types and between their lifts at N. With choice, through IC6. -/
theorem generatedEmbeddingCalComposite_rel_comp (x z : Term signature) :
    (ArrowRel genSignature
        (arrowLocation (arrowTyping generatedEmbeddingCalSource generatedEmbeddingCalTarget) 0 1)
        (rootSite 0) (rootSite 1) generatedEmbeddingCalComposite x z ↔
      ∃ y, ArrowRel genSignature
          (arrowLocation (arrowTyping generatedEmbeddingCalSource generatedEmbeddingCalMiddle) 0 1)
          (rootSite 0) (rootSite 1) generatedEmbeddingCalFirst x y ∧
        ArrowRel genSignature
          (arrowLocation (arrowTyping generatedEmbeddingCalMiddle generatedEmbeddingCalTarget) 0 1)
          (rootSite 0) (rootSite 1) generatedEmbeddingCalSecond y z) ∧
    (natArrowRel (liftGenSort natSignature generatedEmbeddingCalSource)
        (liftGenSort natSignature generatedEmbeddingCalTarget) generatedEmbeddingCalComposite x z ↔
      ∃ y, natArrowRel (liftGenSort natSignature generatedEmbeddingCalSource)
          (liftGenSort natSignature generatedEmbeddingCalMiddle) generatedEmbeddingCalFirst x y ∧
        natArrowRel (liftGenSort natSignature generatedEmbeddingCalMiddle)
          (liftGenSort natSignature generatedEmbeddingCalTarget) generatedEmbeddingCalSecond y
          z) := by
  have key : ((x = inlTerm (inlTerm unitTerm) ∧
          z = pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∨
        (x = inlTerm (inrTerm unitTerm) ∧ z = pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∨
        (x = inrTerm unitTerm ∧ z = pairTerm (inrTerm unitTerm) (inlTerm unitTerm))) ↔
      ∃ y, ((x = inlTerm (inlTerm unitTerm) ∧ y = inlTerm unitTerm) ∨
          (x = inlTerm (inrTerm unitTerm) ∧ y = inlTerm unitTerm) ∨
          (x = inrTerm unitTerm ∧ y = inrTerm unitTerm)) ∧
        ((y = inlTerm unitTerm ∧ z = pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∨
          (y = inrTerm unitTerm ∧ z = pairTerm (inrTerm unitTerm) (inlTerm unitTerm))) := by
    have h := generatedEmbeddingCalCompositeTable_isComposite x z
    simp only [generatedEmbeddingCalFirstTable, generatedEmbeddingCalSecondTable,
      generatedEmbeddingCalCompositeTable, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h
    exact h
  refine ⟨(generatedEmbeddingCalComposite_rel x z).1.trans (key.trans ?_),
    (generatedEmbeddingCalComposite_rel x z).2.trans (key.trans ?_)⟩
  · exact ⟨fun ⟨y, h₁, h₂⟩ => ⟨y, (generatedEmbeddingCalFirst_rel x y).1.mpr h₁,
        (generatedEmbeddingCalSecond_rel y z).1.mpr h₂⟩,
      fun ⟨y, h₁, h₂⟩ => ⟨y, (generatedEmbeddingCalFirst_rel x y).1.mp h₁,
        (generatedEmbeddingCalSecond_rel y z).1.mp h₂⟩⟩
  · exact ⟨fun ⟨y, h₁, h₂⟩ => ⟨y, (generatedEmbeddingCalFirst_rel x y).2.mpr h₁,
        (generatedEmbeddingCalSecond_rel y z).2.mpr h₂⟩,
      fun ⟨y, h₁, h₂⟩ => ⟨y, (generatedEmbeddingCalFirst_rel x y).2.mp h₁,
        (generatedEmbeddingCalSecond_rel y z).2.mp h₂⟩⟩

/-! ## The classes, and composition through the embedding -/

/-- **The first arrow, as a representative between the generated types** (calibration; ledger
G3.PM). -/
def generatedEmbeddingCalFirstRep :
    CaseArrowRep generatedEmbeddingCalSource generatedEmbeddingCalMiddle :=
  ⟨generatedEmbeddingCalFirst, generatedEmbeddingCal_caseArrow.1.1⟩

/-- **The first arrow, as a representative between the lifted sorts at N** (calibration; ledger
G3.PM): the same constellation. -/
def generatedEmbeddingCalFirstNatRep :
    NatArrowRep (liftGenSort natSignature generatedEmbeddingCalSource)
      (liftGenSort natSignature generatedEmbeddingCalMiddle) :=
  ⟨generatedEmbeddingCalFirst, generatedEmbeddingCal_caseArrow.1.2⟩

/-- **The second arrow, as a representative between the generated types** (calibration; ledger
G3.PM). -/
def generatedEmbeddingCalSecondRep :
    CaseArrowRep generatedEmbeddingCalMiddle generatedEmbeddingCalTarget :=
  ⟨generatedEmbeddingCalSecond, generatedEmbeddingCal_caseArrow.2.1.1⟩

/-- **The second arrow, as a representative between the lifted sorts at N** (calibration; ledger
G3.PM): the same constellation. -/
def generatedEmbeddingCalSecondNatRep :
    NatArrowRep (liftGenSort natSignature generatedEmbeddingCalMiddle)
      (liftGenSort natSignature generatedEmbeddingCalTarget) :=
  ⟨generatedEmbeddingCalSecond, generatedEmbeddingCal_caseArrow.2.1.2⟩

/-- **The exhibited execution, as a representative between the generated types** (calibration;
ledger G3.PM). -/
def generatedEmbeddingCalCompositeRep :
    CaseArrowRep generatedEmbeddingCalSource generatedEmbeddingCalTarget :=
  ⟨generatedEmbeddingCalComposite, generatedEmbeddingCal_caseArrow.2.2.1⟩

/-- **The exhibited execution, as a representative between the lifted sorts at N** (calibration;
ledger G3.PM): the same constellation. -/
def generatedEmbeddingCalCompositeNatRep :
    NatArrowRep (liftGenSort natSignature generatedEmbeddingCalSource)
      (liftGenSort natSignature generatedEmbeddingCalTarget) :=
  ⟨generatedEmbeddingCalComposite, generatedEmbeddingCal_caseArrow.2.2.2⟩

/-- **The embedding sends each of the three classes to the class of the same constellation at N**
(calibration; ledger G3.PM, given S0.* and S3.N; IK report l. 445, "the same hom-sets"): at every
proof of the two statements that the map `arrowQuotientLift` reads, the class of the first arrow,
of the second and of the exhibited execution, between the generated types, go to the classes of
the same constellations between the lifted sorts (the second clause of
`arrowQuotientGeneratedEmbedding_holds`). Three equalities of `≃_c`-classes at N. No `HMGU`. -/
theorem generatedEmbeddingCal_lift (ha : arrowQuotientLiftArrowsAt natSignature)
    (he : arrowQuotientLiftEquivCAt natSignature) :
    arrowQuotientLift ha he (CaseHom.ofRep generatedEmbeddingCalFirstRep) =
        NatHom.ofRep generatedEmbeddingCalFirstNatRep ∧
      arrowQuotientLift ha he (CaseHom.ofRep generatedEmbeddingCalSecondRep) =
        NatHom.ofRep generatedEmbeddingCalSecondNatRep ∧
      arrowQuotientLift ha he (CaseHom.ofRep generatedEmbeddingCalCompositeRep) =
        NatHom.ofRep generatedEmbeddingCalCompositeNatRep :=
  ⟨(arrowQuotientGeneratedEmbedding_holds ha he).2.1 _ _ _ _ rfl,
    (arrowQuotientGeneratedEmbedding_holds ha he).2.1 _ _ _ _ rfl,
    (arrowQuotientGeneratedEmbedding_holds ha he).2.1 _ _ _ _ rfl⟩

/-- **Composition through the embedding, on the fixture, under `HMGU`** (calibration; ledger
G3.PM, given S0.*, S1.wire, L.hMGU and S3.N; IK report l. 445, "the same … composition"; the review
of #542, 6171532939, items 5 and 8 (iii)), with principal unifiers, which form the composites of
classes:
1. *between the generated types*: the composite of the classes of the two arrows is the class of
   the exhibited execution (`CaseHom.comp_ofRep`, at `generatedEmbeddingCal_compositeExecution`);
2. *between the lifted sorts at N*: the composite of the classes of the same two constellations is
   the class of the same execution (`NatHom.comp_ofRep`, at the same execution);
3. *through the embedding*: at every proof of the two statements that the map reads, the composite
   at N of the images of the two classes is the image of their composite, both being the class of
   the exhibited execution at N (`generatedEmbeddingCal_lift`);
4. *for the bundled transfer*: the same equation in `natCaseArrowCategory hMGU`, for the map on
   arrows of `arrowQuotientGeneratedTransfer hMGU` and the composition of `caseArrowCategory hMGU`,
   both sides being the class of the exhibited execution at N.

Equalities of `≃_c`-classes. Clauses 3 and 4 are not obtained from the embedding's composition law
(`arrowQuotientLift_comp`, the transfer's `map_comp`): each side is computed, from the one
execution. `HMGU` enters through the formation of the composites of classes, and through nothing
else: the execution is supplied, with no `HMGU`. -/
theorem generatedEmbeddingCal_comp (hMGU : HMGU) :
    CaseHom.comp hMGU (CaseHom.ofRep generatedEmbeddingCalFirstRep)
        (CaseHom.ofRep generatedEmbeddingCalSecondRep) =
      CaseHom.ofRep generatedEmbeddingCalCompositeRep ∧
    NatHom.comp hMGU (NatHom.ofRep generatedEmbeddingCalFirstNatRep)
        (NatHom.ofRep generatedEmbeddingCalSecondNatRep) =
      NatHom.ofRep generatedEmbeddingCalCompositeNatRep ∧
    (∀ (ha : arrowQuotientLiftArrowsAt natSignature)
        (he : arrowQuotientLiftEquivCAt natSignature),
      NatHom.comp hMGU (arrowQuotientLift ha he (CaseHom.ofRep generatedEmbeddingCalFirstRep))
          (arrowQuotientLift ha he (CaseHom.ofRep generatedEmbeddingCalSecondRep)) =
        arrowQuotientLift ha he
          (CaseHom.comp hMGU (CaseHom.ofRep generatedEmbeddingCalFirstRep)
            (CaseHom.ofRep generatedEmbeddingCalSecondRep)) ∧
      arrowQuotientLift ha he
          (CaseHom.comp hMGU (CaseHom.ofRep generatedEmbeddingCalFirstRep)
            (CaseHom.ofRep generatedEmbeddingCalSecondRep)) =
        NatHom.ofRep generatedEmbeddingCalCompositeNatRep) ∧
    (natCaseArrowCategory hMGU).comp
        ((arrowQuotientGeneratedTransfer hMGU).F generatedEmbeddingCalMiddle
          generatedEmbeddingCalTarget (CaseHom.ofRep generatedEmbeddingCalSecondRep))
        ((arrowQuotientGeneratedTransfer hMGU).F generatedEmbeddingCalSource
          generatedEmbeddingCalMiddle (CaseHom.ofRep generatedEmbeddingCalFirstRep)) =
      (arrowQuotientGeneratedTransfer hMGU).F generatedEmbeddingCalSource
        generatedEmbeddingCalTarget
        ((caseArrowCategory hMGU).comp (CaseHom.ofRep generatedEmbeddingCalSecondRep)
          (CaseHom.ofRep generatedEmbeddingCalFirstRep)) ∧
    (arrowQuotientGeneratedTransfer hMGU).F generatedEmbeddingCalSource
        generatedEmbeddingCalTarget
        ((caseArrowCategory hMGU).comp (CaseHom.ofRep generatedEmbeddingCalSecondRep)
          (CaseHom.ofRep generatedEmbeddingCalFirstRep)) =
      NatHom.ofRep generatedEmbeddingCalCompositeNatRep := by
  have hgen : CaseHom.comp hMGU (CaseHom.ofRep generatedEmbeddingCalFirstRep)
      (CaseHom.ofRep generatedEmbeddingCalSecondRep) =
        CaseHom.ofRep generatedEmbeddingCalCompositeRep :=
    CaseHom.comp_ofRep hMGU generatedEmbeddingCalFirstRep generatedEmbeddingCalSecondRep
      generatedEmbeddingCal_compositeExecution
  have hnat : NatHom.comp hMGU (NatHom.ofRep generatedEmbeddingCalFirstNatRep)
      (NatHom.ofRep generatedEmbeddingCalSecondNatRep) =
        NatHom.ofRep generatedEmbeddingCalCompositeNatRep :=
    NatHom.comp_ofRep hMGU generatedEmbeddingCalFirstNatRep generatedEmbeddingCalSecondNatRep
      generatedEmbeddingCal_compositeExecution
  have hlift : ∀ (ha : arrowQuotientLiftArrowsAt natSignature)
      (he : arrowQuotientLiftEquivCAt natSignature),
      NatHom.comp hMGU (arrowQuotientLift ha he (CaseHom.ofRep generatedEmbeddingCalFirstRep))
          (arrowQuotientLift ha he (CaseHom.ofRep generatedEmbeddingCalSecondRep)) =
        arrowQuotientLift ha he
          (CaseHom.comp hMGU (CaseHom.ofRep generatedEmbeddingCalFirstRep)
            (CaseHom.ofRep generatedEmbeddingCalSecondRep)) ∧
      arrowQuotientLift ha he
          (CaseHom.comp hMGU (CaseHom.ofRep generatedEmbeddingCalFirstRep)
            (CaseHom.ofRep generatedEmbeddingCalSecondRep)) =
        NatHom.ofRep generatedEmbeddingCalCompositeNatRep := fun ha he => by
    obtain ⟨h₁, h₂, h₃⟩ := generatedEmbeddingCal_lift ha he
    rw [hgen, h₁, h₂, h₃]
    exact ⟨hnat, rfl⟩
  exact ⟨hgen, hnat, hlift,
    (hlift (arrowQuotientLiftArrows_at natSignature) (arrowQuotientLiftEquivC_at natSignature)).1,
    (hlift (arrowQuotientLiftArrows_at natSignature) (arrowQuotientLiftEquivC_at natSignature)).2⟩

end TranscendentalSyntax.MLL.CaseTyped.Naturals
