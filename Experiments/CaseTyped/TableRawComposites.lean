import Experiments.CaseTyped.TableCategoryProofs

/-!
# R_c⁺: the table category's raw continuation: selected composites of presented tables

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the third follow-up of the user's review of #528
(review 6164388961, item 7): the raw continuation of the finite category of total-function tables.
#528 composes row tables: its closure reads a selected composite, a constellation that presents a
table, and its associativity cuts the row table of a table read off the first composite. Here the
factors of a cut are any constellations that present closed tables, a selected composite among
them, with their stars at any indices and each star's two rays in either order. Each result is
stated first, as a `def … : Prop`, and then proved.

**What it defines.**
- *The rays of a presented closed table* (`TableRays`): every star of the constellation is exactly
  the two rays `+i(c)` and `−o(d)` of a closed row `(c, d)`, at two positions that are not fixed.
  A constellation that presents a closed table has them (`tableRays_of_variants`), and so is a
  factor of H3c's fragment (`TableRays.plainArrowShape`), with ground cut payloads.

**What it states and proves.**
- *The reading of a selected execution* (`tableRawReading`; proved, `tableRawReading_holds`, by
  `tableRays_selected_iff`): for constellations `f` and `g` that present closed tables `F` and `G`,
  at the relocations of a composite, `E` is a selected execution of the cut union iff its
  occurrences correspond one to one to the compatible pairs of occurrences of `f` and of `g`, each
  star a variant of the star of the first row's input and the second row's output. Both ways:
  every selected execution reads so, whatever its representatives, principal solutions and
  variants; and every constellation that reads so is a selected execution, its representatives
  the complete paths and their principal solutions `CaseTyped.CutDischarge`'s explicit ones.
- *The transport theorem* (`tableRawTransport`; proved, `tableRawTransport_holds`, by
  `tableRaw_selected_transport`): the selected executions of the cut of `f` and `g` do not depend
  on the presentations. If `f` and `f'` present `F`, and `g` and `g'` present `G`, the cut unions
  of `f`, `g` and of `f'`, `g'`, at any relocations of a composite, have the same selected
  executions, and the same selected composites; in particular those of `rowTable F` and
  `rowTable G`. The reading above mentions the factors only through their occurrences and rows,
  and the two presentations' occurrences correspond row for row.
- *Closure for raw presented inputs* (`tableRawClosure`; proved, `tableRawClosure_holds`): for
  table arrows `F : X → Y` and `G : Y → Z` and constellations that present them, every selected
  composite presents exactly the table arrows `X → Z` of the composite function, and is the empty
  constellation when `X` is empty.
- *Raw iterated associativity, up to presentation* (`tableRawAssoc`; proved,
  `tableRawAssoc_holds`): for three composable table arrows and constellations that present them,
  the second cut of each bracketing being of the first composite itself, a raw constellation, the
  tables read off the two iterated composites are table arrows `W → Z`, equal in the explicit
  equality.
- *Existence, apart* (`tableRawCompositeExists`; proved, `tableRawCompositeExists_holds`): a
  selected composite of two constellations that present composable table arrows exists, and so do
  the four composites of the two bracketings, with no hypothesis on unifiers.

**Source contract.**
- The review of #528 (review 6164388961), item 7: "Prefer one canonical presentation transport
  theorem for closed row tables: if f presents F and g presents G, transport the selected diagram
  representatives, used ports, equations/principal solutions and residual variants through actual
  occurrence/ray bijections. This may avoid copying the entire fixed-position CutDischarge proof;
  if direct generalization is cleaner, use PlainArrowShape and existential signed-ray positions.
  Prove closure for raw presented inputs, then raw iterated associativity up to presentation, with
  existence separated".
- #528's description, "Not in this PR": "The raw continuation: if `f` presents `F` and `g`
  presents `G`, every selected composite of `f` then `g` presents the composite function's tables.
  With it, associativity would hold for the first composite itself. What blocks it: the last layer
  of `CutDischarge` is stated for `rowTable`, with its rays at fixed positions. A selected composite
  has its two rays in either order".
- The H3c record, #58 comment 7327471280, H3c.2, l. 19: "every selected execution has exactly one
  occurrence for each compatible pair, whose output is the two ground external rays, irrespective
  of principal solution and variant".
- `CaseTyped.CutDischarge`'s structural layer, stated for factors of the fragment with their rays
  at any positions (`cutUnion_cutDischarged_iff`, `cutUnion_vertexStars`,
  `cutUnion_isoRel_of_vertexStars`, `cutUnion_path_witness`, `cutUnion_unifiable_of_correct`), and
  its explicit principal solutions (`tableCut_exists_principal`).

**What is not claimed.**
- Anything about factors with variables or pads: `TableRays` asks two closed rays in each star,
  and nothing else. The reading of a selected execution, and so the transport, are for closed
  tables only; cuts of row tables with variables are not treated, and `HMGU` is neither used nor
  discussed for them.
- A transport of diagrams: no map between the diagrams of two cut unions is built, and no
  statement is made about ordinary executions (`IsExecution`) of presented factors, which with an
  empty factor are not the selected ones.
- That a selected composite is a row table, or that the presentations of a table are equal: they
  have the same selected composites.
- Raw associativity as an equation of constellations, or up to `≃_c`: it is up to presentation,
  the explicit equality of the tables read off the two sides.
- No internal empty type, no initial object among a sequent's members, no type formation, no
  conservative extension of the signature, and no comparison with the restricted arrows of the
  constraint compiler. No change to Gate 0, to a target of `CaseTyped.Targets`, to `EquivC`, `PSh`,
  `IsSelectedExecution` or `SelectedCompositeExecution`, or to the statement of an existing
  theorem: every declaration here is new.

**Choices made here.**
- *The direct generalisation, not a transport of diagrams.* The review allows either. A transport
  would carry diagrams, their isomorphism classes, saturation, principal solutions and output stars
  across a change of presentation of the cut union, a new layer of diagram maps that the base does
  not have for executions. `CaseTyped.CutDischarge`'s structural layer is already stated for
  factors of the fragment with rays at any positions, so only its last layer, the three lemmas
  about `rowTable` with rays at the positions `0` and `1`, is generalised here to existential
  positions (`tableRays_union_first`, `tableRays_union_second`, `tableRays_discharged_iff`,
  `tableRays_outputStar`). The transport theorem is then a corollary of the reading, which is an
  iff and mentions the factors only through their occurrences and rows.
- *The reading is an iff.* Its converse, that every constellation with those stars is a selected
  execution, is what makes the transport go both ways; it uses the explicit principal solutions of
  the first follow-up, and no `HMGU`.
- *The key of the reading is a pair of occurrences* of the two factors, with the rows read through
  the presentations' bijections; `selectedExecutionConserves` keys by the positions of the rows,
  which are the row tables' occurrences.
- *Existence is stated apart*, for one cut and for the four cuts of the two bracketings.

**Choice.** `Classical.choice` is used by 16 of this module's 22 public declarations: those that
mention a cut union or a selected composite, through `SiteRelocation.relocate` and `freezeRay`,
the five statements among them; `tableRays_selected_iff` also chooses the pair of occurrences of
each representative, and the complete path of each pair. No `HMGU` is assumed: the principal
solutions are the explicit ones, of which the execution's constructor chooses one for each diagram.
Choice-free, the other six: `TableRays`, `tableRays_of_variants`, `TableRays.rayRef_cases`,
`TableRays.plainArrowShape`, `TableRays.ground_out` and `TableRays.ground_in`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing; the grammar and the reading
`PresentsTable` are `CaseTyped.TableCategory`'s, and the selection is #512's
`IsSelectedExecution` (supplied, S0.exec). Support (S0.exec): `TableRays` and its lemmas, the rays
of the cut union of two presented tables, its discharged classes and its output stars. Generated
here, each a statement proved here, with the H3c record: `tableRawReading`, `tableRawTransport`,
`tableRawClosure`, `tableRawAssoc` and `tableRawCompositeExists`, with their `_holds` proofs,
`tableRays_selected_iff` and `tableRaw_selected_transport` (G1.comp, given S0.*, S1.wire, with no
L.hMGU: none takes it).

**Imports.** `CaseTyped.TableCategoryProofs`, for the table category (`PresentsTable`,
`presentsTable_rowTable`, `variant_groundStar_of_rays`, `tableClosure_holds`, `tableAssoc_holds`,
`tableCompositeExistsUnconditional_holds`, `exists_compositeTable`, `IsTableArrow.closedRows`);
through it `CaseTyped.CutDischarge` (`PlainArrowShape`, the cut union's structural lemmas,
`cutUnion_path_witness`, `cutUnion_isoRel_of_vertexStars`, `cutUnion_slots_apart`,
`tableCut_exists_principal`, `IsSelectedExecution`, `SelectedCompositeExecution`, `ClosedRows`,
`rowTable`), `CaseTyped.Composition` (`compositeUnion`, `compositeUnion_rayRef_first`,
`compositeUnion_rayRef_second`, `compositeUnion_isSome`, `not_cutSites_composite`),
`CaseTyped.CopyLawExecutions` (`relocate_rayRef_siteRay`), `CaseTyped.CopyLaw`
(`freezeRay_siteRay`), `CaseTyped.ErasureInvariance` (`eq_siteRay_of_rename`),
`CaseTyped.Execution` (the output stars), `CaseTyped.Realisation` (`groundStar`), and the
library's `IndexBijection`, `RawStar.Variant`, `RawConstellation.rayRef_mapRays`,
`RawConstellation.isSome_of_rayRef` and the localised model's `rayRef_of_some`, `siteRay_inj`,
`relocate_siteRay` and `subst_siteRay`. It imports no calibration module;
`CaseTyped.TableCategoryCalibration` imports it, for its raw regression, and no foundation module
does.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The statements -/

/-- **The statement: the reading of a selected execution of a cut of presented closed tables**
(the review of #528, review 6164388961, item 7: "transport the selected diagram representatives,
used ports, equations/principal solutions and residual variants through actual occurrence/ray
bijections"; stated before its proof, `tableRawReading_holds`; ledger G1.comp, given S0.*, S1.wire,
with the supplied selection `IsSelectedExecution` (S0.exec)): for constellations `f` and `g` that
present closed tables `F` and `G`, with the bijections `e₁` and `e₂` of their presentations, at the
relocations of a composite, `E` is a selected execution of the cut union of `f` and `g` iff there
is a key from the occurrences of `E` to the pairs of occurrences of `f` and of `g` that is
injective, onto the pairs whose rows are compatible, the first's output the second's input, and
such that the star of each occurrence of `E` is a variant of the star `[+i(c), −o(d')]` of the
first row's input and the second row's output. For every `E`, both ways, and with no `HMGU`. -/
def tableRawReading : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature))
      (f g : RawConstellation signature),
    CompositeRelocations ρ₀ ρ₁ → ClosedRows F → ClosedRows G → PresentsTable f F →
      PresentsTable g G →
    ∃ (e₁ : IndexBijection f.Occurrence (Fin F.length))
        (e₂ : IndexBijection g.Occurrence (Fin G.length)),
      (∀ o, (f.starAt o).Variant
        (groundStar (F.get (e₁.forward o)).1 (F.get (e₁.forward o)).2)) ∧
      (∀ o, (g.starAt o).Variant
        (groundStar (G.get (e₂.forward o)).1 (G.get (e₂.forward o)).2)) ∧
      ∀ E, IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
          (compositeUnion b ρ₀ ρ₁ f g) E ↔
        ∃ key : E.Occurrence → f.Occurrence × g.Occurrence,
          (∀ o o', key o = key o' → o = o') ∧
          (∀ o₁ o₂, (F.get (e₁.forward o₁)).2 = (G.get (e₂.forward o₂)).1 ↔
            ∃ o, key o = (o₁, o₂)) ∧
          ∀ o, (E.starAt o).Variant (groundStar (F.get (e₁.forward (key o).1)).1
            (G.get (e₂.forward (key o).2)).2)

/-- **The statement: the transport theorem for presented closed tables** (the review of #528,
review 6164388961, item 7: "Prefer one canonical presentation transport theorem for closed row
tables: if f presents F and g presents G"; stated before its proof, `tableRawTransport_holds`;
ledger G1.comp, given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec)):
if `f` and `f'` present the closed table `F`, and `g` and `g'` present the closed table `G`, then
- at any relocations of a composite, on each side, the cut unions of `f`, `g` and of `f'`, `g'`
  have the same selected executions;
- `f`, `g` and `f'`, `g'` have the same selected composites;
- in particular the selected composites of `f` then `g` are those of `rowTable F` then
  `rowTable G`.

So a selected composite depends on its factors only through the tables that they present: not on
the indices of their stars, nor on the order of each star's two rays, nor on the order of the
rows. The equality is of the two predicates on `E`: the same constellations, not constellations up
to a presentation. -/
def tableRawTransport : Prop :=
  ∀ (b : Nat) (F G : List (Term signature × Term signature))
      (f g f' g' : RawConstellation signature),
    ClosedRows F → ClosedRows G → PresentsTable f F → PresentsTable g G → PresentsTable f' F →
      PresentsTable g' G →
    (∀ (ρ₀ ρ₁ ρ₀' ρ₁' : SiteRelocation) (E : RawConstellation signature),
      CompositeRelocations ρ₀ ρ₁ → CompositeRelocations ρ₀' ρ₁' →
      (IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
          (compositeUnion b ρ₀ ρ₁ f g) E ↔
        IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
          (compositeUnion b ρ₀' ρ₁' f' g') E)) ∧
    (∀ E, SelectedCompositeExecution b f g E ↔ SelectedCompositeExecution b f' g' E) ∧
    ∀ E, SelectedCompositeExecution b f g E ↔
      SelectedCompositeExecution b (rowTable F) (rowTable G) E

/-- **The statement: closure for raw presented inputs** (the review of #528, review 6164388961,
item 7: "Prove closure for raw presented inputs"; stated before its proof, `tableRawClosure_holds`;
ledger G1.comp, given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec)):
for table arrows `F : X → Y` and `G : Y → Z` and constellations `f` and `g` that present them, at
any atom of the cut, every selected composite `E` of `f` then `g` presents exactly the table arrows
`X → Z` of the composite function, and is the empty constellation when `X` is empty. It is
`tableClosure` with the two row tables replaced by any presentations of the two tables, a selected
composite among them. That one exists is `tableRawCompositeExists`. -/
def tableRawClosure : Prop :=
  ∀ (b : Nat) (X Y Z : TableCarrier) (F G : List (Term signature × Term signature))
      (f g : RawConstellation signature),
    IsTableArrow X Y F → IsTableArrow Y Z G → PresentsTable f F → PresentsTable g G →
    ∀ E, SelectedCompositeExecution b f g E →
      (∀ H, PresentsTable E H ↔ IsTableArrow X Z H ∧ IsCompositeTable F G H) ∧
      (X.elems = [] → E = emptyConstellation signature)

/-- **The statement: raw iterated associativity, up to presentation** (the review of #528,
review 6164388961, item 7: "then raw iterated associativity up to presentation, with existence
separated"; stated before its proof, `tableRawAssoc_holds`; ledger G1.comp, given S0.*, S1.wire,
with the supplied selection `IsSelectedExecution` (S0.exec)): for table arrows `F : W → X`,
`G : X → Y` and `H : Y → Z` and constellations `f`, `g` and `h` that present them, cut at the atoms
`b` and `c` as in `tableAssoc`,
- on one side, any selected composite `E₁` of `f` then `g`, any selected composite `E₂` of `E₁`
  itself then `h`, and any table `L` that `E₂` presents;
- on the other, any selected composite `E₃` of `g` then `h`, any selected composite `E₄` of `f`
  then `E₃` itself, and any table `L'` that `E₄` presents;

then `L` and `L'` are table arrows `W → Z`, equal in the explicit equality. The second cut of each
side is of the first composite, a raw constellation, where `tableAssoc` cuts the row table of a
table read off it. The equality proved is the explicit equality of the tables that the two
iterated composites present, for every execution; it is not an equation of constellations. That
the four composites exist is `tableRawCompositeExists`. -/
def tableRawAssoc : Prop :=
  ∀ (b c : Nat) (W X Y Z : TableCarrier) (F G H : List (Term signature × Term signature))
      (f g h : RawConstellation signature),
    IsTableArrow W X F → IsTableArrow X Y G → IsTableArrow Y Z H → PresentsTable f F →
      PresentsTable g G → PresentsTable h H →
    ∀ (E₁ E₂ E₃ E₄ : RawConstellation signature) (L L' : List (Term signature × Term signature)),
      SelectedCompositeExecution b f g E₁ → SelectedCompositeExecution c E₁ h E₂ →
      PresentsTable E₂ L →
      SelectedCompositeExecution c g h E₃ → SelectedCompositeExecution b f E₃ E₄ →
      PresentsTable E₄ L' →
      IsTableArrow W Z L ∧ IsTableArrow W Z L' ∧ TableEq L L'

/-- **The statement: existence, apart, for raw presented inputs** (the review of #528, review
6164388961, item 7: "with existence separated"; stated before its proof,
`tableRawCompositeExists_holds`; ledger G1.comp, given S0.*, S1.wire, with the supplied selection
`IsSelectedExecution` (S0.exec)): with no hypothesis on unifiers,
- a selected composite of two constellations that present composable table arrows exists;
- for three composable table arrows and constellations that present them, the four composites of
  the two bracketings exist, each second cut being of the first composite itself. -/
def tableRawCompositeExists : Prop :=
  (∀ (b : Nat) (X Y Z : TableCarrier) (F G : List (Term signature × Term signature))
      (f g : RawConstellation signature),
    IsTableArrow X Y F → IsTableArrow Y Z G → PresentsTable f F → PresentsTable g G →
    ∃ E, SelectedCompositeExecution b f g E) ∧
  ∀ (b c : Nat) (W X Y Z : TableCarrier) (F G H : List (Term signature × Term signature))
      (f g h : RawConstellation signature),
    IsTableArrow W X F → IsTableArrow X Y G → IsTableArrow Y Z H → PresentsTable f F →
      PresentsTable g G → PresentsTable h H →
    ∃ E₁ E₂ E₃ E₄, SelectedCompositeExecution b f g E₁ ∧ SelectedCompositeExecution c E₁ h E₂ ∧
      SelectedCompositeExecution c g h E₃ ∧ SelectedCompositeExecution b f E₃ E₄

/-! ## The rays of a constellation that presents a closed table

A star that is a variant of a closed row's star `[+i(c), −o(d)]` is exactly the two rays `+i(c)`
and `−o(d)`, at two positions. So a constellation that presents a closed table is a factor of H3c's
fragment with ground cut payloads, and `CaseTyped.CutDischarge`'s structural layer applies to it;
its last layer, stated there for `rowTable` with the rays at the positions `0` and `1`, is proved
here with the positions existential. -/

section Rays

variable {f g : RawConstellation signature}

/-- **The stars of `f` are the two rays of closed rows** (support; ledger S0.exec; the review of
#528, item 7: "use PlainArrowShape and existential signed-ray positions"): `row` gives a closed
row `(c, d)` at each occurrence of `f`, and the star there has exactly two rays, `+i(c)` and
`−o(d)`, at two positions that are not fixed: a ray of the star is one of the two, at its
position, and both are rays of it. No pad and no variable. What a constellation that presents a
closed table satisfies (`tableRays_of_variants`), a row table among them, with the positions `0`
and `1`. -/
def TableRays (f : RawConstellation signature)
    (row : f.Occurrence → Term signature × Term signature) : Prop :=
  ∀ o : f.Occurrence,
    ((PlainTerm (row o).1 ∧ Term.Ground (row o).1) ∧ PlainTerm (row o).2 ∧ Term.Ground (row o).2) ∧
    ∃ p q : Nat, ∀ (p' : Nat) (x : Term signature), f.rayRef o.val p' = some x ↔
      (p' = p ∧ x = LocalisedStellar.siteRay true (rootSite 0) (row o).1) ∨
        (p' = q ∧ x = LocalisedStellar.siteRay false (rootSite 1) (row o).2)

/-- **A constellation that presents a closed table has the rays of its rows** (support; ledger
S0.exec): if the occurrences of `f` correspond to the rows of `F`, each star a variant of its row's
star `[+i(c), −o(d)]`, then each star is exactly the two rays `+i(c)` and `−o(d)`. A variant
reindexes the rays and renames variables, of which a closed row has none
(`eq_siteRay_of_rename`), so the star has two rays, the row's, at the positions that the
reindexing gives. No choice. -/
theorem tableRays_of_variants {F : List (Term signature × Term signature)} (hF : ClosedRows F)
    (e : IndexBijection f.Occurrence (Fin F.length))
    (hvar : ∀ o, (f.starAt o).Variant
      (groundStar (F.get (e.forward o)).1 (F.get (e.forward o)).2)) :
    TableRays f fun o => F.get (e.forward o) := by
  refine fun o => ⟨hF _ (List.getElem_mem (e.forward o).isLt), ?_⟩
  obtain ⟨π, ν, hν⟩ := hvar o
  have hg := hF _ (List.getElem_mem (e.forward o).isLt)
  -- a ray of the star renamed onto a ground ray is that ray
  have back : ∀ (i : Fin (f.starAt o).1) {c : Bool} {ℓ : StableSite} {t : Term signature},
      Term.Ground t → Term.rename ν.forward ((f.starAt o).2 i) = LocalisedStellar.siteRay c ℓ t →
        (f.starAt o).2 i = LocalisedStellar.siteRay c ℓ t := fun i _ _ _ ht h => by
    rw [eq_siteRay_of_rename h, Term.rename_eq_subst, Term.subst_of_ground ht]
  have h₀ : (f.starAt o).2 (π.backward ⟨0, Nat.zero_lt_two⟩) =
      LocalisedStellar.siteRay true (rootSite 0) (F.get (e.forward o)).1 :=
    back _ hg.1.2 (by rw [hν, π.rightInv]; rfl)
  have h₁ : (f.starAt o).2 (π.backward ⟨1, Nat.one_lt_two⟩) =
      LocalisedStellar.siteRay false (rootSite 1) (F.get (e.forward o)).2 :=
    back _ hg.2.2 (by rw [hν, π.rightInv]; rfl)
  have hcov : ∀ i : Fin (f.starAt o).1, i = π.backward ⟨0, Nat.zero_lt_two⟩ ∨
      i = π.backward ⟨1, Nat.one_lt_two⟩ := fun i => by
    have h2 : (π.forward i).val < 2 := (π.forward i).isLt
    by_cases h : (π.forward i).val = 0
    · left
      rw [← π.leftInv i]
      exact congrArg π.backward (Fin.ext h)
    · right
      rw [← π.leftInv i]
      exact congrArg π.backward (Fin.ext (show (π.forward i).val = 1 by omega))
  refine ⟨(π.backward ⟨0, Nat.zero_lt_two⟩).val, (π.backward ⟨1, Nat.one_lt_two⟩).val,
    fun p' x => ?_⟩
  have hs : f o.val = some (f.starAt o) := (Option.some_get o.property).symm
  rw [LocalisedStellar.rayRef_of_some hs]
  constructor
  · intro h
    by_cases hp : p' < (f.starAt o).1
    · rw [dite_eq_left hp] at h
      have hx := Option.some.inj h
      rcases hcov ⟨p', hp⟩ with e' | e'
      · exact .inl ⟨congrArg Fin.val e', by rw [← hx, e', h₀]⟩
      · exact .inr ⟨congrArg Fin.val e', by rw [← hx, e', h₁]⟩
    · rw [dite_eq_right hp] at h
      cases h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [dite_eq_left (π.backward ⟨0, Nat.zero_lt_two⟩).isLt, ← h₀]
    · rw [dite_eq_left (π.backward ⟨1, Nat.one_lt_two⟩).isLt, ← h₁]

variable {rf : f.Occurrence → Term signature × Term signature}
  {rg : g.Occurrence → Term signature × Term signature}

/-- **A ray of a presented closed table is its row's input or output** (support; ledger
S0.exec). No choice. -/
theorem TableRays.rayRef_cases (hf : TableRays f rf) {k p : Nat} {x : Term signature}
    (h : f.rayRef k p = some x) : ∃ o : f.Occurrence, o.val = k ∧
      (x = LocalisedStellar.siteRay true (rootSite 0) (rf o).1 ∨
        x = LocalisedStellar.siteRay false (rootSite 1) (rf o).2) := by
  obtain ⟨-, p₀, q₀, hpq⟩ := hf ⟨k, RawConstellation.isSome_of_rayRef h⟩
  rcases (hpq p x).mp h with ⟨-, e⟩ | ⟨-, e⟩
  · exact ⟨_, rfl, .inl e⟩
  · exact ⟨_, rfl, .inr e⟩

/-- **A presented closed table is a factor of H3c's fragment** (support; ledger S0.sequent): one
`+` ray at the input and one `−` ray at the output in each star, with plain payloads, and no other
ray. `ClosedRows.plainArrowShape` for a constellation that need not be a row table. No choice. -/
theorem TableRays.plainArrowShape (hf : TableRays f rf) : PlainArrowShape f where
  shape :=
    { sign := fun hx => by
        obtain ⟨o, -, he | he⟩ := hf.rayRef_cases hx
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inl ⟨rfl, rfl⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inr ⟨rfl, rfl⟩
      input := fun k hk => by
        obtain ⟨-, p, q, hpq⟩ := hf ⟨k, hk⟩
        exact ⟨p, _, (hpq p _).mpr (.inl ⟨rfl, rfl⟩)⟩
      output := fun k hk => by
        obtain ⟨-, p, q, hpq⟩ := hf ⟨k, hk⟩
        exact ⟨q, _, (hpq q _).mpr (.inr ⟨rfl, rfl⟩)⟩
      uniq := fun hx hx' => by
        obtain ⟨-, p₀, q₀, hpq⟩ := hf ⟨_, RawConstellation.isSome_of_rayRef hx⟩
        rcases (hpq _ _).mp hx with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
          rcases (hpq _ _).mp hx' with ⟨rfl, he'⟩ | ⟨rfl, he'⟩
        · rfl
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · rfl }
  plain hx := by
    obtain ⟨o, -, he | he⟩ := hf.rayRef_cases hx
    · exact .inr ⟨true, _, _, he, (hf o).1.1.1⟩
    · exact .inr ⟨false, _, _, he, (hf o).1.2.1⟩

/-- **The outputs of a presented closed table are ground** (support; ledger S0.exec): what
`tableCut_exists_principal` asks of a first factor. No choice. -/
theorem TableRays.ground_out (hf : TableRays f rf) (k p : Nat) (t : Term signature)
    (h : f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t)) : Term.Ground t := by
  obtain ⟨o, -, he | he⟩ := hf.rayRef_cases h
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  · rw [(LocalisedStellar.siteRay_inj he).2.2]
    exact (hf o).1.2.2

/-- **The inputs of a presented closed table are ground** (support; ledger S0.exec): what
`tableCut_exists_principal` asks of a second factor. No choice. -/
theorem TableRays.ground_in (hf : TableRays f rf) (k p : Nat) (t : Term signature)
    (h : f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) t)) : Term.Ground t := by
  obtain ⟨o, -, he | he⟩ := hf.rayRef_cases h
  · rw [(LocalisedStellar.siteRay_inj he).2.2]
    exact (hf o).1.1.2
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

end Rays

section Union

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation} {f g : RawConstellation signature}
  {rf : f.Occurrence → Term signature × Term signature}
  {rg : g.Occurrence → Term signature × Term signature}

/-- **The rays of a first factor's star in the cut union** (support; ledger S0.exec):
`cutTable_first_rays` with the positions existential, and as an iff. The star `4k` of the cut union
has exactly two rays, the row's input `+(0)(c)` and the cut ray `−(2)(d)`, its output moved to the
cut site. -/
theorem tableRays_union_first (hρ : CompositeRelocations ρ₀ ρ₁) (hf : TableRays f rf)
    (o : f.Occurrence) :
    ∃ p q : Nat, ∀ (p' : Nat) (x : Term signature),
      (compositeUnion b ρ₀ ρ₁ f g).rayRef (4 * o.val) p' = some x ↔
        (p' = p ∧ x = LocalisedStellar.siteRay true (rootSite 0) (rf o).1) ∨
          (p' = q ∧ x = LocalisedStellar.siteRay false (rootSite 2) (rf o).2) := by
  obtain ⟨-, p, q, hpq⟩ := hf o
  refine ⟨p, q, fun p' x => ?_⟩
  rw [compositeUnion_rayRef_first]
  constructor
  · intro h
    change (f.mapRays ρ₀.ray).rayRef o.val p' = some x at h
    rw [RawConstellation.rayRef_mapRays] at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases (hpq p' y).mp hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, by rw [LocalisedStellar.relocate_siteRay, hρ.1]⟩
    · exact .inr ⟨rfl, by rw [LocalisedStellar.relocate_siteRay, hρ.2.1]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [← hρ.1]
      exact relocate_rayRef_siteRay ρ₀ ((hpq _ _).mpr (.inl ⟨rfl, rfl⟩))
    · rw [← hρ.2.1]
      exact relocate_rayRef_siteRay ρ₀ ((hpq _ _).mpr (.inr ⟨rfl, rfl⟩))

/-- **The rays of a second factor's star in the cut union** (support; ledger S0.exec):
`cutTable_second_rays` with the positions existential, and as an iff. The star `2j + 1` of the cut
union has exactly two rays, the cut ray `+(3)(c)`, the row's input moved to the cut site, and its
output `−(1)(d)`. -/
theorem tableRays_union_second (hρ : CompositeRelocations ρ₀ ρ₁) (hg : TableRays g rg)
    (o : g.Occurrence) :
    ∃ p q : Nat, ∀ (p' : Nat) (x : Term signature),
      (compositeUnion b ρ₀ ρ₁ f g).rayRef (2 * o.val + 1) p' = some x ↔
        (p' = p ∧ x = LocalisedStellar.siteRay true (rootSite 3) (rg o).1) ∨
          (p' = q ∧ x = LocalisedStellar.siteRay false (rootSite 1) (rg o).2) := by
  obtain ⟨-, p, q, hpq⟩ := hg o
  refine ⟨p, q, fun p' x => ?_⟩
  rw [compositeUnion_rayRef_second]
  constructor
  · intro h
    change (g.mapRays ρ₁.ray).rayRef o.val p' = some x at h
    rw [RawConstellation.rayRef_mapRays] at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases (hpq p' y).mp hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, by rw [LocalisedStellar.relocate_siteRay, hρ.2.2.1]⟩
    · exact .inr ⟨rfl, by rw [LocalisedStellar.relocate_siteRay, hρ.2.2.2]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [← hρ.2.2.1]
      exact relocate_rayRef_siteRay ρ₁ ((hpq _ _).mpr (.inl ⟨rfl, rfl⟩))
    · rw [← hρ.2.2.2]
      exact relocate_rayRef_siteRay ρ₁ ((hpq _ _).mpr (.inr ⟨rfl, rfl⟩))

/-- **The classes that discharge the cut are the compatible pairs of occurrences** (support;
ledger S0.exec; H3c.1: "Thus the selected classes satisfying CutDischarged are Q in all four
cases"): `cutTableDischargedClasses_holds` for presented closed tables. A correct saturated diagram
of the cut union discharges the cut iff it passes through a star of `f`, the wire and a star of `g`
whose rows are compatible, the first's output the second's input: it has an `f` vertex and a `g`
vertex (`cutUnion_cutDischarged_iff`), and their cut payloads, closed, unify only when equal
(`cutUnion_unifiable_of_correct`). -/
theorem tableRays_discharged_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : TableRays f rf)
    (hg : TableRays g rg) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hδ : δ.CorrectSaturated) :
    δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ↔
      ∃ (o₁ : f.Occurrence) (o₂ : g.Occurrence), (rf o₁).2 = (rg o₂).1 ∧
        δ.VertexStars [4 * o₁.val, 2, 2 * o₂.val + 1] := by
  have hF := hf.plainArrowShape
  have hG := hg.plainArrowShape
  rw [cutUnion_cutDischarged_iff hρ hF hG hδ.2]
  constructor
  · rintro ⟨⟨v₀, hv₀⟩, ⟨v₂, hv₂⟩⟩
    have hk : Occurs f (δ.map.vertex v₀ / 4) := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v₀) with ⟨-, hk⟩ | h | ⟨h1, -⟩
      · exact hk
      · rw [h] at hv₀; cases hv₀
      · omega
    have hj : Occurs g (δ.map.vertex v₂ / 2) := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v₂) with ⟨h4, -⟩ | h | ⟨-, hj⟩
      · omega
      · rw [h] at hv₂; cases hv₂
      · exact hj
    obtain ⟨p₀, q₀, hU₁⟩ := tableRays_union_first (b := b) (g := g) hρ hf ⟨_, hk⟩
    obtain ⟨p₁, q₁, hU₂⟩ := tableRays_union_second (b := b) (f := f) hρ hg ⟨_, hj⟩
    have ht := (hU₁ q₀ _).mpr (.inr ⟨rfl, rfl⟩)
    have hu := (hU₂ p₁ _).mpr (.inl ⟨rfl, rfl⟩)
    rw [show 4 * (δ.map.vertex v₀ / 4) = δ.map.vertex v₀ by omega] at ht
    rw [show 2 * (δ.map.vertex v₂ / 2) + 1 = δ.map.vertex v₂ by omega] at hu
    obtain ⟨α, β, e⟩ := cutUnion_unifiable_of_correct hρ hF hG hδ.2 hδ.1 hv₀ hv₂ ht hu
    rw [Term.subst_of_ground (hf ⟨_, hk⟩).1.2.2, Term.subst_of_ground (hg ⟨_, hj⟩).1.1.2] at e
    refine ⟨⟨_, hk⟩, ⟨_, hj⟩, e, ?_⟩
    have hst := (cutUnion_vertexStars hρ hF hG hδ.2).1 v₀ v₂ hv₀ hv₂
    rwa [show δ.map.vertex v₀ = 4 * (δ.map.vertex v₀ / 4) by omega,
      show δ.map.vertex v₂ = 2 * (δ.map.vertex v₂ / 2) + 1 by omega] at hst
  · rintro ⟨o₁, o₂, -, hst⟩
    obtain ⟨v₀, hv₀⟩ := hst.2 (4 * o₁.val) (by simp)
    obtain ⟨v₂, hv₂⟩ := hst.2 (2 * o₂.val + 1) (by simp)
    exact ⟨⟨v₀, by omega⟩, ⟨v₂, by omega⟩⟩

/-- **The output star of a complete path of two presented closed tables** (support; ledger
S0.exec; H3c.2: "its output is the two ground external rays, irrespective of principal solution and
variant"): `cutTable_mem_freePorts` and `cutTable_outputStar` with the positions existential. For
every principal solution, frozen at any sites apart from the roots `0` and `1`, the output star of
a saturated diagram through a star of `f`, the wire and a star of `g` has two rays, the first row's
input `+(0)(c)` and the second row's output `−(1)(d')`: the free ports are those two, the cut rays
and the wire's ports being used, and a ground ray is unchanged by the substitution and by
freezing. -/
theorem tableRays_outputStar (hρ : CompositeRelocations ρ₀ ρ₁) (hf : TableRays f rf)
    (hg : TableRays g rg) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) (o₁ : f.Occurrence) (o₂ : g.Occurrence)
    (hst : δ.VertexStars [4 * o₁.val, 2, 2 * o₂.val + 1])
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (h0 : ¬ Lcut (rootSite 0)) (h1 : ¬ Lcut (rootSite 1)) :
    (δ.outputStar u Lcut).1 = 2 ∧
      (∃ i, (δ.outputStar u Lcut).2 i =
        LocalisedStellar.siteRay true (rootSite 0) (rf o₁).1) ∧
      ∃ i, (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay false (rootSite 1) (rg o₂).2 := by
  have hF := hf.plainArrowShape
  have hG := hg.plainArrowShape
  obtain ⟨hcl₁, -⟩ := hf o₁
  obtain ⟨hcl₂, -⟩ := hg o₂
  obtain ⟨p₀, q₀, hU₁⟩ := tableRays_union_first (b := b) (g := g) hρ hf o₁
  obtain ⟨p₁, q₁, hU₂⟩ := tableRays_union_second (b := b) (f := f) hρ hg o₂
  obtain ⟨v₀, hv₀⟩ := hst.2 (4 * o₁.val) (by simp)
  obtain ⟨v₂, hv₂⟩ := hst.2 (2 * o₂.val + 1) (by simp)
  have hne : 4 * o₁.val ≠ 2 * o₂.val + 1 := by omega
  -- the ray at a port of the `f` vertex, and of the `g` vertex
  have ray₁ : ∀ q : δ.Port, δ.map.vertex q.1 = 4 * o₁.val →
      (q.2.val = p₀ ∧ (δ.starAt q.1).2 q.2 =
        LocalisedStellar.siteRay true (rootSite 0) (rf o₁).1) ∨
      (q.2.val = q₀ ∧ (δ.starAt q.1).2 q.2 =
        LocalisedStellar.siteRay false (rootSite 2) (rf o₁).2) := fun q hv => by
    have hr := δ.rayRef_starAt q.1 q.2
    rw [hv] at hr
    exact (hU₁ _ _).mp hr
  have ray₂ : ∀ q : δ.Port, δ.map.vertex q.1 = 2 * o₂.val + 1 →
      (q.2.val = p₁ ∧ (δ.starAt q.1).2 q.2 =
        LocalisedStellar.siteRay true (rootSite 3) (rg o₂).1) ∨
      (q.2.val = q₁ ∧ (δ.starAt q.1).2 q.2 =
        LocalisedStellar.siteRay false (rootSite 1) (rg o₂).2) := fun q hv => by
    have hr := δ.rayRef_starAt q.1 q.2
    rw [hv] at hr
    exact (hU₂ _ _).mp hr
  -- the free ports: `f`'s input and `g`'s output
  have hfree : ∀ q : δ.Port, q ∈ δ.freePorts ↔ (δ.map.vertex q.1 = 4 * o₁.val ∧ q.2.val = p₀) ∨
      (δ.map.vertex q.1 = 2 * o₂.val + 1 ∧ q.2.val = q₁) := by
    intro q
    have hv := hst.1 q.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have hr := δ.rayRef_starAt q.1 q.2
    rw [δ.mem_freePorts]
    rcases hv with hv | hv | hv
    · rcases ray₁ q hv with ⟨hp, he⟩ | ⟨hp, he⟩
      · -- `f`'s input: never used
        refine ⟨fun _ => .inl ⟨hv, hp⟩, fun _ hu => ?_⟩
        rcases cutUnion_portUsed_cases hρ hF hG δ hu with ⟨t, ht⟩ | ⟨u', hu'⟩ | ⟨h2, -⟩
        · rw [hr, he] at ht
          exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj ht)).1 (by decide)
        · rw [hr, he] at hu'
          exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hu')).2.1 (by decide)
        · omega
      · -- `f`'s cut ray: used
        rw [he] at hr
        refine ⟨fun hn => absurd (hsat _ (cutUnion_linkable_cutRay hρ hF hG δ (by omega) hr
          (.inl rfl))) hn, fun h => ?_⟩
        rcases h with ⟨-, h0'⟩ | ⟨h1', -⟩
        · -- one position cannot carry both rays of the star
          have h' := (hU₁ p₀ _).mpr (.inl ⟨rfl, rfl⟩)
          rw [← h0', hp, (hU₁ q₀ _).mpr (.inr ⟨rfl, rfl⟩)] at h'
          exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj h')).1 (by decide)
        · omega
    · -- the wire: both ports are used
      rcases cutUnion_ray_cases hρ hF hG hr with ⟨h4, -⟩ | ⟨-, ⟨hp, -⟩ | ⟨hp, -⟩⟩ | ⟨h1', -⟩
      · omega
      · have hu := (cutUnion_wirePort_used_iff hρ hF hG hsat hv).1.mpr ⟨v₀, by omega⟩
        rw [← hp] at hu
        refine ⟨fun hn => absurd hu hn, fun h => ?_⟩
        rcases h with ⟨h', -⟩ | ⟨h', -⟩ <;> omega
      · have hu := (cutUnion_wirePort_used_iff hρ hF hG hsat hv).2.mpr ⟨v₂, by omega⟩
        rw [← hp] at hu
        refine ⟨fun hn => absurd hu hn, fun h => ?_⟩
        rcases h with ⟨h', -⟩ | ⟨h', -⟩ <;> omega
      · omega
    · rcases ray₂ q hv with ⟨hp, he⟩ | ⟨hp, he⟩
      · -- `g`'s cut ray: used
        rw [he] at hr
        refine ⟨fun hn => absurd (hsat _ (cutUnion_linkable_cutRay hρ hF hG δ (by omega) hr
          (.inr rfl))) hn, fun h => ?_⟩
        rcases h with ⟨h', -⟩ | ⟨-, h1'⟩
        · omega
        · have h' := (hU₂ q₁ _).mpr (.inr ⟨rfl, rfl⟩)
          rw [← h1', hp, (hU₂ p₁ _).mpr (.inl ⟨rfl, rfl⟩)] at h'
          exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj h')).1 (by decide)
      · -- `g`'s output: never used
        refine ⟨fun _ => .inr ⟨hv, hp⟩, fun _ hu => ?_⟩
        rcases cutUnion_portUsed_cases hρ hF hG δ hu with ⟨t, ht⟩ | ⟨u', hu'⟩ | ⟨h2, -⟩
        · rw [hr, he] at ht
          exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj ht)).2.1 (by decide)
        · rw [hr, he] at hu'
          exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hu')).1 (by decide)
        · omega
  -- the output ray at each free port
  have ray : ∀ q ∈ δ.freePorts, δ.outputRay u Lcut q =
      if δ.map.vertex q.1 = 4 * o₁.val then LocalisedStellar.siteRay true (rootSite 0) (rf o₁).1
      else LocalisedStellar.siteRay false (rootSite 1) (rg o₂).2 := by
    intro q hq
    rw [LinkDiagram.outputRay_eq]
    rcases (hfree q).mp hq with ⟨hv, hp⟩ | ⟨hv, hp⟩
    · rcases ray₁ q hv with ⟨-, he⟩ | ⟨hp', he⟩
      · rw [he, ite_eq_left hv, LocalisedStellar.subst_siteRay,
          Term.subst_of_ground hcl₁.1.2]
        exact freezeRay_siteRay h0 hcl₁.1.1
      · -- the position `p₀` carries the input ray
        exfalso
        have h' := (hU₁ p₀ _).mpr (.inl ⟨rfl, rfl⟩)
        rw [← hp, hp', (hU₁ q₀ _).mpr (.inr ⟨rfl, rfl⟩)] at h'
        exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj h')).1 (by decide)
    · rcases ray₂ q hv with ⟨hp', he⟩ | ⟨-, he⟩
      · exfalso
        have h' := (hU₂ q₁ _).mpr (.inr ⟨rfl, rfl⟩)
        rw [← hp, hp', (hU₂ p₁ _).mpr (.inl ⟨rfl, rfl⟩)] at h'
        exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj h')).1 (by decide)
      · rw [he, ite_eq_right (show ¬ δ.map.vertex q.1 = 4 * o₁.val by omega),
          LocalisedStellar.subst_siteRay, Term.subst_of_ground hcl₂.2.2]
        exact freezeRay_siteRay h1 hcl₂.2.1
  -- the two free ports
  have hp₀ : p₀ < (δ.starAt v₀).1 := δ.lt_of_rayRef_vertex (p := p₀) (by
    rw [hv₀]; exact (hU₁ p₀ _).mpr (.inl ⟨rfl, rfl⟩))
  have hp₂ : q₁ < (δ.starAt v₂).1 := δ.lt_of_rayRef_vertex (p := q₁) (by
    rw [hv₂]; exact (hU₂ q₁ _).mpr (.inr ⟨rfl, rfl⟩))
  let a₀ : δ.Port := ⟨v₀, ⟨p₀, hp₀⟩⟩
  let a₂ : δ.Port := ⟨v₂, ⟨q₁, hp₂⟩⟩
  have ha₀ : a₀ ∈ δ.freePorts := (hfree a₀).mpr (.inl ⟨hv₀, rfl⟩)
  have ha₂ : a₂ ∈ δ.freePorts := (hfree a₂).mpr (.inr ⟨hv₂, rfl⟩)
  have hfp : ∀ q : δ.Port, q ∈ δ.freePorts ↔ q ∈ [a₀, a₂] := by
    intro q
    rw [hfree q]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨hv, hp⟩ | ⟨hv, hp⟩)
      · exact .inl (δ.port_ext (cutUnion_vertex_eq_of_slot hρ hF hG δ (by rw [hv, hv₀])) hp)
      · exact .inr (δ.port_ext (cutUnion_vertex_eq_of_slot hρ hF hG δ (by rw [hv, hv₂])) hp)
    · rintro (rfl | rfl)
      · exact .inl ⟨hv₀, rfl⟩
      · exact .inr ⟨hv₂, rfl⟩
  have hnd : [a₀, a₂].Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    rw [List.mem_singleton] at h
    have := congrArg (fun q : δ.Port => δ.map.vertex q.1) h
    simp only [a₀, a₂, hv₀, hv₂] at this
    exact hne this
  have hlen : δ.freePorts.length = 2 :=
    ((List.perm_ext_iff_of_nodup δ.nodup_freePorts hnd).mpr hfp).length_eq
  refine ⟨?_, ?_, ?_⟩
  · show (δ.freePorts.map (δ.outputRay u Lcut)).length = 2
    rw [List.length_map, hlen]
  · obtain ⟨i, hi⟩ := δ.exists_freePortAt u Lcut ha₀
    refine ⟨i, ?_⟩
    rw [δ.outputStar_apply, ray _ (by rw [hi]; exact ha₀), hi, ite_eq_left hv₀]
  · obtain ⟨i, hi⟩ := δ.exists_freePortAt u Lcut ha₂
    refine ⟨i, ?_⟩
    rw [δ.outputStar_apply, ray _ (by rw [hi]; exact ha₂), hi,
      ite_eq_right (show ¬ δ.map.vertex a₂.1 = 4 * o₁.val by rw [hv₂]; omega)]

/-- **The selected executions of a cut of two presented closed tables, read off their stars**
(generated; ledger G1.comp, given S0.* and S1.wire, with the supplied selection
`IsSelectedExecution` (S0.exec); H3c.2, l. 19: "every selected execution has exactly one occurrence
for each compatible pair, whose output is the two ground external rays, irrespective of principal
solution and variant"): `E` is a selected execution of the cut union iff there is a key from its
occurrences to the pairs of occurrences of `f` and of `g`, injective, onto the compatible pairs,
with the star of each occurrence a variant of the star `[+i(c), −o(d')]` of the first row's input
and the second row's output.
- *Every selected execution reads so*: each representative is a complete path through a compatible
  pair (`tableRays_discharged_iff`), which keys its occurrence; two occurrences with one key have
  isomorphic representatives (`cutUnion_isoRel_of_vertexStars`); every compatible pair's complete
  path (`cutUnion_path_witness`) is covered; and its output star is the two ground rays
  (`tableRays_outputStar`, `variant_groundStar_of_rays`).
- *Every constellation that reads so is a selected execution*: its representatives are the complete
  paths of its keys, and each has a principal solution, given explicitly, with no `HMGU`
  (`tableCut_exists_principal`), whose output star is a variant of the occurrence's star.

With choice: the key of each representative, and the complete path of each key. -/
theorem tableRays_selected_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : TableRays f rf)
    (hg : TableRays g rg) (E : RawConstellation signature) :
    IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
        (compositeUnion b ρ₀ ρ₁ f g) E ↔
      ∃ key : E.Occurrence → f.Occurrence × g.Occurrence,
        (∀ o o', key o = key o' → o = o') ∧
        (∀ o₁ o₂, (rf o₁).2 = (rg o₂).1 ↔ ∃ o, key o = (o₁, o₂)) ∧
        ∀ o, (E.starAt o).Variant (groundStar (rf (key o).1).1 (rg (key o).2).2) := by
  have hF := hf.plainArrowShape
  have hG := hg.plainArrowShape
  have hD := fun (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD) (hδ : δ.CorrectSaturated) =>
    tableRays_discharged_iff hρ hf hg hδ
  have h0 : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 0) :=
    not_cutSites_composite (by decide) (by decide)
  have h1 : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 1) :=
    not_cutSites_composite (by decide) (by decide)
  -- the stars of one star list name one pair of occurrences
  have pairOf : ∀ {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
      {o₁ o₁' : f.Occurrence} {o₂ o₂' : g.Occurrence},
      δ.VertexStars [4 * o₁.val, 2, 2 * o₂.val + 1] →
        δ.VertexStars [4 * o₁'.val, 2, 2 * o₂'.val + 1] → o₁ = o₁' ∧ o₂ = o₂' := by
    intro δ o₁ o₁' o₂ o₂' hs hs'
    obtain ⟨v₀, hv₀⟩ := hs.2 (4 * o₁.val) (by simp)
    obtain ⟨v₂, hv₂⟩ := hs.2 (2 * o₂.val + 1) (by simp)
    have e₀ := hs'.1 v₀
    have e₂ := hs'.1 v₂
    rw [hv₀] at e₀
    rw [hv₂] at e₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e₀ e₂
    exact ⟨Subtype.ext (by omega), Subtype.ext (by omega)⟩
  -- the complete path through a compatible pair of occurrences
  have wit : ∀ (o₁ : f.Occurrence) (o₂ : g.Occurrence), (rf o₁).2 = (rg o₂).1 →
      ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD,
        δ.CorrectSaturated ∧ δ.VertexStars [4 * o₁.val, 2, 2 * o₂.val + 1] := by
    intro o₁ o₂ hc
    obtain ⟨p₀, q₀, hU₁⟩ := tableRays_union_first (b := b) (g := g) hρ hf o₁
    obtain ⟨p₁, q₁, hU₂⟩ := tableRays_union_second (b := b) (f := f) hρ hg o₂
    refine cutUnion_path_witness hρ hF hG ((hU₁ q₀ _).mpr (.inr ⟨rfl, rfl⟩))
      ((hU₂ p₁ _).mpr (.inl ⟨rfl, rfl⟩)) ?_
    rw [hc]
    exact ⟨fun x => .var x, fun x => .var x, rfl⟩
  -- the star of an occurrence whose representative is a complete path
  have star : ∀ {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (o₁ : f.Occurrence)
      (o₂ : g.Occurrence), δ.Saturated → δ.VertexStars [4 * o₁.val, 2, 2 * o₂.val + 1] →
      ∀ u : ScopedEquation.PrincipalFamilySolution δ.equation,
        (δ.outputStar u (cutSites (.negAtom b) (2, []) (3, []))).Variant
          (groundStar (rf o₁).1 (rg o₂).2) := fun o₁ o₂ hsat hst u => by
    obtain ⟨hsize, hin, hout⟩ := tableRays_outputStar hρ hf hg hsat o₁ o₂ hst u h0 h1
    exact variant_groundStar_of_rays hsize hin hout
  constructor
  · rintro ⟨rep, hcs, hiso, hcov, hvar⟩
    have hkey : ∀ o, ∃ k : f.Occurrence × g.Occurrence, (rf k.1).2 = (rg k.2).1 ∧
        (rep o).VertexStars [4 * k.1.val, 2, 2 * k.2.val + 1] := fun o => by
      obtain ⟨o₁, o₂, hc, hst⟩ := (hD (rep o) (hcs o).1).mp (hcs o).2
      exact ⟨(o₁, o₂), hc, hst⟩
    let key : E.Occurrence → f.Occurrence × g.Occurrence := fun o => Classical.choose (hkey o)
    have hks : ∀ o, (rf (key o).1).2 = (rg (key o).2).1 ∧
        (rep o).VertexStars [4 * (key o).1.val, 2, 2 * (key o).2.val + 1] :=
      fun o => Classical.choose_spec (hkey o)
    refine ⟨key, fun o o' h => hiso o o' ?_, fun o₁ o₂ => ⟨fun hc => ?_, fun ⟨o, ho⟩ => ?_⟩,
      fun o => ?_⟩
    · have hs := (hks o).2
      have hs' := (hks o').2
      rw [show key o = key o' from h] at hs
      exact cutUnion_isoRel_of_vertexStars hρ hF hG (hcs o).1.2 (hcs o').1.2
        (cutUnion_slots_apart _ _) hs hs'
    · obtain ⟨δ, hδ, hst⟩ := wit o₁ o₂ hc
      obtain ⟨o, ho⟩ := hcov δ hδ ((hD δ hδ).mpr ⟨o₁, o₂, hc, hst⟩)
      refine ⟨o, ?_⟩
      obtain ⟨e₁, e₂⟩ := pairOf ((ho.vertexStars_iff _).mp hst) (hks o).2
      exact Prod.ext e₁.symm e₂.symm
    · have hc := (hks o).1
      rw [show key o = (o₁, o₂) from ho] at hc
      exact hc
    · obtain ⟨u, hu⟩ := hvar o
      exact hu.trans (star _ _ (hcs o).1.2 (hks o).2 u)
  · rintro ⟨key, hinj, honto, hvar⟩
    have hc : ∀ o, (rf (key o).1).2 = (rg (key o).2).1 := fun o => (honto _ _).mpr ⟨o, rfl⟩
    let rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD :=
      fun o => Classical.choose (wit (key o).1 (key o).2 (hc o))
    have hrep : ∀ o, (rep o).CorrectSaturated ∧
        (rep o).VertexStars [4 * (key o).1.val, 2, 2 * (key o).2.val + 1] :=
      fun o => Classical.choose_spec (wit (key o).1 (key o).2 (hc o))
    refine ⟨rep, fun o => ⟨(hrep o).1, (hD _ (hrep o).1).mpr ⟨_, _, hc o, (hrep o).2⟩⟩,
      fun o o' h => hinj o o' ?_, fun δ hδ hd => ?_, fun o => ?_⟩
    · obtain ⟨e₁, e₂⟩ := pairOf ((h.vertexStars_iff _).mp (hrep o).2) (hrep o').2
      exact Prod.ext e₁ e₂
    · obtain ⟨o₁, o₂, hc', hst⟩ := (hD δ hδ).mp hd
      obtain ⟨o, ho⟩ := (honto o₁ o₂).mp hc'
      refine ⟨o, cutUnion_isoRel_of_vertexStars hρ hF hG hδ.2 (hrep o).1.2
        (cutUnion_slots_apart o₁.val o₂.val) hst ?_⟩
      have h' := (hrep o).2
      rw [ho] at h'
      exact h'
    · obtain ⟨-, u, -⟩ := tableCut_exists_principal hρ hF hG hf.ground_out hg.ground_in
        (hrep o).1.1
      exact ⟨u, (hvar o).trans (star _ _ (hrep o).1.2 (hrep o).2 u).symm⟩

end Union

/-! ## The transport, and what follows from it

The reading of a selected execution mentions the two factors only through their occurrences and
their rows, so it is carried along a correspondence of occurrences that keeps the rows, and two
presentations of one table correspond so. Closure, existence and associativity for raw presented
inputs then come from the row tables', which #528 and the first follow-up prove. -/

section Transport

variable {b : Nat} {f g f' g' : RawConstellation signature}
  {F G : List (Term signature × Term signature)}

/-- The reading of a selected execution is carried along a correspondence of the occurrences of
the factors that keeps their rows. -/
private theorem tableReading_transport {E : RawConstellation signature}
    {rf : f.Occurrence → Term signature × Term signature}
    {rg : g.Occurrence → Term signature × Term signature}
    {rf' : f'.Occurrence → Term signature × Term signature}
    {rg' : g'.Occurrence → Term signature × Term signature}
    (σ₁ : IndexBijection f.Occurrence f'.Occurrence)
    (σ₂ : IndexBijection g.Occurrence g'.Occurrence) (h₁ : ∀ o, rf' (σ₁.forward o) = rf o)
    (h₂ : ∀ o, rg' (σ₂.forward o) = rg o) :
    (∃ key : E.Occurrence → f.Occurrence × g.Occurrence, (∀ o o', key o = key o' → o = o') ∧
        (∀ o₁ o₂, (rf o₁).2 = (rg o₂).1 ↔ ∃ o, key o = (o₁, o₂)) ∧
        ∀ o, (E.starAt o).Variant (groundStar (rf (key o).1).1 (rg (key o).2).2)) →
      ∃ key : E.Occurrence → f'.Occurrence × g'.Occurrence,
        (∀ o o', key o = key o' → o = o') ∧
        (∀ o₁ o₂, (rf' o₁).2 = (rg' o₂).1 ↔ ∃ o, key o = (o₁, o₂)) ∧
        ∀ o, (E.starAt o).Variant (groundStar (rf' (key o).1).1 (rg' (key o).2).2) := by
  rintro ⟨key, hinj, honto, hvar⟩
  refine ⟨fun o => (σ₁.forward (key o).1, σ₂.forward (key o).2), fun o o' h => hinj o o' ?_,
    fun o₁ o₂ => ?_, fun o => ?_⟩
  · exact Prod.ext (σ₁.forward_injective (congrArg Prod.fst h))
      (σ₂.forward_injective (congrArg Prod.snd h))
  · have h := honto (σ₁.backward o₁) (σ₂.backward o₂)
    rw [← h₁, ← h₂, σ₁.rightInv, σ₂.rightInv] at h
    refine h.trans ⟨fun ⟨o, ho⟩ => ⟨o, ?_⟩, fun ⟨o, ho⟩ => ⟨o, ?_⟩⟩
    · exact Prod.ext (show σ₁.forward (key o).1 = o₁ by rw [ho]; exact σ₁.rightInv o₁)
        (show σ₂.forward (key o).2 = o₂ by rw [ho]; exact σ₂.rightInv o₂)
    · have e₁ : σ₁.forward (key o).1 = o₁ := congrArg Prod.fst ho
      have e₂ : σ₂.forward (key o).2 = o₂ := congrArg Prod.snd ho
      exact Prod.ext (by rw [← e₁, σ₁.leftInv]) (by rw [← e₂, σ₂.leftInv])
  · show (E.starAt o).Variant (groundStar (rf' (σ₁.forward (key o).1)).1
      (rg' (σ₂.forward (key o).2)).2)
    rw [h₁, h₂]
    exact hvar o

/-- **Two presentations of two closed tables have the same selected executions** (generated;
ledger G1.comp, given S0.* and S1.wire, with the supplied selection `IsSelectedExecution`
(S0.exec); the review of #528, item 7): if `f` and `f'` present `F`, and `g` and `g'` present `G`,
then at any relocations of a composite, on each side, `E` is a selected execution of the cut union
of `f` and `g` iff it is one of the cut union of `f'` and `g'`. Each side is read off its stars
(`tableRays_selected_iff`), and the occurrences of two presentations of one table correspond row
for row, through the two presentations' bijections. No diagram is carried from one cut union to
the other. -/
theorem tableRaw_selected_transport {ρ₀ ρ₁ ρ₀' ρ₁' : SiteRelocation}
    (hρ : CompositeRelocations ρ₀ ρ₁) (hρ' : CompositeRelocations ρ₀' ρ₁') (hF : ClosedRows F)
    (hG : ClosedRows G) (hf : PresentsTable f F) (hg : PresentsTable g G)
    (hf' : PresentsTable f' F) (hg' : PresentsTable g' G) (E : RawConstellation signature) :
    IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
        (compositeUnion b ρ₀ ρ₁ f g) E ↔
      IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
        (compositeUnion b ρ₀' ρ₁' f' g') E := by
  obtain ⟨e₁, hv₁⟩ := hf
  obtain ⟨e₂, hv₂⟩ := hg
  obtain ⟨e₁', hv₁'⟩ := hf'
  obtain ⟨e₂', hv₂'⟩ := hg'
  rw [tableRays_selected_iff hρ (tableRays_of_variants hF e₁ hv₁)
      (tableRays_of_variants hG e₂ hv₂),
    tableRays_selected_iff hρ' (tableRays_of_variants hF e₁' hv₁')
      (tableRays_of_variants hG e₂' hv₂')]
  constructor
  · exact tableReading_transport (e₁.trans e₁'.symm) (e₂.trans e₂'.symm)
      (fun o => congrArg F.get (e₁'.rightInv (e₁.forward o)))
      (fun o => congrArg G.get (e₂'.rightInv (e₂.forward o)))
  · exact tableReading_transport (e₁'.trans e₁.symm) (e₂'.trans e₂.symm)
      (fun o => congrArg F.get (e₁.rightInv (e₁'.forward o)))
      (fun o => congrArg G.get (e₂.rightInv (e₂'.forward o)))

end Transport

/-- **`tableRawReading`, proved** (generated; ledger G1.comp, given S0.*, S1.wire, with the
supplied selection `IsSelectedExecution` (S0.exec); the review of #528, item 7):
`tableRays_selected_iff`, at the rows that the presentations' bijections give
(`tableRays_of_variants`). No `HMGU`. -/
theorem tableRawReading_holds : tableRawReading := by
  intro b ρ₀ ρ₁ F G f g hρ hF hG hf hg
  obtain ⟨e₁, hv₁⟩ := hf
  obtain ⟨e₂, hv₂⟩ := hg
  exact ⟨e₁, e₂, hv₁, hv₂, fun E => tableRays_selected_iff hρ (tableRays_of_variants hF e₁ hv₁)
    (tableRays_of_variants hG e₂ hv₂) E⟩

/-- **`tableRawTransport`, proved** (generated; ledger G1.comp, given S0.*, S1.wire, with the
supplied selection `IsSelectedExecution` (S0.exec); the review of #528, item 7):
`tableRaw_selected_transport`, at one pair of relocations for the composite forms, and with the
row tables as the second presentations (`presentsTable_rowTable`). No `HMGU`. -/
theorem tableRawTransport_holds : tableRawTransport := by
  intro b F G f g f' g' hF hG hf hg hf' hg'
  have hsel : ∀ {f₁ g₁ f₂ g₂ : RawConstellation signature}, PresentsTable f₁ F →
      PresentsTable g₁ G → PresentsTable f₂ F → PresentsTable g₂ G → ∀ E,
      SelectedCompositeExecution b f₁ g₁ E → SelectedCompositeExecution b f₂ g₂ E :=
    fun h₁ h₂ h₃ h₄ E ⟨ρ₀, ρ₁, hρ, hE⟩ =>
      ⟨ρ₀, ρ₁, hρ, (tableRaw_selected_transport hρ hρ hF hG h₁ h₂ h₃ h₄ E).mp hE⟩
  exact ⟨fun ρ₀ ρ₁ ρ₀' ρ₁' E hρ hρ' => tableRaw_selected_transport hρ hρ' hF hG hf hg hf' hg' E,
    fun E => ⟨hsel hf hg hf' hg' E, hsel hf' hg' hf hg E⟩,
    fun E => ⟨hsel hf hg (presentsTable_rowTable F) (presentsTable_rowTable G) E,
      hsel (presentsTable_rowTable F) (presentsTable_rowTable G) hf hg E⟩⟩

/-- **`tableRawClosure`, proved** (generated; ledger G1.comp, given S0.*, S1.wire, with the
supplied selection `IsSelectedExecution` (S0.exec); the review of #528, item 7): a selected
composite of `f` then `g` is a selected composite of `rowTable F` then `rowTable G`
(`tableRawTransport_holds`), to which #528's closure applies (`tableClosure_holds`). -/
theorem tableRawClosure_holds : tableRawClosure := by
  intro b X Y Z F G f g hF hG hf hg E hE
  exact (tableClosure_holds b X Y Z F G hF hG).2 E
    (((tableRawTransport_holds b F G f g f g hF.closedRows hG.closedRows hf hg hf hg).2.2 E).mp hE)

/-- **`tableRawAssoc`, proved** (generated; ledger G1.comp, given S0.*, S1.wire, with the
supplied selection `IsSelectedExecution` (S0.exec); the review of #528, item 7): the first
composites present the tables `K₁` and `K₂` of the composite functions (`tableRawClosure_holds`,
`exists_compositeTable`), so each of the four cuts is a cut of constellations that present table
arrows, and its selected composites are those of the row tables (`tableRawTransport_holds`); then
#528's associativity (`tableAssoc_holds`), whose second cuts are of the row tables of `K₁` and of
`K₂`. -/
theorem tableRawAssoc_holds : tableRawAssoc := by
  intro b c W X Y Z F G H f g h hF hG hH hf hg hh E₁ E₂ E₃ E₄ L L' h₁ h₂ hL h₃ h₄ hL'
  obtain ⟨K₁, hK₁, hc₁⟩ := exists_compositeTable hF hG
  obtain ⟨K₂, hK₂, hc₂⟩ := exists_compositeTable hG hH
  have hp₁ : PresentsTable E₁ K₁ :=
    (((tableRawClosure_holds b W X Y F G f g hF hG hf hg) E₁ h₁).1 K₁).mpr ⟨hK₁, hc₁⟩
  have hp₃ : PresentsTable E₃ K₂ :=
    (((tableRawClosure_holds c X Y Z G H g h hG hH hg hh) E₃ h₃).1 K₂).mpr ⟨hK₂, hc₂⟩
  have row : ∀ {a : Nat} {P Q : List (Term signature × Term signature)}
      {p q E : RawConstellation signature}, ClosedRows P → ClosedRows Q → PresentsTable p P →
      PresentsTable q Q → SelectedCompositeExecution a p q E →
        SelectedCompositeExecution a (rowTable P) (rowTable Q) E :=
    fun hP hQ hp hq hE => ((tableRawTransport_holds _ _ _ _ _ _ _ hP hQ hp hq hp hq).2.2 _).mp hE
  exact tableAssoc_holds b c W X Y Z F G H hF hG hH E₁ E₂ E₃ E₄ K₁ K₂ L L'
    (row hF.closedRows hG.closedRows hf hg h₁) hp₁
    (row hK₁.closedRows hH.closedRows hp₁ hh h₂) hL
    (row hG.closedRows hH.closedRows hg hh h₃) hp₃
    (row hF.closedRows hK₂.closedRows hf hp₃ h₄) hL'

/-- **`tableRawCompositeExists`, proved** (generated; ledger G1.comp, given S0.*, S1.wire, with
the supplied selection `IsSelectedExecution` (S0.exec); the review of #528, item 7): a selected
composite of the two row tables exists with no hypothesis on unifiers
(`tableCompositeExistsUnconditional_holds`), and it is a selected composite of any two
presentations (`tableRawTransport_holds`); for the two bracketings, the first composites present
table arrows (`tableRawClosure_holds`), so the second cuts are again of presented table arrows.
No `HMGU`. -/
theorem tableRawCompositeExists_holds : tableRawCompositeExists := by
  have ex : ∀ (b : Nat) (X Y Z : TableCarrier) (F G : List (Term signature × Term signature))
      (f g : RawConstellation signature), IsTableArrow X Y F → IsTableArrow Y Z G →
      PresentsTable f F → PresentsTable g G → ∃ E, SelectedCompositeExecution b f g E :=
    fun b X Y Z F G f g hF hG hf hg => by
      obtain ⟨E, hE⟩ := tableCompositeExistsUnconditional_holds b X Y Z F G hF hG
      exact ⟨E, ((tableRawTransport_holds b F G f g f g hF.closedRows hG.closedRows hf hg hf
        hg).2.2 E).mpr hE⟩
  refine ⟨ex, fun b c W X Y Z F G H f g h hF hG hH hf hg hh => ?_⟩
  obtain ⟨K₁, hK₁, hc₁⟩ := exists_compositeTable hF hG
  obtain ⟨K₂, hK₂, hc₂⟩ := exists_compositeTable hG hH
  obtain ⟨E₁, h₁⟩ := ex b W X Y F G f g hF hG hf hg
  obtain ⟨E₃, h₃⟩ := ex c X Y Z G H g h hG hH hg hh
  have hp₁ : PresentsTable E₁ K₁ :=
    (((tableRawClosure_holds b W X Y F G f g hF hG hf hg) E₁ h₁).1 K₁).mpr ⟨hK₁, hc₁⟩
  have hp₃ : PresentsTable E₃ K₂ :=
    (((tableRawClosure_holds c X Y Z G H g h hG hH hg hh) E₃ h₃).1 K₂).mpr ⟨hK₂, hc₂⟩
  obtain ⟨E₂, h₂⟩ := ex c W Y Z K₁ H E₁ h hK₁ hH hp₁ hh
  obtain ⟨E₄, h₄⟩ := ex b W X Z F K₂ f E₃ hF hK₂ hf hp₃
  exact ⟨E₁, E₂, E₃, E₄, h₁, h₂, h₃, h₄⟩

end TranscendentalSyntax.MLL.CaseTyped
