import Experiments.CaseTyped.Composition

/-!
# R_c⁺: cut discharge, the wired cut with empty factors, and the selected execution (H3c)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is H3c's exit item 2 (#58 record 7327471280, the
H-track's H3c/HD2e, its exit list, item 2: "State and prove CutDischarged Iso invariance,
structural equivalence without SiteChain.nonempty, four-case counts, existence and conservation of
selected execution … Keep selection supplied under a separate experimental role X. No weakening of
RcShaped or existing IsExecution"), which the review of #497 puts next ("Then prioritize
H3c/HD3–HD4 operational context and empty-fibre counterexamples"). It also holds the first three
follow-ups of the review of #504 (issuecomment-7339542342): nonempty conservativity, empty-factor
absorption beyond closed tables, and the restriction with its representative-index correspondence,
with ordinary table executions in all four presence cases; and two follow-ups of the review of #512
(review 6149883564): the restriction as a bijection onto the discharged occurrences, unique for one
family of representatives, and per-star arrows as factors; and one follow-up of the review of #528
(review 6164388961, items 3 and 7): explicit principal solutions for the cuts of closed tables, with
which their executions exist with no `HMGU`. Each result is stated first, as a
`def … : Prop`, and then proved; no statement is added to `CaseTyped.Targets`. The regressions and
the blank bystander are in `CaseTyped.CutDischargeCalibration`.

**What it defines.**
- *Cut discharge* (`LinkDiagram.CutDischarged`; supplied): no free port of a diagram carries a site
  ray at a cut site, read on the ports' own rays, before `outputRay` or freezing.
- *The fragment* (`PlainArrowShape`): a factor with the per-star arrow shape at the arrows'
  placement, every payload and pad plain; no star is asked, so either factor may be empty.
- *The stars of a diagram* (`LinkDiagram.VertexStars`), which name its class.
- *Closed tables* (`rowTable`, `ClosedRows`): one pad-free star `[+i(c), −o(d)]` per row of
  closed values; and *the compatible pairs* `Q` (`TableCompatible`).
- *The selected execution* (`IsSelectedExecution`; supplied, experimental): `IsExecution` with the
  representatives' correctness and the coverage restricted to the correct saturated diagrams that
  discharge the cut; distinctness, the equations, principal solutions, `outputStar` and freezing
  are `IsExecution`'s. Its composite form (`SelectedCompositeExecution`), as `CompositeExecution`.

**What it proves.**
- *Invariance* (`cutDischargedIsoInvariant_holds`, of the statement `cutDischargedIsoInvariant`):
  over any constellation, link relation and cut sites, isomorphic diagrams both discharge the cut
  or neither does; an isomorphism keeps star labels and used ports (`LinkDiagram.Iso.portUsed_iff`).
  No grounding, no typing and no most general unifier; no choice.
- *The structural theorem* (`cutUnionVertices_holds`, `cutUnionDischarge_holds`), for factors in
  the fragment, either possibly empty, at the relocations of a composite (#496's `compositeUnion`:
  `f`'s stars at `4k`, the wire `[+(2)(X), −(3)(X)]` at `2`, `g`'s at `2j + 1`), proved directly on
  the diagrams, with no `SiteChain`, whose `nonempty` field an empty factor fails. Every link joins
  a factor's cut ray to the wire (`cutUnion_link_cases`): pads have no partner, and the external
  sites `(0, [])` and `(1, [])` carry one sign each. So in every diagram the wire and its
  neighbours exhaust the graph (`cutUnion_joined`) and each slot holds at most one vertex
  (`cutUnion_vertex_eq_of_slot`); every saturated one has its wire (`cutUnion_exists_wire`), since a
  factor's cut ray has the wire's `X` as a partner, and a factor's vertex iff the factor has a star
  (`cutUnion_exists_factor_iff`). For a saturated diagram, all three slots iff both external ports
  are free iff it discharges the cut, each iff both factors have a star. #496's
  `composite_mem_freePorts` is the special case of nonempty R_c-shaped factors; it is cited, not
  reproved. No typing is used, so this holds when the wire's sort is empty.
- *Diagram classes by stars* (`cutUnion_isoRel_iff`): two saturated diagrams are isomorphic iff they
  carry the same star in each slot, through a generic criterion, a star-keeping vertex bijection
  that carries edges onto edges (`LinkDiagram.isoRel_of_vertexBijection`). A complete path is
  correct iff its two cut payloads unify (`cutUnion_path_witness`,
  `cutUnion_unifiable_of_correct`); the one-sided paths and the bare wire are correct, the wire's
  variable sent to the attached payload (`cutUnion_solves_of`).
- *The four-case class count* for closed tables with `m` and `n` rows, as distinct witnesses that
  cover, each class named by its stars: the classes are `Q` if `m, n > 0`
  (`cutTableClassesComplete_holds`), the `n` wire–`g` paths if `m = 0 < n`
  (`cutTableClassesFirstEmpty_holds`), the `m` `f`–wire paths if `n = 0 < m`
  (`cutTableClassesSecondEmpty_holds`), the bare wire if `m = n = 0`
  (`cutTableClassesBothEmpty_holds`); and in all four cases the classes that discharge the cut are
  `Q` (`cutTableDischargedClasses_holds`). Diagram classes, not shadows or residual terms.
- *The selected execution.* An ordinary execution restricted to its discharged classes is a selected
  one, by the invariance (`isSelectedExecution_restrict`); a family of discharged representatives
  gives one under `HMGU` (`exists_isSelectedExecution`), with no site chain. For closed tables:
  existence under `HMGU` (`selectedExecutionExists_holds`), through the four-case classification;
  with an empty table the empty constellation is the selected execution, with no `HMGU`
  (`cutTable_selected_incomplete`); and conservation (`selectedExecutionConserves_holds`): freezing
  at the cut sites changes no discharged class's output, every selected execution has exactly one
  star for each compatible pair, and that star is the two ground external rays `+(0)(c)` and
  `−(1)(d')`, whatever the representatives, principal solutions and variants
  (`cutTable_outputStar`).
- *The review of #504's follow-ups*, for every `E`:
  - *nonempty conservativity* (`selectedConservativeNonempty_holds`): for factors in the fragment,
    each with a star, every correct saturated diagram discharges the cut, so at every relocations of
    a composite `E` is a selected execution iff it is an execution
    (`isSelectedExecution_iff_of_discharged`, whose proof keeps the representatives), and a
    selected composite iff a composite. No `HMGU`, and the factors may be partial, non-functional
    or non-determinate;
  - *empty absorption beyond closed tables* (`selectedEmptyAbsorbs_holds`): for factors in the
    fragment, either with no star, no correct saturated diagram discharges the cut, so `E` is a
    selected execution, or a selected composite, iff `E` is the empty constellation
    (`isSelectedExecution_iff_eq_empty`), with no `HMGU`; `cutTable_selected_incomplete` is its
    closed-table case;
  - *the restriction, index by index* (`isSelectedExecution_restrict_reps`): for any representatives
    of an ordinary execution, the occurrences of its restriction correspond, index for index and
    star for star, to the occurrences whose representatives discharge the cut, and the
    restriction's representatives are the execution's; `isSelectedExecution_restrict` is derived
    from it;
  - *ordinary table executions in all four presence cases* (`tableExecutionExists_holds`), under
    `HMGU`: in the three incomplete cases from the four-case class count, by a family of
    representatives with no site chain (`exists_isExecution`); with both tables nonempty, a selected
    execution is one, by conservativity. `exists_isSelectedExecution` and `exists_isExecution`
    share one construction (`exists_frozenOutputs`).
- *The review of #512's follow-ups* (review 6149883564, items 3 and 6):
  - *the restriction as a bijection* (`isSelectedExecution_restrict_bijection`): the index map of
    `isSelectedExecution_restrict_reps` is an index bijection, keeping the index both ways, from
    the restriction's occurrences onto the subtype of the execution's occurrences whose
    representatives discharge the cut; for one family of representatives the restriction and its
    bijection are unique (`isSelectedExecution_restrict_unique`, through
    `eq_some_iff_of_indexBijection`), with no choice;
  - *per-star arrows are factors* (`PlainArrowShape.of_perStarArrow`): #503's `PerStarArrow`, by its
    shape and its typing (`PerStarArrow.rays`), so that nonempty conservativity and empty absorption
    hold for per-star arrows.
- *The review of #528's follow-up* (review 6164388961, items 3 and 7), whether a cut of closed
  tables needs `HMGU`: it does not.
  - *An explicit principal solution* (`tableCutPrincipal_holds`): every correct diagram of the cut
    union of two closed tables has a principal solution of its equations, with no hypothesis on
    unifiers. Each edge's equation is between the wire's variable and a closed cut payload
    (`tableCut_edgeHolds_iff`), so the substitution that sends the wire's variable to that payload
    and fixes every other variable solves them, and every solution agrees with it there: it is
    principal (`LinkDiagram.exists_principal_of_groundValues`, read through
    `LinkDiagram.satisfied_iff_edgeHolds`). Only the groundness of the cut payloads is used
    (`tableCut_exists_principal`).
  - *Executions with no `HMGU`* (`tableExecutionExistsUnconditional_holds`,
    `tableSelectedExecutionExistsUnconditional_holds`): by the four-case class count, which takes no
    `HMGU`, and a family of representatives whose principal solutions are given
    (`tableExecution_of_principalFamily`), the cut union of two closed tables has an execution and a
    selected execution, in all four presence cases. `tableExecutionExists` and
    `selectedExecutionExists` are corollaries (`tableExecutionExists_of_unconditional`); their
    statements and their proofs are unchanged.

**Source contract.**
- The record 7327471280 (H3c/HD2e), lines of the comment body: H3c.1, l. 7 (the fragment: "Assume
  only the per-occurrence two-site arrow shape and plain payloads/pads … either factor may be
  empty … Do NOT instantiate SiteChain with empty slots"), l. 9 (`CutDischarged` and its
  invariance), l. 11 (the structural theorem and its hand proof), l. 13 (the four cases); H3c.2,
  l. 17 (the selected execution, "a supplied selection rule"; the restriction of an ordinary
  execution), l. 19 (existence, ordinary then selected, and conservation; "on any cut with both
  nonempty per-star shaped factors every saturated diagram discharges, so selected execution and
  IsExecution have the same admissible outputs"), l. 21 (the regressions); H3c.3, l. 25 (the blank
  bystander); the exit list, l. 48 (item 2).
- The review of #504 (issuecomment-7339542342), its non-blocking follow-ups: "Prove explicit
  nonempty conservativity: SelectedCompositeExecution iff CompositeExecution under the appropriate
  nonempty PlainArrowShape assumptions"; "Generalize empty-factor absorption beyond closed tables:
  for appropriate PlainArrowShape factors, if either is empty, selected execution iff empty
  residual, without HMGU for the characterization"; "Strengthen isSelectedExecution_restrict with
  explicit representative-index correspondence; separate ordinary table execution existence in all
  four cases under HMGU".
- The review of #512 (review 6149883564): item 3 ("Consider exposing an IndexBijection to that
  subtype and uniqueness for a fixed rep family; do not claim raw index invariance under arbitrary
  choices of representative family or full intermediate-value provenance") and item 6 ("Add
  PlainArrowShape.of_perStarArrow by reuse of #503's shape and typing").
- The review of #528 (review 6164388961): item 3 ("No theorem proves HMGU necessary for nonempty
  closed-table cuts; explicit principal solutions for ground paths may remove the global
  hypothesis") and item 7 ("Consider local ground unifier existence before adding a second execution
  abstraction"); and the review of #517 (review 6154361203), item 7 ("a general
  exists_isExecution_of_principalFamilies beside Execution, with HMGU version as wrapper"), for the
  family of representatives with given principal solutions.
- The record 7327009857 (H3b), §3, ll. 17–23 (the incomplete cuts under ordinary execution) and §4,
  ll. 25–34 (option (B), endpoint-complete table execution: "the explicitly restricted predicate
  correct ∧ saturated ∧ has each of the three slots"). On the fragment the selected execution's
  predicate is (B)'s, by `cutUnionDischarge_holds`.
- The record 7328195411 (HD7), §D, item 1 ("finish outstanding Lean negative fixtures, per-star
  adequacy, empty/context obligations").
- The review of #497 ("Next"); B21 of the plan (issuecomment-7284732686, §1.1) for the wired cut,
  and #496's `CaseTyped.Composition` for its union at the relocations of a composite.

**What is not claimed.**
- No change to `IsExecution`, `RcShaped`, `CompositeExecution` or any Gate 0 definition, and no
  target of `CaseTyped.Targets`.
- That cut discharge is derived from the pole or from interaction: the selection is supplied
  (H3c.3: "No claim that cut discharge has been derived from PSh"); and that it is an execution
  rule beyond this fragment: `CaseTyped.CutDischargeCalibration`'s blank bystander refutes cut
  discharge alone off the fragment.
- H3c.2's comparison with the finite-set category, its claims about the extended signature, and the
  partial-function reading of conservation ("compatible pairs have distinct first guards"); H3c's
  exit items 3 and 4; HD2e's witness records; general sequents and `⅋`-stages.
- Conservation beyond closed tables, one star for each compatible pair, the two ground external
  rays: for factors with variables, the structural theorem, the classification by stars,
  conservativity and empty absorption are proved here, not the output stars.
- Beyond their existence (`tableExecutionExists_holds`), anything about the ordinary executions of
  the incomplete cuts, which are H3b's fixtures (#500).
- That the restriction does not depend on the representatives: its uniqueness is for one family of
  them, and another family for the same execution may keep other indices; nor any provenance of
  intermediate values (the review of #512, item 3).
- The later items of the review of #504: HD4's cut adequacy, the finite-table categorical comparison
  including empty sets, HD2e's provenance and witness gluing, typed boundary obligations, and the
  consolidation of the shape, geometry and table helpers shared with `CaseTyped.ArrowPlacement`,
  `CaseTyped.Composition` and `CaseTyped.Realisation`. No extension of `EquivC`, and no universal
  property of an empty type.
- Anything about `HMGU` outside the cuts of closed tables (the review of #528's follow-up). The
  explicit principal solutions are for cut unions whose cut payloads are ground, and executions
  with no `HMGU` are proved for closed tables only. Nothing is shown about a cut of row tables with
  variables, whose equations are matching or unification problems, nor about any other cut union:
  `HMGU` stays the hypothesis of every other existence theorem, and it is not shown false, unneeded
  or provable there. Nor is the general family of representatives a second execution rule:
  `tableExecution_of_principalFamily` builds an `IsExecution`.

**Choices made here.**
- *A located site ray at `ℓ`* (H3c.1) is read as any site ray at `ℓ` (`SiteRayAt`), of either sign
  and any payload: stronger than R00's located ray, which asks a plain payload, and equal to it in
  the fragment; it is the reading that freezing, which acts on a ray's colour, needs.
- *The fragment* asks no finite support: the structural theorem does not use it, and the tables are
  finite lists.
- *The external ports* are read as a free `+` ray at `(0, [])` and a free `−` ray at `(1, [])`, the
  composite's input and output.
- *Closed tables* are lists of rows `(c, d)`, plain and ground, with no sort: the counts need no
  typing; the `k`-th row is the star `k`.
- *The counts* are stated as distinct witnesses that cover (as `calIdEtaTwo_two_pairs`), indexed by
  the compatible pairs, a subtype of `Nat × Nat`, by `Fin` for the one-sided cases, and by one
  witness for the bare wire; each witness is named by its stars (`LinkDiagram.VertexStars`).
- *Conservation's "no free cut rays to freeze"* is stated as: the output star frozen at the cut
  sites equals the output star with nothing frozen, for every discharged class and principal
  solution; *"the two ground external rays"* as: exactly two rays, these two.
- *Existence* indexes the compatible pair `(k, j)` by `j + |G| · k`.
- *Nonempty conservativity* is stated at every relocations of a composite, for every `E`, and for
  the composite forms; "nonempty" is a star in each factor (`∃ k, Occurs f k`). R_c-shaped arrows
  with sorts at both ends meet its assumptions (`PlainArrowShape.of_rcShaped` and
  `exists_occurs_of_rcShaped`).
- *"Empty residual"* is the empty constellation, and "selected execution iff empty residual" an iff
  for every `E`, which includes that the empty constellation is a selected execution; "empty" is no
  star (`∀ k, ¬ Occurs f k`).
- *The representative-index correspondence* is stated for representatives as `IsExecution` admits
  them, its four clauses taken as hypotheses (as `composite_execution_pairs_perStar` takes them): an
  index-keeping map from the restriction's occurrences to the execution's, whose image is the
  occurrences whose representatives discharge the cut, the restriction's representatives being the
  execution's through it.
- *Table execution existence* is one statement for every pair of closed tables, so for the four
  presence cases at once; with both tables nonempty it goes through `selectedExecutionExists_holds`
  and conservativity rather than a second indexing of `Q`.
- *The restriction's bijection* has for codomain the subtype of the execution's occurrences whose
  representatives discharge the cut, `{o : E.Occurrence // (rep o).CutDischarged Lcut}`, and keeps
  the index both ways; *its uniqueness* is stated for any two constellations with such bijections
  that carry the execution's stars, without the selected-execution clauses, which it does not need.
- *The explicit principal solution* is stated for every correct diagram, saturated or not, and
  moves the wire's variable exactly when the diagram has an edge: with none it has no equation, and
  the identity is its principal solution. Its value `m` is given with what determines it: it is
  ground, a cut payload (for tables, the output of a row of `F` or the input of a row of `G`), and
  the wire's value under every solution. "Principal" is the library's
  `ScopedEquation.PrincipalFamilySolution`, unchanged.
- *The unconditional statements* are new names beside the ones they strengthen:
  `tableExecutionExists` and `selectedExecutionExists` are not restated, and their proofs are kept.
  The family of representatives of `tableExecution_of_principalFamily` is indexed by any type coded
  in the naturals, so that the four class counts are used with their own indexings.
- *Two lemmas are proved again under another name*: `tableLiftTerm_toSource` and
  `LinkDiagram.satisfied_iff_edgeHolds` are `CaseTyped.EmptyTypeCalibration`'s `liftTerm_toSource`
  and `LinkDiagram.satisfied_equation_iff`. A calibration module is not imported, and the review of
  #517 (item 7) leaves their one owner to the consolidation.

**Choice.** Every statement that mentions the cut union uses `Classical.choice`, through
`SiteRelocation.relocate`'s renaming of colours, as in `CaseTyped.Composition`;
`IsSelectedExecution` and `SelectedCompositeExecution` through `freezeRay` in `outputStar`;
`LinkDiagram.isoRel_of_vertexBijection` chooses its edge bijection; the counts and existence choose
their witnesses and principal solutions. The review of #504's follow-ups use it through these: each
of their eleven declarations mentions an output star, through `IsExecution`, `IsSelectedExecution`
or the cut union, and `exists_frozenOutputs` chooses its principal solutions. Of the review of
#512's, `isSelectedExecution_restrict_bijection` uses it through
`isSelectedExecution_restrict_reps`. Of the review of #528's fourteen, ten use it: nine through the
cut union, whose principal solutions are given and not chosen, and
`tableExecution_of_principalFamily`, which chooses a principal solution of each representative,
among those it is given, and the index of each code. Choice-free: `LinkDiagram.CutDischarged`,
`LinkDiagram.cutDischarged_iff`, `LinkDiagram.lt_of_rayRef_vertex`, `LinkDiagram.Iso.portUsed_iff`,
`LinkDiagram.Iso.cutDischarged_iff`, `cutDischargedIsoInvariant` and its proof,
`PlainArrowShape` with its fields, `PlainArrowShape.ray_cases`, `plainArrowShape_empty`,
`PlainArrowShape.of_rcShaped`, `cutUnion_cutSites_iff`, `LinkDiagram.VertexStars`,
`LinkDiagram.IsoRel.vertexStars_iff`, `LinkDiagram.IsoRel.mem_of_vertexStars`,
`sameUndirectedLink_of_ends`, `LinkDiagram.subst_eq_of_solves`, `cutUnion_slots_apart`, `rowTable`,
`ClosedRows`, `TableCompatible`, `rowTable_apply`, `occurs_rowTable`, `rayRef_rowTable`,
`plainArrowShape_rowTable`, `ClosedRows.plainArrowShape`, `exists_row_of_occurs`,
`PlainArrowShape.of_perStarArrow`, `eq_some_iff_of_indexBijection`,
`isSelectedExecution_restrict_unique`, `tableLiftTerm_toSource`, `tableLiftTerm_subst_of_ground`,
`LinkDiagram.satisfied_iff_edgeHolds` and `LinkDiagram.exists_principal_of_groundValues`: 36 of this
module's 124 public declarations, counting `PlainArrowShape`'s two fields.

**Ledger** (plan §4). Scope: base. Supplied here: S0.exec, `LinkDiagram.CutDischarged` and
`IsSelectedExecution`, the supplied selection rule beside B21's execution (record 7327471280,
H3c.1–H3c.2). Generated here, each stated before its proof and proved: the statements
`cutDischargedIsoInvariant`, `cutUnionVertices`, `cutUnionDischarge`, the four counts,
`cutTableDischargedClasses`, `selectedExecutionExists` and `selectedExecutionConserves`, and the
review of #504's `selectedConservativeNonempty`, `selectedEmptyAbsorbs` and `tableExecutionExists`,
with their `_holds` proofs (G1.comp, given S0.* and S1.wire, with L.hMGU for existence); and the
review of #528's `tableCutPrincipal`, `tableExecutionExistsUnconditional` and
`tableSelectedExecutionExistsUnconditional`, with their `_holds` proofs and
`tableExecutionExists_of_unconditional` (G1.comp, given S0.* and S1.wire, with no L.hMGU: they take
none). None is a target: targets live in `CaseTyped.Targets`. Support, proved: every other
declaration (S0.exec, S0.psh, S0.sequent).

**Imports.** `CaseTyped.Composition`, for the cut union of a composite (`compositeUnion`,
`compositeUnion_rayRef_first`, `compositeUnion_rayRef_second`, the wire's rays,
`compositeUnion_isSome` and its cases, `compositeUnion_slot_of_isSome`, `oneCutSlot_second`,
`not_cutSites_composite`, `compositeRelocations_root`, `CompositeRelocations`, `PerStarArrow.rays`);
through it
`CaseTyped.CopyLawExecutions` (`cutUnion_rayRef`, `wire_negAtom_rayRef`, `relocate_rayRef_siteRay`,
`oneCutSlot`, `oneCutSlot_arrow`), `CaseTyped.CopyLaw` (`freezeRay_siteRay`),
`CaseTyped.ChainExecutions` (`LinkDiagram.rayRef_starAt`, `liftTerm`, `toSource_liftTerm`),
`CaseTyped.Grounding` (`LinkDiagram.correct_of_solves`, `LinkDiagram.solves_of_correct`,
`LinkDiagram.edgeHolds_iff_endTerm`, `LinkDiagram.Solves`), `CaseTyped.RelationalInvariance`
(`subst_eq_of_underlying_siteRay`), `CaseTyped.ErasureInvariance` (`eq_siteRay_of_rename`),
`CaseTyped.Realisation` (`groundStar`), `CaseTyped.ArrowPlacement` (`ArrowShape`,
`arrowShape_of_rcShaped`, `arrow_rays`, `PerStarArrow`), `CaseTyped.Execution` (`IsExecution`,
`HMGU`, the output stars) and `CaseTyped.Diagrams`; and the library's `RayPort.ext`,
`FiniteMultigraph.Walk`, `Term.subst_of_ground`, `fin_le_of_injective`, `starAt_of_eq_some`,
`IndexBijection`, `ScopedEquation.PrincipalFamilySolution`, `ScopeCode.forFinDecode_encode`,
`SourceDualDescent.toSource_subst_fromTerm` and the localised model's `arity_site`.
`CaseTyped.CutDischargeCalibration` imports this module; no foundation module does.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Cut discharge (H3c.1) -/

section Discharge

variable {X : RawConstellation signature} {R : LinkRelation}

/-- **`δ` discharges the cut at `Lcut`** (H3c.1; supplied; ledger S0.exec; #58 record 7327471280,
H3c.1: "CutDischarged(K,δ) := for every q in δ.freePorts, if the ray at q is a located site ray
at ℓ then ℓ is not a cut site"): no free port of `δ` carries a site ray at a cut site. The ray of
a port is its original label, the star's own ray at that position, before `outputRay` or freezing.
A site ray at `ℓ` is read with any sign and any payload (`SiteRayAt`). -/
def LinkDiagram.CutDischarged (δ : LinkDiagram X R) (Lcut : StableSite → Prop) : Prop :=
  ∀ q ∈ δ.freePorts, ∀ (b : Bool) (ℓ : StableSite), SiteRayAt (δ.starAt q.1) q.2 b ℓ → ¬ Lcut ℓ

/-- **The statement: cut discharge is invariant under diagram isomorphism** (H3c.1; stated before
its proof, `cutDischargedIsoInvariant_holds`; #58 record 7327471280, H3c.1: "This predicate is
invariant under LinkDiagram.Iso (preservation of star labels/positions and used ports); it needs
neither sorted grounding nor a choice of MGU"): over any constellation, any link relation and any
set of cut sites, two diagrams in one diagram class both discharge the cut or neither does. -/
def cutDischargedIsoInvariant : Prop :=
  ∀ (X : RawConstellation signature) (R : LinkRelation) (Lcut : StableSite → Prop)
    (δ ε : LinkDiagram X R), δ.IsoRel ε → (δ.CutDischarged Lcut ↔ ε.CutDischarged Lcut)

namespace LinkDiagram

variable (δ : LinkDiagram X R)

/-- **A ray of a vertex's star is at a position of that star** (support; ledger S0.psh). -/
theorem lt_of_rayRef_vertex {v : Fin δ.graph.vertexCount} {p : Nat} {x : Term signature}
    (h : X.rayRef (δ.map.vertex v) p = some x) : p < (δ.starAt v).1 := by
  obtain ⟨r, hr, -⟩ := RawConstellation.exists_ray_of_rayRef h
  have hs : δ.starAt v = ⟨r.count, r.star⟩ := Option.get_of_eq_some _ r.found
  rw [hs, ← hr]
  exact r.index.isLt

/-- **Cut discharge, read through the constellation's rays** (support; ledger S0.exec): no port
that ends no edge carries a site ray at a cut site. -/
theorem cutDischarged_iff (Lcut : StableSite → Prop) :
    δ.CutDischarged Lcut ↔ ∀ (v : Fin δ.graph.vertexCount) (p : Nat) (b : Bool) (ℓ : StableSite)
      (t : Term signature), X.rayRef (δ.map.vertex v) p = some (LocalisedStellar.siteRay b ℓ t) →
        ¬ δ.PortUsed v p → ¬ Lcut ℓ := by
  constructor
  · intro h v p b ℓ t hr hnu
    have hp := δ.lt_of_rayRef_vertex hr
    have hray : (δ.starAt v).2 ⟨p, hp⟩ = LocalisedStellar.siteRay b ℓ t := by
      have e := δ.rayRef_starAt v ⟨p, hp⟩
      rw [hr] at e
      exact (Option.some.inj e).symm
    exact h ⟨v, ⟨p, hp⟩⟩ (δ.mem_freePorts.mpr hnu) b ℓ ⟨t, hray⟩
  · intro h q hq b ℓ ⟨t, ht⟩
    have e := δ.rayRef_starAt q.1 q.2
    rw [ht] at e
    exact h q.1 q.2.val b ℓ t e (δ.mem_freePorts.mp hq)

variable {δ}

/-- **An isomorphism carries the used ports** (support; ledger S0.psh): a port ends an edge iff its
image, the same position at the image vertex, does. -/
theorem Iso.portUsed_iff {ε : LinkDiagram X R} (i : δ.Iso ε) (v : Fin δ.graph.vertexCount)
    (p : Nat) : δ.PortUsed v p ↔ ε.PortUsed (i.vertex.forward v) p := by
  constructor
  · rintro ⟨e, b, he⟩
    have hm : mapRayPort i.vertex (δ.map.endPort e b) = ⟨i.vertex.forward v, p⟩ := by
      rw [he]
      rfl
    rcases i.rayLink e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases b
    · exact ⟨i.edge.forward e, false, h₁.symm.trans hm⟩
    · exact ⟨i.edge.forward e, true, h₂.symm.trans hm⟩
    · exact ⟨i.edge.forward e, true, h₁.symm.trans hm⟩
    · exact ⟨i.edge.forward e, false, h₂.symm.trans hm⟩
  · rintro ⟨e', c, he'⟩
    have hl := i.rayLink (i.edge.backward e')
    rw [i.edge.rightInv] at hl
    have key : ∃ b, mapRayPort i.vertex (δ.map.endPort (i.edge.backward e') b) =
        ε.map.endPort e' c := by
      rcases hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases c
      · exact ⟨false, h₁⟩
      · exact ⟨true, h₂⟩
      · exact ⟨true, h₂⟩
      · exact ⟨false, h₁⟩
    obtain ⟨b, hb⟩ := key
    rw [he'] at hb
    have hv : i.vertex.forward (δ.map.endPort (i.edge.backward e') b).vertex =
        i.vertex.forward v := congrArg RayPort.vertex hb
    have hp : (δ.map.endPort (i.edge.backward e') b).position = p := congrArg RayPort.position hb
    refine ⟨i.edge.backward e', b, ?_⟩
    have hv' := congrArg i.vertex.backward hv
    rw [i.vertex.leftInv, i.vertex.leftInv] at hv'
    rw [← hv', ← hp]

/-- **An isomorphism keeps cut discharge** (support; ledger S0.exec): the two diagrams have the
same stars at corresponding vertices, and the same used ports. -/
theorem Iso.cutDischarged_iff {ε : LinkDiagram X R} (i : δ.Iso ε) (Lcut : StableSite → Prop) :
    δ.CutDischarged Lcut ↔ ε.CutDischarged Lcut := by
  rw [δ.cutDischarged_iff, ε.cutDischarged_iff]
  constructor
  · intro h v' p b ℓ t hr hnu
    refine h (i.vertex.backward v') p b ℓ t ?_ fun hu => hnu ?_
    · rw [i.starLabel, i.vertex.rightInv]
      exact hr
    · have := (i.portUsed_iff (i.vertex.backward v') p).mp hu
      rwa [i.vertex.rightInv] at this
  · intro h v p b ℓ t hr hnu
    refine h (i.vertex.forward v) p b ℓ t ?_ fun hu => hnu ((i.portUsed_iff v p).mpr hu)
    rw [← i.starLabel]
    exact hr

end LinkDiagram

/-- **Cut discharge is invariant under diagram isomorphism** (H3c.1; generated; ledger G1.comp,
given S0.exec; the statement `cutDischargedIsoInvariant`). No typing, no grounding and no most
general unifier enter: the proof reads the isomorphism's star labels and used ports
(`LinkDiagram.Iso.cutDischarged_iff`). -/
theorem cutDischargedIsoInvariant_holds : cutDischargedIsoInvariant :=
  fun _ _ Lcut _ _ ⟨i⟩ => i.cutDischarged_iff Lcut

end Discharge

/-! ## The factors of the cut, either possibly empty (H3c.1) -/

section Factors

/-- **A factor of the wired cut** (support; ledger S0.sequent; #58 record 7327471280, H3c.1:
"Assume only the per-occurrence two-site arrow shape and plain payloads/pads for the factors …
either factor may be empty. ArrowShape alone is insufficient to constrain non-site rays, so
explicitly assume plain pads and plain site payloads"): the per-star arrow shape at the arrows'
placement (`ArrowShape (rootSite 0) (rootSite 1)`), and every ray a site ray with a plain payload
or a plain pad. No star is asked for, so the empty constellation is one
(`plainArrowShape_empty`), and neither typing nor finite support is asked. -/
structure PlainArrowShape (f : RawConstellation signature) : Prop where
  /-- The per-star arrow shape. -/
  shape : ArrowShape (rootSite 0) (rootSite 1) f
  /-- Every ray is a site ray with a plain payload, or a plain pad. -/
  plain : ∀ {k p : Nat} {x : Term signature}, f.rayRef k p = some x →
    PlainTerm x ∨ ∃ (c : Bool) (ℓ : StableSite) (t : Term signature),
      x = LocalisedStellar.siteRay c ℓ t ∧ PlainTerm t

variable {f : RawConstellation signature}

/-- **The rays of a factor** (support; ledger S0.sequent): `+i(π)` at the input, `−o(t)` at the
output, each payload plain, or a plain pad. -/
theorem PlainArrowShape.ray_cases (hf : PlainArrowShape f) {k p : Nat} {x : Term signature}
    (h : f.rayRef k p = some x) :
    (∃ π, x = LocalisedStellar.siteRay true (rootSite 0) π ∧ PlainTerm π) ∨
      (∃ t, x = LocalisedStellar.siteRay false (rootSite 1) t ∧ PlainTerm t) ∨ PlainTerm x := by
  rcases hf.plain h with hp | ⟨c, ℓ, t, rfl, ht⟩
  · exact .inr (.inr hp)
  · rcases hf.shape.sign h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨t, rfl, ht⟩
    · exact .inr (.inl ⟨t, rfl, ht⟩)

/-- **The empty constellation is a factor** (support; ledger S0.sequent): it has no ray. -/
theorem plainArrowShape_empty : PlainArrowShape (emptyConstellation signature) where
  shape :=
    { sign := fun h => by cases h
      input := fun _ hk => absurd hk (not_occurs_empty signature _)
      output := fun _ hk => absurd hk (not_occurs_empty signature _)
      uniq := fun h _ => by cases h }
  plain h := by cases h

/-- **An R_c-shaped arrow is a factor** (support; ledger S0.sequent): its shape and its rays
(`arrowShape_of_rcShaped`, `arrow_rays`). -/
theorem PlainArrowShape.of_rcShaped {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a b : Nat} {A B : CaseSort S.Base} (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) : PlainArrowShape f where
  shape := arrowShape_of_rcShaped ha hb hf
  plain h := by
    rcases arrow_rays ha hf h with ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | hp
    · exact .inr ⟨true, _, π, rfl, hπ⟩
    · exact .inr ⟨false, _, t, rfl, ht⟩
    · exact .inl hp

/-- **A per-star arrow is a factor** (support; ledger S0.sequent; the review of #512, item 6: "Add
PlainArrowShape.of_perStarArrow by reuse of #503's shape and typing"): #503's per-star arrow
`A → B` (`PerStarArrow`) has the arrow shape as its field, and its typing makes every payload and
every pad plain (`PerStarArrow.rays`). No sort, no star and no split condition is asked. So
nonempty conservativity (`selectedConservativeNonempty_holds`) and empty absorption
(`selectedEmptyAbsorbs_holds`) apply to per-star arrows, as to R_c-shaped ones
(`PlainArrowShape.of_rcShaped`). -/
theorem PlainArrowShape.of_perStarArrow {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a b : Nat} (hf : PerStarArrow κ a b f) : PlainArrowShape f where
  shape := hf.shape
  plain h := by
    rcases hf.rays h with ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | hp
    · exact .inr ⟨true, _, π, rfl, hπ⟩
    · exact .inr ⟨false, _, t, rfl, ht⟩
    · exact .inl hp

/-- **The rays of a relocated factor** (support; ledger S0.sequent): its input and output, moved
to the relocated sites, and its pads; `relocate_arrow_rays` for a factor that need not be
R_c-shaped. -/
theorem PlainArrowShape.relocate_ray_cases (hf : PlainArrowShape f) (ρ : SiteRelocation)
    {j p : Nat} {x : Term signature} (h : (ρ.relocate f).rayRef j p = some x) :
    (∃ π, x = LocalisedStellar.siteRay true (ρ.map (rootSite 0)) π ∧
        f.rayRef j p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧ PlainTerm π) ∨
      (∃ t, x = LocalisedStellar.siteRay false (ρ.map (rootSite 1)) t ∧
        f.rayRef j p = some (LocalisedStellar.siteRay false (rootSite 1) t) ∧ PlainTerm t) ∨
      (PlainTerm x ∧ f.rayRef j p = some x) := by
  change (f.mapRays ρ.ray).rayRef j p = some x at h
  rw [RawConstellation.rayRef_mapRays] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases hf.ray_cases hy with ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | hp
  · exact .inl ⟨π, LocalisedStellar.relocate_siteRay ρ true _ π, hy, hπ⟩
  · exact .inr (.inl ⟨t, LocalisedStellar.relocate_siteRay ρ false _ t, hy, ht⟩)
  · exact .inr (.inr ⟨by rw [ρ.ray_plain hp]; exact hp, by rw [ρ.ray_plain hp]; exact hy⟩)

end Factors

/-! ## The wired-cut union with factors that may be empty, ray by ray -/

section Union

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation} {f g : RawConstellation signature}

/-- **The cut sites of the union** (support; ledger S0.exec): the roots `2` and `3`, where `f`'s
output and `g`'s input are moved. -/
theorem cutUnion_cutSites_iff {ℓ : StableSite} :
    cutSites (.negAtom b) (2, []) (3, []) ℓ ↔ ℓ = rootSite 2 ∨ ℓ = rootSite 3 :=
  Iff.rfl

/-- **The rays of the cut union of two factors** (support; ledger S0.exec):
`compositeUnion_rayRef_cases`, for factors that need not be R_c-shaped or nonempty. At the
multiples of four, `f`'s input, its output moved to `(2, [])`, and its pads; at `2`, the wire
`[+(2)(X), −(3)(X)]`; at the odd indices, `g`'s input moved to `(3, [])`, its output, and its
pads. -/
theorem cutUnion_ray_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {k p : Nat} {x : Term signature}
    (h : (compositeUnion b ρ₀ ρ₁ f g).rayRef k p = some x) :
    (k % 4 = 0 ∧ ((∃ π, x = LocalisedStellar.siteRay true (rootSite 0) π ∧
          f.rayRef (k / 4) p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
          PlainTerm π) ∨
        (∃ t, x = LocalisedStellar.siteRay false (rootSite 2) t ∧
          f.rayRef (k / 4) p = some (LocalisedStellar.siteRay false (rootSite 1) t) ∧
          PlainTerm t) ∨
        (PlainTerm x ∧ f.rayRef (k / 4) p = some x))) ∨
      (k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 2) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 3) X))) ∨
      (k % 2 = 1 ∧ ((∃ u, x = LocalisedStellar.siteRay true (rootSite 3) u ∧
          g.rayRef (k / 2) p = some (LocalisedStellar.siteRay true (rootSite 0) u) ∧
          PlainTerm u) ∨
        (∃ s, x = LocalisedStellar.siteRay false (rootSite 1) s ∧
          g.rayRef (k / 2) p = some (LocalisedStellar.siteRay false (rootSite 1) s) ∧
          PlainTerm s) ∨
        (PlainTerm x ∧ g.rayRef (k / 2) p = some x))) := by
  obtain ⟨h00, h01, h10, h11⟩ := hρ
  unfold compositeUnion at h
  rw [cutUnion_rayRef] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at h
    refine .inr (.inr ⟨h₁, ?_⟩)
    rcases hg.relocate_ray_cases ρ₁ h with ⟨u, rfl, hu, hpu⟩ | ⟨s, rfl, hs, hps⟩ | ⟨hp, hr⟩
    · exact .inl ⟨u, by rw [h10], hu, hpu⟩
    · exact .inr (.inl ⟨s, by rw [h11], hs, hps⟩)
    · exact .inr (.inr ⟨hp, hr⟩)
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h
      refine .inl ⟨h₂, ?_⟩
      rcases hf.relocate_ray_cases ρ₀ h with ⟨π, rfl, hπ, hpπ⟩ | ⟨t, rfl, ht, hpt⟩ | ⟨hp, hr⟩
      · exact .inl ⟨π, by rw [h00], hπ, hpπ⟩
      · exact .inr (.inl ⟨t, by rw [h01], ht, hpt⟩)
      · exact .inr (.inr ⟨hp, hr⟩)
    · rw [ite_eq_right h₂] at h
      obtain ⟨hj, hp⟩ := wire_negAtom_rayRef b (2, []) (3, []) h
      exact .inr (.inl ⟨by omega, hp⟩)

/-- **The site rays of the cut union, by site** (support; ledger S0.exec): each payload is plain;
at the root `0` only `f`'s inputs, `+`; at the root `1` only `g`'s outputs, `−`; at the cut site
`(2, [])` `f`'s outputs, `−`, and the wire's port `0`, `+`; at the cut site `(3, [])` the wire's
port `1`, `−`, and `g`'s inputs, `+`. -/
theorem cutUnion_siteRay_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {k p : Nat} {c : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (compositeUnion b ρ₀ ρ₁ f g).rayRef k p = some (LocalisedStellar.siteRay c ℓ t)) :
    PlainTerm t ∧ ((ℓ = rootSite 0 ∧ c = true ∧ k % 4 = 0) ∨
      (ℓ = rootSite 1 ∧ c = false ∧ k % 2 = 1) ∨ (ℓ = rootSite 2 ∧ c = false ∧ k % 4 = 0) ∨
      (ℓ = rootSite 2 ∧ c = true ∧ k = 2 ∧ p = 0) ∨ (ℓ = rootSite 3 ∧ c = false ∧ k = 2 ∧ p = 1) ∨
      (ℓ = rootSite 3 ∧ c = true ∧ k % 2 = 1)) := by
  rcases cutUnion_ray_cases hρ hf hg h with
    ⟨h₄, ⟨π, he, -, hπ⟩ | ⟨t', he, -, ht'⟩ | ⟨hp, -⟩⟩ | ⟨rfl, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ |
      ⟨h₂, ⟨u, he, -, hu⟩ | ⟨s, he, -, hs⟩ | ⟨hp, -⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨hπ, .inl ⟨rfl, rfl, h₄⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨ht', .inr (.inr (.inl ⟨rfl, rfl, h₄⟩))⟩
  · exact absurd hp LocalisedStellar.siteRay_not_plain
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨.var 0, .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨.var 0, .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))))⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨hu, .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, h₂⟩))))⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨hs, .inr (.inl ⟨rfl, rfl, h₂⟩)⟩
  · exact absurd hp LocalisedStellar.siteRay_not_plain

/-- **One ray of each sign and site per star of the cut union** (support; ledger S0.exec): from
the factors' arrow shape (`ArrowShape.uniq`), and the wire's two rays at two sites. -/
theorem cutUnion_ray_unique (hf : PlainArrowShape f) (hg : PlainArrowShape g) {k p p' : Nat}
    {c : Bool} {ℓ : StableSite} {t t' : Term signature}
    (h : (compositeUnion b ρ₀ ρ₁ f g).rayRef k p = some (LocalisedStellar.siteRay c ℓ t))
    (h' : (compositeUnion b ρ₀ ρ₁ f g).rayRef k p' = some (LocalisedStellar.siteRay c ℓ t')) :
    p = p' := by
  unfold compositeUnion at h h'
  rw [cutUnion_rayRef] at h h'
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at h h'
    rcases hg.relocate_ray_cases ρ₁ h with ⟨u, he, hu, -⟩ | ⟨s, he, hs, -⟩ | ⟨hp, -⟩ <;>
      rcases hg.relocate_ray_cases ρ₁ h' with ⟨u', he', hu', -⟩ | ⟨s', he', hs', -⟩ | ⟨hp', -⟩
    · exact hg.shape.uniq hu hu'
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · exact absurd hp' LocalisedStellar.siteRay_not_plain
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · exact hg.shape.uniq hs hs'
    · exact absurd hp' LocalisedStellar.siteRay_not_plain
    all_goals exact absurd hp LocalisedStellar.siteRay_not_plain
  · rw [ite_eq_right h₁] at h h'
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h h'
      rcases hf.relocate_ray_cases ρ₀ h with ⟨π, he, hπ, -⟩ | ⟨s, he, hs, -⟩ | ⟨hp, -⟩ <;>
        rcases hf.relocate_ray_cases ρ₀ h' with ⟨π', he', hπ', -⟩ | ⟨s', he', hs', -⟩ | ⟨hp', -⟩
      · exact hf.shape.uniq hπ hπ'
      · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
          (LocalisedStellar.siteRay_inj he').1) (by decide)
      · exact absurd hp' LocalisedStellar.siteRay_not_plain
      · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
          (LocalisedStellar.siteRay_inj he').1) (by decide)
      · exact hf.shape.uniq hs hs'
      · exact absurd hp' LocalisedStellar.siteRay_not_plain
      all_goals exact absurd hp LocalisedStellar.siteRay_not_plain
    · rw [ite_eq_right h₂] at h h'
      obtain ⟨-, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ := wire_negAtom_rayRef b (2, []) (3, []) h <;>
        obtain ⟨-, ⟨rfl, he'⟩ | ⟨rfl, he'⟩⟩ := wire_negAtom_rayRef b (2, []) (3, []) h'
      · rfl
      · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
          (LocalisedStellar.siteRay_inj he').1) (by decide)
      · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
          (LocalisedStellar.siteRay_inj he').1) (by decide)
      · rfl

/-- **Every link of the cut union joins a factor's cut port to the wire** (support; ledger
S0.exec; H3c.1: "plain pads cannot link, external ports have no opposite sign partner"): `f`'s
output at `(2, [])` to the wire's port `0`, or the wire's port `1` to `g`'s input at `(3, [])`, in
either orientation. -/
theorem cutUnion_link_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (d : LinkEdge (compositeUnion b ρ₀ ρ₁ f g) DualD) :
    (d.source % 4 = 0 ∧ (∃ t, d.left.value = LocalisedStellar.siteRay false (rootSite 2) t) ∧
        d.target = 2 ∧ d.right.index.val = 0) ∨
      (d.source = 2 ∧ d.left.index.val = 0 ∧ d.target % 4 = 0 ∧
        ∃ t, d.right.value = LocalisedStellar.siteRay false (rootSite 2) t) ∨
      (d.source = 2 ∧ d.left.index.val = 1 ∧ d.target % 2 = 1 ∧
        ∃ u, d.right.value = LocalisedStellar.siteRay true (rootSite 3) u) ∨
      (d.source % 2 = 1 ∧ (∃ u, d.left.value = LocalisedStellar.siteRay true (rootSite 3) u) ∧
        d.target = 2 ∧ d.right.index.val = 1) := by
  have hl := d.left.rayRef_eq
  have hr := d.right.rayRef_eq
  have hd := d.link
  have site : ∀ {k p : Nat} {x : Term signature},
      (compositeUnion b ρ₀ ρ₁ f g).rayRef k p = some x → ¬ PlainTerm x →
        ∃ c ℓ t, x = LocalisedStellar.siteRay c ℓ t := by
    intro k p x h hnp
    rcases cutUnion_ray_cases hρ hf hg h with
      ⟨-, ⟨π, he, -⟩ | ⟨t, he, -⟩ | ⟨hp, -⟩⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ |
        ⟨-, ⟨u, he, -⟩ | ⟨s, he, -⟩ | ⟨hp, -⟩⟩
    all_goals first | exact ⟨_, _, _, he⟩ | exact absurd hp hnp
  obtain ⟨c, ℓ, t, hx⟩ := site hl fun hp => LocalisedStellar.not_dual_plain_left hp hd
  obtain ⟨c', ℓ', u, hy⟩ := site hr fun hp => LocalisedStellar.not_dual_plain_right hp hd
  rw [hx] at hl hd
  rw [hy] at hr hd
  obtain ⟨ht, hcl⟩ := cutUnion_siteRay_cases hρ hf hg hl
  obtain ⟨hu, hcr⟩ := cutUnion_siteRay_cases hρ hf hg hr
  obtain ⟨hc, rfl, -⟩ := (LocalisedStellar.dual_siteRay_iff ht hu).mp hd
  rcases hcl with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1, hp1⟩ |
      ⟨rfl, rfl, h1, hp1⟩ | ⟨rfl, rfl, h1⟩ <;>
    rcases hcr with ⟨hℓ, rfl, h2⟩ | ⟨hℓ, rfl, h2⟩ | ⟨hℓ, rfl, h2⟩ | ⟨hℓ, rfl, h2, hp2⟩ |
      ⟨hℓ, rfl, h2, hp2⟩ | ⟨hℓ, rfl, h2⟩
  all_goals first
    | exact absurd hℓ (by decide)
    | exact absurd hc (by decide)
    | exact .inl ⟨h1, ⟨t, hx⟩, h2, hp2⟩
    | exact .inr (.inl ⟨h1, hp1, h2, ⟨u, hy⟩⟩)
    | exact .inr (.inr (.inl ⟨h1, hp1, h2, ⟨u, hy⟩⟩))
    | exact .inr (.inr (.inr ⟨h1, ⟨t, hx⟩, h2, hp2⟩))

/-- **Every edge of a diagram of the cut union joins the wire to a factor's cut port** (support;
ledger S0.exec): one end, `c`, is at a vertex of the wire `2`, at its port `0` with the other end
at a cut ray `−(2)(t)` of a star of `f`, or at its port `1` with the other end at a cut ray
`+(3)(u)` of a star of `g`. -/
theorem cutUnion_edge_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    (e : Fin δ.graph.edgeCount) :
    ∃ c : Bool, δ.map.vertex (δ.map.endPort e c).vertex = 2 ∧
      (((δ.map.endPort e c).position = 0 ∧ δ.map.vertex (δ.map.endPort e (!c)).vertex % 4 = 0 ∧
          ∃ t, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e (!c)).vertex)
            (δ.map.endPort e (!c)).position =
              some (LocalisedStellar.siteRay false (rootSite 2) t)) ∨
        ((δ.map.endPort e c).position = 1 ∧ δ.map.vertex (δ.map.endPort e (!c)).vertex % 2 = 1 ∧
          ∃ u, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e (!c)).vertex)
            (δ.map.endPort e (!c)).position =
              some (LocalisedStellar.siteRay true (rootSite 3) u))) := by
  have hs : δ.map.vertex (δ.map.endPort e false).vertex = (δ.map.edge e).source :=
    (δ.map.preservesSource e).symm
  have ht : δ.map.vertex (δ.map.endPort e true).vertex = (δ.map.edge e).target :=
    (δ.map.preservesTarget e).symm
  have rs := δ.rayRef_endPort e false
  have rt := δ.rayRef_endPort e true
  rcases cutUnion_link_cases hρ hf hg (δ.map.edge e) with
    ⟨h1, ⟨t, hx⟩, h2, hp2⟩ | ⟨h1, hp1, h2, ⟨t, hy⟩⟩ | ⟨h1, hp1, h2, ⟨u, hy⟩⟩ |
      ⟨h1, ⟨u, hx⟩, h2, hp2⟩
  · refine ⟨true, by rw [ht, h2], .inl ⟨hp2, by rw [Bool.not_true, hs]; exact h1, t, ?_⟩⟩
    rw [Bool.not_true, rs]
    exact congrArg some hx
  · refine ⟨false, by rw [hs, h1], .inl ⟨hp1, by rw [Bool.not_false, ht]; exact h2, t, ?_⟩⟩
    rw [Bool.not_false, rt]
    exact congrArg some hy
  · refine ⟨false, by rw [hs, h1], .inr ⟨hp1, by rw [Bool.not_false, ht]; exact h2, u, ?_⟩⟩
    rw [Bool.not_false, rt]
    exact congrArg some hy
  · refine ⟨true, by rw [ht, h2], .inr ⟨hp2, by rw [Bool.not_true, hs]; exact h1, u, ?_⟩⟩
    rw [Bool.not_true, rs]
    exact congrArg some hx

/-- **An end of an edge at the wire** (support; ledger S0.exec): it is the wire's port `0` and the
other end an `f` star's cut ray, or its port `1` and the other end a `g` star's cut ray. -/
theorem cutUnion_wire_end (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    (e : Fin δ.graph.edgeCount) (c : Bool) (hc : δ.map.vertex (δ.map.endPort e c).vertex = 2) :
    ((δ.map.endPort e c).position = 0 ∧ δ.map.vertex (δ.map.endPort e (!c)).vertex % 4 = 0 ∧
        ∃ t, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e (!c)).vertex)
          (δ.map.endPort e (!c)).position =
            some (LocalisedStellar.siteRay false (rootSite 2) t)) ∨
      ((δ.map.endPort e c).position = 1 ∧ δ.map.vertex (δ.map.endPort e (!c)).vertex % 2 = 1 ∧
        ∃ u, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e (!c)).vertex)
          (δ.map.endPort e (!c)).position =
            some (LocalisedStellar.siteRay true (rootSite 3) u)) := by
  obtain ⟨c', hc', hcase⟩ := cutUnion_edge_cases hρ hf hg δ e
  by_cases hcc : c' = c
  · subst hcc
    exact hcase
  · have hnc : c = !c' := by cases c <;> cases c' <;> simp_all
    subst hnc
    rcases hcase with ⟨-, h4, -⟩ | ⟨-, h2, -⟩ <;> omega

/-- **An end of an edge off the wire** (support; ledger S0.exec): the other end is at the wire, and
this end is an `f` star's cut ray, facing the wire's port `0`, or a `g` star's cut ray, facing its
port `1`. -/
theorem cutUnion_factor_end (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    (e : Fin δ.graph.edgeCount) (c : Bool) (hc : δ.map.vertex (δ.map.endPort e c).vertex ≠ 2) :
    δ.map.vertex (δ.map.endPort e (!c)).vertex = 2 ∧
      (((δ.map.endPort e (!c)).position = 0 ∧ δ.map.vertex (δ.map.endPort e c).vertex % 4 = 0 ∧
          ∃ t, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e c).vertex)
            (δ.map.endPort e c).position = some (LocalisedStellar.siteRay false (rootSite 2) t)) ∨
        ((δ.map.endPort e (!c)).position = 1 ∧ δ.map.vertex (δ.map.endPort e c).vertex % 2 = 1 ∧
          ∃ u, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e c).vertex)
            (δ.map.endPort e c).position =
              some (LocalisedStellar.siteRay true (rootSite 3) u))) := by
  obtain ⟨c', hc', hcase⟩ := cutUnion_edge_cases hρ hf hg δ e
  by_cases hcc : c' = c
  · subst hcc
    exact absurd hc' hc
  · have hnc : c' = !c := by cases c <;> cases c' <;> simp_all
    subst hnc
    rw [Bool.not_not] at hcase
    exact ⟨hc', hcase⟩

/-- **Every vertex is the wire or joined to it** (support; ledger S0.exec; H3c.1: "Each attached
factor is a leaf, so the wire and its neighbors exhaust the connected graph"): in a diagram of the
cut union with a wire vertex `w`, every other vertex is a factor's star, joined to `w` by an edge.
By connectivity: a factor's star has one linkable port, so one edge. -/
theorem cutUnion_joined (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {w : Fin δ.graph.vertexCount} (hw : δ.map.vertex w = 2) (v : Fin δ.graph.vertexCount) :
    v = w ∨ ∃ (e : Fin δ.graph.edgeCount) (c : Bool), (δ.map.endPort e c).vertex = w ∧
      (δ.map.endPort e (!c)).vertex = v ∧ δ.map.vertex v ≠ 2 := by
  let J : Fin δ.graph.vertexCount → Prop := fun x => x = w ∨
    ∃ (e : Fin δ.graph.edgeCount) (c : Bool), (δ.map.endPort e c).vertex = w ∧
      (δ.map.endPort e (!c)).vertex = x ∧ δ.map.vertex x ≠ 2
  have step : ∀ (e : Fin δ.graph.edgeCount) (u u' : Fin δ.graph.vertexCount),
      ((u = δ.graph.source e ∧ u' = δ.graph.target e) ∨
        (u = δ.graph.target e ∧ u' = δ.graph.source e)) → J u → J u' := by
    intro e u u' hadj hu
    obtain ⟨c₁, hc₁, hc₁'⟩ : ∃ c₁, (δ.map.endPort e c₁).vertex = u ∧
        (δ.map.endPort e (!c₁)).vertex = u' := by
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨false, rfl, rfl⟩
      · exact ⟨true, rfl, rfl⟩
    rcases hu with rfl | ⟨e₀, c₀, he₀, he₀', hne⟩
    · have hwire : δ.map.vertex (δ.map.endPort e c₁).vertex = 2 := by rw [hc₁]; exact hw
      refine .inr ⟨e, c₁, hc₁, hc₁', ?_⟩
      rw [← hc₁']
      rcases cutUnion_wire_end hρ hf hg δ e c₁ hwire with ⟨-, h4, -⟩ | ⟨-, h2, -⟩ <;> omega
    · have hu₁ : δ.map.vertex (δ.map.endPort e c₁).vertex ≠ 2 := by rw [hc₁]; exact hne
      have hu₀ : δ.map.vertex (δ.map.endPort e₀ (!c₀)).vertex ≠ 2 := by rw [he₀']; exact hne
      obtain ⟨-, hcase₁⟩ := cutUnion_factor_end hρ hf hg δ e c₁ hu₁
      obtain ⟨-, hcase₀⟩ := cutUnion_factor_end hρ hf hg δ e₀ (!c₀) hu₀
      rw [hc₁] at hcase₁
      rw [he₀'] at hcase₀
      have hpos : (δ.map.endPort e c₁).position = (δ.map.endPort e₀ (!c₀)).position := by
        rcases hcase₁ with ⟨-, h4, t, ht⟩ | ⟨-, h2, t, ht⟩ <;>
          rcases hcase₀ with ⟨-, h4', t', ht'⟩ | ⟨-, h2', t', ht'⟩
        · exact cutUnion_ray_unique hf hg ht ht'
        · omega
        · omega
        · exact cutUnion_ray_unique hf hg ht ht'
      have hport : δ.map.endPort e c₁ = δ.map.endPort e₀ (!c₀) :=
        RayPort.ext (hc₁.trans he₀'.symm) hpos
      obtain ⟨rfl, hcc⟩ := δ.rayInjective e e₀ c₁ (!c₀) hport
      left
      rw [← hc₁', hcc, Bool.not_not]
      exact he₀
  have hwalk : ∀ {a a' : Fin δ.graph.vertexCount}, FiniteMultigraph.Walk δ.graph a a' →
      J a → J a' := by
    intro a a' hwk
    induction hwk with
    | refl _ => exact id
    | step e hadj _ ih => exact fun ha => ih (step e _ _ hadj ha)
  exact hwalk (δ.connected.2 w v) (.inl rfl)

/-- **The slot of a star of the cut union** (support; ledger S0.exec): `0` for `f`'s stars, `1` for
the wire, `2` for `g`'s stars (`oneCutSlot`, from the copy law's one-cut composites). -/
theorem cutUnion_slot_cases {k : Nat} (h : (compositeUnion b ρ₀ ρ₁ f g k).isSome = true) :
    (oneCutSlot k = 0 ↔ k % 4 = 0) ∧ (oneCutSlot k = 1 ↔ k = 2) ∧
      (oneCutSlot k = 2 ↔ k % 2 = 1) := by
  rcases compositeUnion_slot_of_isSome h with ⟨h0, h₄, -⟩ | ⟨h1, rfl⟩ | ⟨h2, h₁, -⟩
  · rw [h0]
    exact ⟨⟨fun _ => h₄, fun _ => rfl⟩, ⟨fun h => absurd h (by decide), fun h => by omega⟩,
      ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
  · exact ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ⟨fun _ => rfl,
      fun _ => rfl⟩, ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · rw [h2]
    exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩, ⟨fun h => absurd h (by decide),
      fun h => by omega⟩, ⟨fun _ => h₁, fun _ => rfl⟩⟩

/-- **One vertex per slot, in every diagram of the cut union** (support; ledger S0.exec; H3c.1:
"the diagram contains exactly one wire vertex and at most one f and at most one g vertex"): two
vertices whose stars are in one slot are one. With a wire vertex, every other vertex is joined to
it (`cutUnion_joined`), an `f` star at its port `0` and a `g` star at its port `1`, one edge each by
ray-injectivity; without one there is no edge, so one vertex. Saturation is not needed. -/
theorem cutUnion_vertex_eq_of_slot (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {v v' : Fin δ.graph.vertexCount}
    (h : oneCutSlot (δ.map.vertex v) = oneCutSlot (δ.map.vertex v')) : v = v' := by
  have sv := cutUnion_slot_cases (δ.map.vertexDefined v)
  have sv' := cutUnion_slot_cases (δ.map.vertexDefined v')
  by_cases hw : ∃ w, δ.map.vertex w = 2
  · obtain ⟨w, hw⟩ := hw
    -- the port of `w` at which a joined vertex hangs is fixed by its slot
    have port : ∀ x, x ≠ w → ∃ (e : Fin δ.graph.edgeCount) (c : Bool),
        δ.map.endPort e c = ⟨w, if δ.map.vertex x % 4 = 0 then 0 else 1⟩ ∧
          (δ.map.endPort e (!c)).vertex = x := by
      intro x hx
      rcases cutUnion_joined hρ hf hg δ hw x with h' | ⟨e, c, he, he', hne⟩
      · exact absurd h' hx
      · have hwire : δ.map.vertex (δ.map.endPort e c).vertex = 2 := by rw [he]; exact hw
        refine ⟨e, c, RayPort.ext he ?_, he'⟩
        rcases cutUnion_wire_end hρ hf hg δ e c hwire with ⟨hp, h4, -⟩ | ⟨hp, h2, -⟩
        · rw [he'] at h4
          rw [hp, ite_eq_left h4]
        · rw [he'] at h2
          rw [hp, ite_eq_right (show ¬ δ.map.vertex x % 4 = 0 by omega)]
    have isw : ∀ x, δ.map.vertex x = 2 → x = w := fun x hx => by
      rcases cutUnion_joined hρ hf hg δ hw x with h' | ⟨-, -, -, -, hne⟩
      · exact h'
      · exact absurd hx hne
    by_cases hv2 : δ.map.vertex v = 2
    · have hv'2 : δ.map.vertex v' = 2 := sv'.2.1.mp (h ▸ sv.2.1.mpr hv2)
      rw [isw v hv2, isw v' hv'2]
    · have hv'2 : δ.map.vertex v' ≠ 2 := fun h' => hv2 (sv.2.1.mp (h.symm ▸ sv'.2.1.mpr h'))
      have hvw : v ≠ w := fun h' => hv2 (h' ▸ hw)
      have hv'w : v' ≠ w := fun h' => hv'2 (h' ▸ hw)
      obtain ⟨e, c, he, he'⟩ := port v hvw
      obtain ⟨e', c', hd, hd'⟩ := port v' hv'w
      have hidx : (if δ.map.vertex v % 4 = 0 then 0 else 1) =
          (if δ.map.vertex v' % 4 = 0 then 0 else 1) := by
        by_cases h4 : δ.map.vertex v % 4 = 0
        · rw [ite_eq_left h4, ite_eq_left (sv'.1.mp (h ▸ sv.1.mpr h4))]
        · rw [ite_eq_right h4,
            ite_eq_right fun h4' => h4 (sv.1.mp (h.symm ▸ sv'.1.mpr h4'))]
      rw [hidx] at he
      obtain ⟨rfl, rfl⟩ := δ.rayInjective e e' c c' (he.trans hd.symm)
      exact he'.symm.trans hd'
  · -- no wire vertex: no edge, so the walk from `v` to `v'` is trivial
    have hnoedge : δ.graph.edgeCount = 0 := by
      refine Nat.eq_zero_of_not_pos fun hpos => hw ?_
      obtain ⟨c, hc, -⟩ := cutUnion_edge_cases hρ hf hg δ ⟨0, hpos⟩
      exact ⟨_, hc⟩
    cases δ.connected.2 v v' with
    | refl _ => rfl
    | step e _ _ => exact absurd e.isLt (by omega)

/-- **The rays of a star of `f` in the cut union** (support; ledger S0.exec): its input `+(0)(π)`
and its cut ray, its output moved to `−(2)(t)`. -/
theorem cutUnion_first_rays (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f) {k : Nat}
    (hk : Occurs f k) :
    (∃ p π, (compositeUnion b ρ₀ ρ₁ f g).rayRef (4 * k) p =
        some (LocalisedStellar.siteRay true (rootSite 0) π)) ∧
      ∃ p t, (compositeUnion b ρ₀ ρ₁ f g).rayRef (4 * k) p =
        some (LocalisedStellar.siteRay false (rootSite 2) t) := by
  obtain ⟨p, π, hp⟩ := hf.shape.input k hk
  obtain ⟨q, t, hq⟩ := hf.shape.output k hk
  refine ⟨⟨p, π, ?_⟩, ⟨q, t, ?_⟩⟩
  · rw [compositeUnion_rayRef_first, ← hρ.1]
    exact relocate_rayRef_siteRay ρ₀ hp
  · rw [compositeUnion_rayRef_first, ← hρ.2.1]
    exact relocate_rayRef_siteRay ρ₀ hq

/-- **The rays of a star of `g` in the cut union** (support; ledger S0.exec): its cut ray, its input
moved to `+(3)(u)`, and its output `−(1)(s)`. -/
theorem cutUnion_second_rays (hρ : CompositeRelocations ρ₀ ρ₁) (hg : PlainArrowShape g) {j : Nat}
    (hj : Occurs g j) :
    (∃ q u, (compositeUnion b ρ₀ ρ₁ f g).rayRef (2 * j + 1) q =
        some (LocalisedStellar.siteRay true (rootSite 3) u)) ∧
      ∃ q s, (compositeUnion b ρ₀ ρ₁ f g).rayRef (2 * j + 1) q =
        some (LocalisedStellar.siteRay false (rootSite 1) s) := by
  obtain ⟨p, u, hp⟩ := hg.shape.input j hj
  obtain ⟨q, s, hq⟩ := hg.shape.output j hj
  refine ⟨⟨p, u, ?_⟩, ⟨q, s, ?_⟩⟩
  · rw [compositeUnion_rayRef_second, ← hρ.2.2.1]
    exact relocate_rayRef_siteRay ρ₁ hp
  · rw [compositeUnion_rayRef_second, ← hρ.2.2.2]
    exact relocate_rayRef_siteRay ρ₁ hq

/-- **A link of two rays of the cut union is a linkable port** (support; ledger S0.psh): the end
`out` of an edge of the dependency multigraph at the vertex's star and position. -/
theorem cutUnion_linkable_of_rays (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {v : Fin δ.graph.vertexCount} {p k' p' : Nat} {x y : Term signature}
    (hx : (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p = some x)
    (hy : (compositeUnion b ρ₀ ρ₁ f g).rayRef k' p' = some y) (hd : DualD x y) :
    δ.Linkable ⟨v, p⟩ := by
  obtain ⟨r₁, hr₁, hv₁⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨r₂, -, hv₂⟩ := RawConstellation.exists_ray_of_rayRef hy
  exact ⟨true, ⟨_, _, r₁, r₂, by rw [hv₁, hv₂]; exact hd⟩, rfl, hr₁⟩

/-- **A factor's cut ray is linkable** (support; ledger S0.exec; H3c.1: "each factor's cut port has
the wire's variable as a unifiable partner"): at a factor's star, off the wire, a ray at a cut
site is `−(2)(t)`, which faces the wire's `+(2)(X)`, or `+(3)(u)`, which faces its `−(3)(X)`,
whatever `t` and `u`, since `X` unifies with every payload. -/
theorem cutUnion_linkable_cutRay (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {v : Fin δ.graph.vertexCount} (hv : δ.map.vertex v ≠ 2) {p : Nat} {c : Bool}
    {ℓ : StableSite} {t : Term signature}
    (h : (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
      some (LocalisedStellar.siteRay c ℓ t)) (hℓ : ℓ = rootSite 2 ∨ ℓ = rootSite 3) :
    δ.Linkable ⟨v, p⟩ := by
  obtain ⟨ht, hcases⟩ := cutUnion_siteRay_cases hρ hf hg h
  rcases hcases with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hk, -⟩ |
      ⟨rfl, rfl, hk, -⟩ | ⟨rfl, rfl, -⟩
  · exact absurd hℓ (by decide)
  · exact absurd hℓ (by decide)
  · exact cutUnion_linkable_of_rays δ h compositeUnion_rayRef_wire_zero
      ((LocalisedStellar.dual_siteRay_iff ht (.var 0)).mpr
        ⟨rfl, rfl, (LocalisedStellar.unifiable_X t).symm⟩)
  · exact absurd hk hv
  · exact absurd hk hv
  · exact cutUnion_linkable_of_rays δ h compositeUnion_rayRef_wire_one
      ((LocalisedStellar.dual_siteRay_iff ht (.var 0)).mpr
        ⟨rfl, rfl, (LocalisedStellar.unifiable_X t).symm⟩)

/-- **The wire's port `0` is linkable when `f` has a star, and its port `1` when `g` has one**
(support; ledger S0.exec; H3c.1: "If a side is nonempty its wire port has a static partner and
must be used, whether or not the two equations are jointly solvable"). -/
theorem cutUnion_linkable_wire (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {w : Fin δ.graph.vertexCount} (hw : δ.map.vertex w = 2) :
    ((∃ k, Occurs f k) → δ.Linkable ⟨w, 0⟩) ∧ ((∃ j, Occurs g j) → δ.Linkable ⟨w, 1⟩) := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨j, hj⟩ => ?_⟩
  · obtain ⟨-, q, t, hq⟩ := cutUnion_first_rays (b := b) (g := g) hρ hf hk
    have ht := (cutUnion_siteRay_cases hρ hf hg hq).1
    refine cutUnion_linkable_of_rays δ (by rw [hw]; exact compositeUnion_rayRef_wire_zero) hq
      ((LocalisedStellar.dual_siteRay_iff (.var 0) ht).mpr
        ⟨rfl, rfl, LocalisedStellar.unifiable_X t⟩)
  · obtain ⟨⟨q, u, hq⟩, -⟩ := cutUnion_second_rays (b := b) (f := f) hρ hg hj
    have hu := (cutUnion_siteRay_cases hρ hf hg hq).1
    refine cutUnion_linkable_of_rays δ (by rw [hw]; exact compositeUnion_rayRef_wire_one) hq
      ((LocalisedStellar.dual_siteRay_iff (.var 0) hu).mpr
        ⟨rfl, rfl, LocalisedStellar.unifiable_X u⟩)

/-- **The linkable ports of the cut union** (support; ledger S0.exec): a factor's cut ray, or the
wire's port `0` when `f` has a star, or its port `1` when `g` has one. The external rays and the
pads have no partner. -/
theorem cutUnion_linkable_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {v : Fin δ.graph.vertexCount} {p : Nat} (h : δ.Linkable ⟨v, p⟩) :
    (∃ t, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay false (rootSite 2) t)) ∨
      (∃ u, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay true (rootSite 3) u)) ∨
      (δ.map.vertex v = 2 ∧ p = 0 ∧ ∃ k, Occurs f k) ∨
      (δ.map.vertex v = 2 ∧ p = 1 ∧ ∃ j, Occurs g j) := by
  obtain ⟨out, d, hv, hp⟩ := h
  have occF : ∀ {k : Nat}, k % 4 = 0 → Occurs (compositeUnion b ρ₀ ρ₁ f g) k →
      ∃ k', Occurs f k' := fun {k} h4 hk => by
    rcases compositeUnion_isSome hk with ⟨-, hk'⟩ | rfl | ⟨h1, -⟩
    · exact ⟨_, hk'⟩
    · exact absurd h4 (by decide)
    · omega
  have occG : ∀ {k : Nat}, k % 2 = 1 → Occurs (compositeUnion b ρ₀ ρ₁ f g) k →
      ∃ j', Occurs g j' := fun {k} h1 hk => by
    rcases compositeUnion_isSome hk with ⟨h4, -⟩ | rfl | ⟨-, hk'⟩
    · omega
    · exact absurd h1 (by decide)
    · exact ⟨_, hk'⟩
  have hl := d.left.rayRef_eq
  have hr := d.right.rayRef_eq
  rcases cutUnion_link_cases hρ hf hg d with
    ⟨h1, ⟨t, hx⟩, h2, hp2⟩ | ⟨h1, hp1, h2, ⟨t, hy⟩⟩ | ⟨h1, hp1, h2, ⟨u, hy⟩⟩ |
      ⟨h1, ⟨u, hx⟩, h2, hp2⟩ <;> cases out <;> simp only [cond] at hv hp
  · exact .inr (.inr (.inl ⟨by rw [← hv, h2], by rw [← hp, hp2],
      occF h1 (LinkDiagram.occurs_of_indexedRay d.left)⟩))
  · refine .inl ⟨t, ?_⟩
    rw [← hv, ← hp, ← hx]
    exact hl
  · refine .inl ⟨t, ?_⟩
    rw [← hv, ← hp, ← hy]
    exact hr
  · exact .inr (.inr (.inl ⟨by rw [← hv, h1], by rw [← hp, hp1],
      occF h2 (LinkDiagram.occurs_of_indexedRay d.right)⟩))
  · refine .inr (.inl ⟨u, ?_⟩)
    rw [← hv, ← hp, ← hy]
    exact hr
  · exact .inr (.inr (.inr ⟨by rw [← hv, h1], by rw [← hp, hp1],
      occG h2 (LinkDiagram.occurs_of_indexedRay d.right)⟩))
  · exact .inr (.inr (.inr ⟨by rw [← hv, h2], by rw [← hp, hp2],
      occG h1 (LinkDiagram.occurs_of_indexedRay d.left)⟩))
  · refine .inr (.inl ⟨u, ?_⟩)
    rw [← hv, ← hp, ← hx]
    exact hl

/-- **The used ports of a diagram of the cut union** (support; ledger S0.exec): a factor's cut
ray, or one of the wire's two ports. -/
theorem cutUnion_portUsed_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {v : Fin δ.graph.vertexCount} {p : Nat} (h : δ.PortUsed v p) :
    (∃ t, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay false (rootSite 2) t)) ∨
      (∃ u, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay true (rootSite 3) u)) ∨
      (δ.map.vertex v = 2 ∧ (p = 0 ∨ p = 1)) := by
  obtain ⟨e, c, he⟩ := h
  by_cases hc : δ.map.vertex (δ.map.endPort e c).vertex = 2
  · rcases cutUnion_wire_end hρ hf hg δ e c hc with ⟨hp, -⟩ | ⟨hp, -⟩
    · rw [he] at hc hp
      exact .inr (.inr ⟨hc, .inl hp⟩)
    · rw [he] at hc hp
      exact .inr (.inr ⟨hc, .inr hp⟩)
  · obtain ⟨-, ⟨-, -, t, ht⟩ | ⟨-, -, u, hu⟩⟩ := cutUnion_factor_end hρ hf hg δ e c hc
    · rw [he] at ht
      exact .inl ⟨t, ht⟩
    · rw [he] at hu
      exact .inr (.inl ⟨u, hu⟩)

/-- **A saturated diagram of the cut union has a wire vertex** (support; ledger S0.exec; H3c.1:
"Any factor vertex therefore reaches a wire"): a vertex at a factor's star has its cut ray, which
is linkable, so used, by an edge whose other end is at the wire. -/
theorem cutUnion_exists_wire (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) : ∃ w, δ.map.vertex w = 2 := by
  let v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
  by_cases h2 : δ.map.vertex v₀ = 2
  · exact ⟨v₀, h2⟩
  · obtain ⟨p, c, ℓ, t, hr, hℓ⟩ : ∃ p c ℓ t, (compositeUnion b ρ₀ ρ₁ f g).rayRef
        (δ.map.vertex v₀) p = some (LocalisedStellar.siteRay c ℓ t) ∧
          (ℓ = rootSite 2 ∨ ℓ = rootSite 3) := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v₀) with ⟨h4, hk⟩ | h | ⟨h1, hk⟩
      · obtain ⟨-, p, t, hp⟩ := cutUnion_first_rays (b := b) (g := g) hρ hf hk
        rw [show 4 * (δ.map.vertex v₀ / 4) = δ.map.vertex v₀ by omega] at hp
        exact ⟨p, false, _, t, hp, .inl rfl⟩
      · exact absurd h h2
      · obtain ⟨⟨q, u, hq⟩, -⟩ := cutUnion_second_rays (b := b) (f := f) hρ hg hk
        rw [show 2 * (δ.map.vertex v₀ / 2) + 1 = δ.map.vertex v₀ by omega] at hq
        exact ⟨q, true, _, u, hq, .inr rfl⟩
    obtain ⟨e, c', he⟩ := hsat ⟨v₀, p⟩ (cutUnion_linkable_cutRay hρ hf hg δ h2 hr hℓ)
    have hne : δ.map.vertex (δ.map.endPort e c').vertex ≠ 2 := by rw [he]; exact h2
    exact ⟨_, (cutUnion_factor_end hρ hf hg δ e c' hne).1⟩

/-- **An `f` vertex iff `f` has a star, a `g` vertex iff `g` has one** (support; ledger S0.exec;
H3c.1: "it contains an f vertex iff f has an occurrence, likewise g"), in a saturated diagram: a
star of `f` makes the wire's port `0` linkable (`cutUnion_linkable_wire`), so used, by an edge to an
`f` vertex. -/
theorem cutUnion_exists_factor_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) :
    ((∃ v, δ.map.vertex v % 4 = 0) ↔ ∃ k, Occurs f k) ∧
      ((∃ v, δ.map.vertex v % 2 = 1) ↔ ∃ j, Occurs g j) := by
  obtain ⟨w, hw⟩ := cutUnion_exists_wire hρ hf hg hsat
  have hlw := cutUnion_linkable_wire hρ hf hg δ hw
  refine ⟨⟨fun ⟨v, hv⟩ => ?_, fun hk => ?_⟩, ⟨fun ⟨v, hv⟩ => ?_, fun hj => ?_⟩⟩
  · rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨-, hk⟩ | h | ⟨h1, -⟩
    · exact ⟨_, hk⟩
    · rw [h] at hv; cases hv
    · omega
  · obtain ⟨e, c, he⟩ := hsat ⟨w, 0⟩ (hlw.1 hk)
    have hwire : δ.map.vertex (δ.map.endPort e c).vertex = 2 := by rw [he]; exact hw
    rcases cutUnion_wire_end hρ hf hg δ e c hwire with ⟨-, h4, -⟩ | ⟨hp, -⟩
    · exact ⟨_, h4⟩
    · rw [he] at hp; cases hp
  · rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨h4, -⟩ | h | ⟨-, hj⟩
    · omega
    · rw [h] at hv; cases hv
    · exact ⟨_, hj⟩
  · obtain ⟨e, c, he⟩ := hsat ⟨w, 1⟩ (hlw.2 hj)
    have hwire : δ.map.vertex (δ.map.endPort e c).vertex = 2 := by rw [he]; exact hw
    rcases cutUnion_wire_end hρ hf hg δ e c hwire with ⟨hp, -⟩ | ⟨-, h1, -⟩
    · rw [he] at hp; cases hp
    · exact ⟨_, h1⟩

end Union

/-! ## The structural theorem (H3c.1)

Stated first (`cutUnionVertices`, `cutUnionDischarge`), then proved, directly on the diagrams of
the union, with no `SiteChain`: a site chain asks a star in every slot (`SiteChain.nonempty`), which
an empty factor does not have. For nonempty R_c-shaped factors the free ports are #496's
`composite_mem_freePorts`, through `compositeChain`; the theorem here holds for every factor in the
fragment, empty or not, and needs no typing, no closed guards, no exhaustiveness, no functionality
and no inhabitance, so it holds when the wire's sort is itself empty. -/

/-- **The statement: the vertices of a saturated diagram of the cut union** (H3c.1 (i); stated
before its proof, `cutUnionVertices_holds`; #58 record 7327471280, H3c.1: "for every saturated
DualD diagram in this fragment, (i) the diagram contains exactly one wire vertex and at most one f
and at most one g vertex; it contains an f vertex iff f has an occurrence, likewise g"): for
factors `f` and `g` in the fragment, either possibly empty, at the relocations of a composite,
every saturated `D`-diagram of the cut union has its vertices at `f`'s stars (`4k`), the wire
(`2`) or `g`'s stars (`2j + 1`); exactly one wire vertex; at most one `f` vertex and at most one `g`
vertex; an `f` vertex iff `f` has a star, a `g` vertex iff `g` has one. -/
def cutUnionVertices : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (f g : RawConstellation signature),
    CompositeRelocations ρ₀ ρ₁ → PlainArrowShape f → PlainArrowShape g →
    ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.Saturated →
      (∀ v, δ.map.vertex v % 4 = 0 ∨ δ.map.vertex v = 2 ∨ δ.map.vertex v % 2 = 1) ∧
      (∃ w, δ.map.vertex w = 2) ∧
      (∀ w w', δ.map.vertex w = 2 → δ.map.vertex w' = 2 → w = w') ∧
      (∀ v v', δ.map.vertex v % 4 = 0 → δ.map.vertex v' % 4 = 0 → v = v') ∧
      (∀ v v', δ.map.vertex v % 2 = 1 → δ.map.vertex v' % 2 = 1 → v = v') ∧
      ((∃ v, δ.map.vertex v % 4 = 0) ↔ ∃ k, Occurs f k) ∧
      ((∃ v, δ.map.vertex v % 2 = 1) ↔ ∃ j, Occurs g j)

/-- **The statement: three equivalent conditions on a saturated diagram of the cut union** (H3c.1
(ii); stated before its proof, `cutUnionDischarge_holds`; #58 record 7327471280, H3c.1: "(ii) all
three of the following are equivalent: contains all three slots; both external located ports occur
in the free boundary; CutDischarged"): for factors in the fragment, either possibly empty, and
every saturated `D`-diagram `δ` of the cut union, these are equivalent:
- `δ` has a vertex in each of the three slots, `f`'s, the wire's and `g`'s;
- both external ports are free: a free port carries a `+` ray at the input `(0, [])`, and one a
  `−` ray at the output `(1, [])`;
- `δ` discharges the cut (`LinkDiagram.CutDischarged`, at the cut sites `(2, [])` and `(3, [])`);

and they hold iff both factors have a star. -/
def cutUnionDischarge : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (f g : RawConstellation signature),
    CompositeRelocations ρ₀ ρ₁ → PlainArrowShape f → PlainArrowShape g →
    ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.Saturated →
      (((∃ v, δ.map.vertex v % 4 = 0) ∧ (∃ v, δ.map.vertex v = 2) ∧
          (∃ v, δ.map.vertex v % 2 = 1)) ↔
        ((∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 true (rootSite 0)) ∧
          ∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 false (rootSite 1))) ∧
      (((∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 true (rootSite 0)) ∧
          ∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 false (rootSite 1)) ↔
        δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, []))) ∧
      (δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ↔
        (∃ k, Occurs f k) ∧ ∃ j, Occurs g j)

section Structure

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation} {f g : RawConstellation signature}

/-- **A free input iff an `f` vertex** (support; ledger S0.exec): a `+` ray at `(0, [])` is an
input of a star of `f`, which no edge uses. No saturation is needed. -/
theorem cutUnion_freeInput_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD) :
    (∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 true (rootSite 0)) ↔
      ∃ v, δ.map.vertex v % 4 = 0 := by
  constructor
  · rintro ⟨q, -, t, ht⟩
    have e := δ.rayRef_starAt q.1 q.2
    rw [ht] at e
    obtain ⟨-, hcases⟩ := cutUnion_siteRay_cases hρ hf hg e
    rcases hcases with ⟨-, -, h4⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨q.1, h4⟩
    all_goals exact absurd h (by decide)
  · rintro ⟨v, hv⟩
    have hk : Occurs f (δ.map.vertex v / 4) := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨-, hk⟩ | h | ⟨h1, -⟩
      · exact hk
      · rw [h] at hv; cases hv
      · omega
    obtain ⟨⟨p, π, hp⟩, -⟩ := cutUnion_first_rays (b := b) (g := g) hρ hf hk
    rw [show 4 * (δ.map.vertex v / 4) = δ.map.vertex v by omega] at hp
    have hlt := δ.lt_of_rayRef_vertex hp
    refine ⟨⟨v, ⟨p, hlt⟩⟩, δ.mem_freePorts.mpr fun hu => ?_, π, ?_⟩
    · rcases cutUnion_portUsed_cases hρ hf hg δ hu with ⟨t, ht⟩ | ⟨u, hu'⟩ | ⟨h2, -⟩
      · rw [hp] at ht
        exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj ht)).1 (by decide)
      · rw [hp] at hu'
        exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hu')).2.1 (by decide)
      · rw [h2] at hv; cases hv
    · have e := δ.rayRef_starAt v ⟨p, hlt⟩
      rw [hp] at e
      exact (Option.some.inj e).symm

/-- **A free output iff a `g` vertex** (support; ledger S0.exec): a `−` ray at `(1, [])` is an
output of a star of `g`, which no edge uses. No saturation is needed. -/
theorem cutUnion_freeOutput_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD) :
    (∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 false (rootSite 1)) ↔
      ∃ v, δ.map.vertex v % 2 = 1 := by
  constructor
  · rintro ⟨q, -, t, ht⟩
    have e := δ.rayRef_starAt q.1 q.2
    rw [ht] at e
    obtain ⟨-, hcases⟩ := cutUnion_siteRay_cases hρ hf hg e
    rcases hcases with ⟨h, -⟩ | ⟨-, -, h1⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact ⟨q.1, h1⟩
    all_goals exact absurd h (by decide)
  · rintro ⟨v, hv⟩
    have hj : Occurs g (δ.map.vertex v / 2) := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨h4, -⟩ | h | ⟨-, hj⟩
      · omega
      · rw [h] at hv; cases hv
      · exact hj
    obtain ⟨-, ⟨q, s, hq⟩⟩ := cutUnion_second_rays (b := b) (f := f) hρ hg hj
    rw [show 2 * (δ.map.vertex v / 2) + 1 = δ.map.vertex v by omega] at hq
    have hlt := δ.lt_of_rayRef_vertex hq
    refine ⟨⟨v, ⟨q, hlt⟩⟩, δ.mem_freePorts.mpr fun hu => ?_, s, ?_⟩
    · rcases cutUnion_portUsed_cases hρ hf hg δ hu with ⟨t, ht⟩ | ⟨u, hu'⟩ | ⟨h2, -⟩
      · rw [hq] at ht
        exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj ht)).2.1 (by decide)
      · rw [hq] at hu'
        exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hu')).1 (by decide)
      · rw [h2] at hv; cases hv
    · have e := δ.rayRef_starAt v ⟨q, hlt⟩
      rw [hq] at e
      exact (Option.some.inj e).symm

/-- **The wire's port `0` is used iff there is an `f` vertex, its port `1` iff a `g` vertex**
(support; ledger S0.exec; H3c.1: "If a side is empty the corresponding wire port is free"), in a
saturated diagram: an edge at the wire's port `0` ends at an `f` star, and an `f` vertex's cut ray,
linkable, is used by an edge to the one wire vertex. -/
theorem cutUnion_wirePort_used_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) {w : Fin δ.graph.vertexCount} (hw : δ.map.vertex w = 2) :
    (δ.PortUsed w 0 ↔ ∃ v, δ.map.vertex v % 4 = 0) ∧
      (δ.PortUsed w 1 ↔ ∃ v, δ.map.vertex v % 2 = 1) := by
  have hwire : ∀ e c, δ.map.endPort e c = ⟨w, 0⟩ ∨ δ.map.endPort e c = ⟨w, 1⟩ →
      δ.map.vertex (δ.map.endPort e c).vertex = 2 := fun e c h => by
    rcases h with h | h <;> rw [h] <;> exact hw
  -- an edge at a factor's cut ray reaches the wire `w` at the port of its slot
  have toWire : ∀ (v : Fin δ.graph.vertexCount) (p : Nat) (c : Bool) (ℓ : StableSite)
      (t : Term signature), δ.map.vertex v ≠ 2 →
      (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay c ℓ t) → (ℓ = rootSite 2 ∨ ℓ = rootSite 3) →
      δ.PortUsed w (if δ.map.vertex v % 4 = 0 then 0 else 1) := by
    intro v p c ℓ t hv hr hℓ
    obtain ⟨e, c', he⟩ := hsat ⟨v, p⟩ (cutUnion_linkable_cutRay hρ hf hg δ hv hr hℓ)
    have hne : δ.map.vertex (δ.map.endPort e c').vertex ≠ 2 := by rw [he]; exact hv
    obtain ⟨hw', hcase⟩ := cutUnion_factor_end hρ hf hg δ e c' hne
    have hx : (δ.map.endPort e (!c')).vertex = w :=
      cutUnion_vertex_eq_of_slot hρ hf hg δ (by rw [hw', hw])
    have hv' : (δ.map.endPort e c').vertex = v := congrArg RayPort.vertex he
    rw [hv'] at hcase
    rcases hcase with ⟨hp, h4, -⟩ | ⟨hp, h1, -⟩
    · exact ⟨e, !c', RayPort.ext hx (by rw [hp, ite_eq_left h4])⟩
    · exact ⟨e, !c', RayPort.ext hx
        (by rw [hp, ite_eq_right (show ¬ δ.map.vertex v % 4 = 0 by omega)])⟩
  refine ⟨⟨fun ⟨e, c, he⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩, ⟨fun ⟨e, c, he⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩⟩
  · rcases cutUnion_wire_end hρ hf hg δ e c (hwire e c (.inl he)) with ⟨-, h4, -⟩ | ⟨hp, -⟩
    · exact ⟨_, h4⟩
    · rw [he] at hp; cases hp
  · have hk : Occurs f (δ.map.vertex v / 4) := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨-, hk⟩ | h | ⟨h1, -⟩
      · exact hk
      · rw [h] at hv; cases hv
      · omega
    obtain ⟨-, p, t, hp⟩ := cutUnion_first_rays (b := b) (g := g) hρ hf hk
    rw [show 4 * (δ.map.vertex v / 4) = δ.map.vertex v by omega] at hp
    have h := toWire v p false _ t (by omega) hp (.inl rfl)
    rwa [ite_eq_left hv] at h
  · rcases cutUnion_wire_end hρ hf hg δ e c (hwire e c (.inr he)) with ⟨hp, -⟩ | ⟨-, h1, -⟩
    · rw [he] at hp; cases hp
    · exact ⟨_, h1⟩
  · have hj : Occurs g (δ.map.vertex v / 2) := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨h4, -⟩ | h | ⟨-, hj⟩
      · omega
      · rw [h] at hv; cases hv
      · exact hj
    obtain ⟨⟨q, u, hq⟩, -⟩ := cutUnion_second_rays (b := b) (f := f) hρ hg hj
    rw [show 2 * (δ.map.vertex v / 2) + 1 = δ.map.vertex v by omega] at hq
    have h := toWire v q true _ u (by omega) hq (.inr rfl)
    rwa [ite_eq_right (show ¬ δ.map.vertex v % 4 = 0 by omega)] at h

/-- **A saturated diagram discharges the cut iff it has an `f` vertex and a `g` vertex** (support;
ledger S0.exec; H3c.1: "Thus no free cut ray iff both sides are present in the diagram"): a free
site ray at a cut site is a wire port (a factor's cut ray, linkable, is used), and the wire's port
`0` is free iff there is no `f` vertex, its port `1` iff no `g` vertex
(`cutUnion_wirePort_used_iff`). -/
theorem cutUnion_cutDischarged_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) :
    δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ↔
      (∃ v, δ.map.vertex v % 4 = 0) ∧ ∃ v, δ.map.vertex v % 2 = 1 := by
  obtain ⟨w, hw⟩ := cutUnion_exists_wire hρ hf hg hsat
  obtain ⟨used0, used1⟩ := cutUnion_wirePort_used_iff hρ hf hg hsat hw
  rw [δ.cutDischarged_iff]
  constructor
  · intro hD
    refine ⟨used0.mp (Classical.byContradiction fun hnu => hD w 0 true (rootSite 2) X
        (by rw [hw]; exact compositeUnion_rayRef_wire_zero) hnu (.inl rfl)),
      used1.mp (Classical.byContradiction fun hnu => hD w 1 false (rootSite 3) X
        (by rw [hw]; exact compositeUnion_rayRef_wire_one) hnu (.inr rfl))⟩
  · rintro ⟨hF, hG⟩ v p c ℓ t hr hnu hcut
    obtain ⟨-, hcases⟩ := cutUnion_siteRay_cases hρ hf hg hr
    rcases hcases with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, rfl, h4⟩ | ⟨rfl, rfl, h2, rfl⟩ |
        ⟨rfl, rfl, h2, rfl⟩ | ⟨rfl, rfl, h1⟩
    · rcases (cutUnion_cutSites_iff (b := b)).mp hcut with h | h <;> exact absurd h (by decide)
    · rcases (cutUnion_cutSites_iff (b := b)).mp hcut with h | h <;> exact absurd h (by decide)
    · exact hnu (hsat ⟨v, p⟩ (cutUnion_linkable_cutRay hρ hf hg δ (by omega) hr (.inl rfl)))
    · obtain rfl : v = w := cutUnion_vertex_eq_of_slot hρ hf hg δ (by rw [h2, hw])
      exact hnu (used0.mpr hF)
    · obtain rfl : v = w := cutUnion_vertex_eq_of_slot hρ hf hg δ (by rw [h2, hw])
      exact hnu (used1.mpr hG)
    · exact hnu (hsat ⟨v, p⟩ (cutUnion_linkable_cutRay hρ hf hg δ (by omega) hr (.inr rfl)))

end Structure

/-- **The vertices of a saturated diagram of the cut union** (H3c.1 (i); generated; ledger
G1.comp, given S0.exec; the statement `cutUnionVertices`): one vertex per slot in every diagram
(`cutUnion_vertex_eq_of_slot`, by connectivity and ray-injectivity), a wire vertex in every
saturated one (`cutUnion_exists_wire`), and a factor's vertex iff the factor has a star
(`cutUnion_exists_factor_iff`). -/
theorem cutUnionVertices_holds : cutUnionVertices := by
  intro b ρ₀ ρ₁ f g hρ hf hg δ hsat
  have slot := fun v => cutUnion_slot_cases (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (f := f) (g := g)
    (δ.map.vertexDefined v)
  refine ⟨fun v => ?_, cutUnion_exists_wire hρ hf hg hsat, fun w w' hw hw' => ?_,
    fun v v' hv hv' => ?_, fun v v' hv hv' => ?_, (cutUnion_exists_factor_iff hρ hf hg hsat).1,
    (cutUnion_exists_factor_iff hρ hf hg hsat).2⟩
  · rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨h4, -⟩ | h | ⟨h1, -⟩
    · exact .inl h4
    · exact .inr (.inl h)
    · exact .inr (.inr h1)
  · exact cutUnion_vertex_eq_of_slot hρ hf hg δ (by rw [(slot w).2.1.mpr hw, (slot w').2.1.mpr hw'])
  · exact cutUnion_vertex_eq_of_slot hρ hf hg δ (by rw [(slot v).1.mpr hv, (slot v').1.mpr hv'])
  · exact cutUnion_vertex_eq_of_slot hρ hf hg δ
      (by rw [(slot v).2.2.mpr hv, (slot v').2.2.mpr hv'])

/-- **Three equivalent conditions on a saturated diagram of the cut union** (H3c.1 (ii); generated;
ledger G1.comp, given S0.exec; the statement `cutUnionDischarge`): all three slots iff both
external ports are free (`cutUnion_freeInput_iff`, `cutUnion_freeOutput_iff`) iff the cut is
discharged (`cutUnion_cutDischarged_iff`), each iff both factors have a star
(`cutUnion_exists_factor_iff`). -/
theorem cutUnionDischarge_holds : cutUnionDischarge := by
  intro b ρ₀ ρ₁ f g hρ hf hg δ hsat
  have hw := cutUnion_exists_wire hρ hf hg hsat
  have hin := cutUnion_freeInput_iff hρ hf hg δ
  have hout := cutUnion_freeOutput_iff hρ hf hg δ
  have hD := cutUnion_cutDischarged_iff hρ hf hg hsat
  have hex := cutUnion_exists_factor_iff hρ hf hg hsat
  refine ⟨?_, ?_, ?_⟩
  · rw [hin, hout]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hw, h.2⟩⟩
  · rw [hin, hout, hD]
  · rw [hD, hex.1, hex.2]

/-! ## Diagram classes of the cut union: isomorphism by stars, correctness, witnesses -/

section Classes

variable {X : RawConstellation signature} {R : LinkRelation}

/-- **The stars of a diagram's vertices are exactly those of `l`** (support; ledger S0.psh): every
vertex is at a star of `l`, and every star of `l` is at a vertex. -/
def LinkDiagram.VertexStars (δ : LinkDiagram X R) (l : List Nat) : Prop :=
  (∀ v, δ.map.vertex v ∈ l) ∧ ∀ k ∈ l, ∃ v, δ.map.vertex v = k

/-- **Isomorphic diagrams have the same stars** (support; ledger S0.psh): the vertex bijection keeps
the star at each vertex. -/
theorem LinkDiagram.IsoRel.vertexStars_iff {δ ε : LinkDiagram X R} (h : δ.IsoRel ε)
    (l : List Nat) : δ.VertexStars l ↔ ε.VertexStars l := by
  obtain ⟨i⟩ := h
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun v' => ?_, fun k hk => ?_⟩
    · have := h₁ (i.vertex.backward v')
      rwa [i.starLabel, i.vertex.rightInv] at this
    · obtain ⟨v, hv⟩ := h₂ k hk
      exact ⟨i.vertex.forward v, by rw [← i.starLabel]; exact hv⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun v => ?_, fun k hk => ?_⟩
    · rw [i.starLabel]
      exact h₁ _
    · obtain ⟨v', hv'⟩ := h₂ k hk
      exact ⟨i.vertex.backward v', by rw [i.starLabel, i.vertex.rightInv]; exact hv'⟩

/-- **Two diagrams are isomorphic when a vertex bijection keeping stars carries edges onto edges**
(support; ledger S0.psh): if every edge's ends, carried by the bijection, are the ends of an edge
of the other diagram, and every edge of the other diagram so arises, then the two are in one
diagram class. The edge bijection is chosen (`Classical.choose`); it is inverse to the chosen
converse by ray-injectivity: an edge is fixed by any one of its ends. -/
theorem LinkDiagram.isoRel_of_vertexBijection {δ ε : LinkDiagram X R}
    (V : IndexBijection (Fin δ.graph.vertexCount) (Fin ε.graph.vertexCount))
    (hV : ∀ v, δ.map.vertex v = ε.map.vertex (V.forward v))
    (hE : ∀ e, ∃ e', SameUndirectedLink (mapRayPort V (δ.map.endPort e false))
      (mapRayPort V (δ.map.endPort e true)) (ε.map.endPort e' false) (ε.map.endPort e' true))
    (hE' : ∀ e', ∃ e, SameUndirectedLink (mapRayPort V (δ.map.endPort e false))
      (mapRayPort V (δ.map.endPort e true)) (ε.map.endPort e' false) (ε.map.endPort e' true)) :
    δ.IsoRel ε := by
  have hinj : ∀ r r' : RayPort δ.graph, mapRayPort V r = mapRayPort V r' → r = r' := by
    intro r r' h
    have hv := congrArg (fun x : RayPort ε.graph => V.backward x.vertex) h
    simp only [mapRayPort, V.leftInv] at hv
    have hp : (mapRayPort V r).position = (mapRayPort V r').position :=
      congrArg RayPort.position h
    exact RayPort.ext hv hp
  -- an end of a carried link is an end of the link it is carried onto, and conversely
  have endOf : ∀ {a b c d : RayPort ε.graph} (x : RayPort ε.graph), SameUndirectedLink a b c d →
      (x = c ∨ x = d) → x = a ∨ x = b := by
    intro a b c d x h hx
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with rfl | rfl <;> simp
  have endOf' : ∀ {a b c d : RayPort ε.graph} (x : RayPort ε.graph), SameUndirectedLink a b c d →
      (x = a ∨ x = b) → x = c ∨ x = d := by
    intro a b c d x h hx
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with rfl | rfl <;> simp
  let fw : Fin δ.graph.edgeCount → Fin ε.graph.edgeCount := fun e => Classical.choose (hE e)
  let bw : Fin ε.graph.edgeCount → Fin δ.graph.edgeCount := fun e' => Classical.choose (hE' e')
  have hfw := fun e => Classical.choose_spec (hE e)
  have hbw := fun e' => Classical.choose_spec (hE' e')
  have left : ∀ e, bw (fw e) = e := by
    intro e
    have h₁ := endOf' (mapRayPort V (δ.map.endPort e false)) (hfw e) (.inl rfl)
    have h₂ := endOf _ (hbw (fw e)) h₁
    rcases h₂ with h | h
    · exact (δ.rayInjective _ _ _ _ (hinj _ _ h)).1.symm
    · exact (δ.rayInjective _ _ _ _ (hinj _ _ h)).1.symm
  have right : ∀ e', fw (bw e') = e' := by
    intro e'
    have h₁ := endOf (ε.map.endPort e' false) (hbw e') (.inl rfl)
    have h₂ := endOf' _ (hfw (bw e')) h₁
    rcases h₂ with h | h
    · exact (ε.rayInjective _ _ _ _ h).1.symm
    · exact (ε.rayInjective _ _ _ _ h).1.symm
  exact ⟨⟨V, ⟨fw, bw, left, right⟩, hV, hfw⟩⟩

/-- **Two ends matched crosswise give one undirected link** (support; no ledger item): if the end
`c` of one link is the end `c'` of another, and the other ends match too, the two links are the
same up to orientation. -/
theorem sameUndirectedLink_of_ends {α : Type} {A B : Bool → α} {c c' : Bool} (h₁ : A c = B c')
    (h₂ : A (!c) = B (!c')) : SameUndirectedLink (A false) (A true) (B false) (B true) := by
  cases c <;> cases c'
  · exact .inl ⟨h₁, h₂⟩
  · exact .inr ⟨h₁, h₂⟩
  · exact .inr ⟨h₂, h₁⟩
  · exact .inl ⟨h₂, h₁⟩

/-- **A solution equates the payloads at an edge's two ends** (support; ledger S0.psh): for two
site rays at one site with plain payloads, the edge's equation is the equation of the payloads,
each under its vertex's substitution, in either orientation. -/
theorem LinkDiagram.subst_eq_of_solves (δ : LinkDiagram X R)
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature} (hξ : δ.Solves ξ)
    (e : Fin δ.graph.edgeCount) (c : Bool) {b₁ b₂ : Bool} {ℓ : StableSite}
    {t u : Term signature} (ht : PlainTerm t) (hu : PlainTerm u)
    (h₁ : X.rayRef (δ.map.vertex (δ.map.endPort e c).vertex) (δ.map.endPort e c).position =
      some (LocalisedStellar.siteRay b₁ ℓ t))
    (h₂ : X.rayRef (δ.map.vertex (δ.map.endPort e (!c)).vertex) (δ.map.endPort e (!c)).position =
      some (LocalisedStellar.siteRay b₂ ℓ u)) :
    Term.subst (ξ (δ.map.endPort e c).vertex) t =
      Term.subst (ξ (δ.map.endPort e (!c)).vertex) u := by
  have hE := δ.edgeHolds_iff_endTerm.mp (hξ e)
  have r₁ : δ.endRay e c = LocalisedStellar.siteRay b₁ ℓ t :=
    Option.some.inj ((δ.rayRef_endPort e c).symm.trans h₁)
  have r₂ : δ.endRay e (!c) = LocalisedStellar.siteRay b₂ ℓ u :=
    Option.some.inj ((δ.rayRef_endPort e (!c)).symm.trans h₂)
  have key : δ.endTerm ξ e c = δ.endTerm ξ e (!c) := by
    cases c
    · exact hE
    · exact hE.symm
  unfold LinkDiagram.endTerm at key
  rw [r₁, r₂] at key
  exact subst_eq_of_underlying_siteRay ht hu key

end Classes

section UnionClasses

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation} {f g : RawConstellation signature}

/-- **A factor's cut ray is used, by an edge to the wire** (support; ledger S0.exec; H3c.1: "each
factor's cut port … must be used by static saturation"): in a saturated diagram, the cut ray of a
vertex off the wire ends an edge whose other end is the wire's port `0` for an `f` star and `1`
for a `g` star. -/
theorem cutUnion_cutRay_used (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) {x : Fin δ.graph.vertexCount} (hx : δ.map.vertex x ≠ 2) {p : Nat}
    {c : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex x) p =
      some (LocalisedStellar.siteRay c ℓ t)) (hℓ : ℓ = rootSite 2 ∨ ℓ = rootSite 3) :
    ∃ (e : Fin δ.graph.edgeCount) (c' : Bool), δ.map.endPort e c' = ⟨x, p⟩ ∧
      δ.map.vertex (δ.map.endPort e (!c')).vertex = 2 ∧
      (δ.map.endPort e (!c')).position = if δ.map.vertex x % 4 = 0 then 0 else 1 := by
  obtain ⟨e, c', he⟩ := hsat ⟨x, p⟩ (cutUnion_linkable_cutRay hρ hf hg δ hx hr hℓ)
  have hne : δ.map.vertex (δ.map.endPort e c').vertex ≠ 2 := by rw [he]; exact hx
  obtain ⟨hw, hcase⟩ := cutUnion_factor_end hρ hf hg δ e c' hne
  have hv : (δ.map.endPort e c').vertex = x := congrArg RayPort.vertex he
  rw [hv] at hcase
  refine ⟨e, c', he, hw, ?_⟩
  rcases hcase with ⟨hp, h4, -⟩ | ⟨hp, h1, -⟩
  · rw [hp, ite_eq_left h4]
  · rw [hp, ite_eq_right (show ¬ δ.map.vertex x % 4 = 0 by omega)]

/-- **Every edge, read from its wire end** (support; ledger S0.exec): `cutUnion_edge_cases`, with
the wire's port named by the slot of the other end, a cut ray off the wire. -/
theorem cutUnion_edge_ends (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    (e : Fin δ.graph.edgeCount) :
    ∃ c : Bool, δ.map.vertex (δ.map.endPort e c).vertex = 2 ∧
      δ.map.vertex (δ.map.endPort e (!c)).vertex ≠ 2 ∧
      (δ.map.endPort e c).position =
        (if δ.map.vertex (δ.map.endPort e (!c)).vertex % 4 = 0 then 0 else 1) ∧
      ∃ (cc : Bool) (ℓ : StableSite) (t : Term signature),
        (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e (!c)).vertex)
          (δ.map.endPort e (!c)).position = some (LocalisedStellar.siteRay cc ℓ t) ∧
        (ℓ = rootSite 2 ∨ ℓ = rootSite 3) := by
  obtain ⟨c, hc, hcase⟩ := cutUnion_edge_cases hρ hf hg δ e
  refine ⟨c, hc, ?_⟩
  rcases hcase with ⟨hp, h4, t, ht⟩ | ⟨hp, h1, u, hu⟩
  · exact ⟨by omega, by rw [hp, ite_eq_left h4], false, _, t, ht, .inl rfl⟩
  · exact ⟨by omega, by rw [hp, ite_eq_right (show ¬ _ % 4 = 0 by omega)], true, _, u, hu,
      .inr rfl⟩

/-- **Two saturated diagrams of the cut union are isomorphic iff they have the same star in each
slot** (support; ledger S0.exec): `SiteChain.isoRel_of_sameSlots` and
`SiteChain.sameSlots_of_isoRel`, without a site chain, so for factors that may be empty. The
vertex bijection matches the vertices slot by slot; each edge, a factor's cut ray to the wire, goes
to the edge at the same cut ray (`cutUnion_cutRay_used`). -/
theorem cutUnion_isoRel_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ δ' : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) (hsat' : δ'.Saturated) :
    δ.IsoRel δ' ↔ ∀ v v', oneCutSlot (δ.map.vertex v) = oneCutSlot (δ'.map.vertex v') →
      δ.map.vertex v = δ'.map.vertex v' := by
  constructor
  · rintro ⟨i⟩ v v' h
    rw [i.starLabel v] at h ⊢
    rw [cutUnion_vertex_eq_of_slot hρ hf hg δ' h]
  · intro hsame
    have slot := fun (d : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD) v =>
      cutUnion_slot_cases (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (f := f) (g := g) (d.map.vertexDefined v)
    have hex := cutUnion_exists_factor_iff hρ hf hg hsat
    have hex' := cutUnion_exists_factor_iff hρ hf hg hsat'
    have ex : ∀ v, ∃ v', δ'.map.vertex v' = δ.map.vertex v := by
      intro v
      rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨h4, -⟩ | h2 | ⟨h1, -⟩
      · obtain ⟨v', hv'⟩ := hex'.1.mpr (hex.1.mp ⟨v, h4⟩)
        exact ⟨v', (hsame v v' (by rw [(slot δ v).1.mpr h4, (slot δ' v').1.mpr hv'])).symm⟩
      · obtain ⟨w', hw'⟩ := cutUnion_exists_wire hρ hf hg hsat'
        exact ⟨w', hw'.trans h2.symm⟩
      · obtain ⟨v', hv'⟩ := hex'.2.mpr (hex.2.mp ⟨v, h1⟩)
        exact ⟨v', (hsame v v' (by rw [(slot δ v).2.2.mpr h1, (slot δ' v').2.2.mpr hv'])).symm⟩
    have ex' : ∀ v', ∃ v, δ.map.vertex v = δ'.map.vertex v' := by
      intro v'
      rcases compositeUnion_isSome (δ'.map.vertexDefined v') with ⟨h4, -⟩ | h2 | ⟨h1, -⟩
      · obtain ⟨v, hv⟩ := hex.1.mpr (hex'.1.mp ⟨v', h4⟩)
        exact ⟨v, hsame v v' (by rw [(slot δ v).1.mpr hv, (slot δ' v').1.mpr h4])⟩
      · obtain ⟨w, hw⟩ := cutUnion_exists_wire hρ hf hg hsat
        exact ⟨w, hw.trans h2.symm⟩
      · obtain ⟨v, hv⟩ := hex.2.mpr (hex'.2.mp ⟨v', h1⟩)
        exact ⟨v, hsame v v' (by rw [(slot δ v).2.2.mpr hv, (slot δ' v').2.2.mpr h1])⟩
    let V : IndexBijection (Fin δ.graph.vertexCount) (Fin δ'.graph.vertexCount) :=
      { forward := fun v => Classical.choose (ex v)
        backward := fun v' => Classical.choose (ex' v')
        leftInv := fun v => cutUnion_vertex_eq_of_slot hρ hf hg δ (by
          rw [Classical.choose_spec (ex' _), Classical.choose_spec (ex v)])
        rightInv := fun v' => cutUnion_vertex_eq_of_slot hρ hf hg δ' (by
          rw [Classical.choose_spec (ex _), Classical.choose_spec (ex' v')]) }
    have hV : ∀ v, δ.map.vertex v = δ'.map.vertex (V.forward v) :=
      fun v => (Classical.choose_spec (ex v)).symm
    -- two wire vertices of `δ'` are one
    have wire' : ∀ y y', δ'.map.vertex y = 2 → δ'.map.vertex y' = 2 → y = y' :=
      fun y y' hy hy' => cutUnion_vertex_eq_of_slot hρ hf hg δ' (by rw [hy, hy'])
    refine LinkDiagram.isoRel_of_vertexBijection V hV (fun e => ?_) (fun e' => ?_)
    · obtain ⟨c, hc, hx, hpos, cc, ℓ, t, hr, hℓ⟩ := cutUnion_edge_ends hρ hf hg δ e
      have hx' : δ'.map.vertex (V.forward (δ.map.endPort e (!c)).vertex) ≠ 2 := by
        rw [← hV]; exact hx
      have hr' := hr
      rw [hV] at hr'
      obtain ⟨e', c', he', hw', hpos'⟩ := cutUnion_cutRay_used hρ hf hg hsat' hx' hr' hℓ
      refine ⟨e', sameUndirectedLink_of_ends (A := fun b' => mapRayPort V (δ.map.endPort e b'))
        (B := δ'.map.endPort e') (c := !c) (c' := c') ?_ ?_⟩
      · exact he'.symm
      · show mapRayPort V (δ.map.endPort e (!!c)) = δ'.map.endPort e' (!c')
        rw [Bool.not_not]
        refine RayPort.ext (wire' _ _ (by
          show δ'.map.vertex (V.forward (δ.map.endPort e c).vertex) = 2
          rw [← hV]; exact hc) hw') ?_
        show (δ.map.endPort e c).position = _
        rw [hpos, hpos', ← hV]
    · obtain ⟨c, hc, hx, hpos, cc, ℓ, t, hr, hℓ⟩ := cutUnion_edge_ends hρ hf hg δ' e'
      have hb : δ'.map.vertex (V.forward (V.backward (δ'.map.endPort e' (!c)).vertex)) =
          δ'.map.vertex (δ'.map.endPort e' (!c)).vertex := by rw [V.rightInv]
      have hx₀ : δ.map.vertex (V.backward (δ'.map.endPort e' (!c)).vertex) ≠ 2 := by
        rw [hV, hb]; exact hx
      have hr₀ : (compositeUnion b ρ₀ ρ₁ f g).rayRef
          (δ.map.vertex (V.backward (δ'.map.endPort e' (!c)).vertex))
          (δ'.map.endPort e' (!c)).position = some (LocalisedStellar.siteRay cc ℓ t) := by
        rw [hV, hb]; exact hr
      obtain ⟨e₀, c₀, he₀, hw₀, hpos₀⟩ := cutUnion_cutRay_used hρ hf hg hsat hx₀ hr₀ hℓ
      refine ⟨e₀, sameUndirectedLink_of_ends (A := fun b' => mapRayPort V (δ.map.endPort e₀ b'))
        (B := δ'.map.endPort e') (c := c₀) (c' := !c) ?_ ?_⟩
      · show mapRayPort V (δ.map.endPort e₀ c₀) = _
        rw [he₀]
        exact RayPort.ext (V.rightInv _) rfl
      · show mapRayPort V (δ.map.endPort e₀ (!c₀)) = δ'.map.endPort e' (!!c)
        rw [Bool.not_not]
        refine RayPort.ext (wire' _ _ (by
          show δ'.map.vertex (V.forward (δ.map.endPort e₀ (!c₀)).vertex) = 2
          rw [← hV]; exact hw₀) hc) ?_
        show (δ.map.endPort e₀ (!c₀)).position = _
        rw [hpos₀, hpos, hV, hb]

/-- **Saturated diagrams with the same stars are isomorphic** (support; ledger S0.exec), when the
stars are in distinct slots (`cutUnion_isoRel_iff`). -/
theorem cutUnion_isoRel_of_vertexStars (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ δ' : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) (hsat' : δ'.Saturated) {l : List Nat}
    (hl : ∀ x ∈ l, ∀ y ∈ l, oneCutSlot x = oneCutSlot y → x = y) (h : δ.VertexStars l)
    (h' : δ'.VertexStars l) : δ.IsoRel δ' :=
  (cutUnion_isoRel_iff hρ hf hg hsat hsat').mpr fun v v' hvv => hl _ (h.1 v) _ (h'.1 v') hvv

/-- **A correct saturated diagram with both factors' vertices solves their payloads together**
(support; ledger S0.exec; H3c.1: "A complete path is correct iff its two middle closed values are
equal"): `f`'s output payload `t` at its cut ray and `g`'s input payload `u` at its cut ray unify,
their variables apart, since a solution equates both with the wire's `X`. -/
theorem cutUnion_unifiable_of_correct (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) (hcor : δ.Correct) {v₀ v₂ : Fin δ.graph.vertexCount} {p q : Nat}
    {t u : Term signature} (hv₀ : δ.map.vertex v₀ % 4 = 0) (hv₂ : δ.map.vertex v₂ % 2 = 1)
    (ht : (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v₀) p =
      some (LocalisedStellar.siteRay false (rootSite 2) t))
    (hu : (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v₂) q =
      some (LocalisedStellar.siteRay true (rootSite 3) u)) :
    LocalisedStellar.Unifiable t u := by
  obtain ⟨ξ, hξ⟩ := δ.solves_of_correct hcor
  obtain ⟨e₁, c₁, he₁, hw₁, hp₁⟩ := cutUnion_cutRay_used hρ hf hg hsat (by omega) ht (.inl rfl)
  obtain ⟨e₂, c₂, he₂, hw₂, hp₂⟩ := cutUnion_cutRay_used hρ hf hg hsat (by omega) hu (.inr rfl)
  rw [ite_eq_left hv₀] at hp₁
  rw [ite_eq_right (show ¬ δ.map.vertex v₂ % 4 = 0 by omega)] at hp₂
  have hw : (δ.map.endPort e₁ (!c₁)).vertex = (δ.map.endPort e₂ (!c₂)).vertex :=
    cutUnion_vertex_eq_of_slot hρ hf hg δ (by rw [hw₁, hw₂])
  have hpt := (cutUnion_siteRay_cases hρ hf hg ht).1
  have hpu := (cutUnion_siteRay_cases hρ hf hg hu).1
  have e₁eq := δ.subst_eq_of_solves hξ e₁ c₁ hpt (.var 0)
    (by rw [he₁]; exact ht) (by rw [hp₁, hw₁]; exact compositeUnion_rayRef_wire_zero)
  have e₂eq := δ.subst_eq_of_solves hξ e₂ c₂ hpu (.var 0)
    (by rw [he₂]; exact hu) (by rw [hp₂, hw₂]; exact compositeUnion_rayRef_wire_one)
  rw [he₁] at e₁eq
  rw [he₂, ← hw] at e₂eq
  exact ⟨ξ v₀, ξ v₂, e₁eq.trans e₂eq.symm⟩

/-- **A saturation criterion for diagrams of the cut union** (support; ledger S0.exec): a diagram
is saturated when every cut ray off the wire is used, and the wire's port `0` when `f` has a star,
its port `1` when `g` has one (`cutUnion_linkable_cases`). -/
theorem cutUnion_saturated_of (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    (hcut : ∀ (v : Fin δ.graph.vertexCount) (p : Nat) (c : Bool) (ℓ : StableSite)
      (t : Term signature), δ.map.vertex v ≠ 2 →
      (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay c ℓ t) → (ℓ = rootSite 2 ∨ ℓ = rootSite 3) →
      δ.PortUsed v p)
    (hw₀ : ∀ w, δ.map.vertex w = 2 → (∃ k, Occurs f k) → δ.PortUsed w 0)
    (hw₁ : ∀ w, δ.map.vertex w = 2 → (∃ j, Occurs g j) → δ.PortUsed w 1) : δ.Saturated := by
  rintro ⟨v, p⟩ hP
  rcases cutUnion_linkable_cases hρ hf hg δ hP with ⟨t, ht⟩ | ⟨u, hu⟩ | ⟨h2, rfl, hk⟩ |
      ⟨h2, rfl, hj⟩
  · have h4 := (cutUnion_siteRay_cases hρ hf hg ht).2
    exact hcut v p false _ t (by
      rcases h4 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      all_goals first | exact absurd h (by decide) | omega) ht (.inl rfl)
  · have h1 := (cutUnion_siteRay_cases hρ hf hg hu).2
    exact hcut v p true _ u (by
      rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
      all_goals first | exact absurd h (by decide) | omega) hu (.inr rfl)
  · exact hw₀ v h2 hk
  · exact hw₁ v h2 hj

/-- **The bare wire** (support; ledger S0.exec; H3c.1: "if m=n=0, the singleton wire"): with both
factors empty, the wire alone is a correct saturated diagram, with no equation and no linkable
port. -/
theorem cutUnion_wire_witness (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (hfe : ∀ k, ¬ Occurs f k) (hge : ∀ j, ¬ Occurs g j) :
    (LinkDiagram.single (compositeUnion b ρ₀ ρ₁ f g) DualD 2
        compositeUnion_isSome_wire).CorrectSaturated ∧
      (LinkDiagram.single (compositeUnion b ρ₀ ρ₁ f g) DualD 2
        compositeUnion_isSome_wire).VertexStars [2] := by
  refine ⟨⟨LinkDiagram.single_correct _ _, cutUnion_saturated_of hρ hf hg _
    (fun _ _ _ _ _ hv _ _ => absurd rfl hv) (fun _ _ ⟨k, hk⟩ => absurd hk (hfe k))
    (fun _ _ ⟨j, hj⟩ => absurd hj (hge j))⟩, fun _ => List.mem_singleton.mpr rfl,
    fun k hk => ⟨⟨0, Nat.one_pos⟩, (List.mem_singleton.mp hk).symm⟩⟩

/-- **An `f`–wire path** (support; ledger S0.exec; H3c.1: "if n=0<m, the m f–wire paths … Each
incomplete path is correct by assigning the wire its attached … value"): with `g` empty, a star `k`
of `f` linked by its cut ray to the wire's port `0` is a correct saturated diagram, the wire's
variable sent to `f`'s output payload. -/
theorem cutUnion_firstLink_witness (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (hge : ∀ j, ¬ Occurs g j) {k : Nat} (hk : Occurs f k) :
    ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD,
      δ.CorrectSaturated ∧ δ.VertexStars [4 * k, 2] := by
  obtain ⟨-, p, t, hp⟩ := cutUnion_first_rays (b := b) (g := g) hρ hf hk
  have ht := (cutUnion_siteRay_cases hρ hf hg hp).1
  obtain ⟨r₁, hr₁, hv₁⟩ := RawConstellation.exists_ray_of_rayRef hp
  obtain ⟨r₂, hr₂, hv₂⟩ := RawConstellation.exists_ray_of_rayRef
    (compositeUnion_rayRef_wire_zero (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (f := f) (g := g))
  have hd : DualD r₁.value r₂.value := by
    rw [hv₁, hv₂]
    exact (LocalisedStellar.dual_siteRay_iff ht (.var 0)).mpr
      ⟨rfl, rfl, (LocalisedStellar.unifiable_X t).symm⟩
  let δ := LinkDiagram.ofLink r₁ r₂ hd
  have hvx : ∀ v, δ.map.vertex v = if v.val = 0 then 4 * k else 2 := fun _ => rfl
  have hlt : ∀ v : Fin δ.graph.vertexCount, v.val < 2 := fun v => v.isLt
  refine ⟨δ, ⟨?_, ?_⟩, ⟨fun v => ?_, fun x hx => ?_⟩⟩
  · let ξ : Fin δ.graph.vertexCount → Nat → Term signature :=
      fun v => if v.val = 0 then fun x => .var x else fun _ => t
    refine δ.correct_of_solves (ξ := ξ) fun e => ?_
    have hs : ξ (δ.graph.source e) = fun x => .var x := rfl
    have hT : ξ (δ.graph.target e) = fun _ => t := rfl
    have hl : (δ.map.edge e).left.value = r₁.value := rfl
    have hr : (δ.map.edge e).right.value = r₂.value := rfl
    show Term.subst (ξ (δ.graph.source e)) (Term.underlying (δ.map.edge e).left.value) =
      Term.subst (ξ (δ.graph.target e)) (Term.underlying (δ.map.edge e).right.value)
    rw [hs, hT, hl, hr, hv₁, hv₂, LocalisedStellar.subst_underlying_siteRay _ _ _ ht,
      LocalisedStellar.subst_underlying_siteRay _ _ _ (show PlainTerm X from .var 0),
      Term.subst_var]
    rfl
  · refine cutUnion_saturated_of hρ hf hg δ (fun v p' c ℓ t' hv hr hℓ => ?_)
      (fun w hw _ => ?_) (fun _ _ ⟨j, hj⟩ => absurd hj (hge j))
    · by_cases h0 : v.val = 0
      · rw [hvx, ite_eq_left h0] at hr hv
        obtain ⟨-, hcases⟩ := cutUnion_siteRay_cases hρ hf hg hr
        have hcp : c = false ∧ ℓ = rootSite 2 := by
          rcases hcases with ⟨rfl, -, -⟩ | ⟨-, -, h⟩ | ⟨rfl, rfl, -⟩ | ⟨-, -, h, -⟩ |
              ⟨-, -, h, -⟩ | ⟨-, -, h⟩
          · rcases hℓ with h₁ | h₁ <;> exact absurd h₁ (by decide)
          · omega
          · exact ⟨rfl, rfl⟩
          · omega
          · omega
          · omega
        obtain ⟨rfl, rfl⟩ := hcp
        obtain rfl := cutUnion_ray_unique hf hg hr hp
        exact ⟨⟨0, Nat.one_pos⟩, false, RayPort.ext (Fin.ext h0.symm) hr₁⟩
      · exact absurd (by rw [hvx, ite_eq_right h0]) hv
    · by_cases h0 : w.val = 0
      · rw [hvx, ite_eq_left h0] at hw
        omega
      · exact ⟨⟨0, Nat.one_pos⟩, true, RayPort.ext
          (Fin.ext (show (1 : Nat) = w.val by have := hlt w; omega)) hr₂⟩
  · rw [hvx]
    split <;> simp
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨⟨0, Nat.zero_lt_two⟩, rfl⟩
    · exact ⟨⟨1, Nat.one_lt_two⟩, (List.mem_singleton.mp hx).symm⟩

/-- **A solution of a diagram of the cut union, kind by kind** (support; ledger S0.exec; H3c.1:
"Each incomplete path is correct by assigning the wire its attached closed value; singleton wire
has no equation"): if `α` sends every `f` star's cut payload to `m`, and `β` every `g` star's,
then `α` at the `f` vertices, the constant `m` at the wire and `β` at the `g` vertices solve every
edge, each equating a cut payload with the wire's `X`. -/
theorem cutUnion_solves_of (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    (α β : Nat → Term signature) (m : Term signature)
    (hF : ∀ (v : Fin δ.graph.vertexCount) (p : Nat) (t : Term signature),
      δ.map.vertex v % 4 = 0 → (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay false (rootSite 2) t) → Term.subst α t = m)
    (hG : ∀ (v : Fin δ.graph.vertexCount) (q : Nat) (u : Term signature),
      δ.map.vertex v % 2 = 1 → (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) q =
        some (LocalisedStellar.siteRay true (rootSite 3) u) → Term.subst β u = m) :
    δ.Solves fun v => if δ.map.vertex v % 4 = 0 then α else
      if δ.map.vertex v = 2 then fun _ => m else β := by
  intro e
  rw [LinkDiagram.edgeHolds_iff_endTerm]
  obtain ⟨c, hc, hcase⟩ := cutUnion_edge_cases hρ hf hg δ e
  have hξw : (if δ.map.vertex (δ.map.endPort e c).vertex % 4 = 0 then α else
      if δ.map.vertex (δ.map.endPort e c).vertex = 2 then fun _ => m else β) = fun _ => m := by
    rw [hc]
    rfl
  have ray : ∀ (bb : Bool) {x : Term signature},
      (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e bb).vertex)
        (δ.map.endPort e bb).position = some x → δ.endRay e bb = x :=
    fun bb _ h => Option.some.inj ((δ.rayRef_endPort e bb).symm.trans h)
  have key : δ.endTerm (fun v => if δ.map.vertex v % 4 = 0 then α else
      if δ.map.vertex v = 2 then fun _ => m else β) e c =
      δ.endTerm (fun v => if δ.map.vertex v % 4 = 0 then α else
        if δ.map.vertex v = 2 then fun _ => m else β) e (!c) := by
    unfold LinkDiagram.endTerm
    dsimp only
    rcases hcase with ⟨hp, h4, t, ht⟩ | ⟨hp, h1, u, hu⟩
    · have hpt := (cutUnion_siteRay_cases hρ hf hg ht).1
      rw [hξw, ray c (by rw [hc, hp]; exact compositeUnion_rayRef_wire_zero), ray (!c) ht,
        ite_eq_left h4,
        LocalisedStellar.subst_underlying_siteRay _ _ _ (show PlainTerm X from .var 0),
        LocalisedStellar.subst_underlying_siteRay _ _ _ hpt, hF _ _ t h4 ht]
      rfl
    · have hpu := (cutUnion_siteRay_cases hρ hf hg hu).1
      rw [hξw, ray c (by rw [hc, hp]; exact compositeUnion_rayRef_wire_one), ray (!c) hu,
        ite_eq_right (show ¬ _ % 4 = 0 by omega), ite_eq_right (show ¬ _ = 2 by omega),
        LocalisedStellar.subst_underlying_siteRay _ _ _ (show PlainTerm X from .var 0),
        LocalisedStellar.subst_underlying_siteRay _ _ _ hpu, hG _ _ u h1 hu]
      rfl
  cases c
  · exact key
  · exact key.symm

/-- **A wire–`g` path** (support; ledger S0.exec; H3c.1: "if m=0<n, they are the n wire–g paths"):
with `f` empty, the wire's port `1` linked to the cut ray of a star `j` of `g` is a correct
saturated diagram, the wire's variable sent to `g`'s input payload. -/
theorem cutUnion_secondLink_witness (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (hfe : ∀ k, ¬ Occurs f k) {j : Nat} (hj : Occurs g j) :
    ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD,
      δ.CorrectSaturated ∧ δ.VertexStars [2, 2 * j + 1] := by
  obtain ⟨⟨q, u, hq⟩, -⟩ := cutUnion_second_rays (b := b) (f := f) hρ hg hj
  have hu := (cutUnion_siteRay_cases hρ hf hg hq).1
  obtain ⟨r₁, hr₁, hv₁⟩ := RawConstellation.exists_ray_of_rayRef
    (compositeUnion_rayRef_wire_one (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (f := f) (g := g))
  obtain ⟨r₂, hr₂, hv₂⟩ := RawConstellation.exists_ray_of_rayRef hq
  have hd : DualD r₁.value r₂.value := by
    rw [hv₁, hv₂]
    exact (LocalisedStellar.dual_siteRay_iff (.var 0) hu).mpr
      ⟨rfl, rfl, LocalisedStellar.unifiable_X u⟩
  let δ := LinkDiagram.ofLink r₁ r₂ hd
  have hvx : ∀ v, δ.map.vertex v = if v.val = 0 then 2 else 2 * j + 1 := fun _ => rfl
  have hlt : ∀ v : Fin δ.graph.vertexCount, v.val < 2 := fun v => v.isLt
  -- the one cut ray off the wire is `g`'s, at `q`
  have only : ∀ (v : Fin δ.graph.vertexCount) (p' : Nat) (c : Bool) (ℓ : StableSite)
      (t' : Term signature), δ.map.vertex v ≠ 2 →
      (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p' =
        some (LocalisedStellar.siteRay c ℓ t') → (ℓ = rootSite 2 ∨ ℓ = rootSite 3) →
      v.val = 1 ∧ p' = q ∧ t' = u := by
    intro v p' c ℓ t' hv hr hℓ
    have h1 : v.val = 1 := by
      by_cases h0 : v.val = 0
      · exact absurd (by rw [hvx, ite_eq_left h0]) hv
      · have := hlt v; omega
    rw [hvx, ite_eq_right (show ¬ v.val = 0 by omega)] at hr
    obtain ⟨-, hcases⟩ := cutUnion_siteRay_cases hρ hf hg hr
    have hcp : c = true ∧ ℓ = rootSite 3 := by
      rcases hcases with ⟨-, -, h⟩ | ⟨rfl, -, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ |
          ⟨rfl, rfl, -⟩
      · omega
      · rcases hℓ with h₁ | h₁ <;> exact absurd h₁ (by decide)
      · omega
      · omega
      · omega
      · exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hcp
    obtain rfl := cutUnion_ray_unique hf hg hr hq
    exact ⟨h1, rfl, (LocalisedStellar.siteRay_inj (Option.some.inj (hr.symm.trans hq))).2.2⟩
  refine ⟨δ, ⟨δ.correct_of_solves (cutUnion_solves_of hρ hf hg δ (fun x => .var x)
    (fun x => .var x) u (fun v _ _ h4 _ => ?_) (fun v q' u' h1 hr => ?_)), ?_⟩, ⟨fun v => ?_,
    fun x hx => ?_⟩⟩
  · exfalso
    by_cases h0 : v.val = 0
    · rw [hvx, ite_eq_left h0] at h4; cases h4
    · rw [hvx, ite_eq_right h0] at h4; omega
  · obtain ⟨-, rfl, rfl⟩ := only v q' true _ u' (by omega) hr (.inr rfl)
    exact Term.subst_var _
  · refine cutUnion_saturated_of hρ hf hg δ (fun v p' c ℓ t' hv hr hℓ => ?_)
      (fun _ _ ⟨k, hk⟩ => absurd hk (hfe k)) (fun w hw _ => ?_)
    · obtain ⟨h1, rfl, -⟩ := only v p' c ℓ t' hv hr hℓ
      exact ⟨⟨0, Nat.one_pos⟩, true, RayPort.ext (Fin.ext (show (1 : Nat) = v.val from h1.symm))
        hr₂⟩
    · have h0 : w.val = 0 := by
        by_cases h0 : w.val = 0
        · exact h0
        · rw [hvx, ite_eq_right h0] at hw; omega
      exact ⟨⟨0, Nat.one_pos⟩, false, RayPort.ext (Fin.ext (show (0 : Nat) = w.val from h0.symm))
        hr₁⟩
  · rw [hvx]
    split <;> simp
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨⟨0, Nat.zero_lt_two⟩, rfl⟩
    · exact ⟨⟨1, Nat.one_lt_two⟩, (List.mem_singleton.mp hx).symm⟩

/-- **A complete path** (support; ledger S0.exec; H3c.1: "A complete path is correct iff its two
middle closed values are equal"): a star `k` of `f`, the wire and a star `j` of `g`, linked
through both cut rays, is a correct saturated diagram when the two cut payloads unify, their
variables apart; the converse is `cutUnion_unifiable_of_correct`. -/
theorem cutUnion_path_witness (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {k j p q : Nat} {t u : Term signature}
    (hp : (compositeUnion b ρ₀ ρ₁ f g).rayRef (4 * k) p =
      some (LocalisedStellar.siteRay false (rootSite 2) t))
    (hq : (compositeUnion b ρ₀ ρ₁ f g).rayRef (2 * j + 1) q =
      some (LocalisedStellar.siteRay true (rootSite 3) u))
    (hunif : LocalisedStellar.Unifiable t u) :
    ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD,
      δ.CorrectSaturated ∧ δ.VertexStars [4 * k, 2, 2 * j + 1] := by
  have ht := (cutUnion_siteRay_cases hρ hf hg hp).1
  have hu := (cutUnion_siteRay_cases hρ hf hg hq).1
  obtain ⟨r₁, hr₁, hv₁⟩ := RawConstellation.exists_ray_of_rayRef hp
  obtain ⟨r₂, hr₂, hv₂⟩ := RawConstellation.exists_ray_of_rayRef
    (compositeUnion_rayRef_wire_zero (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (f := f) (g := g))
  obtain ⟨s₂, hs₂, hw₂⟩ := RawConstellation.exists_ray_of_rayRef
    (compositeUnion_rayRef_wire_one (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (f := f) (g := g))
  obtain ⟨r₃, hr₃, hv₃⟩ := RawConstellation.exists_ray_of_rayRef hq
  have h₁ : DualD r₁.value r₂.value := by
    rw [hv₁, hv₂]
    exact (LocalisedStellar.dual_siteRay_iff ht (.var 0)).mpr
      ⟨rfl, rfl, (LocalisedStellar.unifiable_X t).symm⟩
  have h₂ : DualD s₂.value r₃.value := by
    rw [hw₂, hv₃]
    exact (LocalisedStellar.dual_siteRay_iff (.var 0) hu).mpr
      ⟨rfl, rfl, LocalisedStellar.unifiable_X u⟩
  let δ := LinkDiagram.ofPath r₁ r₂ s₂ r₃ h₁ h₂ (by rw [hr₂, hs₂]; decide)
  have hvx : ∀ v, δ.map.vertex v =
      if v.val = 0 then 4 * k else if v.val = 1 then 2 else 2 * j + 1 := fun _ => rfl
  have hlt : ∀ v : Fin δ.graph.vertexCount, v.val < 3 := fun v => v.isLt
  -- the cut rays off the wire are `f`'s at `p` and `g`'s at `q`
  have only : ∀ (v : Fin δ.graph.vertexCount) (p' : Nat) (c : Bool) (ℓ : StableSite)
      (t' : Term signature), δ.map.vertex v ≠ 2 →
      (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p' =
        some (LocalisedStellar.siteRay c ℓ t') → (ℓ = rootSite 2 ∨ ℓ = rootSite 3) →
      (v.val = 0 ∧ p' = p ∧ t' = t) ∨ (v.val = 2 ∧ p' = q ∧ t' = u) := by
    intro v p' c ℓ t' hv hr hℓ
    by_cases h0 : v.val = 0
    · rw [hvx, ite_eq_left h0] at hr
      obtain ⟨-, hcases⟩ := cutUnion_siteRay_cases hρ hf hg hr
      have hcp : c = false ∧ ℓ = rootSite 2 := by
        rcases hcases with ⟨rfl, -, -⟩ | ⟨-, -, h⟩ | ⟨rfl, rfl, -⟩ | ⟨-, -, h, -⟩ |
            ⟨-, -, h, -⟩ | ⟨-, -, h⟩
        · rcases hℓ with h₁ | h₁ <;> exact absurd h₁ (by decide)
        · omega
        · exact ⟨rfl, rfl⟩
        · omega
        · omega
        · omega
      obtain ⟨rfl, rfl⟩ := hcp
      obtain rfl := cutUnion_ray_unique hf hg hr hp
      exact .inl ⟨h0, rfl, (LocalisedStellar.siteRay_inj (Option.some.inj (hr.symm.trans hp))).2.2⟩
    · have h1 : v.val ≠ 1 := fun h1 => hv (by rw [hvx, ite_eq_right h0, ite_eq_left h1])
      rw [hvx, ite_eq_right h0, ite_eq_right h1] at hr
      obtain ⟨-, hcases⟩ := cutUnion_siteRay_cases hρ hf hg hr
      have hcp : c = true ∧ ℓ = rootSite 3 := by
        rcases hcases with ⟨-, -, h⟩ | ⟨rfl, -, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ |
            ⟨rfl, rfl, -⟩
        · omega
        · rcases hℓ with h₁ | h₁ <;> exact absurd h₁ (by decide)
        · omega
        · omega
        · omega
        · exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hcp
      obtain rfl := cutUnion_ray_unique hf hg hr hq
      exact .inr ⟨by have := hlt v; omega, rfl,
        (LocalisedStellar.siteRay_inj (Option.some.inj (hr.symm.trans hq))).2.2⟩
  obtain ⟨α, β, hαβ⟩ := hunif
  refine ⟨δ, ⟨δ.correct_of_solves (cutUnion_solves_of hρ hf hg δ α β (Term.subst α t)
    (fun v p' t' h4 hr => ?_) (fun v q' u' h1 hr => ?_)), ?_⟩, ⟨fun v => ?_, fun x hx => ?_⟩⟩
  · rcases only v p' false _ t' (by omega) hr (.inl rfl) with ⟨-, -, rfl⟩ | ⟨h2, -, -⟩
    · rfl
    · rw [hvx, ite_eq_right (show ¬ v.val = 0 by omega),
        ite_eq_right (show ¬ v.val = 1 by omega)] at h4
      omega
  · rcases only v q' true _ u' (by omega) hr (.inr rfl) with ⟨h0, -, -⟩ | ⟨-, -, rfl⟩
    · rw [hvx, ite_eq_left h0] at h1
      omega
    · exact hαβ.symm
  · refine cutUnion_saturated_of hρ hf hg δ (fun v p' c ℓ t' hv hr hℓ => ?_)
      (fun w hw _ => ?_) (fun w hw _ => ?_)
    · rcases only v p' c ℓ t' hv hr hℓ with ⟨h0, rfl, -⟩ | ⟨h2, rfl, -⟩
      · exact ⟨⟨0, Nat.zero_lt_two⟩, false,
          RayPort.ext (Fin.ext (show (0 : Nat) = v.val from h0.symm)) hr₁⟩
      · exact ⟨⟨1, Nat.one_lt_two⟩, true,
          RayPort.ext (Fin.ext (show (2 : Nat) = v.val from h2.symm)) hr₃⟩
    · have h1 : w.val = 1 := by
        by_cases h0 : w.val = 0
        · rw [hvx, ite_eq_left h0] at hw; omega
        · by_cases h1 : w.val = 1
          · exact h1
          · rw [hvx, ite_eq_right h0, ite_eq_right h1] at hw; omega
      exact ⟨⟨0, Nat.zero_lt_two⟩, true,
        RayPort.ext (Fin.ext (show (1 : Nat) = w.val from h1.symm)) hr₂⟩
    · have h1 : w.val = 1 := by
        by_cases h0 : w.val = 0
        · rw [hvx, ite_eq_left h0] at hw; omega
        · by_cases h1 : w.val = 1
          · exact h1
          · rw [hvx, ite_eq_right h0, ite_eq_right h1] at hw; omega
      exact ⟨⟨1, Nat.one_lt_two⟩, false,
        RayPort.ext (Fin.ext (show (1 : Nat) = w.val from h1.symm)) hs₂⟩
  · rw [hvx]
    split
    · simp
    · split <;> simp
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨⟨0, by show 0 < 3; decide⟩, rfl⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨⟨1, by show 1 < 3; decide⟩, rfl⟩
      · exact ⟨⟨2, by show 2 < 3; decide⟩, (List.mem_singleton.mp hx).symm⟩

/-- **The stars of a saturated diagram of the cut union** (support; ledger S0.exec): its `f` vertex
if `f` has a star, the wire, and its `g` vertex if `g` has one (`cutUnionVertices_holds`), the
four cases of H3c.1's count. -/
theorem cutUnion_vertexStars (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) :
    (∀ v₀ v₂, δ.map.vertex v₀ % 4 = 0 → δ.map.vertex v₂ % 2 = 1 →
        δ.VertexStars [δ.map.vertex v₀, 2, δ.map.vertex v₂]) ∧
      ((∀ j, ¬ Occurs g j) → ∀ v₀, δ.map.vertex v₀ % 4 = 0 →
        δ.VertexStars [δ.map.vertex v₀, 2]) ∧
      ((∀ k, ¬ Occurs f k) → ∀ v₂, δ.map.vertex v₂ % 2 = 1 →
        δ.VertexStars [2, δ.map.vertex v₂]) ∧
      ((∀ k, ¬ Occurs f k) → (∀ j, ¬ Occurs g j) → δ.VertexStars [2]) := by
  obtain ⟨hkind, ⟨w, hw⟩, -, huf, hug, hexf, hexg⟩ :=
    cutUnionVertices_holds b ρ₀ ρ₁ f g hρ hf hg δ hsat
  refine ⟨fun v₀ v₂ h₀ h₂ => ⟨fun v => ?_, fun x hx => ?_⟩, fun hge v₀ h₀ => ⟨fun v => ?_,
    fun x hx => ?_⟩, fun hfe v₂ h₂ => ⟨fun v => ?_, fun x hx => ?_⟩, fun hfe hge =>
    ⟨fun v => ?_, fun x hx => ?_⟩⟩
  · rcases hkind v with h4 | h2 | h1
    · rw [huf v v₀ h4 h₀]; simp
    · rw [h2]; simp
    · rw [hug v v₂ h1 h₂]; simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨v₀, rfl⟩
    · exact ⟨w, hw⟩
    · exact ⟨v₂, rfl⟩
  · rcases hkind v with h4 | h2 | h1
    · rw [huf v v₀ h4 h₀]; simp
    · rw [h2]; simp
    · obtain ⟨j, hj⟩ := hexg.mp ⟨v, h1⟩
      exact absurd hj (hge j)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨v₀, rfl⟩
    · exact ⟨w, hw⟩
  · rcases hkind v with h4 | h2 | h1
    · obtain ⟨k, hk⟩ := hexf.mp ⟨v, h4⟩
      exact absurd hk (hfe k)
    · rw [h2]; simp
    · rw [hug v v₂ h1 h₂]; simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨w, hw⟩
    · exact ⟨v₂, rfl⟩
  · rcases hkind v with h4 | h2 | h1
    · obtain ⟨k, hk⟩ := hexf.mp ⟨v, h4⟩
      exact absurd hk (hfe k)
    · rw [h2]; simp
    · obtain ⟨j, hj⟩ := hexg.mp ⟨v, h1⟩
      exact absurd hj (hge j)
  · rw [List.mem_singleton.mp hx]
    exact ⟨w, hw⟩

/-- **The stars `4k`, `2` and `2j + 1` are in three slots** (support; ledger S0.exec): two of them
in one slot are one. -/
theorem cutUnion_slots_apart (k j : Nat) :
    ∀ x ∈ [4 * k, 2, 2 * j + 1], ∀ y ∈ [4 * k, 2, 2 * j + 1], oneCutSlot x = oneCutSlot y →
      x = y := by
  have s₀ := oneCutSlot_arrow k
  have s₂ := oneCutSlot_second j
  have s₁ : oneCutSlot 2 = 1 := rfl
  intro x hx y hy h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all

/-- **Isomorphic diagrams share their stars** (support; ledger S0.psh): every star of the first's
list is in the second's. -/
theorem LinkDiagram.IsoRel.mem_of_vertexStars {X : RawConstellation signature} {R : LinkRelation}
    {δ ε : LinkDiagram X R} (h : δ.IsoRel ε) {l l' : List Nat} (hl : δ.VertexStars l)
    (hl' : ε.VertexStars l') {x : Nat} (hx : x ∈ l) : x ∈ l' := by
  obtain ⟨v, hv⟩ := ((h.vertexStars_iff l).mp hl).2 x hx
  rw [← hv]
  exact hl'.1 v

end UnionClasses

/-! ## Closed tables, and the four-case class count (H3c.1)

The pad-free closed tables of H3c.1: one star `[+i(c), −o(d)]` per row `(c, d)` of closed values
(`rowTable`, with `ClosedRows`), in the order of the rows, so the `m` rows of `F` are the stars
`0, …, m − 1`. The compatible pairs `Q` are the pairs `(k, j)` with `F`'s `k`-th output equal to
`G`'s `j`-th input (`TableCompatible`). Each count is stated as the composites' calibrations state
theirs (`calIdEtaTwo_two_pairs`): distinct witnesses that cover, here a family of correct
saturated diagrams indexed by the classes, pairwise not isomorphic, every correct saturated
diagram isomorphic to one of them, each named by its stars. These are counts of diagram classes,
not of shadows or of distinct residual terms. -/

/-- **The table of a list of rows** (support; ledger S0.sequent; #58 record 7327471280, H3c.1:
"pad-free closed tables with m,n occurring stars"): one star `[+i(c), −o(d)]` (`groundStar c d`)
for each row `(c, d)`, in order. -/
def rowTable (F : List (Term signature × Term signature)) : RawConstellation signature :=
  RawConstellation.ofList (F.map fun r => groundStar r.1 r.2)

/-- **Closed rows** (support; ledger S0.sequent): each row's input and output are plain and ground.
No sort is asked: the count needs no typing. -/
def ClosedRows (F : List (Term signature × Term signature)) : Prop :=
  ∀ r ∈ F, (PlainTerm r.1 ∧ Term.Ground r.1) ∧ (PlainTerm r.2 ∧ Term.Ground r.2)

/-- **The compatible pairs `Q`** (support; ledger S0.exec; H3c.1:
"Q={(k,j): output(f_k)=input(g_j)}"):
the `k`-th row of `F` and the `j`-th row of `G`, the first's output the second's input. -/
def TableCompatible (F G : List (Term signature × Term signature)) (k j : Nat) : Prop :=
  ∃ r r', F[k]? = some r ∧ G[j]? = some r' ∧ r.2 = r'.1

section Tables

variable {F G : List (Term signature × Term signature)}

/-- **The stars of a table** (support; ledger S0.sequent). -/
theorem rowTable_apply (k : Nat) : rowTable F k = F[k]?.map fun r => groundStar r.1 r.2 :=
  List.getElem?_map

/-- **A table has a star at each row** (support; ledger S0.sequent). -/
theorem occurs_rowTable {k : Nat} : Occurs (rowTable F) k ↔ k < F.length := by
  unfold Occurs
  rw [rowTable_apply, Option.isSome_map, Option.isSome_iff_ne_none, Ne,
    List.getElem?_eq_none_iff, Nat.not_le]

/-- **The rays of a table** (support; ledger S0.sequent): the star of the row `(c, d)` has `+i(c)`
at `0` and `−o(d)` at `1`, and no other ray. -/
theorem rayRef_rowTable {k p : Nat} {x : Term signature} :
    (rowTable F).rayRef k p = some x ↔ ∃ r, F[k]? = some r ∧
      ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) r.1) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) r.2)) := by
  have hstar : ∀ {s : RawStar signature}, rowTable F k = some s ↔
      ∃ r, F[k]? = some r ∧ s = groundStar r.1 r.2 := by
    intro s
    rw [rowTable_apply, Option.map_eq_some_iff]
    exact ⟨fun ⟨r, hr, he⟩ => ⟨r, hr, he.symm⟩, fun ⟨r, hr, he⟩ => ⟨r, hr, he.symm⟩⟩
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
    obtain ⟨r, hr, rfl⟩ := hstar.mp hs
    rw [LocalisedStellar.rayRef_of_some hs] at h
    refine ⟨r, hr, ?_⟩
    match p, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    | n + 2, h =>
        rw [dite_eq_right (show ¬ n + 2 < (groundStar r.1 r.2).1 from
          Nat.not_lt.mpr (Nat.le_add_left 2 n))] at h
        cases h
  · rintro ⟨r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [LocalisedStellar.rayRef_of_some (hstar.mpr ⟨r, hr, rfl⟩)]
      rfl
    · rw [LocalisedStellar.rayRef_of_some (hstar.mpr ⟨r, hr, rfl⟩)]
      rfl

/-- **A table of plain rows is a factor** (support; ledger S0.sequent): each star holds one input
and one output, with plain payloads, and nothing else. -/
theorem plainArrowShape_rowTable (h : ∀ r ∈ F, PlainTerm r.1 ∧ PlainTerm r.2) :
    PlainArrowShape (rowTable F) where
  shape :=
    { sign := fun hx => by
        obtain ⟨r, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_rowTable.mp hx
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inl ⟨rfl, rfl⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inr ⟨rfl, rfl⟩
      input := fun k hk => by
        obtain ⟨r, hr⟩ : ∃ r, F[k]? = some r :=
          ⟨F[k]'(occurs_rowTable.mp hk), List.getElem?_eq_getElem _⟩
        exact ⟨0, r.1, rayRef_rowTable.mpr ⟨r, hr, .inl ⟨rfl, rfl⟩⟩⟩
      output := fun k hk => by
        obtain ⟨r, hr⟩ : ∃ r, F[k]? = some r :=
          ⟨F[k]'(occurs_rowTable.mp hk), List.getElem?_eq_getElem _⟩
        exact ⟨1, r.2, rayRef_rowTable.mpr ⟨r, hr, .inr ⟨rfl, rfl⟩⟩⟩
      uniq := fun hx hx' => by
        obtain ⟨r, -, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ := rayRef_rowTable.mp hx <;>
          obtain ⟨r', -, ⟨rfl, he'⟩ | ⟨rfl, he'⟩⟩ := rayRef_rowTable.mp hx'
        · rfl
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · rfl }
  plain hx := by
    obtain ⟨r, hr, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_rowTable.mp hx
    · exact .inr ⟨true, _, r.1, rfl, (h r (List.mem_of_getElem? hr)).1⟩
    · exact .inr ⟨false, _, r.2, rfl, (h r (List.mem_of_getElem? hr)).2⟩

/-- **A table of closed rows is a factor** (support; ledger S0.sequent). -/
theorem ClosedRows.plainArrowShape (hF : ClosedRows F) : PlainArrowShape (rowTable F) :=
  plainArrowShape_rowTable fun r hr => ⟨(hF r hr).1.1, (hF r hr).2.1⟩

/-- **A table's star at row `k` exists iff the row does** (support; ledger S0.sequent). -/
theorem exists_row_of_occurs {k : Nat} (hk : Occurs (rowTable F) k) : ∃ r, F[k]? = some r :=
  ⟨F[k]'(occurs_rowTable.mp hk), List.getElem?_eq_getElem _⟩

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation}

/-- **The rays of a table's star in the cut union, as the first factor** (support; ledger
S0.exec): `+(0)(c)` at `0` and the cut ray `−(2)(d)` at `1`, for the row `(c, d)`. -/
theorem cutTable_first_rays (hρ : CompositeRelocations ρ₀ ρ₁) {k : Nat}
    {r : Term signature × Term signature} (hk : F[k]? = some r) :
    (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)).rayRef (4 * k) 0 =
        some (LocalisedStellar.siteRay true (rootSite 0) r.1) ∧
      (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)).rayRef (4 * k) 1 =
        some (LocalisedStellar.siteRay false (rootSite 2) r.2) := by
  refine ⟨?_, ?_⟩
  · rw [compositeUnion_rayRef_first, ← hρ.1]
    exact relocate_rayRef_siteRay ρ₀ (rayRef_rowTable.mpr ⟨r, hk, .inl ⟨rfl, rfl⟩⟩)
  · rw [compositeUnion_rayRef_first, ← hρ.2.1]
    exact relocate_rayRef_siteRay ρ₀ (rayRef_rowTable.mpr ⟨r, hk, .inr ⟨rfl, rfl⟩⟩)

/-- **The rays of a table's star in the cut union, as the second factor** (support; ledger
S0.exec): the cut ray `+(3)(c)` at `0` and `−(1)(d)` at `1`, for the row `(c, d)`. -/
theorem cutTable_second_rays (hρ : CompositeRelocations ρ₀ ρ₁) {j : Nat}
    {r : Term signature × Term signature} (hj : G[j]? = some r) :
    (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)).rayRef (2 * j + 1) 0 =
        some (LocalisedStellar.siteRay true (rootSite 3) r.1) ∧
      (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)).rayRef (2 * j + 1) 1 =
        some (LocalisedStellar.siteRay false (rootSite 1) r.2) := by
  refine ⟨?_, ?_⟩
  · rw [compositeUnion_rayRef_second, ← hρ.2.2.1]
    exact relocate_rayRef_siteRay ρ₁ (rayRef_rowTable.mpr ⟨r, hj, .inl ⟨rfl, rfl⟩⟩)
  · rw [compositeUnion_rayRef_second, ← hρ.2.2.2]
    exact relocate_rayRef_siteRay ρ₁ (rayRef_rowTable.mpr ⟨r, hj, .inr ⟨rfl, rfl⟩⟩)

/-- **A correct saturated diagram with both tables' vertices passes through a compatible pair**
(support; ledger S0.exec; H3c.1: "A complete path is correct iff its two middle closed values are
equal"): the two cut payloads unify (`cutUnion_unifiable_of_correct`), and closed values unify
only when equal. -/
theorem cutTable_compatible_of_correct (hρ : CompositeRelocations ρ₀ ρ₁) (hF : ClosedRows F)
    (hG : ClosedRows G)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD}
    (hδ : δ.CorrectSaturated) {v₀ v₂ : Fin δ.graph.vertexCount} (hv₀ : δ.map.vertex v₀ % 4 = 0)
    (hv₂ : δ.map.vertex v₂ % 2 = 1) :
    TableCompatible F G (δ.map.vertex v₀ / 4) (δ.map.vertex v₂ / 2) := by
  have hf := hF.plainArrowShape
  have hg := hG.plainArrowShape
  have hk : Occurs (rowTable F) (δ.map.vertex v₀ / 4) := by
    rcases compositeUnion_isSome (δ.map.vertexDefined v₀) with ⟨-, hk⟩ | h | ⟨h1, -⟩
    · exact hk
    · rw [h] at hv₀; cases hv₀
    · omega
  have hj : Occurs (rowTable G) (δ.map.vertex v₂ / 2) := by
    rcases compositeUnion_isSome (δ.map.vertexDefined v₂) with ⟨h4, -⟩ | h | ⟨-, hj⟩
    · omega
    · rw [h] at hv₂; cases hv₂
    · exact hj
  obtain ⟨r, hr⟩ := exists_row_of_occurs hk
  obtain ⟨r', hr'⟩ := exists_row_of_occurs hj
  have ht := (cutTable_first_rays (b := b) (G := G) hρ hr).2
  have hu := (cutTable_second_rays (b := b) (F := F) hρ hr').1
  rw [show 4 * (δ.map.vertex v₀ / 4) = δ.map.vertex v₀ by omega] at ht
  rw [show 2 * (δ.map.vertex v₂ / 2) + 1 = δ.map.vertex v₂ by omega] at hu
  obtain ⟨α, β, e⟩ := cutUnion_unifiable_of_correct hρ hf hg hδ.2 hδ.1 hv₀ hv₂ ht hu
  rw [Term.subst_of_ground (hF r (List.mem_of_getElem? hr)).2.2,
    Term.subst_of_ground (hG r' (List.mem_of_getElem? hr')).1.2] at e
  exact ⟨r, r', hr, hr', e⟩

end Tables

/-- **The statement: the classes when both tables are nonempty** (H3c.1; stated before its proof,
`cutTableClassesComplete_holds`; #58 record 7327471280, H3c.1: "if m,n>0, correct saturated Iso
classes are Q"): for closed tables `F` and `G` with `m, n > 0` rows, the correct saturated
diagram classes of the cut union are indexed by the compatible pairs `Q`, the class of `(k, j)`
the path through the star `k` of `F`, the wire and the star `j` of `G`. -/
def cutTableClassesComplete : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature)),
    CompositeRelocations ρ₀ ρ₁ → ClosedRows F → ClosedRows G → F ≠ [] → G ≠ [] →
    ∃ D : {kj : Nat × Nat // TableCompatible F G kj.1 kj.2} →
        LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
      (∀ q, (D q).CorrectSaturated ∧ (D q).VertexStars [4 * q.1.1, 2, 2 * q.1.2 + 1]) ∧
      (∀ q q', (D q).IsoRel (D q') → q = q') ∧
      ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
        δ.CorrectSaturated → ∃ q, δ.IsoRel (D q)

/-- **The statement: the classes when only the first table is empty** (H3c.1; stated before its
proof, `cutTableClassesFirstEmpty_holds`; H3c.1: "if m=0<n, they are the n wire–g paths"): the
correct saturated diagram classes are indexed by the `n` rows of `G`, the class of `j` the path
through the wire and the star `j` of `G`. -/
def cutTableClassesFirstEmpty : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature)),
    CompositeRelocations ρ₀ ρ₁ → ClosedRows F → ClosedRows G → F = [] → G ≠ [] →
    ∃ D : Fin G.length → LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
      (∀ j, (D j).CorrectSaturated ∧ (D j).VertexStars [2, 2 * j.val + 1]) ∧
      (∀ j j', (D j).IsoRel (D j') → j = j') ∧
      ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
        δ.CorrectSaturated → ∃ j, δ.IsoRel (D j)

/-- **The statement: the classes when only the second table is empty** (H3c.1; stated before its
proof, `cutTableClassesSecondEmpty_holds`; H3c.1: "if n=0<m, the m f–wire paths"): the correct
saturated diagram classes are indexed by the `m` rows of `F`, the class of `k` the path through
the star `k` of `F` and the wire. -/
def cutTableClassesSecondEmpty : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature)),
    CompositeRelocations ρ₀ ρ₁ → ClosedRows F → ClosedRows G → G = [] → F ≠ [] →
    ∃ D : Fin F.length → LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
      (∀ k, (D k).CorrectSaturated ∧ (D k).VertexStars [4 * k.val, 2]) ∧
      (∀ k k', (D k).IsoRel (D k') → k = k') ∧
      ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
        δ.CorrectSaturated → ∃ k, δ.IsoRel (D k)

/-- **The statement: the one class when both tables are empty** (H3c.1; stated before its proof,
`cutTableClassesBothEmpty_holds`; H3c.1: "if m=n=0, the singleton wire"): the bare wire is a
correct saturated diagram, and every correct saturated diagram is isomorphic to it. -/
def cutTableClassesBothEmpty : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature)),
    CompositeRelocations ρ₀ ρ₁ → ClosedRows F → ClosedRows G → F = [] → G = [] →
    ∃ δ₀ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
      (δ₀.CorrectSaturated ∧ δ₀.VertexStars [2]) ∧
      ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
        δ.CorrectSaturated → δ.IsoRel δ₀

/-- **The statement: the classes that discharge the cut are `Q`, in all four cases** (H3c.1;
stated before its proof, `cutTableDischargedClasses_holds`; H3c.1: "Thus the selected classes
satisfying CutDischarged are Q in all four cases"): a correct saturated diagram of the cut union
of two closed tables discharges the cut iff it passes through a star `k` of `F`, the wire and a
star `j` of `G` with `(k, j)` compatible. With an empty table there is no compatible pair, and no
class discharges. -/
def cutTableDischargedClasses : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature)),
    CompositeRelocations ρ₀ ρ₁ → ClosedRows F → ClosedRows G →
    ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
      δ.CorrectSaturated →
        (δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ↔
          ∃ k j, TableCompatible F G k j ∧ δ.VertexStars [4 * k, 2, 2 * j + 1])

/-- **The classes when both tables are nonempty** (H3c.1; generated; ledger G1.comp, given S0.exec;
the statement `cutTableClassesComplete`): a witness for each compatible pair, the complete path
(`cutUnion_path_witness`); witnesses of distinct pairs have distinct stars; and every correct
saturated diagram has an `f` vertex and a `g` vertex (`cutUnion_exists_factor_iff`) at a compatible
pair (`cutTable_compatible_of_correct`), so it has that pair's stars and is isomorphic to its
witness (`cutUnion_isoRel_of_vertexStars`). With choice, through the witnesses. -/
theorem cutTableClassesComplete_holds : cutTableClassesComplete := by
  intro b ρ₀ ρ₁ F G hρ hF hG hFne hGne
  have hf := hF.plainArrowShape
  have hg := hG.plainArrowShape
  have wit : ∀ q : {kj : Nat × Nat // TableCompatible F G kj.1 kj.2},
      ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
        δ.CorrectSaturated ∧ δ.VertexStars [4 * q.1.1, 2, 2 * q.1.2 + 1] := by
    rintro ⟨⟨k, j⟩, r, r', hk, hj, hrr⟩
    refine cutUnion_path_witness hρ hf hg (cutTable_first_rays hρ hk).2
      (cutTable_second_rays hρ hj).1 ?_
    rw [hrr]
    exact ⟨fun x => .var x, fun x => .var x, rfl⟩
  refine ⟨fun q => Classical.choose (wit q), fun q => Classical.choose_spec (wit q),
    fun q q' hqq => ?_, fun δ hδ => ?_⟩
  · have hs := (Classical.choose_spec (wit q)).2
    have hs' := (Classical.choose_spec (wit q')).2
    have h₀ := hqq.mem_of_vertexStars hs hs' (x := 4 * q.1.1) (by simp)
    have h₂ := hqq.mem_of_vertexStars hs hs' (x := 2 * q.1.2 + 1) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₀ h₂
    obtain ⟨⟨k, j⟩, hq⟩ := q
    obtain ⟨⟨k', j'⟩, hq'⟩ := q'
    simp only at h₀ h₂
    have hk : k = k' := by omega
    have hj : j = j' := by omega
    subst hk hj
    rfl
  · obtain ⟨v₀, hv₀⟩ := (cutUnion_exists_factor_iff hρ hf hg hδ.2).1.mpr
      ⟨0, occurs_rowTable.mpr (List.length_pos_iff.mpr hFne)⟩
    obtain ⟨v₂, hv₂⟩ := (cutUnion_exists_factor_iff hρ hf hg hδ.2).2.mpr
      ⟨0, occurs_rowTable.mpr (List.length_pos_iff.mpr hGne)⟩
    have hc := cutTable_compatible_of_correct hρ hF hG hδ hv₀ hv₂
    refine ⟨⟨(δ.map.vertex v₀ / 4, δ.map.vertex v₂ / 2), hc⟩, ?_⟩
    have hst := (cutUnion_vertexStars hρ hf hg hδ.2).1 v₀ v₂ hv₀ hv₂
    rw [show δ.map.vertex v₀ = 4 * (δ.map.vertex v₀ / 4) by omega,
      show δ.map.vertex v₂ = 2 * (δ.map.vertex v₂ / 2) + 1 by omega] at hst
    exact cutUnion_isoRel_of_vertexStars hρ hf hg hδ.2
      (Classical.choose_spec (wit ⟨(δ.map.vertex v₀ / 4, δ.map.vertex v₂ / 2), hc⟩)).1.2
      (cutUnion_slots_apart _ _) hst
      (Classical.choose_spec (wit ⟨(δ.map.vertex v₀ / 4, δ.map.vertex v₂ / 2), hc⟩)).2

/-- **The classes when only the first table is empty** (H3c.1; generated; ledger G1.comp, given
S0.exec; the statement `cutTableClassesFirstEmpty`): a wire–`g` path for each row of `G`
(`cutUnion_secondLink_witness`), with distinct stars, and every correct saturated diagram has no
`f` vertex and one `g` vertex, so it is isomorphic to its row's path. With choice, through the
witnesses. -/
theorem cutTableClassesFirstEmpty_holds : cutTableClassesFirstEmpty := by
  intro b ρ₀ ρ₁ F G hρ hF hG hFe hGne
  have hf := hF.plainArrowShape
  have hg := hG.plainArrowShape
  have hfe : ∀ k, ¬ Occurs (rowTable F) k := fun k hk => by
    have := occurs_rowTable.mp hk
    rw [hFe] at this
    exact Nat.not_lt_zero _ this
  have wit : ∀ j : Fin G.length,
      ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
        δ.CorrectSaturated ∧ δ.VertexStars [2, 2 * j.val + 1] :=
    fun j => cutUnion_secondLink_witness hρ hf hg hfe (occurs_rowTable.mpr j.isLt)
  refine ⟨fun j => Classical.choose (wit j), fun j => Classical.choose_spec (wit j),
    fun j j' hjj => ?_, fun δ hδ => ?_⟩
  · have h₂ := hjj.mem_of_vertexStars (Classical.choose_spec (wit j)).2
      (Classical.choose_spec (wit j')).2 (x := 2 * j.val + 1) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₂
    exact Fin.ext (by omega)
  · obtain ⟨v₂, hv₂⟩ := (cutUnion_exists_factor_iff hρ hf hg hδ.2).2.mpr
      ⟨0, occurs_rowTable.mpr (List.length_pos_iff.mpr hGne)⟩
    have hj : δ.map.vertex v₂ / 2 < G.length := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v₂) with ⟨h4, -⟩ | h | ⟨-, hj⟩
      · omega
      · rw [h] at hv₂; cases hv₂
      · exact occurs_rowTable.mp hj
    have hst := (cutUnion_vertexStars hρ hf hg hδ.2).2.2.1 hfe v₂ hv₂
    rw [show δ.map.vertex v₂ = 2 * (δ.map.vertex v₂ / 2) + 1 by omega] at hst
    refine ⟨⟨_, hj⟩, cutUnion_isoRel_of_vertexStars hρ hf hg hδ.2
      (Classical.choose_spec (wit ⟨_, hj⟩)).1.2 ?_ hst (Classical.choose_spec (wit ⟨_, hj⟩)).2⟩
    intro x hx y hy hxy
    exact cutUnion_slots_apart 0 (δ.map.vertex v₂ / 2) x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy) hxy

/-- **The classes when only the second table is empty** (H3c.1; generated; ledger G1.comp, given
S0.exec; the statement `cutTableClassesSecondEmpty`): an `f`–wire path for each row of `F`
(`cutUnion_firstLink_witness`), with distinct stars, and every correct saturated diagram has one
`f` vertex and no `g` vertex. With choice, through the witnesses. -/
theorem cutTableClassesSecondEmpty_holds : cutTableClassesSecondEmpty := by
  intro b ρ₀ ρ₁ F G hρ hF hG hGe hFne
  have hf := hF.plainArrowShape
  have hg := hG.plainArrowShape
  have hge : ∀ j, ¬ Occurs (rowTable G) j := fun j hj => by
    have := occurs_rowTable.mp hj
    rw [hGe] at this
    exact Nat.not_lt_zero _ this
  have wit : ∀ k : Fin F.length,
      ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
        δ.CorrectSaturated ∧ δ.VertexStars [4 * k.val, 2] :=
    fun k => cutUnion_firstLink_witness hρ hf hg hge (occurs_rowTable.mpr k.isLt)
  refine ⟨fun k => Classical.choose (wit k), fun k => Classical.choose_spec (wit k),
    fun k k' hkk => ?_, fun δ hδ => ?_⟩
  · have h₀ := hkk.mem_of_vertexStars (Classical.choose_spec (wit k)).2
      (Classical.choose_spec (wit k')).2 (x := 4 * k.val) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₀
    exact Fin.ext (by omega)
  · obtain ⟨v₀, hv₀⟩ := (cutUnion_exists_factor_iff hρ hf hg hδ.2).1.mpr
      ⟨0, occurs_rowTable.mpr (List.length_pos_iff.mpr hFne)⟩
    have hk : δ.map.vertex v₀ / 4 < F.length := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v₀) with ⟨-, hk⟩ | h | ⟨h1, -⟩
      · exact occurs_rowTable.mp hk
      · rw [h] at hv₀; cases hv₀
      · omega
    have hst := (cutUnion_vertexStars hρ hf hg hδ.2).2.1 hge v₀ hv₀
    rw [show δ.map.vertex v₀ = 4 * (δ.map.vertex v₀ / 4) by omega] at hst
    refine ⟨⟨_, hk⟩, cutUnion_isoRel_of_vertexStars hρ hf hg hδ.2
      (Classical.choose_spec (wit ⟨_, hk⟩)).1.2 ?_ hst (Classical.choose_spec (wit ⟨_, hk⟩)).2⟩
    intro x hx y hy hxy
    have sub : ∀ z ∈ [4 * (δ.map.vertex v₀ / 4), 2],
        z ∈ [4 * (δ.map.vertex v₀ / 4), 2, 2 * 0 + 1] :=
      fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
        omega
    exact cutUnion_slots_apart _ 0 x (sub x hx) y (sub y hy) hxy

/-- **The one class when both tables are empty** (H3c.1; generated; ledger G1.comp, given S0.exec;
the statement `cutTableClassesBothEmpty`): the bare wire (`cutUnion_wire_witness`), and every
correct saturated diagram has the wire alone. -/
theorem cutTableClassesBothEmpty_holds : cutTableClassesBothEmpty := by
  intro b ρ₀ ρ₁ F G hρ hF hG hFe hGe
  have hf := hF.plainArrowShape
  have hg := hG.plainArrowShape
  have hfe : ∀ k, ¬ Occurs (rowTable F) k := fun k hk => by
    have := occurs_rowTable.mp hk
    rw [hFe] at this
    exact Nat.not_lt_zero _ this
  have hge : ∀ j, ¬ Occurs (rowTable G) j := fun j hj => by
    have := occurs_rowTable.mp hj
    rw [hGe] at this
    exact Nat.not_lt_zero _ this
  obtain ⟨hcs, hst⟩ := cutUnion_wire_witness (b := b) hρ hf hg hfe hge
  refine ⟨_, ⟨hcs, hst⟩, fun δ hδ => cutUnion_isoRel_of_vertexStars hρ hf hg hδ.2 hcs.2
    (fun x hx y hy _ => (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm)
    ((cutUnion_vertexStars hρ hf hg hδ.2).2.2.2 hfe hge) hst⟩

/-- **The classes that discharge the cut are `Q`** (H3c.1; generated; ledger G1.comp, given
S0.exec; the statement `cutTableDischargedClasses`): a saturated diagram discharges the cut iff it
has an `f` vertex and a `g` vertex (`cutUnion_cutDischarged_iff`), whose stars, for a correct one,
are a compatible pair (`cutTable_compatible_of_correct`). -/
theorem cutTableDischargedClasses_holds : cutTableDischargedClasses := by
  intro b ρ₀ ρ₁ F G hρ hF hG δ hδ
  have hf := hF.plainArrowShape
  have hg := hG.plainArrowShape
  rw [cutUnion_cutDischarged_iff hρ hf hg hδ.2]
  constructor
  · rintro ⟨⟨v₀, hv₀⟩, ⟨v₂, hv₂⟩⟩
    refine ⟨_, _, cutTable_compatible_of_correct hρ hF hG hδ hv₀ hv₂, ?_⟩
    have hst := (cutUnion_vertexStars hρ hf hg hδ.2).1 v₀ v₂ hv₀ hv₂
    rwa [show δ.map.vertex v₀ = 4 * (δ.map.vertex v₀ / 4) by omega,
      show δ.map.vertex v₂ = 2 * (δ.map.vertex v₂ / 2) + 1 by omega] at hst
  · rintro ⟨k, j, -, hst⟩
    obtain ⟨v₀, hv₀⟩ := hst.2 (4 * k) (by simp)
    obtain ⟨v₂, hv₂⟩ := hst.2 (2 * j + 1) (by simp)
    exact ⟨⟨v₀, by omega⟩, ⟨v₂, by omega⟩⟩

/-! ## The selected execution (H3c.2): a supplied, experimental rule

`IsSelectedExecution` is `IsExecution` with the representatives' correctness and the coverage
restricted to the correct saturated diagrams that discharge the cut. It is a supplied selection
rule (H3c.2: "This is a supplied selection rule, although its equivalence to endpoint-completeness
is a derived result"), not derived from the pole, and `IsExecution` and `RcShaped` are unchanged.
Here the definitions and the generic lemmas: the two predicates compared when every class or no
class discharges the cut, the restriction of an ordinary execution, and existence from a family of
representatives. -/

/-- **`E` is a selected execution of `X` under `R`, frozen at `Lcut`** (H3c.2; supplied, an
experimental rule; ledger S0.exec; #58 record 7327471280, H3c.2: "Define a downstream experimental
selected-execution predicate by restricting IsExecution's representative correctness and coverage
to correct saturated diagrams satisfying CutDischarged; keep representative distinctness,
equations, principal solutions, outputStar and freeze unchanged"): one star of `E` for each class
of the correct saturated `R`-diagrams that discharge the cut (`LinkDiagram.CutDischarged`), a
variant of the frozen output of a representative under a principal solution. Classes are by
diagram isomorphism, as in `IsExecution`. -/
def IsSelectedExecution (R : LinkRelation) (Lcut : StableSite → Prop)
    (X E : RawConstellation signature) : Prop :=
  ∃ rep : E.Occurrence → LinkDiagram X R,
    (∀ o, (rep o).CorrectSaturated ∧ (rep o).CutDischarged Lcut) ∧
    (∀ o o', (rep o).IsoRel (rep o') → o = o') ∧
    (∀ δ : LinkDiagram X R, δ.CorrectSaturated → δ.CutDischarged Lcut → ∃ o, δ.IsoRel (rep o)) ∧
    ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u Lcut)

/-- **`E` is a selected composite of `f` then `g`** (support; ledger S0.exec):
`CompositeExecution` with the selected execution in place of `IsExecution`: for some relocations
of a composite, `E` is a selected execution of the cut union `compositeUnion b ρ₀ ρ₁ f g`, cut at
`B` (the atom `b`), `(2, [])` against `(3, [])`. -/
def SelectedCompositeExecution (b : Nat) (f g E : RawConstellation signature) : Prop :=
  ∃ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ ∧
    IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, [])) (compositeUnion b ρ₀ ρ₁ f g) E

section Selected

variable {X : RawConstellation signature} {R : LinkRelation} {Lcut : StableSite → Prop}

/-- **When every correct saturated diagram discharges the cut, the selected executions are the
executions** (support; ledger S0.exec): the two predicates then ask the same of the representatives
and cover the same diagrams, with the same distinctness, principal solutions and variants. -/
theorem isSelectedExecution_iff_of_discharged {E : RawConstellation signature}
    (h : ∀ δ : LinkDiagram X R, δ.CorrectSaturated → δ.CutDischarged Lcut) :
    IsSelectedExecution R Lcut X E ↔ IsExecution R Lcut X E := by
  constructor
  · rintro ⟨rep, hcs, hiso, hcov, hvar⟩
    exact ⟨rep, fun o => (hcs o).1, hiso, fun δ hδ => hcov δ hδ (h δ hδ), hvar⟩
  · rintro ⟨rep, hcs, hiso, hcov, hvar⟩
    exact ⟨rep, fun o => ⟨hcs o, h _ (hcs o)⟩, hiso, fun δ hδ _ => hcov δ hδ, hvar⟩

/-- **When no correct saturated diagram discharges the cut, the one selected execution is the empty
constellation** (support; ledger S0.exec): a star of a selected execution has a representative that
discharges the cut, so there is none; and the empty constellation is a selected execution, its
coverage vacuous. No principal unifier is asked (no `HMGU`). -/
theorem isSelectedExecution_iff_eq_empty {E : RawConstellation signature}
    (h : ∀ δ : LinkDiagram X R, δ.CorrectSaturated → ¬ δ.CutDischarged Lcut) :
    IsSelectedExecution R Lcut X E ↔ E = emptyConstellation signature := by
  constructor
  · rintro ⟨rep, hcs, -, -, -⟩
    funext k
    cases hk : E k with
    | none => rfl
    | some s => exact absurd (hcs ⟨k, by rw [hk]; rfl⟩).2 (h _ (hcs _).1)
  · rintro rfl
    exact ⟨fun o => absurd o.property (by simp [emptyConstellation]),
      fun o => absurd o.property (by simp [emptyConstellation]),
      fun o => absurd o.property (by simp [emptyConstellation]), fun δ h₁ h₂ => absurd h₂ (h δ h₁),
      fun o => absurd o.property (by simp [emptyConstellation])⟩

/-- **An ordinary execution, restricted to the classes that discharge the cut, index by index**
(support; ledger S0.exec; the review of #504, issuecomment-7339542342: "Strengthen
isSelectedExecution_restrict with explicit representative-index correspondence"; H3c.2: "take an
ordinary execution together with its rep witness and restrict output occurrences to those whose
pre-freeze diagrams discharge the cut; invariance under Iso gives the required coverage"): for every
representatives `rep` that `IsExecution` admits for `E`, a constellation `E'` and a map `idx` from
its occurrences to `E`'s such that
- `idx` keeps the index, and `E'` carries `E`'s star there;
- an occurrence of `E` is in `idx`'s image iff its representative discharges the cut;
- `E'` is a selected execution whose representative at each occurrence `o'` is `rep (idx o')`:
  the four clauses of `IsSelectedExecution` hold for those representatives.

So the occurrences of `E'` correspond one to one, index for index, to the occurrences of `E` whose
representatives discharge the cut. A correct saturated diagram that discharges the cut is
isomorphic to a representative, which then discharges it too (`cutDischargedIsoInvariant_holds`).
With choice, by cases on discharge. -/
theorem isSelectedExecution_restrict_reps {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram X R} (hcs : ∀ o, (rep o).CorrectSaturated)
    (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o')
    (hcov : ∀ δ : LinkDiagram X R, δ.CorrectSaturated → ∃ o, δ.IsoRel (rep o))
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u Lcut)) :
    ∃ (E' : RawConstellation signature) (idx : E'.Occurrence → E.Occurrence),
      (∀ o', (idx o').val = o'.val ∧ E'.starAt o' = E.starAt (idx o')) ∧
      (∀ k s, E' k = some s → E k = some s) ∧
      (∀ o, (rep o).CutDischarged Lcut ↔ ∃ o', idx o' = o) ∧
      (∀ o', (rep (idx o')).CorrectSaturated ∧ (rep (idx o')).CutDischarged Lcut) ∧
      (∀ o₁ o₂, (rep (idx o₁)).IsoRel (rep (idx o₂)) → o₁ = o₂) ∧
      (∀ δ : LinkDiagram X R, δ.CorrectSaturated → δ.CutDischarged Lcut →
        ∃ o', δ.IsoRel (rep (idx o'))) ∧
      ∀ o', ∃ u : ScopedEquation.PrincipalFamilySolution (rep (idx o')).equation,
        (E'.starAt o').Variant ((rep (idx o')).outputStar u Lcut) := by
  classical
  let keep : Nat → Prop := fun k => ∃ hk : (E k).isSome, (rep ⟨k, hk⟩).CutDischarged Lcut
  let E' : RawConstellation signature := fun k => if keep k then E k else none
  have hsome : ∀ o : E'.Occurrence, keep o.val := fun o => by
    have h := o.property
    refine Classical.byContradiction fun hn => ?_
    simp only [E', ite_eq_right hn] at h
    cases h
  have hE' : ∀ k, keep k → E' k = E k := fun k hk => ite_eq_left hk
  let idx : E'.Occurrence → E.Occurrence := fun o => ⟨o.val, (hsome o).1⟩
  have hs : ∀ o', E'.starAt o' = E.starAt (idx o') := fun o' => by
    unfold RawConstellation.starAt
    simp only [hE' _ (hsome o')]
    rfl
  refine ⟨E', idx, fun o' => ⟨rfl, hs o'⟩, fun k s h => ?_, fun o => ⟨fun hd => ?_, ?_⟩,
    fun o' => ⟨hcs _, (hsome o').2⟩, fun o₁ o₂ h => ?_, fun δ h₁ h₂ => ?_, fun o' => ?_⟩
  · by_cases hk : keep k
    · rw [← hE' k hk]; exact h
    · simp only [E', ite_eq_right hk] at h
      cases h
  · have hk : keep o.val := ⟨o.property, hd⟩
    exact ⟨⟨o.val, by rw [hE' _ hk]; exact o.property⟩, rfl⟩
  · rintro ⟨o', rfl⟩
    exact (hsome o').2
  · exact Subtype.ext (congrArg (fun x : E.Occurrence => x.val) (hiso (idx o₁) (idx o₂) h))
  · obtain ⟨o, ho⟩ := hcov δ h₁
    have hd : (rep o).CutDischarged Lcut := (cutDischargedIsoInvariant_holds X R Lcut δ _ ho).mp h₂
    have hk : keep o.val := ⟨o.property, hd⟩
    exact ⟨⟨o.val, by rw [hE' _ hk]; exact o.property⟩, ho⟩
  · obtain ⟨u, hu⟩ := hvar (idx o')
    exact ⟨u, by rw [hs o']; exact hu⟩

/-- **An ordinary execution, restricted to the classes that discharge the cut, is a selected one**
(support; ledger S0.exec; H3c.2: "Equivalently for these tables, take an ordinary execution
together with its rep witness and restrict output occurrences to those whose pre-freeze diagrams
discharge the cut; invariance under Iso gives the required coverage"): keep the stars whose
representatives discharge the cut. Every star of the restriction is a star of the execution.
`isSelectedExecution_restrict_reps`, with the representatives and the index map forgotten. With
choice, by cases on discharge. -/
theorem isSelectedExecution_restrict {E : RawConstellation signature}
    (hE : IsExecution R Lcut X E) :
    ∃ E', IsSelectedExecution R Lcut X E' ∧ ∀ k s, E' k = some s → E k = some s := by
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := hE
  obtain ⟨E', idx, -, hsub, -, h₁, h₂, h₃, h₄⟩ :=
    isSelectedExecution_restrict_reps hcs hiso hcov hvar
  exact ⟨E', ⟨fun o' => rep (idx o'), h₁, h₂, h₃, h₄⟩, hsub⟩

/-- **The restriction's occurrences, in bijection with the discharged occurrences** (support;
ledger S0.exec; the review of #512, item 3: "Index preservation gives injectivity, and the image iff
supplies surjectivity onto the discharged subtype … Consider exposing an IndexBijection to that
subtype and uniqueness for a fixed rep family; do not claim raw index invariance under arbitrary
choices of representative family or full intermediate-value provenance"): for every representatives
`rep` that `IsExecution` admits for `E`, the restriction `E'` of
`isSelectedExecution_restrict_reps` and an index bijection `b` from its occurrences onto the
occurrences of `E` whose representatives discharge the cut, such that
- `b` keeps the index both ways, and `E'` carries `E`'s star at each occurrence;
- every star of `E'` is a star of `E`;
- the four clauses of `IsSelectedExecution` hold for `E'` with the representatives `rep` at `b`.

`b` is `isSelectedExecution_restrict_reps`'s index map, injective as it keeps the index, and onto
the discharged occurrences by its image; its inverse keeps the index too, with no choice. The
restriction depends on `rep`: for another family of representatives of the same `E`, other indices
may be kept, and nothing here compares the two. For one family it is unique
(`isSelectedExecution_restrict_unique`). -/
theorem isSelectedExecution_restrict_bijection {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram X R} (hcs : ∀ o, (rep o).CorrectSaturated)
    (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o')
    (hcov : ∀ δ : LinkDiagram X R, δ.CorrectSaturated → ∃ o, δ.IsoRel (rep o))
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u Lcut)) :
    ∃ (E' : RawConstellation signature)
      (b : IndexBijection E'.Occurrence {o : E.Occurrence // (rep o).CutDischarged Lcut}),
      (∀ o', (b.forward o').1.val = o'.val ∧ E'.starAt o' = E.starAt (b.forward o').1) ∧
      (∀ o, (b.backward o).val = o.1.val) ∧
      (∀ k s, E' k = some s → E k = some s) ∧
      (∀ o', (rep (b.forward o').1).CorrectSaturated ∧
        (rep (b.forward o').1).CutDischarged Lcut) ∧
      (∀ o₁ o₂, (rep (b.forward o₁).1).IsoRel (rep (b.forward o₂).1) → o₁ = o₂) ∧
      (∀ δ : LinkDiagram X R, δ.CorrectSaturated → δ.CutDischarged Lcut →
        ∃ o', δ.IsoRel (rep (b.forward o').1)) ∧
      ∀ o', ∃ u : ScopedEquation.PrincipalFamilySolution (rep (b.forward o').1).equation,
        (E'.starAt o').Variant ((rep (b.forward o').1).outputStar u Lcut) := by
  obtain ⟨E', idx, hidx, hsub, himg, h₁, h₂, h₃, h₄⟩ :=
    isSelectedExecution_restrict_reps hcs hiso hcov hvar
  -- a discharged occurrence is `idx` of the occurrence of `E'` at its index
  have hback : ∀ o : {o : E.Occurrence // (rep o).CutDischarged Lcut}, (E' o.1.val).isSome := by
    rintro ⟨o, hd⟩
    obtain ⟨o', ho'⟩ := (himg o).mp hd
    have h := o'.property
    rwa [show o'.val = o.val from (hidx o').1.symm.trans (congrArg Subtype.val ho')] at h
  exact ⟨E', ⟨fun o' => ⟨idx o', (himg _).mpr ⟨o', rfl⟩⟩, fun o => ⟨o.1.val, hback o⟩,
      fun o' => Subtype.ext (hidx o').1, fun o => Subtype.ext (Subtype.ext (hidx _).1)⟩,
    fun o' => hidx o', fun _ => rfl, hsub, h₁, h₂, h₃, h₄⟩

/-- **A constellation in index-keeping bijection with some occurrences of `E`, carrying their
stars, has a star at `k` exactly at their indices** (support; ledger S0.exec): `E' k = some s` iff
one of those occurrences is at `k`, with the star `s` in `E`. No choice. -/
theorem eq_some_iff_of_indexBijection {E E' : RawConstellation signature}
    {P : E.Occurrence → Prop} {b : IndexBijection E'.Occurrence {o : E.Occurrence // P o}}
    (h : ∀ o', (b.forward o').1.val = o'.val ∧ E'.starAt o' = E.starAt (b.forward o').1)
    (k : Nat) (s : RawStar signature) :
    E' k = some s ↔ ∃ o : {o : E.Occurrence // P o}, o.1.val = k ∧ E.starAt o.1 = s := by
  constructor
  · intro hk
    let o' : E'.Occurrence := ⟨k, by rw [hk]; rfl⟩
    refine ⟨b.forward o', (h o').1, ?_⟩
    rw [← (h o').2]
    exact starAt_of_eq_some hk
  · rintro ⟨o, rfl, rfl⟩
    have hval : (b.backward o).val = o.1.val := by
      have h' := (h (b.backward o)).1
      rw [b.rightInv] at h'
      exact h'.symm
    have hstar : E'.starAt (b.backward o) = E.starAt o.1 := by
      rw [(h (b.backward o)).2, b.rightInv]
    rw [← hval, ← hstar]
    exact (Option.some_get (b.backward o).property).symm

/-- **For one family of representatives, the restriction is unique** (support; ledger S0.exec; the
review of #512, item 3: "uniqueness for a fixed rep family"): two constellations, each with an
index-keeping bijection from its occurrences onto the occurrences of `E` whose representatives
`rep` discharge the cut, and each carrying `E`'s star at each occurrence, are equal, and their
bijections agree index by index. So the `E'` and `b` of `isSelectedExecution_restrict_bijection`
are fixed by `E` and `rep`. Nothing is claimed for two families of representatives. No choice. -/
theorem isSelectedExecution_restrict_unique {E E₁ E₂ : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram X R}
    {b₁ : IndexBijection E₁.Occurrence {o : E.Occurrence // (rep o).CutDischarged Lcut}}
    {b₂ : IndexBijection E₂.Occurrence {o : E.Occurrence // (rep o).CutDischarged Lcut}}
    (h₁ : ∀ o', (b₁.forward o').1.val = o'.val ∧ E₁.starAt o' = E.starAt (b₁.forward o').1)
    (h₂ : ∀ o', (b₂.forward o').1.val = o'.val ∧ E₂.starAt o' = E.starAt (b₂.forward o').1) :
    E₁ = E₂ ∧ ∀ o₁ o₂, o₁.val = o₂.val → b₁.forward o₁ = b₂.forward o₂ :=
  ⟨funext fun k => Option.ext fun s =>
      (eq_some_iff_of_indexBijection h₁ k s).trans (eq_some_iff_of_indexBijection h₂ k s).symm,
    fun o₁ o₂ h => Subtype.ext (Subtype.ext ((h₁ o₁).1.trans (h.trans (h₂ o₂).1.symm)))⟩

/-- **The frozen outputs of a family of correct diagrams** (support; ledger S0.exec), under `HMGU`:
given a correct diagram for each valid index, a constellation with a star exactly at the valid
indices, each a variant (here the output itself) of the frozen output of its index's diagram under
a principal solution. The construction shared by `exists_isSelectedExecution` and
`exists_isExecution`. No site chain is asked; the index set may be empty. With choice: the
principal solutions are chosen. -/
theorem exists_frozenOutputs (hMGU : HMGU) (Lcut : StableSite → Prop) {valid : Nat → Prop}
    (D : ∀ m, valid m → LinkDiagram X R) (hcor : ∀ m h, (D m h).Correct) :
    ∃ (E : RawConstellation signature) (hv : ∀ o : E.Occurrence, valid o.val),
      (∀ m, valid m → (E m).isSome = true) ∧
      ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (D o.val (hv o)).equation,
        (E.starAt o).Variant ((D o.val (hv o)).outputStar u Lcut) := by
  classical
  have hu : ∀ m h, Nonempty (ScopedEquation.PrincipalFamilySolution (D m h).equation) :=
    fun m h => ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU
      (hMGU (D m h).graph.vertexCount) (D m h).graph.edgeCount (D m h).equation (hcor m h)
  let E : RawConstellation signature := fun k =>
    if h : valid k then some ((D k h).outputStar (Classical.choice (hu k h)) Lcut) else none
  have hv : ∀ o : E.Occurrence, valid o.val := fun o => by
    have h := o.property
    refine Classical.byContradiction fun hn => ?_
    simp only [E, dite_eq_right hn] at h
    cases h
  refine ⟨E, hv, fun m h => by simp only [E, dite_eq_left h]; rfl,
    fun o => ⟨Classical.choice (hu _ (hv o)), ?_⟩⟩
  have hs : E.starAt o = (D o.val (hv o)).outputStar (Classical.choice (hu _ (hv o))) Lcut := by
    unfold RawConstellation.starAt
    simp only [E, dite_eq_left (hv o)]
    rfl
  rw [hs]
  exact RawStar.Variant.refl _

/-- **A selected execution from a family of representatives** (support; ledger S0.exec), under
`HMGU`: given, for each valid index, a correct saturated diagram that discharges the cut, pairwise
not isomorphic, and covering every correct saturated diagram that discharges the cut, the
constellation of their frozen outputs under principal solutions (`exists_frozenOutputs`) is a
selected execution. No site chain is asked; the index set may be empty. With choice: the principal
solutions are chosen. -/
theorem exists_isSelectedExecution (hMGU : HMGU) {valid : Nat → Prop}
    (D : ∀ m, valid m → LinkDiagram X R)
    (hcs : ∀ m h, (D m h).CorrectSaturated ∧ (D m h).CutDischarged Lcut)
    (hsep : ∀ m m' h h', (D m h).IsoRel (D m' h') → m = m')
    (hcov : ∀ δ : LinkDiagram X R, δ.CorrectSaturated → δ.CutDischarged Lcut →
      ∃ m h, δ.IsoRel (D m h)) :
    ∃ E, IsSelectedExecution R Lcut X E := by
  obtain ⟨E, hv, hsome, hvar⟩ := exists_frozenOutputs hMGU Lcut D fun m h => (hcs m h).1.1
  refine ⟨E, fun o => D o.val (hv o), fun o => hcs _ _, fun o o' h => Subtype.ext
    (hsep _ _ _ _ h), fun δ h₁ h₂ => ?_, hvar⟩
  obtain ⟨m, h, hδ⟩ := hcov δ h₁ h₂
  exact ⟨⟨m, hsome m h⟩, hδ⟩

/-- **An execution from a family of representatives** (support; ledger S0.exec; H3c.2: "construct
finite family of representatives, using the four-case class count; the incomplete cases need no
nonempty SiteChain"), under `HMGU`: given, for each valid index, a correct saturated diagram,
pairwise not isomorphic, and covering every correct saturated diagram, the constellation of their
frozen outputs under principal solutions (`exists_frozenOutputs`) is an execution (`IsExecution`).
`exists_isSelectedExecution`'s ordinary form: no site chain is asked, so a factor may be empty, and
the index set may be empty. With choice: the principal solutions are chosen. -/
theorem exists_isExecution (hMGU : HMGU) {valid : Nat → Prop}
    (D : ∀ m, valid m → LinkDiagram X R) (hcs : ∀ m h, (D m h).CorrectSaturated)
    (hsep : ∀ m m' h h', (D m h).IsoRel (D m' h') → m = m')
    (hcov : ∀ δ : LinkDiagram X R, δ.CorrectSaturated → ∃ m h, δ.IsoRel (D m h)) :
    ∃ E, IsExecution R Lcut X E := by
  obtain ⟨E, hv, hsome, hvar⟩ := exists_frozenOutputs hMGU Lcut D fun m h => (hcs m h).1
  refine ⟨E, fun o => D o.val (hv o), fun o => hcs _ _, fun o o' h => Subtype.ext
    (hsep _ _ _ _ h), fun δ hδ => ?_, hvar⟩
  obtain ⟨m, h, hδ'⟩ := hcov δ hδ
  exact ⟨⟨m, hsome m h⟩, hδ'⟩

end Selected

/-! ## Nonempty conservativity and empty absorption (the review of #504)

The user's review of #504 (issuecomment-7339542342) asks, among its non-blocking follow-ups:
"Prove explicit nonempty conservativity: SelectedCompositeExecution iff CompositeExecution under
the appropriate nonempty PlainArrowShape assumptions", and "Generalize empty-factor absorption
beyond closed tables: for appropriate PlainArrowShape factors, if either is empty, selected
execution iff empty residual, without HMGU for the characterization". By the structural theorem
(`cutUnionDischarge_holds`), a saturated diagram of the cut union discharges the cut iff both
factors have a star. So with both factors nonempty every correct saturated diagram does, and the
selected execution asks what `IsExecution` asks (`isSelectedExecution_iff_of_discharged`); with
either empty none does, and the empty constellation is the one selected execution
(`isSelectedExecution_iff_eq_empty`). Each stated first, then proved. -/

/-- **The statement: with both factors nonempty, the selected executions are the executions** (the
review of #504, issuecomment-7339542342: "explicit nonempty conservativity"; stated before its
proof, `selectedConservativeNonempty_holds`; #58 record 7327471280, H3c.2, l. 19: "on any cut with
both nonempty per-star shaped factors every saturated diagram discharges, so selected execution
and IsExecution have the same admissible outputs, even if the two factors are partial or
nondeterminate"): for factors `f` and `g` in the fragment (`PlainArrowShape`), each with a star,
- at every relocations of a composite, `E` is a selected execution of the cut union iff it is an
  execution of it (`IsExecution`);
- so `E` is a selected composite of `f` then `g` (`SelectedCompositeExecution`) iff it is a
  composite (`CompositeExecution`).

For every `E`, with no `HMGU`, and with no typing, no closed guards, no functionality and no
exhaustiveness asked of the factors. -/
def selectedConservativeNonempty : Prop :=
  ∀ (b : Nat) (f g : RawConstellation signature), PlainArrowShape f → PlainArrowShape g →
    (∃ k, Occurs f k) → (∃ j, Occurs g j) →
    (∀ (ρ₀ ρ₁ : SiteRelocation) (E : RawConstellation signature), CompositeRelocations ρ₀ ρ₁ →
      (IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
          (compositeUnion b ρ₀ ρ₁ f g) E ↔
        IsExecution DualD (cutSites (.negAtom b) (2, []) (3, [])) (compositeUnion b ρ₀ ρ₁ f g) E)) ∧
    ∀ E, SelectedCompositeExecution b f g E ↔ CompositeExecution b f g E

/-- **With both factors nonempty, the selected executions are the executions** (the review of #504;
generated; ledger G1.comp, given S0.exec; the statement `selectedConservativeNonempty`): every
correct saturated diagram of the cut union discharges the cut, both factors having a star
(`cutUnionDischarge_holds`), so the two predicates agree at every relocations
(`isSelectedExecution_iff_of_discharged`, whose proof keeps the representatives), and so do their
composite forms, which quantify over the same relocations. -/
theorem selectedConservativeNonempty_holds : selectedConservativeNonempty := by
  intro b f g hf hg hfn hgn
  have hrel : ∀ (ρ₀ ρ₁ : SiteRelocation) (E : RawConstellation signature),
      CompositeRelocations ρ₀ ρ₁ →
      (IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
          (compositeUnion b ρ₀ ρ₁ f g) E ↔
        IsExecution DualD (cutSites (.negAtom b) (2, []) (3, [])) (compositeUnion b ρ₀ ρ₁ f g) E) :=
    fun ρ₀ ρ₁ _ hρ => isSelectedExecution_iff_of_discharged fun δ hδ =>
      (cutUnionDischarge_holds b ρ₀ ρ₁ f g hρ hf hg δ hδ.2).2.2.mpr ⟨hfn, hgn⟩
  exact ⟨hrel, fun E => ⟨fun ⟨ρ₀, ρ₁, hρ, hE⟩ => ⟨ρ₀, ρ₁, hρ, (hrel ρ₀ ρ₁ E hρ).mp hE⟩,
    fun ⟨ρ₀, ρ₁, hρ, hE⟩ => ⟨ρ₀, ρ₁, hρ, (hrel ρ₀ ρ₁ E hρ).mpr hE⟩⟩⟩

/-- **The statement: with either factor empty, the one selected execution is the empty
constellation** (the review of #504, issuecomment-7339542342: "Generalize empty-factor absorption
beyond closed tables: for appropriate PlainArrowShape factors, if either is empty, selected
execution iff empty residual, without HMGU for the characterization"; stated before its proof,
`selectedEmptyAbsorbs_holds`; #58 record 7327471280, H3c.2, l. 21: "For source 0, every selected
output is empty"): for factors `f` and `g` in the fragment (`PlainArrowShape`), either of which has
no star,
- at every relocations of a composite, `E` is a selected execution of the cut union iff `E` is the
  empty constellation;
- so `E` is a selected composite of `f` then `g` iff `E` is the empty constellation.

For every `E`, and with no `HMGU`: the characterisation includes that the empty constellation is
a selected execution. The factors may have variables and pads: they need not be closed tables, and
no typing is asked, so a factor's sorts may be empty or not. -/
def selectedEmptyAbsorbs : Prop :=
  ∀ (b : Nat) (f g : RawConstellation signature), PlainArrowShape f → PlainArrowShape g →
    ((∀ k, ¬ Occurs f k) ∨ ∀ j, ¬ Occurs g j) →
    (∀ (ρ₀ ρ₁ : SiteRelocation) (E : RawConstellation signature), CompositeRelocations ρ₀ ρ₁ →
      (IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
          (compositeUnion b ρ₀ ρ₁ f g) E ↔
        E = emptyConstellation signature)) ∧
    ∀ E, SelectedCompositeExecution b f g E ↔ E = emptyConstellation signature

/-- **With either factor empty, the one selected execution is the empty constellation** (the review
of #504; generated; ledger G1.comp, given S0.exec; the statement `selectedEmptyAbsorbs`): a
saturated diagram of the cut union discharges the cut only if both factors have a star
(`cutUnionDischarge_holds`), so none does (`isSelectedExecution_iff_eq_empty`); a selected composite
is a selected execution at some relocations, and the empty constellation is one at R00's root
relocations (`compositeRelocations_root`). No principal unifier is used. -/
theorem selectedEmptyAbsorbs_holds : selectedEmptyAbsorbs := by
  intro b f g hf hg hempty
  have hrel : ∀ (ρ₀ ρ₁ : SiteRelocation) (E : RawConstellation signature),
      CompositeRelocations ρ₀ ρ₁ →
      (IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
          (compositeUnion b ρ₀ ρ₁ f g) E ↔
        E = emptyConstellation signature) :=
    fun ρ₀ ρ₁ _ hρ => isSelectedExecution_iff_eq_empty fun δ hδ hd => by
      obtain ⟨⟨k, hk⟩, ⟨j, hj⟩⟩ := (cutUnionDischarge_holds b ρ₀ ρ₁ f g hρ hf hg δ hδ.2).2.2.mp hd
      rcases hempty with h | h
      · exact h k hk
      · exact h j hj
  exact ⟨hrel, fun E => ⟨fun ⟨ρ₀, ρ₁, hρ, hE⟩ => (hrel ρ₀ ρ₁ E hρ).mp hE,
    fun hE => ⟨_, _, compositeRelocations_root, (hrel _ _ E compositeRelocations_root).mpr hE⟩⟩⟩

/-! ## Selected executions of closed tables: existence and conservation (H3c.2)

Stated first (`selectedExecutionExists`, `selectedExecutionConserves`), with the tables' rays, free
ports and output stars, then proved. -/

/-- **The statement: selected executions of a cut of closed tables exist** (H3c.2; stated before
its proof, `selectedExecutionExists_holds`; #58 record 7327471280, H3c.2: "Under HMGU every finite
table cut has an ordinary execution (construct finite family of representatives, using the
four-case class count; the incomplete cases need no nonempty SiteChain). Restrict it to get
selected-execution existence"): under `HMGU`, for closed tables `F` and `G`, either possibly
empty, at the relocations of a composite, the cut union has a selected execution. -/
def selectedExecutionExists : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature)),
    CompositeRelocations ρ₀ ρ₁ → ClosedRows F → ClosedRows G → HMGU →
    ∃ E, IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
      (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) E

/-- **The statement: selected executions of a cut of closed tables conserve the table composite**
(H3c.2; stated before its proof, `selectedExecutionConserves_holds`; #58 record 7327471280, H3c.2:
"Conversely every selected execution has exactly one occurrence for each compatible pair, whose
output is the two ground external rays, irrespective of principal solution and variant; no free
cut rays to freeze"): for closed tables `F` and `G`, at the relocations of a composite,
- freezing at the cut sites changes the output star of no correct saturated diagram that discharges
  the cut, under any principal solution: no cut ray is left free to freeze;
- every selected execution has exactly one occurrence for each compatible pair `(k, j)`: a key from
  its occurrences to the pairs, injective, onto the compatible pairs;
- and the star of each occurrence, for every choice of representatives, principal solutions and
  variants that `IsSelectedExecution` admits, is exactly the two ground external rays: two rays,
  `+(0)(c)` for the row `(c, d)` of `F` at `k`, and `−(1)(d')` for the row `(c', d')` of `G` at
  `j`. -/
def selectedExecutionConserves : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature)),
    CompositeRelocations ρ₀ ρ₁ → ClosedRows F → ClosedRows G →
    (∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
      δ.CorrectSaturated → δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) →
      ∀ u : ScopedEquation.PrincipalFamilySolution δ.equation,
        δ.outputStar u (cutSites (.negAtom b) (2, []) (3, [])) =
          δ.outputStar u fun _ => False) ∧
    ∀ E, IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
        (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) E →
      ∃ key : E.Occurrence → Nat × Nat,
        (∀ o o', key o = key o' → o = o') ∧
        (∀ k j, TableCompatible F G k j ↔ ∃ o, key o = (k, j)) ∧
        ∀ o, ∃ r r', F[(key o).1]? = some r ∧ G[(key o).2]? = some r' ∧ (E.starAt o).1 = 2 ∧
          (∃ i, (E.starAt o).2 i = LocalisedStellar.siteRay true (rootSite 0) r.1) ∧
          ∃ i, (E.starAt o).2 i = LocalisedStellar.siteRay false (rootSite 1) r'.2

section TableExecutions

variable {F G : List (Term signature × Term signature)} {b : Nat} {ρ₀ ρ₁ : SiteRelocation}

/-- **The rays of the cut union of two tables** (support; ledger S0.exec): at `4k`, the row
`(c, d)` of `F` at `k` as `+(0)(c)` at `0` and the cut ray `−(2)(d)` at `1`; at `2`, the wire; at
`2j + 1`, the row `(c', d')` of `G` at `j` as the cut ray `+(3)(c')` at `0` and `−(1)(d')` at
`1`. -/
theorem cutTable_ray_cases (hρ : CompositeRelocations ρ₀ ρ₁) {k p : Nat} {x : Term signature}
    (h : (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)).rayRef k p = some x) :
    (k % 4 = 0 ∧ ∃ r, F[k / 4]? = some r ∧
        ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) r.1) ∨
          (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 2) r.2))) ∨
      (k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 2) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 3) X))) ∨
      (k % 2 = 1 ∧ ∃ r, G[k / 2]? = some r ∧
        ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 3) r.1) ∨
          (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) r.2))) := by
  obtain ⟨h00, h01, h10, h11⟩ := hρ
  unfold compositeUnion at h
  rw [cutUnion_rayRef] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at h
    change ((rowTable G).mapRays ρ₁.ray).rayRef (k / 2) p = some x at h
    rw [RawConstellation.rayRef_mapRays] at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := rayRef_rowTable.mp hy
    · exact .inr (.inr ⟨h₁, r, hr, .inl ⟨rfl, by rw [LocalisedStellar.relocate_siteRay, h10]⟩⟩)
    · exact .inr (.inr ⟨h₁, r, hr, .inr ⟨rfl, by rw [LocalisedStellar.relocate_siteRay, h11]⟩⟩)
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h
      change ((rowTable F).mapRays ρ₀.ray).rayRef (k / 4) p = some x at h
      rw [RawConstellation.rayRef_mapRays] at h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := rayRef_rowTable.mp hy
      · exact .inl ⟨h₂, r, hr, .inl ⟨rfl, by rw [LocalisedStellar.relocate_siteRay, h00]⟩⟩
      · exact .inl ⟨h₂, r, hr, .inr ⟨rfl, by rw [LocalisedStellar.relocate_siteRay, h01]⟩⟩
    · rw [ite_eq_right h₂] at h
      obtain ⟨hj, hp⟩ := wire_negAtom_rayRef b (2, []) (3, []) h
      exact .inr (.inl ⟨by omega, hp⟩)

/-- **The free ports of a complete path of two tables** (support; ledger S0.exec; H3c.1: "both free
external ports are present"): in a saturated diagram through the star `k` of `F`, the wire and the
star `j` of `G`, the free ports are `F`'s input, at `0` of the star `4k`, and `G`'s output, at `1`
of the star `2j + 1`: the cut rays and the wire's two ports are used. -/
theorem cutTable_mem_freePorts (hρ : CompositeRelocations ρ₀ ρ₁) (hF : ClosedRows F)
    (hG : ClosedRows G)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD}
    (hsat : δ.Saturated) {k j : Nat} (hst : δ.VertexStars [4 * k, 2, 2 * j + 1]) {q : δ.Port} :
    q ∈ δ.freePorts ↔ (δ.map.vertex q.1 = 4 * k ∧ q.2.val = 0) ∨
      (δ.map.vertex q.1 = 2 * j + 1 ∧ q.2.val = 1) := by
  have hf := hF.plainArrowShape
  have hg := hG.plainArrowShape
  have hv := hst.1 q.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  have hr := δ.rayRef_starAt q.1 q.2
  rw [δ.mem_freePorts]
  rcases cutTable_ray_cases hρ hr with ⟨h4, r, -, ⟨hp, he⟩ | ⟨hp, he⟩⟩ | ⟨h2, ⟨hp, -⟩ | ⟨hp, -⟩⟩ |
      ⟨h1, r, -, ⟨hp, he⟩ | ⟨hp, he⟩⟩
  · -- `F`'s input: never used
    refine ⟨fun _ => .inl ⟨by omega, hp⟩, fun _ hu => ?_⟩
    rcases cutUnion_portUsed_cases hρ hf hg δ hu with ⟨t, ht⟩ | ⟨u, hu'⟩ | ⟨h2, -⟩
    · rw [hr, he] at ht
      exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj ht)).1 (by decide)
    · rw [hr, he] at hu'
      exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hu')).2.1 (by decide)
    · omega
  · -- `F`'s cut ray: used
    rw [he] at hr
    refine ⟨fun hn => absurd (hsat _ (cutUnion_linkable_cutRay hρ hf hg δ (by omega) hr
      (.inl rfl))) hn, fun h => ?_⟩
    rcases h with ⟨-, h0⟩ | ⟨h1, -⟩
    · omega
    · omega
  · -- the wire's port `0`: used, since there is an `f` vertex
    obtain ⟨v₀, hv₀⟩ := hst.2 (4 * k) (by simp)
    have hu := ((cutUnion_wirePort_used_iff hρ hf hg hsat h2).1.mpr ⟨v₀, by omega⟩)
    rw [← hp] at hu
    refine ⟨fun hn => absurd hu hn, fun h => ?_⟩
    rcases h with ⟨h', -⟩ | ⟨h', -⟩ <;> omega
  · -- the wire's port `1`: used, since there is a `g` vertex
    obtain ⟨v₂, hv₂⟩ := hst.2 (2 * j + 1) (by simp)
    have hu := ((cutUnion_wirePort_used_iff hρ hf hg hsat h2).2.mpr ⟨v₂, by omega⟩)
    rw [← hp] at hu
    refine ⟨fun hn => absurd hu hn, fun h => ?_⟩
    rcases h with ⟨h', -⟩ | ⟨h', -⟩ <;> omega
  · -- `G`'s cut ray: used
    rw [he] at hr
    refine ⟨fun hn => absurd (hsat _ (cutUnion_linkable_cutRay hρ hf hg δ (by omega) hr
      (.inr rfl))) hn, fun h => ?_⟩
    rcases h with ⟨h', -⟩ | ⟨-, h1'⟩
    · omega
    · omega
  · -- `G`'s output: never used
    refine ⟨fun _ => .inr ⟨by omega, hp⟩, fun _ hu => ?_⟩
    rcases cutUnion_portUsed_cases hρ hf hg δ hu with ⟨t, ht⟩ | ⟨u, hu'⟩ | ⟨h2, -⟩
    · rw [hr, he] at ht
      exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj ht)).2.1 (by decide)
    · rw [hr, he] at hu'
      exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hu')).1 (by decide)
    · omega

/-- **The output star of a complete path of two tables** (support; ledger S0.exec; H3c.2: "its
output is the two ground external rays, irrespective of principal solution and variant"): for
every principal solution, frozen at any sites apart from the roots `0` and `1`, the output star of a
correct saturated diagram through the row `(c, d)` of `F` at `k`, the wire and the row `(c', d')`
of `G` at `j` has two rays, `+(0)(c)` and `−(1)(d')`, each its port's ground ray, unchanged by
the substitution and by freezing. -/
theorem cutTable_outputStar (hρ : CompositeRelocations ρ₀ ρ₁) (hF : ClosedRows F)
    (hG : ClosedRows G)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD}
    (hsat : δ.Saturated) {k j : Nat} {r r' : Term signature × Term signature}
    (hk : F[k]? = some r) (hj : G[j]? = some r') (hst : δ.VertexStars [4 * k, 2, 2 * j + 1])
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (h0 : ¬ Lcut (rootSite 0)) (h1 : ¬ Lcut (rootSite 1)) :
    (∀ q ∈ δ.freePorts, δ.outputRay u Lcut q =
        if δ.map.vertex q.1 = 4 * k then LocalisedStellar.siteRay true (rootSite 0) r.1
        else LocalisedStellar.siteRay false (rootSite 1) r'.2) ∧
      (δ.outputStar u Lcut).1 = 2 ∧
      (∃ i, (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay true (rootSite 0) r.1) ∧
      (∃ i, (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay false (rootSite 1) r'.2) ∧
      ∀ i, (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay true (rootSite 0) r.1 ∨
        (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay false (rootSite 1) r'.2 := by
  have hrow := hF r (List.mem_of_getElem? hk)
  have hrow' := hG r' (List.mem_of_getElem? hj)
  have hne : 4 * k ≠ 2 * j + 1 := by omega
  -- the ray at each free port
  have ray : ∀ q ∈ δ.freePorts, δ.outputRay u Lcut q =
      if δ.map.vertex q.1 = 4 * k then LocalisedStellar.siteRay true (rootSite 0) r.1
      else LocalisedStellar.siteRay false (rootSite 1) r'.2 := by
    intro q hq
    have hr := δ.rayRef_starAt q.1 q.2
    rw [LinkDiagram.outputRay_eq]
    rcases (cutTable_mem_freePorts hρ hF hG hsat hst).mp hq with ⟨hv, hp⟩ | ⟨hv, hp⟩
    · rw [hv] at hr
      rcases cutTable_ray_cases hρ hr with ⟨-, r₀, hr₀, ⟨-, he⟩ | ⟨hp', -⟩⟩ | ⟨h2, -⟩ |
          ⟨h1', -⟩
      · rw [show 4 * k / 4 = k by omega, hk] at hr₀
        obtain rfl := Option.some.inj hr₀
        rw [he, ite_eq_left hv, LocalisedStellar.subst_siteRay,
          Term.subst_of_ground hrow.1.2]
        exact freezeRay_siteRay h0 hrow.1.1
      · omega
      · omega
      · omega
    · rw [hv] at hr
      rcases cutTable_ray_cases hρ hr with ⟨h4, -⟩ | ⟨h2, -⟩ | ⟨-, r₀, hr₀, ⟨hp', -⟩ | ⟨-, he⟩⟩
      · omega
      · omega
      · omega
      · rw [show (2 * j + 1) / 2 = j by omega, hj] at hr₀
        obtain rfl := Option.some.inj hr₀
        rw [he, ite_eq_right (show ¬ δ.map.vertex q.1 = 4 * k by omega),
          LocalisedStellar.subst_siteRay, Term.subst_of_ground hrow'.2.2]
        exact freezeRay_siteRay h1 hrow'.2.1
  -- the two free ports
  obtain ⟨v₀, hv₀⟩ := hst.2 (4 * k) (by simp)
  obtain ⟨v₂, hv₂⟩ := hst.2 (2 * j + 1) (by simp)
  have hp₀ : 0 < (δ.starAt v₀).1 := δ.lt_of_rayRef_vertex (p := 0) (by
    rw [hv₀]; exact (cutTable_first_rays (b := b) (G := G) hρ hk).1)
  have hp₂ : 1 < (δ.starAt v₂).1 := δ.lt_of_rayRef_vertex (p := 1) (by
    rw [hv₂]; exact (cutTable_second_rays (b := b) (F := F) hρ hj).2)
  let q₀ : δ.Port := ⟨v₀, ⟨0, hp₀⟩⟩
  let q₂ : δ.Port := ⟨v₂, ⟨1, hp₂⟩⟩
  have hq₀ : q₀ ∈ δ.freePorts := (cutTable_mem_freePorts hρ hF hG hsat hst).mpr (.inl ⟨hv₀, rfl⟩)
  have hq₂ : q₂ ∈ δ.freePorts := (cutTable_mem_freePorts hρ hF hG hsat hst).mpr (.inr ⟨hv₂, rfl⟩)
  have hfp : ∀ q : δ.Port, q ∈ δ.freePorts ↔ q ∈ [q₀, q₂] := by
    intro q
    rw [cutTable_mem_freePorts hρ hF hG hsat hst]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨hv, hp⟩ | ⟨hv, hp⟩)
      · refine .inl (δ.port_ext (cutUnion_vertex_eq_of_slot hρ hF.plainArrowShape
          hG.plainArrowShape δ (by rw [hv, hv₀])) hp)
      · refine .inr (δ.port_ext (cutUnion_vertex_eq_of_slot hρ hF.plainArrowShape
          hG.plainArrowShape δ (by rw [hv, hv₂])) hp)
    · rintro (rfl | rfl)
      · exact .inl ⟨hv₀, rfl⟩
      · exact .inr ⟨hv₂, rfl⟩
  have hnd : [q₀, q₂].Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    rw [List.mem_singleton] at h
    have := congrArg (fun q : δ.Port => δ.map.vertex q.1) h
    simp only [q₀, q₂, hv₀, hv₂] at this
    exact hne this
  have hlen : δ.freePorts.length = 2 :=
    ((List.perm_ext_iff_of_nodup δ.nodup_freePorts hnd).mpr hfp).length_eq
  refine ⟨ray, ?_, ?_, ?_, fun i => ?_⟩
  · show (δ.freePorts.map (δ.outputRay u Lcut)).length = 2
    rw [List.length_map, hlen]
  · obtain ⟨i, hi⟩ := δ.exists_freePortAt u Lcut hq₀
    refine ⟨i, ?_⟩
    rw [δ.outputStar_apply, ray _ (by rw [hi]; exact hq₀), hi, ite_eq_left hv₀]
  · obtain ⟨i, hi⟩ := δ.exists_freePortAt u Lcut hq₂
    refine ⟨i, ?_⟩
    rw [δ.outputStar_apply, ray _ (by rw [hi]; exact hq₂), hi,
      ite_eq_right (show ¬ δ.map.vertex q₂.1 = 4 * k by rw [hv₂]; omega)]
  · rw [δ.outputStar_apply, ray _ (δ.freePortAt_mem u Lcut i)]
    split
    · exact .inl rfl
    · exact .inr rfl

/-- **With an empty table, no diagram discharges the cut, and every selected execution is empty**
(support; ledger S0.exec; H3c.2: "the incomplete cases need no nonempty SiteChain"): the empty
constellation is then a selected execution, with no principal unifier asked (no `HMGU`), and every
selected execution has no star. The closed-table case of `selectedEmptyAbsorbs_holds`, an empty
table having no star. -/
theorem cutTable_selected_incomplete (hρ : CompositeRelocations ρ₀ ρ₁) (hF : ClosedRows F)
    (hG : ClosedRows G) (h : F = [] ∨ G = []) :
    IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
        (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) (emptyConstellation signature) ∧
      ∀ E, IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
        (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) E → ∀ k, E k = none := by
  have hempty : (∀ k, ¬ Occurs (rowTable F) k) ∨ ∀ j, ¬ Occurs (rowTable G) j := by
    rcases h with rfl | rfl
    · exact .inl fun k hk => Nat.not_lt_zero _ (occurs_rowTable.mp hk)
    · exact .inr fun j hj => Nat.not_lt_zero _ (occurs_rowTable.mp hj)
  have hrel := (selectedEmptyAbsorbs_holds b _ _ hF.plainArrowShape hG.plainArrowShape hempty).1
    ρ₀ ρ₁
  exact ⟨(hrel _ hρ).mpr rfl, fun E hE k => by rw [(hrel E hρ).mp hE]; rfl⟩

end TableExecutions

/-- **Selected executions of a cut of closed tables exist** (H3c.2; generated; ledger G1.comp,
given S0.exec and L.hMGU; the statement `selectedExecutionExists`): under `HMGU`, the frozen outputs
of the complete paths, one for each compatible pair (`cutUnion_path_witness`), indexed by
`j + |G| · k`, are a selected execution (`exists_isSelectedExecution`): they discharge the cut, have
distinct stars, and cover every correct saturated diagram that discharges it
(`cutTableDischargedClasses_holds`). With an empty table the family is empty; no site chain is
used. With choice, through the witnesses and the principal solutions. -/
theorem selectedExecutionExists_holds : selectedExecutionExists := by
  intro b ρ₀ ρ₁ F G hρ hF hG hMGU
  have hf := hF.plainArrowShape
  have hg := hG.plainArrowShape
  have hD := cutTableDischargedClasses_holds b ρ₀ ρ₁ F G hρ hF hG
  let N := G.length
  have wit : ∀ m, TableCompatible F G (m / N) (m % N) →
      ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
        δ.CorrectSaturated ∧ δ.VertexStars [4 * (m / N), 2, 2 * (m % N) + 1] := by
    rintro m ⟨r, r', hk, hj, hrr⟩
    refine cutUnion_path_witness hρ hf hg (cutTable_first_rays hρ hk).2
      (cutTable_second_rays hρ hj).1 ?_
    rw [hrr]
    exact ⟨fun x => .var x, fun x => .var x, rfl⟩
  refine exists_isSelectedExecution hMGU (valid := fun m => TableCompatible F G (m / N) (m % N))
    (fun m h => Classical.choose (wit m h)) (fun m h => ⟨(Classical.choose_spec (wit m h)).1,
      (hD _ (Classical.choose_spec (wit m h)).1).mpr ⟨_, _, h,
        (Classical.choose_spec (wit m h)).2⟩⟩) (fun m m' h h' hiso => ?_) (fun δ h₁ h₂ => ?_)
  · have hs := (Classical.choose_spec (wit m h)).2
    have hs' := (Classical.choose_spec (wit m' h')).2
    have e₀ := hiso.mem_of_vertexStars hs hs' (x := 4 * (m / N)) (by simp)
    have e₂ := hiso.mem_of_vertexStars hs hs' (x := 2 * (m % N) + 1) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e₀ e₂
    have hdiv : m / N = m' / N := by omega
    have hmod : m % N = m' % N := by omega
    rw [← Nat.div_add_mod m N, ← Nat.div_add_mod m' N, hdiv, hmod]
  · obtain ⟨k, j, hc, hst⟩ := (hD δ h₁).mp h₂
    obtain ⟨r, r', hk, hj, hrr⟩ := hc
    have hjN : j < N := (List.getElem?_eq_some_iff.mp hj).1
    have hN : 0 < N := by omega
    have hm₁ : (j + N * k) / N = k := by
      rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hjN, Nat.zero_add]
    have hm₂ : (j + N * k) % N = j := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjN]
    have hv : TableCompatible F G ((j + N * k) / N) ((j + N * k) % N) := by
      rw [hm₁, hm₂]
      exact ⟨r, r', hk, hj, hrr⟩
    refine ⟨j + N * k, hv, cutUnion_isoRel_of_vertexStars hρ hf hg h₁.2
      (Classical.choose_spec (wit _ hv)).1.2 (cutUnion_slots_apart k j) hst ?_⟩
    have hl : [4 * ((j + N * k) / N), 2, 2 * ((j + N * k) % N) + 1] = [4 * k, 2, 2 * j + 1] := by
      rw [hm₁, hm₂]
    exact hl ▸ (Classical.choose_spec (wit _ hv)).2

/-- **Selected executions of a cut of closed tables conserve the table composite** (H3c.2;
generated; ledger G1.comp, given S0.exec; the statement `selectedExecutionConserves`): every
representative is a complete path through a compatible pair (`cutTableDischargedClasses_holds`),
which keys its occurrence; two occurrences with one key have isomorphic representatives
(`cutUnion_isoRel_of_vertexStars`), so are one; every compatible pair's complete path discharges
the cut, so is covered; and the output star of a complete path is its two ground external rays,
under every principal solution, unchanged by freezing (`cutTable_outputStar`), which a variant
keeps, ground rays being fixed by renaming. With choice, through the keys. -/
theorem selectedExecutionConserves_holds : selectedExecutionConserves := by
  intro b ρ₀ ρ₁ F G hρ hF hG
  have hf := hF.plainArrowShape
  have hg := hG.plainArrowShape
  have hD := cutTableDischargedClasses_holds b ρ₀ ρ₁ F G hρ hF hG
  have h0 : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 0) :=
    not_cutSites_composite (by decide) (by decide)
  have h1 : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 1) :=
    not_cutSites_composite (by decide) (by decide)
  refine ⟨fun δ hcs hd u => ?_, fun E ⟨rep, hcs, hiso, hcov, hvar⟩ => ?_⟩
  · -- no cut ray is left free to freeze
    obtain ⟨k, j, ⟨r, r', hk, hj, -⟩, hst⟩ := (hD δ hcs).mp hd
    have hL := (cutTable_outputStar hρ hF hG hcs.2 hk hj hst u h0 h1).1
    have hF' := (cutTable_outputStar (Lcut := fun _ => False) hρ hF hG hcs.2 hk hj hst u
      (fun h => h) (fun h => h)).1
    show listStar (δ.freePorts.map _) = listStar (δ.freePorts.map _)
    exact congrArg listStar (List.map_congr_left fun q hq => (hL q hq).trans (hF' q hq).symm)
  · have hkey : ∀ o, ∃ kj : Nat × Nat, TableCompatible F G kj.1 kj.2 ∧
        (rep o).VertexStars [4 * kj.1, 2, 2 * kj.2 + 1] := fun o => by
      obtain ⟨k, j, hc, hst⟩ := (hD (rep o) (hcs o).1).mp (hcs o).2
      exact ⟨(k, j), hc, hst⟩
    let key : E.Occurrence → Nat × Nat := fun o => Classical.choose (hkey o)
    have hks : ∀ o, TableCompatible F G (key o).1 (key o).2 ∧
        (rep o).VertexStars [4 * (key o).1, 2, 2 * (key o).2 + 1] :=
      fun o => Classical.choose_spec (hkey o)
    -- the stars of one star list name one pair
    have pairOf : ∀ {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD}
        {k j k' j' : Nat}, δ.VertexStars [4 * k, 2, 2 * j + 1] →
          δ.VertexStars [4 * k', 2, 2 * j' + 1] → k = k' ∧ j = j' := by
      intro δ k j k' j' hs hs'
      obtain ⟨v₀, hv₀⟩ := hs.2 (4 * k) (by simp)
      obtain ⟨v₂, hv₂⟩ := hs.2 (2 * j + 1) (by simp)
      have e₀ := hs'.1 v₀
      have e₂ := hs'.1 v₂
      rw [hv₀] at e₀
      rw [hv₂] at e₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e₀ e₂
      exact ⟨by omega, by omega⟩
    refine ⟨key, fun o o' h => hiso o o' ?_, fun k j => ⟨fun hc => ?_, fun ⟨o, ho⟩ => ?_⟩,
      fun o => ?_⟩
    · have hs := (hks o).2
      have hs' := (hks o').2
      rw [show key o = key o' from h] at hs
      exact cutUnion_isoRel_of_vertexStars hρ hf hg (hcs o).1.2 (hcs o').1.2
        (cutUnion_slots_apart _ _) hs hs'
    · obtain ⟨r, r', hk, hj, hrr⟩ := hc
      obtain ⟨δ, hδ, hst⟩ := cutUnion_path_witness (b := b) hρ hf hg
        (cutTable_first_rays hρ hk).2 (cutTable_second_rays hρ hj).1
        (by rw [hrr]; exact ⟨fun x => .var x, fun x => .var x, rfl⟩)
      obtain ⟨o, ho⟩ := hcov δ hδ ((hD δ hδ).mpr ⟨k, j, ⟨r, r', hk, hj, hrr⟩, hst⟩)
      refine ⟨o, ?_⟩
      have hs := (ho.vertexStars_iff _).mp hst
      obtain ⟨e₁, e₂⟩ := pairOf hs (hks o).2
      exact Prod.ext e₁.symm e₂.symm
    · have hc := (hks o).1
      rw [show key o = (k, j) from ho] at hc
      exact hc
    · obtain ⟨⟨r, r', hk, hj, -⟩, hst⟩ := hks o
      obtain ⟨u, π, ν, hν⟩ := hvar o
      obtain ⟨-, hsize, ⟨i₀, hi₀⟩, ⟨i₂, hi₂⟩, hall⟩ :=
        cutTable_outputStar hρ hF hG (hcs o).1.2 hk hj hst u h0 h1
      have hrow := hF r (List.mem_of_getElem? hk)
      have hrow' := hG r' (List.mem_of_getElem? hj)
      -- a ray of the star renamed onto a ground ray is that ray
      have back : ∀ {i : Fin (E.starAt o).1} {c : Bool} {ℓ : StableSite} {t : Term signature},
          Term.Ground t → Term.rename ν.forward ((E.starAt o).2 i) =
            LocalisedStellar.siteRay c ℓ t → (E.starAt o).2 i = LocalisedStellar.siteRay c ℓ t :=
        fun ht h => by
          rw [eq_siteRay_of_rename h, Term.rename_eq_subst, Term.subst_of_ground ht]
      refine ⟨r, r', hk, hj, ?_, ⟨π.backward i₀, back hrow.1.2 ?_⟩,
        ⟨π.backward i₂, back hrow'.2.2 ?_⟩⟩
      · refine Nat.le_antisymm ?_ ?_
        · rw [← hsize]
          exact fin_le_of_injective π.forward fun x y h => by
            rw [← π.leftInv x, ← π.leftInv y, h]
        · rw [← hsize]
          exact fin_le_of_injective π.backward fun x y h => by
            rw [← π.rightInv x, ← π.rightInv y, h]
      · rw [hν, π.rightInv, hi₀]
      · rw [hν, π.rightInv, hi₂]

/-! ## Ordinary executions of a cut of closed tables, in all four presence cases (review of #504)

The review of #504 asks to "separate ordinary table execution existence in all four cases under
HMGU": H3c.2's route, "Under HMGU every finite table cut has an ordinary execution (construct finite
family of representatives, using the four-case class count; the incomplete cases need no nonempty
SiteChain). Restrict it to get selected-execution existence". Stated first, then proved. Restricting
the execution (`isSelectedExecution_restrict`) gives a selected one, `selectedExecutionExists`
again. -/

/-- **The statement: a cut of closed tables has an ordinary execution, in all four presence cases**
(the review of #504, issuecomment-7339542342: "separate ordinary table execution existence in all
four cases under HMGU"; stated before its proof, `tableExecutionExists_holds`; #58 record
7327471280, H3c.2, l. 19: "Under HMGU every finite table cut has an ordinary execution (construct
finite family of representatives, using the four-case class count; the incomplete cases need no
nonempty SiteChain)"): under `HMGU`, for closed tables `F` and `G` at the relocations of a
composite, whether both are nonempty, only `F` is empty, only `G` is, or both are, the cut union has
an execution (`IsExecution`): the composite of `F` then `G` by ordinary execution exists. -/
def tableExecutionExists : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature)),
    CompositeRelocations ρ₀ ρ₁ → ClosedRows F → ClosedRows G → HMGU →
    ∃ E, IsExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
      (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) E

/-- **A cut of closed tables has an ordinary execution, in all four presence cases** (the review of
#504; generated; ledger G1.comp, given S0.exec and L.hMGU; the statement `tableExecutionExists`): by
the four-case class count, a family of distinct representatives that cover every correct saturated
diagram, with no site chain (`exists_isExecution`): the bare wire when both tables are empty
(`cutTableClassesBothEmpty_holds`), the wire–`g` paths when only `F` is
(`cutTableClassesFirstEmpty_holds`), the `f`–wire paths when only `G` is
(`cutTableClassesSecondEmpty_holds`); and when both are nonempty every class discharges the cut, so
a selected execution (`selectedExecutionExists_holds`) is an execution
(`selectedConservativeNonempty_holds`). With choice, through the witnesses and the principal
solutions. -/
theorem tableExecutionExists_holds : tableExecutionExists := by
  intro b ρ₀ ρ₁ F G hρ hF hG hMGU
  by_cases hFe : F = []
  · by_cases hGe : G = []
    · -- both empty: the bare wire, one class
      obtain ⟨δ₀, ⟨hcs, -⟩, hcov⟩ := cutTableClassesBothEmpty_holds b ρ₀ ρ₁ F G hρ hF hG hFe hGe
      exact exists_isExecution hMGU (valid := fun m => m = 0) (fun _ _ => δ₀) (fun _ _ => hcs)
        (fun _ _ h h' _ => h.trans h'.symm) fun δ hδ => ⟨0, rfl, hcov δ hδ⟩
    · -- only `F` empty: the wire–`g` paths, one for each row of `G`
      obtain ⟨D, hD, hsep, hcov⟩ := cutTableClassesFirstEmpty_holds b ρ₀ ρ₁ F G hρ hF hG hFe hGe
      exact exists_isExecution hMGU (valid := fun m => m < G.length) (fun m h => D ⟨m, h⟩)
        (fun _ _ => (hD _).1) (fun _ _ _ _ h => congrArg Fin.val (hsep _ _ h)) fun δ hδ => by
          obtain ⟨j, hj⟩ := hcov δ hδ
          exact ⟨j.val, j.isLt, hj⟩
  · by_cases hGe : G = []
    · -- only `G` empty: the `f`–wire paths, one for each row of `F`
      obtain ⟨D, hD, hsep, hcov⟩ := cutTableClassesSecondEmpty_holds b ρ₀ ρ₁ F G hρ hF hG hGe hFe
      exact exists_isExecution hMGU (valid := fun m => m < F.length) (fun m h => D ⟨m, h⟩)
        (fun _ _ => (hD _).1) (fun _ _ _ _ h => congrArg Fin.val (hsep _ _ h)) fun δ hδ => by
          obtain ⟨k, hk⟩ := hcov δ hδ
          exact ⟨k.val, k.isLt, hk⟩
    · -- both nonempty: every class discharges the cut, so a selected execution is an execution
      obtain ⟨E, hE⟩ := selectedExecutionExists_holds b ρ₀ ρ₁ F G hρ hF hG hMGU
      exact ⟨E, ((selectedConservativeNonempty_holds b _ _ hF.plainArrowShape hG.plainArrowShape
        ⟨0, occurs_rowTable.mpr (List.length_pos_iff.mpr hFe)⟩
        ⟨0, occurs_rowTable.mpr (List.length_pos_iff.mpr hGe)⟩).1 ρ₀ ρ₁ E hρ).mp hE⟩

/-! ## Explicit principal solutions: a cut of closed tables needs no `HMGU` (review of #528)

The user's review of #528 (review 6164388961) asks, in its items 3 and 7, whether a cut of closed
tables needs `HMGU` at all: "No theorem proves HMGU necessary for nonempty closed-table cuts;
explicit principal solutions for ground paths may remove the global hypothesis", and "Consider local
ground unifier existence before adding a second execution abstraction". It does not. Every edge of
a diagram of the cut union joins the wire's `X` to a cut payload (`cutUnion_edge_cases`), and a
closed table's cut payloads are ground. So an edge's equation says that the wire's variable is that
payload (`tableCut_edgeHolds_iff`), and the substitution that sends the wire's variable to it and
fixes every other variable is a principal solution, given explicitly
(`tableCutPrincipal_holds`): every solution sends the wire's variable there, so it factors through
this one by itself. With the four-case class count, which takes no `HMGU`, the cut union then has
an execution, and a selected one, in all four presence cases, with no hypothesis on unifiers
(`tableExecutionExistsUnconditional_holds`, `tableSelectedExecutionExistsUnconditional_holds`).
`tableExecutionExists` and `selectedExecutionExists` keep their statements, and are corollaries
(`tableExecutionExists_of_unconditional`). Each stated first, then proved. -/

section GroundPrincipal

/-- **Decoding a reified scoped term gives it back** (support; ledger S0.exec): `liftTerm` is a left
inverse of the reification `ScopedTerm.toSource (ScopeCode.forFin n)`, which is therefore injective.
`CaseTyped.EmptyTypeCalibration` proves the same as `liftTerm_toSource`; a calibration module is not
imported, so it is proved here, under another name. No choice. -/
theorem tableLiftTerm_toSource {n : Nat} (hn : 0 < n) :
    ∀ s : ScopedTerm signature (Fin n), liftTerm hn (s.toSource (ScopeCode.forFin n)) = s
  | .var v y => by
      show ScopedTerm.var (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode v y)).1
        (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode v y)).2 = .var v y
      rw [ScopeCode.forFinDecode_encode]
  | .app h args => congrArg (ScopedTerm.app h) (funext fun i => tableLiftTerm_toSource hn (args i))

/-- **A ground term, decoded, is fixed by every scoped substitution** (support; ledger S0.exec): it
has no variable. No choice. -/
theorem tableLiftTerm_subst_of_ground {n : Nat} (hn : 0 < n)
    (η : Fin n → Nat → ScopedTerm signature (Fin n)) :
    ∀ t : Term signature, Term.Ground t → ScopedTerm.subst η (liftTerm hn t) = liftTerm hn t
  | .var _, h => h.elim
  | .app head args, h => congrArg (ScopedTerm.app head)
      (funext fun i => tableLiftTerm_subst_of_ground hn η (args i) (h i))

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation} (δ : LinkDiagram X R)

/-- **A scoped substitution solves an edge's equation iff the edge holds under its reified reading**
(support; ledger S0.psh): reified, the two sides are the edge's rays under the reified substitution
(`SourceDualDescent.toSource_subst_fromTerm`), and the reification is injective
(`tableLiftTerm_toSource`). `CaseTyped.EmptyTypeCalibration` proves the same as
`LinkDiagram.satisfied_equation_iff`; a calibration module is not imported. No choice. -/
theorem satisfied_iff_edgeHolds
    (θ : Fin δ.graph.vertexCount → Nat → ScopedTerm signature (Fin δ.graph.vertexCount))
    (e : Fin δ.graph.edgeCount) :
    ScopedEquation.Satisfied θ (δ.equation e) ↔
      δ.EdgeHolds (fun v y => (θ v y).toSource (ScopeCode.forFin δ.graph.vertexCount)) e := by
  have key : ∀ (v : Fin δ.graph.vertexCount) (t : Term signature),
      (ScopedTerm.subst θ (ScopedTerm.fromTerm v t)).toSource
          (ScopeCode.forFin δ.graph.vertexCount) =
        Term.subst (fun y => (θ v y).toSource (ScopeCode.forFin δ.graph.vertexCount)) t :=
    fun v t => SourceDualDescent.toSource_subst_fromTerm _ θ v t
  constructor
  · intro h
    have h' := congrArg (ScopedTerm.toSource (ScopeCode.forFin δ.graph.vertexCount)) h
    change ScopedTerm.toSource _ (ScopedTerm.subst θ (ScopedTerm.fromTerm _ _)) =
      ScopedTerm.toSource _ (ScopedTerm.subst θ (ScopedTerm.fromTerm _ _)) at h'
    rw [key, key] at h'
    exact h'
  · intro h
    have h' : (ScopedTerm.subst θ (ScopedTerm.fromTerm (δ.graph.source e)
          (Term.underlying (δ.map.edge e).left.value))).toSource
            (ScopeCode.forFin δ.graph.vertexCount) =
        (ScopedTerm.subst θ (ScopedTerm.fromTerm (δ.graph.target e)
          (Term.underlying (δ.map.edge e).right.value))).toSource
            (ScopeCode.forFin δ.graph.vertexCount) := by
      rw [key, key]
      exact h
    have h'' := congrArg (liftTerm δ.connected.1) h'
    rw [tableLiftTerm_toSource, tableLiftTerm_toSource] at h''
    exact h''

/-- **A principal solution, given explicitly, from the ground values that every solution takes**
(support; ledger S0.exec; the review of #528, item 7: "Consider local ground unifier existence"):
let `det` pick some variables of the diagram's vertices and `t` give a ground term at each. If
sending those variables to their terms and fixing every other variable solves the diagram's
equations, and every solution of them takes the value `t v y` at each picked variable `(v, y)`,
then that substitution is a principal solution: a solution `η` factors through it by `η` itself,
which agrees with it at the picked variables and fixes their ground images. No unifier is asked
for, and nothing is chosen. -/
theorem exists_principal_of_groundValues (det : Fin δ.graph.vertexCount → Nat → Prop)
    [∀ v y, Decidable (det v y)] (t : Fin δ.graph.vertexCount → Nat → Term signature)
    (hground : ∀ v y, det v y → Term.Ground (t v y))
    (hsolves : δ.Solves fun v y => if det v y then t v y
      else .var ((ScopeCode.forFin δ.graph.vertexCount).encode v y))
    (hforced : ∀ ξ, δ.Solves ξ → ∀ v y, det v y → ξ v y = t v y) :
    ∃ u : ScopedEquation.PrincipalFamilySolution δ.equation, ∀ v y, u.substitution v y =
      if det v y then liftTerm δ.connected.1 (t v y) else .var v y := by
  have hn := δ.connected.1
  let θ : Fin δ.graph.vertexCount → Nat → ScopedTerm signature (Fin δ.graph.vertexCount) :=
    fun v y => if det v y then liftTerm hn (t v y) else .var v y
  have hread : (fun v y => (θ v y).toSource (ScopeCode.forFin δ.graph.vertexCount)) =
      fun v y => if det v y then t v y
        else .var ((ScopeCode.forFin δ.graph.vertexCount).encode v y) := by
    funext v y
    show (if det v y then liftTerm hn (t v y) else ScopedTerm.var v y).toSource _ = _
    by_cases h : det v y
    · rw [ite_eq_left h, ite_eq_left h, toSource_liftTerm]
    · rw [ite_eq_right h, ite_eq_right h]
      rfl
  refine ⟨⟨θ, fun e => (δ.satisfied_iff_edgeHolds θ e).mpr (by rw [hread]; exact hsolves e),
    fun η hη => ⟨η, fun v y => ?_⟩⟩, fun _ _ => rfl⟩
  show η v y = ScopedTerm.subst η (if det v y then liftTerm hn (t v y) else .var v y)
  by_cases h : det v y
  · rw [ite_eq_left h, tableLiftTerm_subst_of_ground hn η _ (hground v y h)]
    have hη' : δ.Solves fun v y => (η v y).toSource (ScopeCode.forFin δ.graph.vertexCount) :=
      fun e => (δ.satisfied_iff_edgeHolds η e).mp (hη e)
    rw [← hforced _ hη' v y h, tableLiftTerm_toSource]
  · rw [ite_eq_right h]
    rfl

end LinkDiagram

end GroundPrincipal

section CutPrincipal

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation} {f g : RawConstellation signature}

/-- **An edge of a cut union with ground cut payloads holds iff the wire's variable is the payload**
(support; ledger S0.exec; H3c.1: "Each incomplete path is correct by assigning the wire its attached
closed value"): for factors in the fragment whose cut payloads are ground, `f`'s outputs and `g`'s
inputs, every edge of a diagram of the cut union has an end `c` at the wire and its other end at a
cut ray whose payload `m` is ground, an output of `f` or an input of `g`; and a substitution makes
the edge hold iff it sends the wire's variable, the variable `0` of that vertex, to `m`. Each
equation is between the wire's `X` and a ground payload (`cutUnion_edge_cases`). -/
theorem tableCut_edgeHolds_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g)
    (hfg : ∀ k p t, f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      Term.Ground t)
    (hgg : ∀ j q u, g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u) →
      Term.Ground u)
    (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD) (e : Fin δ.graph.edgeCount) :
    ∃ (c : Bool) (m : Term signature), δ.map.vertex (δ.map.endPort e c).vertex = 2 ∧
      Term.Ground m ∧
      ((∃ k p, f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) m)) ∨
        ∃ j q, g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) m)) ∧
      ∀ ξ : Fin δ.graph.vertexCount → Nat → Term signature,
        δ.EdgeHolds ξ e ↔ ξ (δ.map.endPort e c).vertex 0 = m := by
  obtain ⟨c, hc, hcase⟩ := cutUnion_edge_cases hρ hf hg δ e
  have ray : ∀ (bb : Bool) {x : Term signature},
      (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e bb).vertex)
        (δ.map.endPort e bb).position = some x → δ.endRay e bb = x :=
    fun bb _ h => Option.some.inj ((δ.rayRef_endPort e bb).symm.trans h)
  -- the equation of the two ends, read at the wire's end
  have key : ∀ {bw bo : Bool} {ℓ : StableSite} {m : Term signature}, PlainTerm m → Term.Ground m →
      δ.endRay e c = LocalisedStellar.siteRay bw ℓ X →
      δ.endRay e (!c) = LocalisedStellar.siteRay bo ℓ m →
      ∀ ξ : Fin δ.graph.vertexCount → Nat → Term signature,
        δ.EdgeHolds ξ e ↔ ξ (δ.map.endPort e c).vertex 0 = m := by
    intro bw bo ℓ m hpm hgm hw ho ξ
    have h₁ : δ.endTerm ξ e c =
        .app (.plain ℓ.colour) (fun _ => ξ (δ.map.endPort e c).vertex 0) := by
      unfold LinkDiagram.endTerm
      rw [hw, LocalisedStellar.subst_underlying_siteRay _ _ _ (show PlainTerm X from .var 0)]
      rfl
    have h₂ : δ.endTerm ξ e (!c) = .app (.plain ℓ.colour) (fun _ => m) := by
      unfold LinkDiagram.endTerm
      rw [ho, LocalisedStellar.subst_underlying_siteRay _ _ _ hpm, Term.subst_of_ground hgm]
    have h₃ : δ.endTerm ξ e c = δ.endTerm ξ e (!c) ↔ ξ (δ.map.endPort e c).vertex 0 = m := by
      rw [h₁, h₂]
      constructor
      · intro h
        injection h with _ h'
        exact congrFun h' ⟨0, LocalisedStellar.arity_site ℓ⟩
      · intro h
        rw [h]
    rw [LinkDiagram.edgeHolds_iff_endTerm]
    cases c
    · exact h₃
    · exact ⟨fun h => h₃.mp h.symm, fun h => (h₃.mpr h).symm⟩
  rcases hcase with ⟨hp, h4, t, ht⟩ | ⟨hp, h1, u, hu⟩
  · have hpt := (cutUnion_siteRay_cases hρ hf hg ht).1
    have hft : ∃ k p, f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
      rcases cutUnion_ray_cases hρ hf hg ht with
        ⟨-, ⟨π, he, -⟩ | ⟨t', he, hr, -⟩ | ⟨hp', -⟩⟩ | ⟨h2, -⟩ | ⟨h1', -⟩
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact ⟨_, _, hr⟩
      · exact absurd hp' LocalisedStellar.siteRay_not_plain
      · omega
      · omega
    obtain ⟨k, p, hr⟩ := hft
    have hgt := hfg k p t hr
    exact ⟨c, t, hc, hgt, .inl ⟨k, p, hr⟩, key hpt hgt
      (ray c (by rw [hc, hp]; exact compositeUnion_rayRef_wire_zero)) (ray (!c) ht)⟩
  · have hpu := (cutUnion_siteRay_cases hρ hf hg hu).1
    have hgu' : ∃ j q, g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u) := by
      rcases cutUnion_ray_cases hρ hf hg hu with
        ⟨h4, -⟩ | ⟨h2, -⟩ | ⟨-, ⟨u', he, hr, -⟩ | ⟨s, he, -⟩ | ⟨hp', -⟩⟩
      · omega
      · omega
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact ⟨_, _, hr⟩
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · exact absurd hp' LocalisedStellar.siteRay_not_plain
    obtain ⟨j, q, hr⟩ := hgu'
    have hgu := hgg j q u hr
    exact ⟨c, u, hc, hgu, .inr ⟨j, q, hr⟩, key hpu hgu
      (ray c (by rw [hc, hp]; exact compositeUnion_rayRef_wire_one)) (ray (!c) hu)⟩

/-- **The principal solution of a correct diagram of a cut union with ground cut payloads, given
explicitly** (support; ledger S0.exec; the review of #528, item 3: "explicit principal solutions
for ground paths may remove the global hypothesis"): for factors in the fragment whose cut payloads
are ground, a correct diagram `δ` of the cut union, saturated or not, has a principal solution of
its equations, with no hypothesis on unifiers: the substitution that sends the wire's variable, the
variable `0` of the vertex at the star `2`, to a term `m` when the diagram has an edge, and fixes
every other variable. With an edge, `m` is ground, a cut payload of a factor, and the value of the
wire's variable under every solution; with none, the diagram has no equation and the substitution
is the identity. One wire vertex per diagram (`cutUnion_vertex_eq_of_slot`), each edge's equation
by `tableCut_edgeHolds_iff`, then `LinkDiagram.exists_principal_of_groundValues`. The factors need
not be closed tables: only the cut payloads are asked to be ground. -/
theorem tableCut_exists_principal (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g)
    (hfg : ∀ k p t, f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      Term.Ground t)
    (hgg : ∀ j q u, g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u) →
      Term.Ground u)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hcor : δ.Correct) :
    ∃ (m : Term signature) (u : ScopedEquation.PrincipalFamilySolution δ.equation),
      (∀ v y, u.substitution v y =
        if δ.map.vertex v = 2 ∧ y = 0 ∧ 0 < δ.graph.edgeCount then liftTerm δ.connected.1 m
        else .var v y) ∧
      (0 < δ.graph.edgeCount → Term.Ground m ∧
        ((∃ k p, f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) m)) ∨
          ∃ j q, g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) m)) ∧
        ∀ ξ, δ.Solves ξ → ∀ w, δ.map.vertex w = 2 → ξ w 0 = m) := by
  obtain ⟨ξ₀, hξ₀⟩ := δ.solves_of_correct hcor
  by_cases hpos : 0 < δ.graph.edgeCount
  · obtain ⟨c, m, hc, hgm, hfrom, hiff⟩ :=
      tableCut_edgeHolds_iff hρ hf hg hfg hgg δ ⟨0, hpos⟩
    -- every solution sends the wire's variable to `m`
    have hm : ∀ ξ, δ.Solves ξ → ∀ w, δ.map.vertex w = 2 → ξ w 0 = m := fun ξ hξ w hw => by
      obtain rfl : (δ.map.endPort ⟨0, hpos⟩ c).vertex = w :=
        cutUnion_vertex_eq_of_slot hρ hf hg δ (by rw [hc, hw])
      exact (hiff ξ).mp (hξ _)
    obtain ⟨u, hu⟩ := δ.exists_principal_of_groundValues
      (fun v y => δ.map.vertex v = 2 ∧ y = 0 ∧ 0 < δ.graph.edgeCount) (fun _ _ => m)
      (fun _ _ _ => hgm)
      (fun e => by
        obtain ⟨c', m', hc', -, -, hiff'⟩ := tableCut_edgeHolds_iff hρ hf hg hfg hgg δ e
        refine (hiff' _).mpr ?_
        show (if δ.map.vertex (δ.map.endPort e c').vertex = 2 ∧ 0 = 0 ∧ 0 < δ.graph.edgeCount
          then m else _) = m'
        rw [ite_eq_left ⟨hc', rfl, hpos⟩]
        exact (hm ξ₀ hξ₀ _ hc').symm.trans ((hiff' ξ₀).mp (hξ₀ e)))
      (fun ξ hξ v y h => by
        obtain ⟨hv, rfl, -⟩ := h
        exact hm ξ hξ v hv)
    exact ⟨m, u, hu, fun _ => ⟨hgm, hfrom, hm⟩⟩
  · obtain ⟨u, hu⟩ := δ.exists_principal_of_groundValues
      (fun v y => δ.map.vertex v = 2 ∧ y = 0 ∧ 0 < δ.graph.edgeCount) (fun _ _ => .var 0)
      (fun _ _ h => absurd h.2.2 hpos)
      (fun e => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) e.isLt) hpos)
      (fun _ _ _ _ h => absurd h.2.2 hpos)
    exact ⟨.var 0, u, hu, fun h => absurd h hpos⟩

end CutPrincipal

/-- **The statement: a correct diagram of a cut of closed tables has a principal solution, given
explicitly** (the review of #528, review 6164388961, item 3: "No theorem proves HMGU necessary for
nonempty closed-table cuts; explicit principal solutions for ground paths may remove the global
hypothesis"; stated before its proof, `tableCutPrincipal_holds`): for closed tables `F` and `G`,
either possibly empty, at the relocations of a composite, every correct diagram `δ` of the cut
union has a principal solution `u` of its equations, with no hypothesis on unifiers:
- `u` sends the variable `0` of the vertex at the wire, the wire's `X`, to a term `m` when `δ` has
  an edge, and fixes every other variable;
- when `δ` has an edge, `m` is ground, it is the output of a row of `F` or the input of a row of
  `G`, and every solution of `δ`'s equations sends the wire's variable to `m`.

So each equation is between the wire's variable and a closed payload, and the principal solution
is read off the diagram. In the library's sense (`ScopedEquation.PrincipalFamilySolution`): `u`
solves every equation, and every solution factors through it. -/
def tableCutPrincipal : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature)),
    CompositeRelocations ρ₀ ρ₁ → ClosedRows F → ClosedRows G →
    ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD, δ.Correct →
      ∃ (m : Term signature) (u : ScopedEquation.PrincipalFamilySolution δ.equation),
        (∀ v y, u.substitution v y =
          if δ.map.vertex v = 2 ∧ y = 0 ∧ 0 < δ.graph.edgeCount then liftTerm δ.connected.1 m
          else .var v y) ∧
        (0 < δ.graph.edgeCount → Term.Ground m ∧ ((∃ r ∈ F, r.2 = m) ∨ ∃ r ∈ G, r.1 = m) ∧
          ∀ ξ, δ.Solves ξ → ∀ w, δ.map.vertex w = 2 → ξ w 0 = m)

/-- **A correct diagram of a cut of closed tables has a principal solution, given explicitly** (the
review of #528, item 3; generated; ledger G1.comp, given S0.* and S1.wire; the statement
`tableCutPrincipal`): `tableCut_exists_principal`, a closed table's cut payloads being the outputs
of its rows as the first factor and their inputs as the second (`rayRef_rowTable`), each ground. No
`HMGU`. With choice only through the cut union's relocations: the solution is not chosen. -/
theorem tableCutPrincipal_holds : tableCutPrincipal := by
  intro b ρ₀ ρ₁ F G hρ hF hG δ hcor
  -- a table's ray at the output is a row's output, and its ray at the input a row's input
  have out : ∀ {K : List (Term signature × Term signature)} {k p : Nat} {t : Term signature},
      (rowTable K).rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) →
        ∃ r ∈ K, r.2 = t := by
    intro K k p t h
    obtain ⟨r, hr, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_rowTable.mp h
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact ⟨r, List.mem_of_getElem? hr, ((LocalisedStellar.siteRay_inj he).2.2).symm⟩
  have inp : ∀ {K : List (Term signature × Term signature)} {j q : Nat} {u : Term signature},
      (rowTable K).rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u) →
        ∃ r ∈ K, r.1 = u := by
    intro K j q u h
    obtain ⟨r, hr, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_rowTable.mp h
    · exact ⟨r, List.mem_of_getElem? hr, ((LocalisedStellar.siteRay_inj he).2.2).symm⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  obtain ⟨m, u, hu, hm⟩ := tableCut_exists_principal hρ hF.plainArrowShape hG.plainArrowShape
    (fun k p t h => by
      obtain ⟨r, hr, rfl⟩ := out h
      exact (hF r hr).2.2)
    (fun j q t h => by
      obtain ⟨r, hr, rfl⟩ := inp h
      exact (hG r hr).1.2) hcor
  refine ⟨m, u, hu, fun hpos => ?_⟩
  obtain ⟨hgm, hfrom, hall⟩ := hm hpos
  refine ⟨hgm, ?_, hall⟩
  rcases hfrom with ⟨k, p, h⟩ | ⟨j, q, h⟩
  · exact .inl (out h)
  · exact .inr (inp h)

section Constructor

variable {X : RawConstellation signature} {R : LinkRelation} {Lcut : StableSite → Prop}

/-- **An execution from a family of representatives with principal solutions** (support; ledger
S0.exec; the review of #517, item 7: "a general exists_isExecution_of_principalFamilies beside
Execution, with HMGU version as wrapper"): given a correct saturated diagram for each index of a
type coded in the naturals, pairwise not isomorphic, covering every correct saturated diagram, and
each with a principal solution of its equations, the constellation of their frozen outputs, the
star of an index at its code, is an execution (`IsExecution`). `exists_isExecution` with the
principal solutions given in place of `HMGU`; no site chain is asked, and the index type may be
empty. With choice: a principal solution of each diagram and the index of each code are chosen. -/
theorem tableExecution_of_principalFamily {ι : Type} (code : ι → Nat)
    (hcode : ∀ i i', code i = code i' → i = i') (D : ι → LinkDiagram X R)
    (hcs : ∀ i, (D i).CorrectSaturated) (hsep : ∀ i i', (D i).IsoRel (D i') → i = i')
    (hcov : ∀ δ : LinkDiagram X R, δ.CorrectSaturated → ∃ i, δ.IsoRel (D i))
    (hu : ∀ i, Nonempty (ScopedEquation.PrincipalFamilySolution (D i).equation)) :
    ∃ E, IsExecution R Lcut X E := by
  classical
  let E : RawConstellation signature := fun k =>
    if h : ∃ i, code i = k then
      some ((D (Classical.choose h)).outputStar (Classical.choice (hu _)) Lcut)
    else none
  have hex : ∀ o : E.Occurrence, ∃ i, code i = o.val := fun o => by
    have h := o.property
    refine Classical.byContradiction fun hn => ?_
    simp only [E, dite_eq_right hn] at h
    cases h
  let idx : E.Occurrence → ι := fun o => Classical.choose (hex o)
  have hidx : ∀ o, code (idx o) = o.val := fun o => Classical.choose_spec (hex o)
  have hsome : ∀ i, (E (code i)).isSome = true := fun i => by
    simp only [E, dite_eq_left (⟨i, rfl⟩ : ∃ i', code i' = code i)]
    rfl
  refine ⟨E, fun o => D (idx o), fun o => hcs _, fun o o' h => Subtype.ext ?_, fun δ hδ => ?_,
    fun o => ⟨Classical.choice (hu (idx o)), ?_⟩⟩
  · rw [← hidx o, ← hidx o', hsep _ _ h]
  · obtain ⟨i, hi⟩ := hcov δ hδ
    refine ⟨⟨code i, hsome i⟩, ?_⟩
    have e : idx ⟨code i, hsome i⟩ = i := hcode _ _ (hidx ⟨code i, hsome i⟩)
    show δ.IsoRel (D (idx ⟨code i, hsome i⟩))
    rw [e]
    exact hi
  · have hs : E.starAt o = (D (idx o)).outputStar (Classical.choice (hu (idx o))) Lcut := by
      unfold RawConstellation.starAt
      simp only [E, dite_eq_left (hex o)]
      rfl
    rw [hs]
    exact RawStar.Variant.refl _

end Constructor

/-- **The statement: a cut of closed tables has an execution, in all four presence cases, with no
hypothesis on unifiers** (the review of #528, review 6164388961, items 3 and 7; stated before its
proof, `tableExecutionExistsUnconditional_holds`; #58 record 7327471280, H3c.2, l. 19: "construct
finite family of representatives, using the four-case class count; the incomplete cases need no
nonempty SiteChain"): for closed tables `F` and `G` at the relocations of a composite, whether both
are nonempty, only `F` is empty, only `G` is, or both are, the cut union has an execution
(`IsExecution`). It is `tableExecutionExists` with no `HMGU`, which that statement takes and this
one does not. -/
def tableExecutionExistsUnconditional : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature)),
    CompositeRelocations ρ₀ ρ₁ → ClosedRows F → ClosedRows G →
    ∃ E, IsExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
      (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) E

/-- **The statement: a cut of closed tables has a selected execution, with no hypothesis on
unifiers** (the review of #528, review 6164388961, items 3 and 7; stated before its proof,
`tableSelectedExecutionExistsUnconditional_holds`): for closed tables `F` and `G`, either possibly
empty, at the relocations of a composite, the cut union has a selected execution
(`IsSelectedExecution`). It is `selectedExecutionExists` with no `HMGU`. -/
def tableSelectedExecutionExistsUnconditional : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (F G : List (Term signature × Term signature)),
    CompositeRelocations ρ₀ ρ₁ → ClosedRows F → ClosedRows G →
    ∃ E, IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
      (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) E

/-- **A cut of closed tables has an execution, in all four presence cases, with no hypothesis on
unifiers** (the review of #528, items 3 and 7; generated; ledger G1.comp, given S0.* and S1.wire;
the statement `tableExecutionExistsUnconditional`): by the four-case class count, which takes no
`HMGU`, a family of distinct representatives that cover every correct saturated diagram: the
complete paths, one for each compatible pair `(k, j)`, coded by `j + |G| · k`
(`cutTableClassesComplete_holds`); the wire–`g` paths (`cutTableClassesFirstEmpty_holds`); the
`f`–wire paths (`cutTableClassesSecondEmpty_holds`); or the bare wire
(`cutTableClassesBothEmpty_holds`). Each has a principal solution, given explicitly
(`tableCutPrincipal_holds`), so their frozen outputs are an execution
(`tableExecution_of_principalFamily`). With choice, through the witnesses and the output stars:
that constructor chooses, for each diagram, one of the principal solutions proved to exist. No
`HMGU` is assumed, and no unifier is searched for. -/
theorem tableExecutionExistsUnconditional_holds : tableExecutionExistsUnconditional := by
  intro b ρ₀ ρ₁ F G hρ hF hG
  have hu : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ (rowTable F) (rowTable G)) DualD,
      δ.CorrectSaturated → Nonempty (ScopedEquation.PrincipalFamilySolution δ.equation) :=
    fun δ hδ => by
      obtain ⟨-, u, -⟩ := tableCutPrincipal_holds b ρ₀ ρ₁ F G hρ hF hG δ hδ.1
      exact ⟨u⟩
  by_cases hFe : F = []
  · by_cases hGe : G = []
    · -- both empty: the bare wire, one class
      obtain ⟨δ₀, ⟨hcs, -⟩, hcov⟩ := cutTableClassesBothEmpty_holds b ρ₀ ρ₁ F G hρ hF hG hFe hGe
      exact tableExecution_of_principalFamily (ι := Unit) (fun _ => 0) (fun _ _ _ => rfl)
        (fun _ => δ₀) (fun _ => hcs) (fun _ _ _ => rfl) (fun δ hδ => ⟨(), hcov δ hδ⟩)
        fun _ => hu _ hcs
    · -- only `F` empty: the wire–`g` paths, one for each row of `G`
      obtain ⟨D, hD, hsep, hcov⟩ := cutTableClassesFirstEmpty_holds b ρ₀ ρ₁ F G hρ hF hG hFe hGe
      exact tableExecution_of_principalFamily Fin.val (fun _ _ => Fin.ext) D (fun j => (hD j).1)
        hsep hcov fun j => hu _ (hD j).1
  · by_cases hGe : G = []
    · -- only `G` empty: the `f`–wire paths, one for each row of `F`
      obtain ⟨D, hD, hsep, hcov⟩ := cutTableClassesSecondEmpty_holds b ρ₀ ρ₁ F G hρ hF hG hGe hFe
      exact tableExecution_of_principalFamily Fin.val (fun _ _ => Fin.ext) D (fun k => (hD k).1)
        hsep hcov fun k => hu _ (hD k).1
    · -- both nonempty: the complete paths, one for each compatible pair
      obtain ⟨D, hD, hsep, hcov⟩ := cutTableClassesComplete_holds b ρ₀ ρ₁ F G hρ hF hG hFe hGe
      refine tableExecution_of_principalFamily (fun q => q.1.2 + G.length * q.1.1)
        (fun q q' h => ?_) D (fun q => (hD q).1) hsep hcov fun q => hu _ (hD q).1
      -- the code of a compatible pair names it: the second row's index is below `|G|`
      have hlt : ∀ q : {kj : Nat × Nat // TableCompatible F G kj.1 kj.2}, q.1.2 < G.length :=
        fun q => by
          obtain ⟨-, r', -, hj, -⟩ := q.2
          exact (List.getElem?_eq_some_iff.mp hj).1
      have hN : 0 < G.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt q)
      have hk : q.1.1 = q'.1.1 := by
        have e := congrArg (· / G.length) h
        simp only [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (hlt q),
          Nat.div_eq_of_lt (hlt q'), Nat.zero_add] at e
        exact e
      have hj : q.1.2 = q'.1.2 := by
        have e := congrArg (· % G.length) h
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt q),
          Nat.mod_eq_of_lt (hlt q')] at e
        exact e
      exact Subtype.ext (Prod.ext hk hj)

/-- **A cut of closed tables has a selected execution, with no hypothesis on unifiers** (the review
of #528, items 3 and 7; generated; ledger G1.comp, given S0.* and S1.wire; the statement
`tableSelectedExecutionExistsUnconditional`): with an empty table, the empty constellation
(`cutTable_selected_incomplete`); with both nonempty, every class discharges the cut, so an
execution (`tableExecutionExistsUnconditional_holds`) is a selected one
(`selectedConservativeNonempty_holds`). With choice, through the witnesses and the output stars,
as for the ordinary execution. No `HMGU` is assumed. -/
theorem tableSelectedExecutionExistsUnconditional_holds :
    tableSelectedExecutionExistsUnconditional := by
  intro b ρ₀ ρ₁ F G hρ hF hG
  by_cases h : F = [] ∨ G = []
  · exact ⟨_, (cutTable_selected_incomplete hρ hF hG h).1⟩
  · obtain ⟨E, hE⟩ := tableExecutionExistsUnconditional_holds b ρ₀ ρ₁ F G hρ hF hG
    exact ⟨E, ((selectedConservativeNonempty_holds b _ _ hF.plainArrowShape hG.plainArrowShape
      ⟨0, occurs_rowTable.mpr (List.length_pos_iff.mpr fun e => h (.inl e))⟩
      ⟨0, occurs_rowTable.mpr (List.length_pos_iff.mpr fun e => h (.inr e))⟩).1 ρ₀ ρ₁ E hρ).mpr
        hE⟩

/-- **`tableExecutionExists` and `selectedExecutionExists` are corollaries** (the review of #528,
item 3; generated; ledger G1.comp, given S0.* and S1.wire): each is its unconditional form with a
hypothesis `HMGU` that the proof does not use. Their statements, and their proofs above, are
unchanged; this is their second proof, from `tableExecutionExistsUnconditional_holds` and
`tableSelectedExecutionExistsUnconditional_holds`. -/
theorem tableExecutionExists_of_unconditional : tableExecutionExists ∧ selectedExecutionExists :=
  ⟨fun b ρ₀ ρ₁ F G hρ hF hG _ => tableExecutionExistsUnconditional_holds b ρ₀ ρ₁ F G hρ hF hG,
    fun b ρ₀ ρ₁ F G hρ hF hG _ =>
      tableSelectedExecutionExistsUnconditional_holds b ρ₀ ρ₁ F G hρ hF hG⟩

end TranscendentalSyntax.MLL.CaseTyped
