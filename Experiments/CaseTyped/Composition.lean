import Experiments.CaseTyped.DeterminacyCriterion
import Experiments.CaseTyped.Members
import Experiments.LocalisedStellar.AdmissibleCategory
import TranscendentalSyntax.FreeTermLifts

/-!
# R_c⁺: composition of case-defined arrows (D-3)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is D-3 of the R_c⁺ Lean plan
(issuecomment-7284732686, §3, "D4: DT, with VDT": "D-3: Lemma A for D4's composites, as in H's T3
(VH report §1.2)"), the composition that the review of #492 asks for ("Proceed with … composition";
the K3 analogue "is a characterization of classes, not yet a construction of a category or a proof
of composition closure"). It proves the five composition targets of `CaseTyped.Targets`:
`compositionExecutions`, `compositionLemmaA`, `compositionCongr`, `compositionUnits` and
`compositionAssoc`. Since the review of #518 (item 5 (ii): "Approve Composition generalization …
Generalize the per-star proof stack once, then shaped/CaseArrow specializations, preserving every
public theorem type; separate HMGU existence from per-execution properties") its proofs are stated
over any sort signature, and each statement at the generated types is the instance of its general
form.

**What it proves.**
- *The composite's cut union is a site chain* (`compositeUnion`, `compositeChain`): `f`, its output
  moved to `(2, [])`, the wire of `B`, and `g`, its input moved to `(3, [])`, in three slots; sorted
  at `⊢ A^⊥, C` (`compositeSorted`). R00's root relocations are relocations of a composite
  (`compositeRelocations_root`: `rootOut`, `rootIn`).
- *Its diagrams* (H's T3 (a)): a saturated diagram is a star `k` of `f`, the wire and a star `j` of
  `g` (`composite_line`); a solution equates `f`'s output with `g`'s input through the wire
  (`composite_solves_iff`); the free ports are `f`'s input and pads and `g`'s output and pads
  (`composite_mem_freePorts`, `composite_freePort_ray`).
- *Its output stars* (T3 (b)): the principal solution of a correct saturated diagram has plain
  images (`composite_plain_solutionAt`), so nothing is frozen (`composite_outputRay_eq`,
  `composite_outputStar_eq`); an output star is `[+i(πψ), −o(sψ)]` with the two stars' pads
  (`composite_outputRay_cases`, `composite_starShape`, `composite_outputStar_payloads`); its
  relation is that of `k` followed by that of `j` (`composite_starJointRel_iff`); and it is
  determinate (`composite_output_vars`), as VH checked: "The composite is again determinate".
- *Executions whose classes are indexed by choices*: a composite's classes are pairs of a star of
  `f` and a star of `g`, indexed by `j + N·k` (`compositeChoice`, `composite_cover`), not keyed by
  `f`'s star alone as `CaseTyped.ChainExecutions`' `SiteChain.KeyedBy` asks, since one star of `f`
  may face several stars of `g` (VDT report l. 215). The generic existence and finiteness lemmas
  for such classes, `SiteChain.exists_execution_of_choices` and `SiteChain.supportBelow_of_choices`,
  were proved here and moved to `CaseTyped.ChainExecutions` after the review of #496. Existence
  under `HMGU`: `composite_exists_execution`.
- *Every execution, star by star* (`composite_execution_stars`): for every representative and
  principal solution that `IsExecution` admits, each star is, up to `Variant`, the output star of
  its class; two occurrences through the same two stars are one; a pair of instances that meet
  keys an occurrence (`composite_exists_occurrence`).
- *Lemma A for every execution* (`composite_execution`): a case-defined arrow `A → C` with relation
  `R_g ∘ R_f`. Its guards are disjoint in VDT's per-input wording (R6): a closed input that two
  guards share is related through one star of `f` (`arrow_guards_apart`) to one output (`R_f` is
  functional, `caseArrow_functional`), which meets one guard of `g`. That argument needs only `R_f`
  functional, not determinacy: `composite_execution_shaped` proves, for R_c-shaped members with
  `R_f` functional, every execution an R_c-shaped member with relation `R_g ∘ R_f`; determinacy is
  added from `f`'s and `g`'s (`composite_execution_vars`). Nothing is frozen
  (`composite_nothing_frozen`).
- *The lift to the members satisfying the copy law* (`composite_copyMembers`; DT report ll.
  330–332, "Composition by execution is well defined on these classes"): for R_c-shaped members `f`
  and `g` with functional relations, every composite is `≃_c` to every composite of case-defined
  `f₁ ≃_c f` and `g₁ ≃_c g`, which exist (`f°`, `g°`, by `equivC_caseArrow_iff`).
- *The composition of every member whose relation is functional* (`composite_functionalMembers`;
  the review of #496): with D1-a (`rcShaped_of_arrowSequent`, #494) for the shape, composites of
  such members exist under `HMGU`, every composite is a member whose relation `R_g ∘ R_f` is
  functional, and composites of `≃_c` factors are `≃_c`, for arbitrary representatives of the
  factors' classes, which are members too (`arrowSequent_of_equivC`).
- *The identity* `[+i(x), −o(x)]` (`Fixtures.idArrow`, `idArrow_eq_listStar`) is a case-defined
  arrow (`caseArrow_idArrow`) whose relation is the diagonal of the values (`arrowRel_idArrow`).
- *The targets*: `compositionExecutions_holds`, `compositionLemmaA_holds`, and, from Lemma A and
  D1-b (`equivC_iff_arrowRel`), `compositionCongr_holds`, `compositionUnits_holds` and
  `compositionAssoc_holds`.
- *The per-star results for per-star arrows* (porter HF4; HD4e, issuecomment-7327782545): every
  result above about the cut union, its chain, diagrams, output stars and executions holds for
  factors that are per-star arrows with a star (`PerStarArrow`: finite, typed at the arrows'
  location, of the single-leaf arrow shape star by star, with no split condition), as its per-star
  form, named `…_perStar` (`compositeChainPerStar`, `compositeSortedPerStar`), with the arrow
  lemmas `PerStarArrow.rays`, `PerStarArrow.relocate_rays`, `PerStarArrow.star_typed` and
  `ArrowShape.star_payload_eq`. Each R_c-shaped form keeps its name and statement and is derived
  from its per-star form in a line, an R_c-shaped arrow being a per-star arrow
  (`perStarArrow_of_rcShaped`). Of `RcShaped` those proofs read only `oneInput`, `branches` and, of
  `splits`, `oneSplit` (for the per-star shape), `typed` and, for existence, `support`: never
  `splitsAtInputs` or the disjointness of guards.
- *Every execution of a composite of per-star arrows* (the payoff): for every representative and
  principal solution that `IsExecution` admits, the pair of stars that each occurrence's class
  passes through is a bijection from the occurrences onto the solvable pairs (`SolvablePair`, the
  cut's two equations through the wire jointly solvable), and each occurrence's relation is the
  existential join of its pair's two star relations (`composite_execution_pairs_perStar`); every
  execution is a per-star arrow `A → C` with relation `R_g ∘ R_f`
  (`composite_execution_perStarArrow`), from which `composite_execution_shaped` now takes its shape,
  typing, support and relation; and `composite_perStarArrows` gathers these, with existence under
  `HMGU` as a separate clause. `CaseTyped.PerStarCalibration` shows it outside R_c-shape.
- *Solvable pairs by closed values* (`solvablePair_iff_intermediateValue`; the review of #503): at
  the generated types, a pair is solvable exactly when some closed value of `B` is output by its
  star of `f` and admitted by its star of `g`, HD3a's compatible key for two factors, by the sorted
  grounding of the two unifying substitutions. The intermediate value need not be unique, and each
  solvable pair is still one occurrence: `CaseTyped.OccurrenceCalibration` has a pair with two.
- *Over a sort signature* (the reviews of #509, issuecomment-7342955052, items 6 (ii) and 7, and of
  #518, items 5 (ii) and 7): the cut union, its chain, its ports and its diagrams read no sort's
  values, and were stated over any sort signature `S` from the start. Every other result above is
  proved over any `S`, as its general form `…_at` (`compositeSortedPerStarAt` and
  `compositeSortedAt` for the two sortings), with the data of `S` that its proof reads and no more:
  - a sort oracle `O`, where a substitution is grounded sort by sort
    (`SortOracle.sortedGrounding`): the plain principal solutions, so the output stars and their
    variables, nothing frozen, and the reading of solvable pairs by closed values;
  - also a code of the sorts `K`, where the output stars are typed
    (`SiteChain.outputStar_starTyped`): the stars' relations, every execution star by star, the
    occurrences' bijection, the closure of the per-star arrows, Lemma A and its corollaries;
  - a value `d s` of each sort, `hd : ∀ s, IsValue S s (d s)`, where inhabitedness is used; the
    chain's sorting asks it of the cut's sort alone (`SortInhabited S B`), the identity's typing of
    its own sort, and the identity's relation not at all;
  - an exact singleton-sort classifier, for `composite_copyMembers_at` alone, which takes `f°`
    (`equivC_caseArrow_iff_at`);
  - nothing, for the chain's cover, the occurrence that two meeting stars key and the solvable pair
    of a diagram; and `HMGU`, for the existence of an execution only.

  The per-star stack is generalised once; the R_c-shaped forms are its specialisations, each in a
  line, and the case-defined forms (`composite_execution_shaped_at`, `composite_execution_at`,
  `composite_copyMembers_at`, `composite_functionalMembers_at`, `caseArrow_idArrow_at`) rest on them
  with IC6, D1-a and K3 over a signature. The five targets are proved over `S`
  (`compositionExecutions_at`, `compositionLemmaA_at`, `compositionCongr_at`, `compositionUnits_at`,
  `compositionAssoc_at`), as the statements that `CaseTyped.Naturals.Targets` names `…At S`. Every
  statement at the generated types keeps its name and its type, as the instance of its general form
  at `SortOracle.gen`, `SortCode.gen`, `genValue` and `unitLike`. `CaseTyped.Naturals.Composition`
  takes the five targets at N.

**Source contract.** The regime's sources, on the evidence branch `research/c3-judgment-evidence` at
934b2761, cited by the plan's labels (§0), and the #58 records by comment id.
- H's report: T3, ll. 258–271 ((a) ll. 260–262; (b) ll. 264–267, "Its stars are (σ⁻ ∪ ⋃ g_j⁻)ψ …
  Their guards are pairwise disjoint"; (c) l. 269; (d) l. 271), its calibrations, ll. 273–289; and
  l. 189: "On cut unions D_c = D, since the wiring's payloads are variables. Nothing is frozen."
- VH's report §1.2, ll. 94–131: (a) ll. 95–100, "every diagram is a tree with at most one f-star";
  (b) ll. 101–103, "The composite is again determinate"; l. 105, "Nothing is frozen".
- DT's report §1.10, l. 332: "Composition by execution is well defined on these classes. An output
  with only one-value fresh variables meets at most one guard, so R_{g∘f} = R_g∘R_f"; §3, ll.
  403–405 (composition at generic points leaves 𝒰_c).
- VDT's report, claim 4e, ll. 212–216 (l. 214: "Each composite is a valid split, finite, with
  nothing frozen, and R_{g∘f} = R_g∘R_f"; l. 215: DT's wording "is false as worded … What holds,
  per closed input, suffices"), and repairs R6 and R7, ll. 296–297.
- TFb's report §1.10, ll. 376–379, TS's Lemma A checked: "The composites are disjoint,
  exhaustive and typed, and compute the composite function … disjointness needs a determinate
  first factor".
- The DT/GC record 7236434619 (§1, the K3 analogue; §2, GC's C3 (a): "members compose; R_{g∘f} =
  R_g∘R_f; composition is associative, and unital up to relabelling; and ≃ is a congruence") and the
  VDT record 7238091634 ("Composition wording").
- R00's root composition, the template for the sites (`LocalisedStellar.AdmissibleCategory`:
  `rootComp`, the wired cut at the roots `2` and `3` of `f` relocated by `rootOut` and `g` by
  `rootIn`).
- The review of #496: "State the combined public corollary for all functional members (using
  #494): existence under HMGU, membership, functional output relation, and congruence for
  arbitrary representatives … Keep HMGU explicit; do not replace operational composition with
  relational composition"; and its layering note, which moved the generic chain lemmas.
- The H-track's HD4 record (issuecomment-7327782545), HD4e, the "Stronger operational cut target":
  "extend #496's per-star geometry/grounding/actualisation lemmas from RcShaped factors to merely
  finite typed per-star ArrowShape (plain payloads/pads), with no split disjointness on M. Do not
  apply existing composite_execution_shaped to invalid M. Under HMGU existence by SiteChain keyed
  by solvable pairs. For any such execution p;M, per-output-star joint relation is the existential
  join of its factor-star relations, and each compatible pair occurs once"; the H3c/HD2e record
  (issuecomment-7327471280), HD2e.3, which asks for "#496's unconditional per-star shape, typing
  and star-joint-relation results"; and the HD7 record (issuecomment-7328195411), item 1, "per-star
  adequacy".

**What is not claimed.**
- *The hom-sets as functions* `V_A → V_B`, toward TFa's `M_c^gen ≃ FinSet_{≠∅}`: the map from
  classes to relations is injective (D1-b) and respects composition and identities (Lemma A,
  `arrowRel_idArrow`), but that every function is realised is D1-c's realisation, not here.
- That executions are unique up to presentation; T3 (a)'s count of saturated diagrams; T3 (d)'s
  associativity, and TFb's units, up to `~ps`: the laws are up to `≃_c` only.
- Composition of members whose relation is not functional. Determinacy is not needed:
  `composite_copyMembers` composes the R_c-shaped members whose relations are functional,
  non-determinate ones among them (a fresh output variable of a one-value type passes through).
  For a non-functional first factor the composite's guards can overlap (TFb report l. 379,
  "disjointness needs a determinate first factor"; functionality suffices). Nor generic points
  (DT §3, item 3), GC's `Ex_sl` and labelled bundles, or `⅋`-stages.
- `dEqualsDc`: executions are under `D`, which the definitions use, and `D_c` is not needed.
- A bundled category of classes, or its comparison with finite nonempty sets: the targets are for
  case-defined arrows (`CaseArrow`), and `composite_functionalMembers`, with D1-a, for every member
  whose relation is functional; nothing here is bundled.
- For per-star arrows: that a composite is R_c-shaped, exhaustive, determinate or a member (its
  guards can overlap: `CaseTyped.PerStarCalibration`); HD4c's `ContextOK`, HD4e's specialization and
  its count of the occurrences that admit a closed input (these are in
  `CaseTyped.ContextSpecialization` and `CaseTyped.ContextComposition`, which characterises the
  R_c-shaped exhaustive composites by `ContextOK`); HD3a's flat chains of `n` factors; empty
  factors (H3c.1), which a site chain cannot hold; and a count of a pair's intermediate values by
  occurrences: a solvable pair is one occurrence of every execution, whatever their number
  (`solvablePair_iff_intermediateValue` characterises the pairs by them, and counts nothing).
- Over a sort signature: anything at a signature with an empty sort, the general forms asking a
  value of every sort where they read inhabitedness (at an uninhabited sort D1-a fails, H3b,
  `CaseTyped.EmptyTypeCalibration`); a signature whose sorts have no code; a category at another
  signature, or an embedding or equivalence between two. Nothing here enumerates a sort's values:
  the ground realisation (`groundSplit` over `genValues`), cardinalities and the comparison with
  finite sets stay at the generated types, in `CaseTyped.Realisation` and `CaseTyped.ArrowCategory`.

**Choices made here.**
- *The relocations*: the targets take any relocations that move the two roots as R00's do
  (`CompositeRelocations`); existence is witnessed by R00's own `rootOut` and `rootIn`, which this
  module imports rather than defining a second pair.
- *Classes indexed by choices*: the copy law's executions keyed classes by the first slot; here the
  index of a class is `j + N·k`, decoded by division and remainder, and the generic existence and
  finiteness lemmas, in `CaseTyped.ChainExecutions`, take any family of choices.
- *Plain principal solutions*: the plainness that keeps the free rays unfrozen comes from a plain
  solution, the sorted grounding of any solution, through principality and `PlainTerm.of_subst`,
  rather than from the copy law's renamings, which a genuine unifier is not.
- *Determinacy by variables*: each variable of the output payload is traced back through `g`'s
  determinacy, the principal solution's equation of `g`'s input with `f`'s output, and `f`'s
  determinacy.
- *Disjointness per closed input* (VDT's R6), through the relation and the functionality of `R_f`,
  as the copy law's executions argue, not by comparing unifiers.
- *The per-star class* (`PerStarArrow`, in `CaseTyped.ArrowPlacement` beside `ArrowShape`, its
  lowest owner): finite support, typing at the arrows' location and `ArrowShape`, bundled. A star
  is asked apart (`hfne`, `hgne`), as with `RcShaped`, so the class keeps the empty constellation;
  plain payloads and pads are not asked, the typing giving them. Each per-star lemma takes only the
  sorts its proof reads: the chain, its ports, lines, free ports, cover, existence, occurrences and
  solvable pairs none; the principal solutions and the output stars `κ b`; the output variables
  `κ b` and `κ c`; the sorting, the relation and the closure `κ a`, `κ b` and `κ c`.
- *Names*: the per-star forms take the suffix `_perStar` (`PerStar` in definitions' names), and the
  arrow lemmas live in `PerStarArrow`'s namespace; the R_c-shaped forms keep theirs.
- *Solvable pairs* are stated by the unification, apart, of `f`'s output payload and `g`'s input
  payload, the cut's equations themselves, not by closed values;
  `solvablePair_iff_intermediateValue` proves the two readings equivalent at the generated types,
  with the intermediate value a tuple of each star's relation (`StarJointRel`), as the
  occurrences' relations are stated.
- *An occurrence's pair* is chosen (`Classical.choose`) among the pairs its representative's class
  passes through, of which there is one: so the bijection is for each representative, as
  `IsExecution` admits several.
- *One proof of the shaped closure*: `composite_execution_shaped` takes its shape, typing, support
  and relation from `composite_execution_perStarArrow`, its statement unchanged, and adds the
  disjointness, exhaustiveness and membership.
- *The signature's data.* Inhabitedness is taken as a value `d s` of each sort (`hd`), as IC6's
  general form takes it (`arrowSequent_iff_exhaustiveAt_at`) and the other general forms of the
  base do (the review of #518, item 1). The per-star stack reads it only as `SortInhabited`,
  through the sorted grounding and `SiteChain.outputStar_starTyped`, which ask every sort
  inhabited; `∀ τ, SortInhabited S τ` would do there. Where one sort's inhabitedness is all a
  statement needs, it asks that alone (`compositeSortedPerStarAt`, as `oneCutSorted` does;
  `idArrow_typed_at`), so that `arrowRel_idArrow_at` asks nothing. The oracle and the code are
  explicit arguments, as in `CaseTyped.CopyLaw`; no general form takes one it does not read.
- *The composition of the functional members without a classifier*: `composite_functionalMembers_at`
  reads its composites through Lemma A without determinacy (`composite_execution_shaped_at`), whose
  three conclusions are all it used of `composite_copyMembers`; so it needs no singleton-sort
  classifier, and the second factor's functionality only for the composite's.
- *The general forms' names*: `X_at` for a theorem `X`, `XAt` for a definition, as in
  `CaseTyped.FreshNormalisation`; `plainTerm_sortedGrounding_at` for
  `plainTerm_sortedGrounding_gen`. The lemmas that read no sort (`ArrowShape.star_payload_eq`,
  `not_cutSites_composite`, `compositeChoice`, `SolvablePair`, the identity's constellation) have
  one form.

**Choice.** `Classical.choice` is used by every statement about the cut union, through
`SiteRelocation.relocate`'s renaming of colours (`SiteRelocation.colourMap`, by `Exists.choose`), so
by `compositeUnion`, `PerStarArrow.relocate_rays` and every lemma that mentions them; through
`freezeRay` in the output stars; through `CaseTyped.ChainExecutions`' generic execution lemmas (by
cases on validity, and `supportBelow_of_keys`); through the choice of an occurrence's pair in
`composite_execution_pairs_perStar`; and through IC6 and D1-b in `caseArrow_idArrow`,
`composite_copyMembers`, `composite_functionalMembers` and the five `_holds` theorems, with the
general forms of all these: 129 of the 152 public declarations. Choice-free:
`compositeRelocations_root`, `PerStarArrow.rays`, `PerStarArrow.star_typed`, `oneCutSlot_second`,
`compositeSite`, `compositeSite_cases`, `plainTerm_sortedGrounding_gen`,
`ArrowShape.star_payload_eq`, `arrow_star_payload_eq`, `not_cutSites_composite`, `compositeChoice`,
`SolvablePair`, `solvablePair_iff_intermediateValue`, `idArrow_eq_listStar`, `idArrow_apply`,
`rayRef_idArrow`, `idArrow_typed` and `arrowRel_idArrow`, and the general forms of the five that
have one (`plainTerm_sortedGrounding_at`, `arrow_star_payload_eq_at`,
`solvablePair_iff_intermediateValue_at`, `idArrow_typed_at`, `arrowRel_idArrow_at`). No general
form uses an axiom that its statement at the generated types did not.

**Ledger** (plan §4). Scope: base. Generated here: the five `_holds` theorems,
`composite_execution`, `composite_execution_shaped`, `composite_copyMembers`,
`composite_functionalMembers`, `composite_nothing_frozen` and `composite_nothing_frozen_perStar`
(G1.comp, given S0.* and S1.wire, with L.hMGU for `compositionExecutions_holds` and
`composite_functionalMembers`), `caseArrow_idArrow` (G1.comp), and HF4's
`composite_execution_perStarArrow` and `composite_perStarArrows` (G1.comp, given S0.* and S1.wire,
with L.hMGU for the latter's existence). Support, proved: every other declaration (S0.exec for the
cut union, its chain, diagrams and executions, `SolvablePair`, its reading by closed values
(`solvablePair_iff_intermediateValue`) and the occurrences' bijection; S0.universe for the sorting
and `PerStarArrow.star_typed`; S0.sequent for the stars' shape, relation and variables and
`PerStarArrow.rays`; S1.syntax for `PerStarArrow.relocate_rays`; S0.pres for the grounding). Each
per-star lemma sits beside its R_c-shaped form, on its row; and each form over a sort signature
(`…_at`, `…At`) on the row of the statement it generalises, the five targets' forms on their
`_holds` rows. Supplied here: nothing.

**Imports.** `CaseTyped.DeterminacyCriterion`, for K3's first statement over a signature
(`caseArrow_functional_at`) and arm (2) (`equivC_caseArrow_iff_at`), and through it IC6 on
R_c-shaped arrows over a signature (`arrowSequent_iff_exhaustiveAt_at`, in
`CaseTyped.InternalCompleteness`), the generated types' values (`genValue`, `isValue_genValue`, in
`CaseTyped.CoPoints`) and their exact classifier (`unitLike`, `oneValueSort_iff_unitLike`, in
`CaseTyped.FreshNormalisation`); through it `CaseTyped.CopyLaw`
(`freezeRay_of_plain`, `freezeRay_siteRay`, `oneCutSlot_arrow`, `starAt_eq_of_eq_some`),
`CaseTyped.CopyLawExecutions` (`cutUnion_rayRef`, `cutUnion_apply`, the wire's rays, `arrow_typed`,
`arrow_guards_apart`, `relocate_arrow_rays`, `relocate_rayRef_siteRay`, `relocate_isSome`,
`oneCutSlot`, `inT_X`), `CaseTyped.ChainExecutions` (site chains, `exists_chainDiagram`,
`exists_chainSolves`, `outputStar_starTyped`, `typed_of_execution`, the executions for classes
indexed by choices, `SiteChain.exists_execution_of_choices` and `SiteChain.supportBelow_of_choices`,
the factorisation through the principal solution, `SortCode.gen`), `CaseTyped.ArrowPlacement`
(`rcShaped_of_arrowShape`, moved there from `CaseTyped.FreshNormalisation` by #495; the per-star
class `PerStarArrow` and `perStarArrow_of_rcShaped`), `CaseTyped.PointTests` (`Typed.rayTyped`),
`CaseTyped.JointRelations` (`StarShape`, `StarJointRel`,
`jointRel_singleton_iff`), `CaseTyped.ArrowRelations` (D1-b, `isValue_of_arrowRel`,
`exhaustiveAt_iff_arrowRel`), `CaseTyped.InternalCompleteness` (`exists_occurs_of_rcShaped`),
`CaseTyped.ErasureInvariance` (`eq_siteRay_of_rename`) and `CaseTyped.Grounding` (the sorted
grounding). `CaseTyped.Members`, for D1-a's shape over a signature
(`rcShaped_of_arrowSequent_at`) and `arrowSequent_of_equivC_at`, in
`composite_functionalMembers_at`: it adds `CaseTyped.Members` and `CaseTyped.Realisation` to the
import closure, both below this module, neither importing it. No naturals module is imported.
`LocalisedStellar.AdmissibleCategory`, for R00's `rootOut` and `rootIn`.
`TranscendentalSyntax.FreeTermLifts`, for `FreeTermLifts.hasVar_subst`. `PlainTerm.of_subst`
(`TranscendentalSyntax.ContractionIteration`) and `pairIndex`'s arithmetic lemmas are in the
import closure. No foundation module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The relocations of a composite -/

/-- **R00's root relocations are relocations of a composite** (support; ledger S0.exec): `rootOut`
moves the root `1` to the root `2` and keeps the root `0`, and `rootIn` moves the root `0` to the
root `3` and keeps the root `1` (`LocalisedStellar.AdmissibleCategory`, the relocations of R00's
root composition `rootComp`). No choice. -/
theorem compositeRelocations_root :
    CompositeRelocations LocalisedStellar.rootOut LocalisedStellar.rootIn :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## The cut union of a composite, star by star -/

section Union

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b c : Nat}
  {A B C : CaseSort S.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **The cut union of a composite** (support; ledger S0.exec): `f`, relocated by `ρ₀`, the wire of
`B` from `(2, [])` to `(3, [])`, and `g`, relocated by `ρ₁`. -/
noncomputable def compositeUnion (b : Nat) (ρ₀ ρ₁ : SiteRelocation)
    (f g : RawConstellation signature) : RawConstellation signature :=
  cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g)

theorem compositeUnion_rayRef_first (j p : Nat) :
    (compositeUnion b ρ₀ ρ₁ f g).rayRef (4 * j) p = (ρ₀.relocate f).rayRef j p := by
  unfold compositeUnion
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 4 * j % 2 = 1 by omega),
    ite_eq_left (show 4 * j % 4 = 0 by omega), show 4 * j / 4 = j by omega]

theorem compositeUnion_rayRef_second (j p : Nat) :
    (compositeUnion b ρ₀ ρ₁ f g).rayRef (2 * j + 1) p = (ρ₁.relocate g).rayRef j p := by
  unfold compositeUnion
  rw [cutUnion_rayRef, ite_eq_left (show (2 * j + 1) % 2 = 1 by omega),
    show (2 * j + 1) / 2 = j by omega]

theorem compositeUnion_rayRef_wire_zero :
    (compositeUnion b ρ₀ ρ₁ f g).rayRef 2 0 =
      some (LocalisedStellar.siteRay true (rootSite 2) X) := by
  unfold compositeUnion
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  exact wire_negAtom_rayRef_zero b (2, []) (3, [])

theorem compositeUnion_rayRef_wire_one :
    (compositeUnion b ρ₀ ρ₁ f g).rayRef 2 1 =
      some (LocalisedStellar.siteRay false (rootSite 3) X) := by
  unfold compositeUnion
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  exact wire_negAtom_rayRef_one b (2, []) (3, [])

theorem compositeUnion_isSome {k : Nat} (h : (compositeUnion b ρ₀ ρ₁ f g k).isSome = true) :
    (k % 4 = 0 ∧ (f (k / 4)).isSome = true) ∨ k = 2 ∨
      (k % 2 = 1 ∧ (g (k / 2)).isSome = true) := by
  unfold compositeUnion at h
  rw [cutUnion_apply] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁, relocate_isSome] at h
    exact .inr (.inr ⟨h₁, h⟩)
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂, relocate_isSome] at h
      exact .inl ⟨h₂, h⟩
    · rw [ite_eq_right h₂] at h
      have := wire_negAtom_isSome b (2, []) (3, []) h
      exact .inr (.inl (by omega))

theorem compositeUnion_isSome_first {j : Nat} (h : (f j).isSome = true) :
    (compositeUnion b ρ₀ ρ₁ f g (4 * j)).isSome = true := by
  unfold compositeUnion
  rw [cutUnion_apply, ite_eq_right (show ¬ 4 * j % 2 = 1 by omega),
    ite_eq_left (show 4 * j % 4 = 0 by omega), show 4 * j / 4 = j by omega, relocate_isSome]
  exact h

theorem compositeUnion_isSome_wire : (compositeUnion b ρ₀ ρ₁ f g 2).isSome = true := by
  unfold compositeUnion
  rw [cutUnion_apply, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  rfl

theorem compositeUnion_isSome_second {j : Nat} (h : (g j).isSome = true) :
    (compositeUnion b ρ₀ ρ₁ f g (2 * j + 1)).isSome = true := by
  unfold compositeUnion
  rw [cutUnion_apply, ite_eq_left (show (2 * j + 1) % 2 = 1 by omega),
    show (2 * j + 1) / 2 = j by omega, relocate_isSome]
  exact h

/-- **The rays of a per-star arrow** (support; ledger S0.sequent; HD4e, issuecomment-7327782545): a
`+` ray at the input and a `−` ray at the output, each with a plain payload, or a plain ray, a pad.
The signs and the sites are the arrow shape's; the plain payloads and pads are the typing's. The
per-star form of `arrow_rays`, which reads the same off the branches of an R_c-shaped arrow. -/
theorem PerStarArrow.rays (hf : PerStarArrow κ a b f) {k p : Nat} {x : Term signature}
    (h : f.rayRef k p = some x) :
    (∃ π, x = LocalisedStellar.siteRay true (rootSite 0) π ∧ PlainTerm π) ∨
      (∃ t, x = LocalisedStellar.siteRay false (rootSite 1) t ∧ PlainTerm t) ∨ PlainTerm x := by
  obtain ⟨Γ, hΓ⟩ := hf.typed.rayTyped h
  rcases hΓ with ⟨cc, ℓ, t, rfl, -, hpay⟩ | hpad
  · have ht : PlainTerm t := by
      rcases hpay with ⟨τ, -, hin⟩ | ⟨-, hr⟩
      · exact hin.plainTerm
      · exact hr.1
    rcases hf.shape.sign h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨t, rfl, ht⟩
    · exact .inr (.inl ⟨t, rfl, ht⟩)
  · exact .inr (.inr hpad.1)

/-- **The rays of a relocated per-star arrow** (support; ledger S1.syntax): its input and output,
moved to the relocated sites, and its pads. The per-star form of `relocate_arrow_rays`. -/
theorem PerStarArrow.relocate_rays (hf : PerStarArrow κ a b f) (ρ : SiteRelocation) {j p : Nat}
    {x : Term signature} (h : (ρ.relocate f).rayRef j p = some x) :
    (∃ π, x = LocalisedStellar.siteRay true (ρ.map (rootSite 0)) π ∧
        f.rayRef j p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧ PlainTerm π) ∨
      (∃ t, x = LocalisedStellar.siteRay false (ρ.map (rootSite 1)) t ∧
        f.rayRef j p = some (LocalisedStellar.siteRay false (rootSite 1) t) ∧ PlainTerm t) ∨
      (PlainTerm x ∧ f.rayRef j p = some x) := by
  change (f.mapRays ρ.ray).rayRef j p = some x at h
  rw [RawConstellation.rayRef_mapRays] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases hf.rays hy with ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | hp
  · exact .inl ⟨π, LocalisedStellar.relocate_siteRay ρ true _ π, hy, hπ⟩
  · exact .inr (.inl ⟨t, LocalisedStellar.relocate_siteRay ρ false _ t, hy, ht⟩)
  · exact .inr (.inr ⟨by rw [ρ.ray_plain hp]; exact hp, by rw [ρ.ray_plain hp]; exact hy⟩)

/-- **The rays of a per-star arrow's star are typed under one context** (support; ledger
S0.universe): the per-star form of `arrow_typed`, from the typing alone. -/
theorem PerStarArrow.star_typed (hf : PerStarArrow κ a b f) {k : Nat}
    (hk : (f k).isSome = true) : ∃ Γ : SortCtx S, ∀ p x, f.rayRef k p = some x →
      RayTyped S (arrowLocation κ a b) Γ x := by
  obtain ⟨Γ, hΓ⟩ := hf.typed k _ (Option.some_get hk).symm
  refine ⟨Γ, fun p x hx => ?_⟩
  rw [rayRef_eq_rayAt (Option.some_get hk).symm] at hx
  unfold starRayAt at hx
  split at hx
  · cases hx
    exact hΓ _
  · cases hx

/-- **The rays of a composite's cut union, for per-star arrows** (support; ledger S0.exec; HD4e): at
the multiples of four, `f`'s input, its output moved to `(2, [])`, and its pads; at `2`, the wire
`[+(2)(X), −(3)(X)]`; at the odd indices, `g`'s input moved to `(3, [])`, its output, and its pads.
Each star's shape and typing are all it reads: no split condition, no sort. -/
theorem compositeUnion_rayRef_cases_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hg : PerStarArrow κ b c g) {k p : Nat} {x : Term signature}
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
    rcases hg.relocate_rays ρ₁ h with ⟨u, rfl, hu, hpu⟩ | ⟨s, rfl, hs, hps⟩ | ⟨hp, hr⟩
    · exact .inl ⟨u, by rw [h10], hu, hpu⟩
    · exact .inr (.inl ⟨s, by rw [h11], hs, hps⟩)
    · exact .inr (.inr ⟨hp, hr⟩)
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h
      refine .inl ⟨h₂, ?_⟩
      rcases hf.relocate_rays ρ₀ h with ⟨π, rfl, hπ, hpπ⟩ | ⟨t, rfl, ht, hpt⟩ | ⟨hp, hr⟩
      · exact .inl ⟨π, by rw [h00], hπ, hpπ⟩
      · exact .inr (.inl ⟨t, by rw [h01], ht, hpt⟩)
      · exact .inr (.inr ⟨hp, hr⟩)
    · rw [ite_eq_right h₂] at h
      obtain ⟨hj, hp⟩ := wire_negAtom_rayRef b (2, []) (3, []) h
      exact .inr (.inl ⟨by omega, hp⟩)

/-- **The rays of a composite's cut union** (support; ledger S0.exec): at the multiples of four,
`f`'s input, its output moved to `(2, [])`, and its pads; at `2`, the wire `[+(2)(X), −(3)(X)]`; at
the odd indices, `g`'s input moved to `(3, [])`, its output, and its pads. Derived from
`compositeUnion_rayRef_cases_perStar`, an R_c-shaped arrow being a per-star arrow
(`perStarArrow_of_rcShaped`). -/
theorem compositeUnion_rayRef_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) {k p : Nat} {x : Term signature}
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
        (PlainTerm x ∧ g.rayRef (k / 2) p = some x))) :=
  compositeUnion_rayRef_cases_perStar hρ (perStarArrow_of_rcShaped hA hf)
    (perStarArrow_of_rcShaped hB hg) h

theorem oneCutSlot_second (j : Nat) : oneCutSlot (2 * j + 1) = 2 := by
  unfold oneCutSlot
  rw [ite_eq_right (show ¬ (2 * j + 1) % 4 = 0 by omega),
    ite_eq_right (show ¬ (2 * j + 1) % 2 = 0 by omega)]

theorem compositeUnion_slot_of_isSome {k : Nat}
    (h : (compositeUnion b ρ₀ ρ₁ f g k).isSome = true) :
    (oneCutSlot k = 0 ∧ k % 4 = 0 ∧ (f (k / 4)).isSome = true) ∨ (oneCutSlot k = 1 ∧ k = 2) ∨
      (oneCutSlot k = 2 ∧ k % 2 = 1 ∧ (g (k / 2)).isSome = true) := by
  rcases compositeUnion_isSome h with ⟨h₁, h₂⟩ | rfl | ⟨h₁, h₂⟩
  · exact .inl ⟨by simp [oneCutSlot, h₁], h₁, h₂⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · refine .inr (.inr ⟨?_, h₁, h₂⟩)
    rw [← show 2 * (k / 2) + 1 = k by omega]
    exact oneCutSlot_second _

end Union

/-! ## The cut union of a composite is a site chain -/

section Chain

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b c : Nat}
  {A B C : CaseSort S.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **The boundary sites of a composite** (support; ledger S0.exec): the cut's two roots, `f`'s
moved output `(2, [])` and `g`'s moved input `(3, [])`. -/
def compositeSite (j : Nat) : StableSite := if j = 0 then rootSite 2 else rootSite 3

theorem compositeSite_cases (j : Nat) :
    compositeSite j = rootSite 2 ∨ compositeSite j = rootSite 3 := by
  unfold compositeSite
  split
  · exact .inl rfl
  · exact .inr rfl

/-- **The cut union of a composite of per-star arrows is a site chain** (support; ledger S0.exec;
VH report §1.2 (a), ll. 95–98: "A g-star has one linkable ray and a K-star two, so every diagram is
a tree with at most one f-star"; HD4e, issuecomment-7327782545): `f — K — g`, linked at `(2, [])`
and `(3, [])`, for per-star arrows `f` and `g` with a star each. Only each star's shape and its
plain payloads and pads enter: no split condition, and no sort. -/
def compositeChainPerStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true) : SiteChain (compositeUnion b ρ₀ ρ₁ f g) where
  n := 3
  slot := oneCutSlot
  site := compositeSite
  sgn _ := false
  slot_lt k _ := by
    unfold oneCutSlot
    split
    · omega
    · split <;> omega
  nonempty i hi := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · obtain ⟨k, hk⟩ := hfne
      exact ⟨4 * k, compositeUnion_isSome_first hk, oneCutSlot_arrow k⟩
    · exact ⟨2, compositeUnion_isSome_wire, rfl⟩
    · obtain ⟨j, hj⟩ := hgne
      exact ⟨2 * j + 1, compositeUnion_isSome_second hj, oneCutSlot_second j⟩
  site_inj i j hi hj h := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      first | rfl | exact absurd h (by decide)
  shape k p x h := by
    rcases compositeUnion_rayRef_cases_perStar hρ hf hg h with
      ⟨-, ⟨π, rfl, -, hπ⟩ | ⟨t, rfl, -, ht⟩ | ⟨hp, -⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ |
        ⟨-, ⟨u, rfl, -, hu⟩ | ⟨s, rfl, -, hs⟩ | ⟨hp, -⟩⟩
    · exact .inr ⟨_, _, _, rfl, hπ⟩
    · exact .inr ⟨_, _, _, rfl, ht⟩
    · exact .inl hp
    · exact .inr ⟨_, _, _, rfl, .var 0⟩
    · exact .inr ⟨_, _, _, rfl, .var 0⟩
    · exact .inr ⟨_, _, _, rfl, hu⟩
    · exact .inr ⟨_, _, _, rfl, hs⟩
    · exact .inl hp
  boundary k p bb i t hi h := by
    have hsite := compositeSite_cases i
    have hi0 : compositeSite i = rootSite 2 → i = 0 := fun hs => by
      refine Decidable.byContradiction fun hi0 => ?_
      have : compositeSite i = rootSite 3 := by simp [compositeSite, hi0]
      rw [this] at hs
      exact absurd hs (by decide)
    have hi1 : compositeSite i = rootSite 3 → i = 1 := fun hs => by
      refine Decidable.byContradiction fun hi1 => ?_
      have : compositeSite i = rootSite 2 := by simp [compositeSite, show i = 0 by omega]
      rw [this] at hs
      exact absurd hs (by decide)
    rcases compositeUnion_rayRef_cases_perStar hρ hf hg h with
      ⟨h₄, ⟨π, he, -⟩ | ⟨t', he, -⟩ | ⟨hp, -⟩⟩ | ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ |
        ⟨h₂, ⟨u, he, -⟩ | ⟨s, he, -⟩ | ⟨hp, -⟩⟩
    · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
      rcases hsite with hs' | hs' <;> rw [hs'] at hs <;> exact absurd hs (by decide)
    · obtain ⟨rfl, hs, -⟩ := LocalisedStellar.siteRay_inj he
      obtain rfl := hi0 hs
      exact .inl ⟨by simp [oneCutSlot, h₄], rfl⟩
    · exact absurd hp LocalisedStellar.siteRay_not_plain
    · obtain ⟨rfl, hs, -⟩ := LocalisedStellar.siteRay_inj he
      obtain rfl := hi0 hs
      exact .inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, hs, -⟩ := LocalisedStellar.siteRay_inj he
      obtain rfl := hi1 hs
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, hs, -⟩ := LocalisedStellar.siteRay_inj he
      obtain rfl := hi1 hs
      refine .inr ⟨?_, rfl⟩
      rw [← show 2 * (k / 2) + 1 = k by omega]
      exact oneCutSlot_second _
    · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
      rcases hsite with hs' | hs' <;> rw [hs'] at hs <;> exact absurd hs (by decide)
    · exact absurd hp LocalisedStellar.siteRay_not_plain
  opposite k p bb ℓ t k' p' t' h h' := by
    by_cases h₂ : ℓ = rootSite 2
    · exact ⟨0, by decide, h₂⟩
    by_cases h₃ : ℓ = rootSite 3
    · exact ⟨1, by decide, h₃⟩
    -- at any other site every ray has the sign `decide (ℓ = rootSite 0)`
    have quiet : ∀ {k p : Nat} {bb : Bool} {t : Term signature},
        (compositeUnion b ρ₀ ρ₁ f g).rayRef k p = some (LocalisedStellar.siteRay bb ℓ t) →
          bb = decide (ℓ = rootSite 0) := by
      intro k p bb t h
      rcases compositeUnion_rayRef_cases_perStar hρ hf hg h with
        ⟨-, ⟨π, he, -⟩ | ⟨t', he, -⟩ | ⟨hp, -⟩⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ |
          ⟨-, ⟨u, he, -⟩ | ⟨s, he, -⟩ | ⟨hp, -⟩⟩
      · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        simp
      · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd rfl h₂
      · exact absurd hp LocalisedStellar.siteRay_not_plain
      · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd rfl h₂
      · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd rfl h₃
      · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd rfl h₃
      · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        simp [show rootSite 1 ≠ rootSite 0 by decide]
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    have e₁ := quiet h
    have e₂ := quiet h'
    rw [← e₁] at e₂
    cases bb <;> simp at e₂
  unique k p p' bb i t t' hi h h' := by
    have hsite := compositeSite_cases i
    -- the rays at a boundary site: `f`'s output, the wire's two, `g`'s input
    have pos : ∀ {q : Nat} {t₀ : Term signature},
        (compositeUnion b ρ₀ ρ₁ f g).rayRef k q =
          some (LocalisedStellar.siteRay bb (compositeSite i) t₀) →
          (k % 4 = 0 ∧ f.rayRef (k / 4) q = some (LocalisedStellar.siteRay false (rootSite 1) t₀)) ∨
            (k = 2 ∧ q = if bb then 0 else 1) ∨
            (k % 2 = 1 ∧
              g.rayRef (k / 2) q = some (LocalisedStellar.siteRay true (rootSite 0) t₀)) := by
      intro q t₀ hq
      rcases compositeUnion_rayRef_cases_perStar hρ hf hg hq with
        ⟨h₄, ⟨π, he, -⟩ | ⟨t', he, ht', -⟩ | ⟨hp, -⟩⟩ | ⟨rfl, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ |
          ⟨h₂, ⟨u, he, hu', -⟩ | ⟨s, he, -⟩ | ⟨hp, -⟩⟩
      · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
        rcases hsite with hs' | hs' <;> rw [hs'] at hs <;> exact absurd hs (by decide)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        exact .inl ⟨h₄, ht'⟩
      · exact absurd hp LocalisedStellar.siteRay_not_plain
      · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
        exact .inr (.inl ⟨rfl, rfl⟩)
      · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
        exact .inr (.inl ⟨rfl, rfl⟩)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        exact .inr (.inr ⟨h₂, hu'⟩)
      · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
        rcases hsite with hs' | hs' <;> rw [hs'] at hs <;> exact absurd hs (by decide)
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    rcases pos h with ⟨h₄, e⟩ | ⟨h₂, e⟩ | ⟨h₁, e⟩ <;>
      rcases pos h' with ⟨h₄', e'⟩ | ⟨h₂', e'⟩ | ⟨h₁', e'⟩
    · exact hf.shape.uniq e e'
    · omega
    · omega
    · omega
    · rw [e, e']
    · omega
    · omega
    · omega
    · exact hg.shape.uniq e e'
  right k hk hs := by
    rcases compositeUnion_slot_of_isSome hk with ⟨h0, h₄, hfk⟩ | ⟨h1, rfl⟩ | ⟨h2, -⟩
    · obtain ⟨p, t, hp⟩ := hf.shape.output _ hfk
      refine ⟨p, t, ?_⟩
      rw [h0, ← show 4 * (k / 4) = k by omega, compositeUnion_rayRef_first]
      have e := relocate_rayRef_siteRay ρ₀ hp
      rw [hρ.2.1] at e
      exact e
    · exact ⟨1, X, compositeUnion_rayRef_wire_one⟩
    · simp [h2] at hs
  left k hk hs := by
    rcases compositeUnion_slot_of_isSome hk with ⟨h0, -, -⟩ | ⟨h1, rfl⟩ | ⟨h2, h₁, hgk⟩
    · simp [h0] at hs
    · exact ⟨0, X, compositeUnion_rayRef_wire_zero⟩
    · obtain ⟨p, u, hp⟩ := hg.shape.input _ hgk
      refine ⟨p, u, ?_⟩
      rw [h2, ← show 2 * (k / 2) + 1 = k by omega, compositeUnion_rayRef_second]
      have e := relocate_rayRef_siteRay ρ₁ hp
      rw [hρ.2.2.1] at e
      exact e
  unify k j p q t u hjk hj hp hq := by
    rcases compositeUnion_rayRef_cases_perStar hρ hf hg hq with
      ⟨h₄, -⟩ | ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h₁, -⟩
    · have hj0 : oneCutSlot j = 0 := by simp [oneCutSlot, h₄]
      exact absurd (hjk.symm.trans hj0) (Nat.succ_ne_zero _)
    · rw [(LocalisedStellar.siteRay_inj he).2.2]
      exact (LocalisedStellar.unifiable_X t).symm
    · rw [(LocalisedStellar.siteRay_inj he).2.2]
      exact (LocalisedStellar.unifiable_X t).symm
    · -- the left port of a star of `g` faces the wire's `−(3)(X)`
      have hk2 : oneCutSlot k = 1 := by
        have := oneCutSlot_second (j / 2)
        rw [show 2 * (j / 2) + 1 = j by omega] at this
        omega
      have hk : k = 2 := by
        rcases compositeUnion_slot_of_isSome (RawConstellation.isSome_of_rayRef hp) with
          ⟨h0, -⟩ | ⟨-, rfl⟩ | ⟨h2, -⟩
        · omega
        · rfl
        · omega
      subst hk
      rcases compositeUnion_rayRef_cases_perStar hρ hf hg hp with
        ⟨h₄, -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h₁', -⟩
      · exact absurd h₄ (by decide)
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact LocalisedStellar.unifiable_X u
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact LocalisedStellar.unifiable_X u
      · exact absurd h₁' (by decide)

/-- **The cut union of a composite is a site chain** (support; ledger S0.exec; VH report §1.2 (a),
ll. 95–98: "A g-star has one linkable ray and a K-star two, so every diagram is a tree with at most
one f-star"): `f — K — g`, linked at `(2, [])` and `(3, [])`, for R_c-shaped `f` and `g` with a
star each. It is `compositeChainPerStar`, an R_c-shaped arrow being a per-star arrow
(`perStarArrow_of_rcShaped`). -/
def compositeChain (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true) :
    SiteChain (compositeUnion b ρ₀ ρ₁ f g) :=
  compositeChainPerStar hρ (perStarArrow_of_rcShaped hA hf) hfne (perStarArrow_of_rcShaped hB hg)
    hgne

end Chain

/-! ## The ports, the lines and the solutions of a composite's diagrams, for per-star arrows -/

section LinesPerStar

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b c : Nat}
  {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}
  {hρ : CompositeRelocations ρ₀ ρ₁} {hf : PerStarArrow κ a b f}
  {hfne : ∃ k, (f k).isSome = true} {hg : PerStarArrow κ b c g}
  {hgne : ∃ j, (g j).isSome = true}

theorem compositeChainPerStar_rPort {k p : Nat} {t : Term signature} :
    (compositeChainPerStar hρ hf hfne hg hgne).RPort k p t ↔ oneCutSlot k + 1 < 3 ∧
      (compositeUnion b ρ₀ ρ₁ f g).rayRef k p =
        some (LocalisedStellar.siteRay false (compositeSite (oneCutSlot k)) t) := Iff.rfl

theorem compositeChainPerStar_lPort {k p : Nat} {t : Term signature} :
    (compositeChainPerStar hρ hf hfne hg hgne).LPort k p t ↔ 0 < oneCutSlot k ∧
      (compositeUnion b ρ₀ ρ₁ f g).rayRef k p =
        some (LocalisedStellar.siteRay true (compositeSite (oneCutSlot k - 1)) t) := Iff.rfl

/-- **The right port of a star of `f` is its output, for per-star arrows** (support; ledger
S0.exec). -/
theorem composite_rPort_first_perStar {j p : Nat} {t : Term signature} :
    (compositeChainPerStar hρ hf hfne hg hgne).RPort (4 * j) p t ↔
      f.rayRef j p = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
  rw [compositeChainPerStar_rPort, compositeUnion_rayRef_first, oneCutSlot_arrow]
  constructor
  · rintro ⟨-, h⟩
    rcases hf.relocate_rays ρ₀ h with ⟨π, he, -⟩ | ⟨t', he, ht', -⟩ | ⟨hp, -⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · rwa [(LocalisedStellar.siteRay_inj he).2.2]
    · exact absurd hp LocalisedStellar.siteRay_not_plain
  · intro h
    refine ⟨by decide, ?_⟩
    have e := relocate_rayRef_siteRay ρ₀ h
    rw [hρ.2.1] at e
    exact e

theorem not_composite_lPort_first_perStar {j p : Nat} {t : Term signature} :
    ¬ (compositeChainPerStar hρ hf hfne hg hgne).LPort (4 * j) p t := fun h => by
  have h1 := (compositeChainPerStar_lPort.mp h).1
  rw [oneCutSlot_arrow] at h1
  exact Nat.lt_irrefl 0 h1

theorem composite_rPort_wire_perStar {p : Nat} {t : Term signature} :
    (compositeChainPerStar hρ hf hfne hg hgne).RPort 2 p t ↔ p = 1 ∧ t = X := by
  rw [compositeChainPerStar_rPort]
  constructor
  · rintro ⟨-, h⟩
    rcases compositeUnion_rayRef_cases_perStar hρ hf hg h with
      ⟨h₄, -⟩ | ⟨-, ⟨-, he⟩ | ⟨rfl, he⟩⟩ | ⟨h1, -⟩
    · exact absurd h₄ (by decide)
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
    · exact absurd h1 (by decide)
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, compositeUnion_rayRef_wire_one⟩

theorem composite_lPort_wire_perStar {p : Nat} {t : Term signature} :
    (compositeChainPerStar hρ hf hfne hg hgne).LPort 2 p t ↔ p = 0 ∧ t = X := by
  rw [compositeChainPerStar_lPort]
  constructor
  · rintro ⟨-, h⟩
    rcases compositeUnion_rayRef_cases_perStar hρ hf hg h with
      ⟨h₄, -⟩ | ⟨-, ⟨rfl, he⟩ | ⟨-, he⟩⟩ | ⟨h1, -⟩
    · exact absurd h₄ (by decide)
    · exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact absurd h1 (by decide)
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, compositeUnion_rayRef_wire_zero⟩

theorem not_composite_rPort_second_perStar {j p : Nat} {t : Term signature} :
    ¬ (compositeChainPerStar hρ hf hfne hg hgne).RPort (2 * j + 1) p t := fun h => by
  have h1 := (compositeChainPerStar_rPort.mp h).1
  rw [oneCutSlot_second] at h1
  exact absurd h1 (by decide)

/-- **The left port of a star of `g` is its input, for per-star arrows** (support; ledger S0.exec).
-/
theorem composite_lPort_second_perStar {j p : Nat} {u : Term signature} :
    (compositeChainPerStar hρ hf hfne hg hgne).LPort (2 * j + 1) p u ↔
      g.rayRef j p = some (LocalisedStellar.siteRay true (rootSite 0) u) := by
  rw [compositeChainPerStar_lPort, compositeUnion_rayRef_second, oneCutSlot_second]
  constructor
  · rintro ⟨-, h⟩
    rcases hg.relocate_rays ρ₁ h with ⟨u', he, hu', -⟩ | ⟨s, he, -⟩ | ⟨hp, -⟩
    · rwa [(LocalisedStellar.siteRay_inj he).2.2]
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact absurd hp LocalisedStellar.siteRay_not_plain
  · intro h
    refine ⟨by decide, ?_⟩
    have e := relocate_rayRef_siteRay ρ₁ h
    rw [hρ.2.2.1] at e
    exact e

/-- **The line of a saturated diagram of a composite, for per-star arrows** (support; ledger
S0.exec; H's T3 (a), H report ll. 260–262: "Every saturated diagram contains exactly one f-star
occurrence σ, the wiring stars at its cut outputs, and one g-star at each"): a star `k` of `f`, the
wire, a star `j` of `g`, and no other vertex. -/
theorem composite_line_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hsat : δ.Saturated) :
    ∃ (v₀ v₁ v₂ : Fin δ.graph.vertexCount) (k j : Nat),
      δ.map.vertex v₀ = 4 * k ∧ (f k).isSome = true ∧ δ.map.vertex v₁ = 2 ∧
        δ.map.vertex v₂ = 2 * j + 1 ∧ (g j).isSome = true ∧ ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ := by
  let C := compositeChainPerStar hρ hf hfne hg hgne
  obtain ⟨line, h₁, h₂⟩ := C.exists_line hsat
  have hon := SiteChain.eq_line h₁ h₂
  have s0 : oneCutSlot (δ.map.vertex (line 0)) = 0 := h₁ 0 (show 0 < 3 by decide)
  have s1 : oneCutSlot (δ.map.vertex (line 1)) = 1 := h₁ 1 (show 1 < 3 by decide)
  have s2 : oneCutSlot (δ.map.vertex (line 2)) = 2 := h₁ 2 (show 2 < 3 by decide)
  have e0 : δ.map.vertex (line 0) % 4 = 0 ∧ (f (δ.map.vertex (line 0) / 4)).isSome = true := by
    rcases compositeUnion_slot_of_isSome (δ.map.vertexDefined (line 0)) with
      ⟨-, h, h'⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨h, h'⟩
    · rw [s0] at h; cases h
    · rw [s0] at h; cases h
  have e1 : δ.map.vertex (line 1) = 2 := by
    rcases compositeUnion_slot_of_isSome (δ.map.vertexDefined (line 1)) with
      ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · rw [s1] at h; cases h
    · exact h
    · rw [s1] at h; cases h
  have e2 : δ.map.vertex (line 2) % 2 = 1 ∧ (g (δ.map.vertex (line 2) / 2)).isSome = true := by
    rcases compositeUnion_slot_of_isSome (δ.map.vertexDefined (line 2)) with
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, h'⟩
    · rw [s2] at h; cases h
    · rw [s2] at h; cases h
    · exact ⟨h, h'⟩
  refine ⟨line 0, line 1, line 2, δ.map.vertex (line 0) / 4, δ.map.vertex (line 2) / 2, by omega,
    e0.2, e1, by omega, e2.2, fun v => ?_⟩
  have hv := hon v
  have hlt : oneCutSlot (δ.map.vertex v) < 3 := C.slot_lt _ (δ.map.vertexDefined v)
  rcases (show oneCutSlot (δ.map.vertex v) = 0 ∨ oneCutSlot (δ.map.vertex v) = 1 ∨
      oneCutSlot (δ.map.vertex v) = 2 by omega) with h | h | h
  · exact .inl (hv.trans (congrArg line h))
  · exact .inr (.inl (hv.trans (congrArg line h)))
  · exact .inr (.inr (hv.trans (congrArg line h)))

/-- **The solutions of a saturated diagram of a composite, for per-star arrows** (support; ledger
S0.exec; H's T3 (b), "ψ = mgu{t_i = u_{j_i}}"): `f`'s output payload, the wire's two `X` and `g`'s
input payload in one chain of equalities. -/
theorem composite_solves_iff_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat}
    (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₁ : δ.map.vertex v₁ = 2)
    (hv₂ : δ.map.vertex v₂ = 2 * j + 1) (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂)
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature} :
    δ.Solves ξ ↔ (∀ q t, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
        Term.subst (ξ v₀) t = Term.subst (ξ v₁) X) ∧
      ∀ q u, g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u) →
        Term.subst (ξ v₁) X = Term.subst (ξ v₂) u := by
  let C := compositeChainPerStar hρ hf hfne hg hgne
  have hs₀ : C.slot (δ.map.vertex v₀) = 0 := by
    show oneCutSlot _ = 0
    rw [hv₀, oneCutSlot_arrow]
  have hs₁ : C.slot (δ.map.vertex v₁) = 1 := by
    show oneCutSlot _ = 1
    rw [hv₁]
    rfl
  have hs₂ : C.slot (δ.map.vertex v₂) = 2 := by
    show oneCutSlot _ = 2
    rw [hv₂, oneCutSlot_second]
  have hat : ∀ x i, C.slot (δ.map.vertex x) = i →
      (i = 0 → x = v₀) ∧ (i = 1 → x = v₁) ∧ (i = 2 → x = v₂) := by
    intro x i hx
    rcases hcases x with rfl | rfl | rfl
    · rw [hs₀] at hx
      subst hx
      exact ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [hs₁] at hx
      subst hx
      exact ⟨fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide)⟩
    · rw [hs₂] at hx
      subst hx
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl⟩
  have hnext : ∀ u w : Fin δ.graph.vertexCount,
      C.slot (δ.map.vertex w) = C.slot (δ.map.vertex u) + 1 →
        (u = v₀ ∧ w = v₁) ∨ (u = v₁ ∧ w = v₂) := by
    intro u w h
    have hw3 : C.slot (δ.map.vertex w) < 3 := C.slot_lt _ (δ.map.vertexDefined w)
    rcases Nat.lt_or_ge (C.slot (δ.map.vertex u)) 1 with h0 | h1
    · exact .inl ⟨(hat u 0 (by omega)).1 rfl, (hat w 1 (by omega)).2.1 rfl⟩
    · exact .inr ⟨(hat u 1 (by omega)).2.1 rfl, (hat w 2 (by omega)).2.2 rfl⟩
  constructor
  · intro hξ
    refine ⟨fun q t hq => ?_, fun q u hq => ?_⟩
    · obtain ⟨e, w, hJ⟩ := C.exists_joins_right hsat (u := v₀)
        (by rw [hs₀]; show 0 + 1 < 3; decide)
      obtain ⟨-, rfl⟩ | ⟨h, -⟩ := hnext v₀ w hJ.1
      · refine SiteChain.eq_of_solves hξ hJ (p := q) (q := 0) ?_ ?_
        · rw [hv₀]
          exact composite_rPort_first_perStar.mpr hq
        · rw [hv₁]
          exact composite_lPort_wire_perStar.mpr ⟨rfl, rfl⟩
      · rw [h] at hs₀
        rw [hs₀] at hs₁
        cases hs₁
    · obtain ⟨e, w, hJ⟩ := C.exists_joins_right hsat (u := v₁)
        (by rw [hs₁]; show 1 + 1 < 3; decide)
      obtain ⟨h, -⟩ | ⟨-, rfl⟩ := hnext v₁ w hJ.1
      · rw [h] at hs₁
        rw [hs₁] at hs₀
        cases hs₀
      · refine SiteChain.eq_of_solves hξ hJ (p := 1) (q := q) ?_ ?_
        · rw [hv₁]
          exact composite_rPort_wire_perStar.mpr ⟨rfl, rfl⟩
        · rw [hv₂]
          exact composite_lPort_second_perStar.mpr hq
  · rintro ⟨h₁, h₂⟩
    refine SiteChain.solves_of_joins (C := C) fun e u w hJ p t q t' hR hL => ?_
    rcases hnext u w hJ.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hv₀] at hR
      rw [hv₁] at hL
      obtain ⟨-, rfl⟩ := composite_lPort_wire_perStar.mp hL
      exact h₁ p t (composite_rPort_first_perStar.mp hR)
    · rw [hv₁] at hR
      rw [hv₂] at hL
      obtain ⟨-, rfl⟩ := composite_rPort_wire_perStar.mp hR
      exact h₂ q t' (composite_lPort_second_perStar.mp hL)

/-- **The free ports of a saturated diagram of a composite, for per-star arrows** (support; ledger
S0.exec): the rays of the star of `f` but its output, and those of the star of `g` but its input. -/
theorem composite_mem_freePorts_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat}
    (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₁ : δ.map.vertex v₁ = 2)
    (hv₂ : δ.map.vertex v₂ = 2 * j + 1) (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {q : δ.Port} :
    q ∈ δ.freePorts ↔
      (q.1 = v₀ ∧ ∀ t, f.rayRef k q.2.val ≠
          some (LocalisedStellar.siteRay false (rootSite 1) t)) ∨
        (q.1 = v₂ ∧ ∀ u, g.rayRef j q.2.val ≠
          some (LocalisedStellar.siteRay true (rootSite 0) u)) := by
  rw [SiteChain.mem_freePorts_iff (C := compositeChainPerStar hρ hf hfne hg hgne) hsat]
  have h01 : v₀ ≠ v₁ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₁] at this
    omega
  have h02 : v₀ ≠ v₂ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₂] at this
    omega
  have h12 : v₁ ≠ v₂ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₁, hv₂] at this
    omega
  obtain ⟨v, p⟩ := q
  show ((∀ t, ¬ (compositeChainPerStar hρ hf hfne hg hgne).RPort (δ.map.vertex v) p.val t) ∧
      ∀ t, ¬ (compositeChainPerStar hρ hf hfne hg hgne).LPort (δ.map.vertex v) p.val t) ↔
    (v = v₀ ∧ ∀ t, f.rayRef k p.val ≠ some (LocalisedStellar.siteRay false (rootSite 1) t)) ∨
      (v = v₂ ∧ ∀ u, g.rayRef j p.val ≠ some (LocalisedStellar.siteRay true (rootSite 0) u))
  rcases hcases v with rfl | rfl | rfl
  · rw [hv₀]
    constructor
    · rintro ⟨hR, -⟩
      exact .inl ⟨rfl, fun t ht => hR t (composite_rPort_first_perStar.mpr ht)⟩
    · rintro (⟨-, hR⟩ | ⟨h', -⟩)
      · exact ⟨fun t ht => hR t (composite_rPort_first_perStar.mp ht),
          fun t ht => not_composite_lPort_first_perStar ht⟩
      · exact absurd h' h02
  · have hr := δ.rayRef_starAt v p
    rw [hv₁] at hr ⊢
    have hp : p.val = 0 ∨ p.val = 1 := by
      rcases compositeUnion_rayRef_cases_perStar hρ hf hg hr with
        ⟨h₄, -⟩ | ⟨-, ⟨hp, -⟩ | ⟨hp, -⟩⟩ | ⟨h1, -⟩
      · exact absurd h₄ (by decide)
      · exact .inl hp
      · exact .inr hp
      · exact absurd h1 (by decide)
    constructor
    · rintro ⟨hR, hL⟩
      rcases hp with hp | hp
      · exact absurd (composite_lPort_wire_perStar.mpr ⟨hp, rfl⟩) (hL X)
      · exact absurd (composite_rPort_wire_perStar.mpr ⟨hp, rfl⟩) (hR X)
    · rintro (⟨h', -⟩ | ⟨h', -⟩)
      · exact absurd h'.symm h01
      · exact absurd h' h12
  · rw [hv₂]
    constructor
    · rintro ⟨-, hL⟩
      exact .inr ⟨rfl, fun u hu => hL u (composite_lPort_second_perStar.mpr hu)⟩
    · rintro (⟨h', -⟩ | ⟨-, hL⟩)
      · exact absurd h'.symm h02
      · exact ⟨fun t ht => not_composite_rPort_second_perStar ht,
          fun u hu => hL u (composite_lPort_second_perStar.mp hu)⟩

end LinesPerStar

/-! ## The ports, the lines and the solutions of a composite's diagrams

The R_c-shaped forms, their statements unchanged, each derived from its per-star form above, an
R_c-shaped arrow being a per-star arrow (`perStarArrow_of_rcShaped`). -/

section Lines

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b c : Nat}
  {A B C : CaseSort S.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}
  {hρ : CompositeRelocations ρ₀ ρ₁} {hA : κ a = some A} {hf : RcShaped κ (arrowPlacement a b) f}
  {hfne : ∃ k, (f k).isSome = true} {hB : κ b = some B} {hg : RcShaped κ (arrowPlacement b c) g}
  {hgne : ∃ j, (g j).isSome = true}

theorem compositeChain_rPort {k p : Nat} {t : Term signature} :
    (compositeChain hρ hA hf hfne hB hg hgne).RPort k p t ↔ oneCutSlot k + 1 < 3 ∧
      (compositeUnion b ρ₀ ρ₁ f g).rayRef k p =
        some (LocalisedStellar.siteRay false (compositeSite (oneCutSlot k)) t) :=
  compositeChainPerStar_rPort

theorem compositeChain_lPort {k p : Nat} {t : Term signature} :
    (compositeChain hρ hA hf hfne hB hg hgne).LPort k p t ↔ 0 < oneCutSlot k ∧
      (compositeUnion b ρ₀ ρ₁ f g).rayRef k p =
        some (LocalisedStellar.siteRay true (compositeSite (oneCutSlot k - 1)) t) :=
  compositeChainPerStar_lPort

/-- **The right port of a star of `f` is its output** (support; ledger S0.exec). -/
theorem composite_rPort_first {j p : Nat} {t : Term signature} :
    (compositeChain hρ hA hf hfne hB hg hgne).RPort (4 * j) p t ↔
      f.rayRef j p = some (LocalisedStellar.siteRay false (rootSite 1) t) :=
  composite_rPort_first_perStar

theorem not_composite_lPort_first {j p : Nat} {t : Term signature} :
    ¬ (compositeChain hρ hA hf hfne hB hg hgne).LPort (4 * j) p t :=
  not_composite_lPort_first_perStar

theorem composite_rPort_wire {p : Nat} {t : Term signature} :
    (compositeChain hρ hA hf hfne hB hg hgne).RPort 2 p t ↔ p = 1 ∧ t = X :=
  composite_rPort_wire_perStar

theorem composite_lPort_wire {p : Nat} {t : Term signature} :
    (compositeChain hρ hA hf hfne hB hg hgne).LPort 2 p t ↔ p = 0 ∧ t = X :=
  composite_lPort_wire_perStar

theorem not_composite_rPort_second {j p : Nat} {t : Term signature} :
    ¬ (compositeChain hρ hA hf hfne hB hg hgne).RPort (2 * j + 1) p t :=
  not_composite_rPort_second_perStar

/-- **The left port of a star of `g` is its input** (support; ledger S0.exec). -/
theorem composite_lPort_second {j p : Nat} {u : Term signature} :
    (compositeChain hρ hA hf hfne hB hg hgne).LPort (2 * j + 1) p u ↔
      g.rayRef j p = some (LocalisedStellar.siteRay true (rootSite 0) u) :=
  composite_lPort_second_perStar

/-- **The line of a saturated diagram of a composite** (support; ledger S0.exec; H's T3 (a), H
report ll. 260–262: "Every saturated diagram contains exactly one f-star occurrence σ, the wiring
stars at its cut outputs, and one g-star at each"): a star `k` of `f`, the wire, a star `j` of `g`,
and no other vertex. Derived from `composite_line_perStar`. -/
theorem composite_line (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hsat : δ.Saturated) :
    ∃ (v₀ v₁ v₂ : Fin δ.graph.vertexCount) (k j : Nat),
      δ.map.vertex v₀ = 4 * k ∧ (f k).isSome = true ∧ δ.map.vertex v₁ = 2 ∧
        δ.map.vertex v₂ = 2 * j + 1 ∧ (g j).isSome = true ∧ ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ :=
  composite_line_perStar hρ (perStarArrow_of_rcShaped hA hf) hfne (perStarArrow_of_rcShaped hB hg)
    hgne hsat

/-- **The solutions of a saturated diagram of a composite** (support; ledger S0.exec; H's T3 (b),
"ψ = mgu{t_i = u_{j_i}}"): `f`'s output payload, the wire's two `X` and `g`'s input payload in one
chain of equalities. Derived from `composite_solves_iff_perStar`. -/
theorem composite_solves_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat}
    (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₁ : δ.map.vertex v₁ = 2)
    (hv₂ : δ.map.vertex v₂ = 2 * j + 1) (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂)
    {ξ : Fin δ.graph.vertexCount → Nat → Term signature} :
    δ.Solves ξ ↔ (∀ q t, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
        Term.subst (ξ v₀) t = Term.subst (ξ v₁) X) ∧
      ∀ q u, g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u) →
        Term.subst (ξ v₁) X = Term.subst (ξ v₂) u :=
  composite_solves_iff_perStar hρ (perStarArrow_of_rcShaped hA hf) hfne
    (perStarArrow_of_rcShaped hB hg) hgne hsat hv₀ hv₁ hv₂ hcases

/-- **The free ports of a saturated diagram of a composite** (support; ledger S0.exec): the rays of
the star of `f` but its output, and those of the star of `g` but its input. Derived from
`composite_mem_freePorts_perStar`. -/
theorem composite_mem_freePorts (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat}
    (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₁ : δ.map.vertex v₁ = 2)
    (hv₂ : δ.map.vertex v₂ = 2 * j + 1) (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {q : δ.Port} :
    q ∈ δ.freePorts ↔
      (q.1 = v₀ ∧ ∀ t, f.rayRef k q.2.val ≠
          some (LocalisedStellar.siteRay false (rootSite 1) t)) ∨
        (q.1 = v₂ ∧ ∀ u, g.rayRef j q.2.val ≠
          some (LocalisedStellar.siteRay true (rootSite 0) u)) :=
  composite_mem_freePorts_perStar hρ (perStarArrow_of_rcShaped hA hf) hfne
    (perStarArrow_of_rcShaped hB hg) hgne hsat hv₀ hv₁ hv₂ hcases

end Lines

/-! ## The sorting of a composite's chain, and its output stars, over a sort signature

From here on the proofs read the sorts, so they are stated over any sort signature `S`, each with
the data of `S` that it reads and no more (the reviews of #509, issuecomment-7342955052, item 6
(ii), and of #518, item 5 (ii)):
- a sort oracle `O`, where a substitution is grounded sort by sort (`SortOracle.sortedGrounding`);
- a code of the sorts `K`, where the output stars are typed (`SiteChain.outputStar_starTyped`, by
  `SortOracle.principal_typing`);
- a value `d s` of each sort, `hd : ∀ s, IsValue S s (d s)`, where inhabitedness is used: the sorted
  grounding is closed at inhabited sorts, and Z2 asks the sort of a variable inhabited. The chain's
  sorting reads it of the cut's sort alone, and takes that (`SortInhabited S B`);
- principal unifiers (`HMGU`), for the existence of an execution only.
No finite enumeration of values is read. The general forms are named `…_at` (`…At` for a
definition); the statements at the generated types follow them, each the instance of its general
form at `SortOracle.gen`, `SortCode.gen` and `genValue`, its name and statement unchanged. -/

section OutputsAt

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}
  {κ : Nat → Option (CaseSort S.Base)} {a b c : Nat}
  {A B C : CaseSort S.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **A composite's chain is sorted, for per-star arrows, over a sort signature** (support; ledger
S0.universe): both boundaries carry `B`; `f`'s and `g`'s stars keep their contexts, the wire sorts
its variable by `B`; the free rays are `f`'s input and pads and `g`'s output and pads, typed at the
arrows' location of `⊢ A^⊥, C` and off `Lcut`, which holds neither root. `compositeSortedPerStar` is
its instance at the generated types. -/
def compositeSortedPerStarAt (hinhB : SortInhabited S B) (hρ : CompositeRelocations ρ₀ ρ₁)
    (hA : κ a = some A) (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) {Lcut : StableSite → Prop} (hcut₀ : ¬ Lcut (rootSite 0))
    (hcut₁ : ¬ Lcut (rootSite 1)) :
    (compositeChainPerStar hρ hf hfne hg hgne).Sorted (arrowLocation κ a c) Lcut where
  sort _ := B
  ctx k hk := by
    have hpadTyped : ∀ {L L' : Location S} {Γ : SortCtx S}
        {x : Term signature}, PlainTerm x → RayTyped S L Γ x →
          RayTyped S L' Γ x ∧ ∀ bb ℓ t, x = LocalisedStellar.siteRay bb ℓ t → ¬ Lcut ℓ :=
      fun hp hx => by
        rcases hx with ⟨bb, ℓ, t, he, -⟩ | hpad
        · exact absurd (he ▸ hp) LocalisedStellar.siteRay_not_plain
        · exact ⟨.inr hpad, fun bb ℓ t he => absurd (he ▸ hp) LocalisedStellar.siteRay_not_plain⟩
    rcases compositeUnion_slot_of_isSome hk with ⟨h0, h₄, hfk⟩ | ⟨h1, rfl⟩ | ⟨h2, h₁, hgk⟩
    · obtain ⟨Γ, hΓ⟩ := hf.star_typed hfk
      have hk' : k = 4 * (k / 4) := by omega
      refine ⟨Γ, fun p t hR => ?_, fun p t hL => ?_, fun p x hx hnR hnL => ?_⟩
      · rw [hk'] at hR
        exact inT_of_rayTyped (arrowLocation_sortAt_output.trans hB)
          (hΓ _ _ (composite_rPort_first_perStar.mp hR))
      · rw [hk'] at hL
        exact absurd hL not_composite_lPort_first_perStar
      · rw [hk'] at hx hnR
        rcases compositeUnion_rayRef_cases_perStar hρ hf hg hx with
          ⟨-, ⟨π, rfl, hπ, -⟩ | ⟨t, rfl, ht, -⟩ | ⟨hp, hx'⟩⟩ | ⟨h2, -⟩ | ⟨h1, -⟩
        · rw [show 4 * (k / 4) / 4 = k / 4 by omega] at hπ
          refine ⟨.inl ⟨true, rootSite 0, π, rfl, arrowLocation_sites.mpr (.inl rfl),
            .inl ⟨A, arrowLocation_sortAt_input.trans hA,
              inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hΓ _ _ hπ)⟩⟩, ?_⟩
          intro bb ℓ t he
          obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact hcut₀
        · rw [show 4 * (k / 4) / 4 = k / 4 by omega] at ht
          exact absurd (composite_rPort_first_perStar.mpr ht) (hnR t)
        · rw [show 4 * (k / 4) / 4 = k / 4 by omega] at hx'
          exact hpadTyped hp (hΓ _ _ hx')
        · omega
        · omega
    · refine ⟨fun y => if y = 0 then some B else none, fun p t hR => ?_, fun p t hL => ?_,
        fun p x hx hnR hnL => ?_⟩
      · rw [(composite_rPort_wire_perStar.mp hR).2]
        exact inT_X hinhB
      · rw [(composite_lPort_wire_perStar.mp hL).2]
        exact inT_X hinhB
      · rcases compositeUnion_rayRef_cases_perStar hρ hf hg hx with
          ⟨h₄, -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h, -⟩
        · cases h₄
        · exact absurd (composite_lPort_wire_perStar.mpr ⟨rfl, rfl⟩) (hnL X)
        · exact absurd (composite_rPort_wire_perStar.mpr ⟨rfl, rfl⟩) (hnR X)
        · cases h
    · obtain ⟨Γ, hΓ⟩ := hg.star_typed hgk
      have hk' : k = 2 * (k / 2) + 1 := by omega
      refine ⟨Γ, fun p t hR => ?_, fun p t hL => ?_, fun p x hx hnR hnL => ?_⟩
      · rw [hk'] at hR
        exact absurd hR not_composite_rPort_second_perStar
      · rw [hk'] at hL
        exact inT_of_rayTyped (arrowLocation_sortAt_input.trans hB)
          (hΓ _ _ (composite_lPort_second_perStar.mp hL))
      · rw [hk'] at hx hnL
        rcases compositeUnion_rayRef_cases_perStar hρ hf hg hx with
          ⟨h4, -⟩ | ⟨h2', -⟩ | ⟨-, ⟨u, rfl, hu, -⟩ | ⟨s, rfl, hs, -⟩ | ⟨hp, hx'⟩⟩
        · omega
        · omega
        · rw [show (2 * (k / 2) + 1) / 2 = k / 2 by omega] at hu
          exact absurd (composite_lPort_second_perStar.mpr hu) (hnL u)
        · rw [show (2 * (k / 2) + 1) / 2 = k / 2 by omega] at hs
          refine ⟨.inl ⟨false, rootSite 1, s, rfl, arrowLocation_sites.mpr (.inr rfl),
            .inl ⟨C, arrowLocation_sortAt_output.trans hC,
              inT_of_rayTyped (arrowLocation_sortAt_output.trans hC) (hΓ _ _ hs)⟩⟩, ?_⟩
          intro bb ℓ t he
          obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact hcut₁
        · rw [show (2 * (k / 2) + 1) / 2 = k / 2 by omega] at hx'
          exact hpadTyped hp (hΓ _ _ hx')

/-- **The sorted grounding has plain images, over a sort signature with a sort oracle and a value
of each sort** (support; ledger S0.pres): a value at a sorted variable, its sort being inhabited, an
R00 projection at the others. `plainTerm_sortedGrounding_gen` is its instance at the generated
types. -/
theorem plainTerm_sortedGrounding_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (Γ : SortCtx S) (θ : Nat → Term signature)
    (y : Nat) : PlainTerm (O.sortedGrounding Γ θ y) := by
  cases hy : Γ y with
  | some s =>
      exact InTWith.plainTerm (O.closedSorted_sortedGrounding
        (fun _ s' _ => ⟨d s', hd s'⟩) θ y s hy)
  | none => exact (O.r00_sortedGrounding θ hy).2.1

/-- **The principal solution of a correct saturated diagram of a composite has plain images, for
per-star arrows, over a sort signature** (support; ledger S0.exec): the diagram has a solution with
plain images, the sorted grounding of any solution at `f`'s and `g`'s stars, the wire taking their
common value; it is an instance of the principal one, and a substitution removes no coloured symbol.
`composite_plain_solutionAt_perStar` is its instance at the generated types. -/
theorem composite_plain_solutionAt_perStar_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) (v : Fin δ.graph.vertexCount)
    (y : Nat) : PlainTerm (δ.solutionAt u v y) := by
  obtain ⟨v₀, v₁, v₂, k, j, hv₀, hk, hv₁, hv₂, hj, hcases⟩ :=
    composite_line_perStar hρ hf hfne hg hgne hδ.2
  have hsolves := fun ξ => composite_solves_iff_perStar (ξ := ξ) hρ hf hfne hg hgne hδ.2 hv₀ hv₁
    hv₂ hcases
  obtain ⟨θ, hθ⟩ := δ.solves_of_correct hδ.1
  obtain ⟨hθ₁, hθ₂⟩ := (hsolves θ).mp hθ
  obtain ⟨q₀, t₀, hq₀⟩ := hf.shape.output _ hk
  obtain ⟨p₀, u₀, hp₀⟩ := hg.shape.input _ hj
  obtain ⟨Γf, hΓf⟩ := hf.star_typed hk
  obtain ⟨Γg, hΓg⟩ := hg.star_typed hj
  have ht₀ : InT S Γf B t₀ :=
    inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hΓf _ _ hq₀)
  have hu₀ : InT S Γg B u₀ :=
    inT_of_rayTyped (arrowLocation_sortAt_input.trans hB) (hΓg _ _ hp₀)
  have hout : ∀ q t, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      t = t₀ := fun q t hq => by
    obtain rfl := hf.shape.uniq hq hq₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hq.symm.trans hq₀))).2.2
  have hin : ∀ q u', g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u') →
      u' = u₀ := fun q u' hq => by
    obtain rfl := hg.shape.uniq hq hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hq.symm.trans hp₀))).2.2
  let ζf := O.sortedGrounding Γf (θ v₀)
  let ζg := O.sortedGrounding Γg (θ v₂)
  have heq : Term.subst ζf t₀ = Term.subst ζg u₀ := by
    rw [O.subst_sortedGrounding_of_inT ht₀,
      O.subst_sortedGrounding_of_inT hu₀, hθ₁ q₀ t₀ hq₀, hθ₂ p₀ u₀ hp₀]
  have h10 : v₁ ≠ v₀ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₁] at this
    omega
  have h20 : v₂ ≠ v₀ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₂] at this
    omega
  have h21 : v₂ ≠ v₁ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₁, hv₂] at this
    omega
  let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
    if w = v₀ then ζf else if w = v₁ then fun _ => Term.subst ζf t₀ else ζg
  have hξ0 : ξ v₀ = ζf := ite_eq_left rfl
  have hξ1 : ξ v₁ = fun _ => Term.subst ζf t₀ := by
    show (if v₁ = v₀ then ζf else if v₁ = v₁ then fun _ => Term.subst ζf t₀ else ζg) = _
    rw [ite_eq_right h10, ite_eq_left rfl]
  have hξ2 : ξ v₂ = ζg := by
    show (if v₂ = v₀ then ζf else if v₂ = v₁ then fun _ => Term.subst ζf t₀ else ζg) = _
    rw [ite_eq_right h20, ite_eq_right h21]
  have hξ : δ.Solves ξ := by
    refine (hsolves ξ).mpr ⟨fun q t hq => ?_, fun q u' hq => ?_⟩
    · rw [hout q t hq, hξ0, hξ1]
      rfl
    · rw [hin q u' hq, hξ1, hξ2]
      exact heq
  obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hξ
  refine PlainTerm.of_subst μ _ ?_
  rw [← hμ v y]
  rcases hcases v with rfl | rfl | rfl
  · rw [hξ0]
    exact plainTerm_sortedGrounding_at O hd Γf _ y
  · rw [hξ1]
    exact plainTerm_subst (InTWith.plainTerm ht₀) fun x _ =>
      plainTerm_sortedGrounding_at O hd Γf _ x
  · rw [hξ2]
    exact plainTerm_sortedGrounding_at O hd Γg _ y

/-- **Nothing is frozen in a composite, for per-star arrows, over a sort signature** (support;
ledger S0.exec; H report l. 189; VH report l. 105): every output ray of a correct saturated diagram,
at a free port, is its port's ray under the principal solution, unfrozen, at every `Lcut` that holds
neither root. The free rays are `f`'s input and pads and `g`'s output and pads, at the roots `0` and
`1` or plain, with plain images. `composite_outputRay_eq_perStar` is its instance at the generated
types. -/
theorem composite_outputRay_eq_perStar_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) {q : δ.Port}
    (hq : q ∈ δ.freePorts) :
    δ.outputRay u Lcut q = Term.subst (δ.solutionAt u q.1) ((δ.starAt q.1).2 q.2) := by
  obtain ⟨v₀, v₁, v₂, k, j, hv₀, hk, hv₁, hv₂, hj, hcases⟩ :=
    composite_line_perStar hρ hf hfne hg hgne hδ.2
  have hplain : ∀ w {r : Term signature}, PlainTerm r →
      PlainTerm (Term.subst (δ.solutionAt u w) r) := fun w r hr =>
    plainTerm_subst hr fun y _ => composite_plain_solutionAt_perStar_at O hd hρ hf hfne hB hg hgne
      hδ u w y
  rw [LinkDiagram.outputRay_eq]
  obtain ⟨v, p⟩ := q
  have hr := δ.rayRef_starAt v p
  rcases (composite_mem_freePorts_perStar hρ hf hfne hg hgne hδ.2 hv₀ hv₁ hv₂ hcases).mp hq with
    ⟨rfl, hnot⟩ | ⟨rfl, hnot⟩
  · rw [hv₀, compositeUnion_rayRef_first] at hr
    rcases hf.relocate_rays ρ₀ hr with ⟨π, he, -, hpπ⟩ | ⟨t, he, ht, -⟩ | ⟨hp, -⟩
    · show LocalisedStellar.freezeRay Lcut (Term.subst _ ((δ.starAt _).2 p)) = _
      rw [he, LocalisedStellar.subst_siteRay, hρ.1]
      exact freezeRay_siteRay hcut₀ (hplain _ hpπ)
    · exact absurd ht (hnot t)
    · exact freezeRay_of_plain (hplain _ hp)
  · rw [hv₂, compositeUnion_rayRef_second] at hr
    rcases hg.relocate_rays ρ₁ hr with ⟨u', he, hu', -⟩ | ⟨s, he, -, hps⟩ | ⟨hp, -⟩
    · exact absurd hu' (hnot u')
    · show LocalisedStellar.freezeRay Lcut (Term.subst _ ((δ.starAt _).2 p)) = _
      rw [he, LocalisedStellar.subst_siteRay, hρ.2.2.2]
      exact freezeRay_siteRay hcut₁ (hplain _ hps)
    · exact freezeRay_of_plain (hplain _ hp)

/-- **The output star does not depend on where it is frozen, for per-star arrows, over a sort
signature** (support; ledger S0.exec), among the `Lcut` that hold neither root: the cut sites, and
the empty set. `composite_outputStar_eq_perStar` is its instance at the generated types. -/
theorem composite_outputStar_eq_perStar_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut Lcut' : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) (hcut₀' : ¬ Lcut' (rootSite 0))
    (hcut₁' : ¬ Lcut' (rootSite 1)) : δ.outputStar u Lcut = δ.outputStar u Lcut' := by
  unfold LinkDiagram.outputStar
  rw [List.map_congr_left fun q hq =>
    (composite_outputRay_eq_perStar_at O hd hρ hf hfne hB hg hgne hδ u hcut₀ hcut₁ hq).trans
      (composite_outputRay_eq_perStar_at O hd hρ hf hfne hB hg hgne hδ u hcut₀' hcut₁' hq).symm]

/-- **The ray at a free port of a composite's diagram, for per-star arrows, over a sort signature**
(support; ledger S0.exec): at the star of `f`, its input or a pad, unmoved by the relocation; at the
star of `g`, its output or a pad. `composite_freePort_ray_perStar` is its instance at the generated
types. -/
theorem composite_freePort_ray_perStar_at (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat}
    (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {v : Fin δ.graph.vertexCount}
    {p : Fin (δ.starAt v).1} (hq : (⟨v, p⟩ : δ.Port) ∈ δ.freePorts) :
    (v = v₀ ∧ f.rayRef k p.val = some ((δ.starAt v).2 p) ∧
        ((∃ π, (δ.starAt v).2 p = LocalisedStellar.siteRay true (rootSite 0) π) ∨
          PlainTerm ((δ.starAt v).2 p))) ∨
      (v = v₂ ∧ g.rayRef j p.val = some ((δ.starAt v).2 p) ∧
        ((∃ s, (δ.starAt v).2 p = LocalisedStellar.siteRay false (rootSite 1) s) ∨
          PlainTerm ((δ.starAt v).2 p))) := by
  have hr := δ.rayRef_starAt v p
  rcases (composite_mem_freePorts_perStar hρ hf hfne hg hgne hsat hv₀ hv₁ hv₂ hcases).mp hq with
    ⟨hv, hnot⟩ | ⟨hv, hnot⟩
  · have hv' : v = v₀ := hv
    have hr' : (compositeUnion b ρ₀ ρ₁ f g).rayRef (4 * k) p.val = some ((δ.starAt v).2 p) := by
      rw [← hv₀, ← hv']
      exact hr
    rw [compositeUnion_rayRef_first] at hr'
    rcases hf.relocate_rays ρ₀ hr' with ⟨π, he, hπ, -⟩ | ⟨t, he, ht, -⟩ | ⟨hp, hr''⟩
    · refine .inl ⟨hv', ?_, .inl ⟨π, ?_⟩⟩
      · rw [he, hρ.1]
        exact hπ
      · rw [he, hρ.1]
    · exact absurd ht (hnot t)
    · exact .inl ⟨hv', hr'', .inr hp⟩
  · have hv' : v = v₂ := hv
    have hr' : (compositeUnion b ρ₀ ρ₁ f g).rayRef (2 * j + 1) p.val =
        some ((δ.starAt v).2 p) := by
      rw [← hv₂, ← hv']
      exact hr
    rw [compositeUnion_rayRef_second] at hr'
    rcases hg.relocate_rays ρ₁ hr' with ⟨u', he, hu', -⟩ | ⟨s, he, hs, -⟩ | ⟨hp, hr''⟩
    · exact absurd hu' (hnot u')
    · refine .inr ⟨hv', ?_, .inl ⟨s, ?_⟩⟩
      · rw [he, hρ.2.2.2]
        exact hs
      · rw [he, hρ.2.2.2]
    · exact .inr ⟨hv', hr'', .inr hp⟩

/-- **The output rays of a composite's diagram, classified, for per-star arrows, over a sort
signature** (support; ledger S0.exec; H's T3 (b), "Its stars are (σ⁻ ∪ ⋃ g_j⁻)ψ"): `f`'s input under
the principal solution at its star, `g`'s output under it at the star of `g`, or plain.
`composite_outputRay_cases_perStar` is its instance at the generated types. -/
theorem composite_outputRay_cases_perStar_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) {v₀ v₁ v₂ : Fin δ.graph.vertexCount}
    {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₁ : δ.map.vertex v₁ = 2)
    (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {q : δ.Port} (hq : q ∈ δ.freePorts) :
    (∃ π, q.1 = v₀ ∧ f.rayRef k q.2.val = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
        δ.outputRay u Lcut q =
          LocalisedStellar.siteRay true (rootSite 0) (Term.subst (δ.solutionAt u v₀) π)) ∨
      (∃ s, q.1 = v₂ ∧ g.rayRef j q.2.val = some (LocalisedStellar.siteRay false (rootSite 1) s) ∧
        δ.outputRay u Lcut q =
          LocalisedStellar.siteRay false (rootSite 1) (Term.subst (δ.solutionAt u v₂) s)) ∨
      PlainTerm (δ.outputRay u Lcut q) := by
  rw [composite_outputRay_eq_perStar_at O hd hρ hf hfne hB hg hgne hδ u hcut₀ hcut₁ hq]
  obtain ⟨v, p⟩ := q
  rcases composite_freePort_ray_perStar_at hρ hf hfne hg hgne hδ.2 hv₀ hv₁ hv₂ hcases hq with
    ⟨hv, hr, ⟨π, he⟩ | hp⟩ | ⟨hv, hr, ⟨s, he⟩ | hp⟩
  · refine .inl ⟨π, hv, ?_, ?_⟩
    · rw [← he]
      exact hr
    · show Term.subst (δ.solutionAt u v) ((δ.starAt v).2 p) = _
      rw [he, LocalisedStellar.subst_siteRay, hv]
  · exact .inr (.inr (plainTerm_subst hp fun y _ =>
      composite_plain_solutionAt_perStar_at O hd hρ hf hfne hB hg hgne hδ u v y))
  · refine .inr (.inl ⟨s, hv, ?_, ?_⟩)
    · rw [← he]
      exact hr
    · show Term.subst (δ.solutionAt u v) ((δ.starAt v).2 p) = _
      rw [he, LocalisedStellar.subst_siteRay, hv]
  · exact .inr (.inr (plainTerm_subst hp fun y _ =>
      composite_plain_solutionAt_perStar_at O hd hρ hf hfne hB hg hgne hδ u v y))

/-- **A composite's output star has the single-leaf arrow shape, for per-star arrows, over a sort
signature** (support; ledger S0.sequent; H's T3 (b)): one `+` ray at the input, `f`'s input under
the principal solution, one `−` ray at the output, `g`'s output under it, and pads.
`composite_starShape_perStar` is its instance at the generated types. -/
theorem composite_starShape_perStar_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) :
    StarShape (rootSite 0) [rootSite 1] (δ.outputStar u Lcut) := by
  obtain ⟨v₀, v₁, v₂, k, j, hv₀, hk, hv₁, hv₂, hj, hcases⟩ :=
    composite_line_perStar hρ hf hfne hg hgne hδ.2
  have hcl := fun (i : Fin (δ.outputStar u Lcut).1) =>
    composite_outputRay_cases_perStar_at O hd hρ hf hfne hB hg hgne hδ u hcut₀ hcut₁ hv₀ hv₁ hv₂
      hcases
      (δ.freePortAt_mem u Lcut i)
  -- a free port of the star of `f` with a `+` ray, and one of the star of `g` with a `−` ray
  have hport : ∀ (w : Fin δ.graph.vertexCount) (kk p : Nat) (r : Term signature),
      δ.map.vertex w = kk → (compositeUnion b ρ₀ ρ₁ f g).rayRef kk p = some r →
        ∃ i : Fin (δ.starAt w).1, (δ.starAt w).2 i = r ∧ i.val = p := fun w kk p r hw hr => by
    rw [← hw, rayRef_eq_rayAt (Option.some_get (δ.map.vertexDefined w)).symm] at hr
    exact exists_of_starRayAt hr
  refine ⟨fun {i cc ℓ w} hi => ?_, ?_, fun o ho => ?_, fun {i i' cc ℓ w w'} hi hi' => ?_⟩
  · rw [LinkDiagram.outputStar_apply] at hi
    rcases hcl i with ⟨π, -, -, he⟩ | ⟨s, -, -, he⟩ | hp
    · rw [he] at hi
      obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hi
      exact .inl ⟨rfl, rfl⟩
    · rw [he] at hi
      obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hi
      exact .inr ⟨rfl, List.mem_singleton.mpr rfl⟩
    · rw [hi] at hp
      exact absurd hp LocalisedStellar.siteRay_not_plain
  · obtain ⟨p₀, π₀, hp₀⟩ := hf.shape.input _ hk
    have hr : (compositeUnion b ρ₀ ρ₁ f g).rayRef (4 * k) p₀ =
        some (LocalisedStellar.siteRay true (rootSite 0) π₀) := by
      rw [compositeUnion_rayRef_first]
      have e := relocate_rayRef_siteRay ρ₀ hp₀
      rw [hρ.1] at e
      exact e
    obtain ⟨i₀, hi₀, hip⟩ := hport v₀ _ _ _ hv₀ hr
    have hq : (⟨v₀, i₀⟩ : δ.Port) ∈ δ.freePorts := by
      refine (composite_mem_freePorts_perStar hρ hf hfne hg hgne hδ.2 hv₀ hv₁ hv₂ hcases).mpr
        (.inl ⟨rfl, fun t ht => ?_⟩)
      have ht' : f.rayRef k p₀ = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
        rw [← hip]
        exact ht
      rw [hp₀] at ht'
      exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj ht')).1 (by decide)
    obtain ⟨i, hi⟩ := δ.exists_freePortAt u Lcut hq
    refine ⟨i, Term.subst (δ.solutionAt u v₀) π₀, ?_⟩
    rw [LinkDiagram.outputStar_apply, hi,
      composite_outputRay_eq_perStar_at O hd hρ hf hfne hB hg hgne hδ u hcut₀ hcut₁ hq]
    show Term.subst _ ((δ.starAt v₀).2 i₀) = _
    rw [hi₀, LocalisedStellar.subst_siteRay]
  · rw [List.mem_singleton] at ho
    subst ho
    obtain ⟨q₀, s₀, hq₀⟩ := hg.shape.output _ hj
    have hr : (compositeUnion b ρ₀ ρ₁ f g).rayRef (2 * j + 1) q₀ =
        some (LocalisedStellar.siteRay false (rootSite 1) s₀) := by
      rw [compositeUnion_rayRef_second]
      have e := relocate_rayRef_siteRay ρ₁ hq₀
      rw [hρ.2.2.2] at e
      exact e
    obtain ⟨i₀, hi₀, hip⟩ := hport v₂ _ _ _ hv₂ hr
    have hq : (⟨v₂, i₀⟩ : δ.Port) ∈ δ.freePorts := by
      refine (composite_mem_freePorts_perStar hρ hf hfne hg hgne hδ.2 hv₀ hv₁ hv₂ hcases).mpr
        (.inr ⟨rfl, fun u' hu => ?_⟩)
      have hu' : g.rayRef j q₀ = some (LocalisedStellar.siteRay true (rootSite 0) u') := by
        rw [← hip]
        exact hu
      rw [hq₀] at hu'
      exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hu')).1 (by decide)
    obtain ⟨i, hi⟩ := δ.exists_freePortAt u Lcut hq
    refine ⟨i, Term.subst (δ.solutionAt u v₂) s₀, ?_⟩
    rw [LinkDiagram.outputStar_apply, hi,
      composite_outputRay_eq_perStar_at O hd hρ hf hfne hB hg hgne hδ u hcut₀ hcut₁ hq]
    show Term.subst _ ((δ.starAt v₂).2 i₀) = _
    rw [hi₀, LocalisedStellar.subst_siteRay]
  · refine δ.freePortAt_injective u Lcut ?_
    rw [LinkDiagram.outputStar_apply] at hi hi'
    rcases hcl i with ⟨π, h₁, hr, he⟩ | ⟨s, h₁, hr, he⟩ | hp <;>
      rcases hcl i' with ⟨π', h₁', hr', he'⟩ | ⟨s', h₁', hr', he'⟩ | hp'
    · exact δ.port_ext (h₁.trans h₁'.symm) (hf.shape.uniq hr hr')
    · rw [he] at hi
      rw [he'] at hi'
      exact absurd ((LocalisedStellar.siteRay_inj hi).1.trans
        (LocalisedStellar.siteRay_inj hi').1.symm) (by decide)
    · rw [hi'] at hp'
      exact absurd hp' LocalisedStellar.siteRay_not_plain
    · rw [he] at hi
      rw [he'] at hi'
      exact absurd ((LocalisedStellar.siteRay_inj hi).1.trans
        (LocalisedStellar.siteRay_inj hi').1.symm) (by decide)
    · exact δ.port_ext (h₁.trans h₁'.symm) (hg.shape.uniq hr hr')
    · rw [hi'] at hp'
      exact absurd hp' LocalisedStellar.siteRay_not_plain
    all_goals
      rw [hi] at hp
      exact absurd hp LocalisedStellar.siteRay_not_plain

/-! ### The R_c-shaped forms, over a sort signature

Each is derived from its per-star form above in a line, an R_c-shaped arrow being a per-star arrow
(`perStarArrow_of_rcShaped`), with the same data of the signature. -/

/-- **A composite's chain is sorted, over a sort signature** (support; ledger S0.universe): both
boundaries carry `B`; `f`'s and `g`'s stars keep their contexts, the wire sorts its variable by `B`;
the free rays are `f`'s input and pads and `g`'s output and pads, typed at the arrows' location of
`⊢ A^⊥, C` and off `Lcut`, which holds neither root. It is `compositeSortedPerStarAt`.
`compositeSorted` is its instance at the generated types. -/
def compositeSortedAt (hinhB : SortInhabited S B) (hρ : CompositeRelocations ρ₀ ρ₁)
    (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) {Lcut : StableSite → Prop} (hcut₀ : ¬ Lcut (rootSite 0))
    (hcut₁ : ¬ Lcut (rootSite 1)) :
    (compositeChain hρ hA hf hfne hB hg hgne).Sorted (arrowLocation κ a c) Lcut :=
  compositeSortedPerStarAt hinhB hρ hA (perStarArrow_of_rcShaped hA hf) hfne hB
    (perStarArrow_of_rcShaped hB hg) hgne hC hcut₀ hcut₁

/-- **The principal solution of a correct saturated diagram of a composite has plain images, over a
sort signature** (support; ledger S0.exec). Derived from `composite_plain_solutionAt_perStar_at`.
`composite_plain_solutionAt` is its instance at the generated types. -/
theorem composite_plain_solutionAt_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g)
    (hgne : ∃ j, (g j).isSome = true) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hδ : δ.CorrectSaturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (v : Fin δ.graph.vertexCount)
    (y : Nat) : PlainTerm (δ.solutionAt u v y) :=
  composite_plain_solutionAt_perStar_at O hd hρ (perStarArrow_of_rcShaped hA hf) hfne hB
    (perStarArrow_of_rcShaped hB hg) hgne hδ u v y

/-- **Nothing is frozen in a composite, over a sort signature** (support; ledger S0.exec; H report
l. 189; VH report l. 105): every output ray of a correct saturated diagram, at a free port, is its
port's ray under the principal solution, unfrozen, at every `Lcut` that holds neither root. Derived
from `composite_outputRay_eq_perStar_at`. `composite_outputRay_eq` is its instance at the generated
types. -/
theorem composite_outputRay_eq_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g)
    (hgne : ∃ j, (g j).isSome = true) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hδ : δ.CorrectSaturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {Lcut : StableSite → Prop} (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1))
    {q : δ.Port}
    (hq : q ∈ δ.freePorts) :
    δ.outputRay u Lcut q = Term.subst (δ.solutionAt u q.1) ((δ.starAt q.1).2 q.2) :=
  composite_outputRay_eq_perStar_at O hd hρ (perStarArrow_of_rcShaped hA hf) hfne hB
    (perStarArrow_of_rcShaped hB hg) hgne hδ u hcut₀ hcut₁ hq

/-- **The output star does not depend on where it is frozen, over a sort signature** (support;
ledger S0.exec), among the `Lcut` that hold neither root. Derived from
`composite_outputStar_eq_perStar_at`. `composite_outputStar_eq` is its instance at the generated
types. -/
theorem composite_outputStar_eq_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g)
    (hgne : ∃ j, (g j).isSome = true) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hδ : δ.CorrectSaturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {Lcut Lcut' : StableSite → Prop} (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1))
    (hcut₀' : ¬ Lcut' (rootSite 0))
    (hcut₁' : ¬ Lcut' (rootSite 1)) : δ.outputStar u Lcut = δ.outputStar u Lcut' :=
  composite_outputStar_eq_perStar_at O hd hρ (perStarArrow_of_rcShaped hA hf) hfne hB
    (perStarArrow_of_rcShaped hB hg) hgne hδ u hcut₀ hcut₁ hcut₀' hcut₁'

/-- **The ray at a free port of a composite's diagram, over a sort signature** (support; ledger
S0.exec): at the star of `f`, its input or a pad, unmoved by the relocation; at the star of `g`, its
output or a pad. Derived from `composite_freePort_ray_perStar_at`. `composite_freePort_ray` is its
instance at the generated types. -/
theorem composite_freePort_ray_at (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hsat : δ.Saturated)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {v : Fin δ.graph.vertexCount}
    {p : Fin (δ.starAt v).1} (hq : (⟨v, p⟩ : δ.Port) ∈ δ.freePorts) :
    (v = v₀ ∧ f.rayRef k p.val = some ((δ.starAt v).2 p) ∧
        ((∃ π, (δ.starAt v).2 p = LocalisedStellar.siteRay true (rootSite 0) π) ∨
          PlainTerm ((δ.starAt v).2 p))) ∨
      (v = v₂ ∧ g.rayRef j p.val = some ((δ.starAt v).2 p) ∧
        ((∃ s, (δ.starAt v).2 p = LocalisedStellar.siteRay false (rootSite 1) s) ∨
          PlainTerm ((δ.starAt v).2 p))) :=
  composite_freePort_ray_perStar_at hρ (perStarArrow_of_rcShaped hA hf) hfne
    (perStarArrow_of_rcShaped hB hg) hgne hsat hv₀ hv₁ hv₂ hcases hq

/-- **The output rays of a composite's diagram, classified, over a sort signature** (support; ledger
S0.exec; H's T3 (b), "Its stars are (σ⁻ ∪ ⋃ g_j⁻)ψ"). Derived from
`composite_outputRay_cases_perStar_at`. `composite_outputRay_cases` is its instance at the generated
types. -/
theorem composite_outputRay_cases_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g)
    (hgne : ∃ j, (g j).isSome = true) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hδ : δ.CorrectSaturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {Lcut : StableSite → Prop} (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1))
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {q : δ.Port} (hq : q ∈ δ.freePorts) :
    (∃ π, q.1 = v₀ ∧ f.rayRef k q.2.val = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
        δ.outputRay u Lcut q =
          LocalisedStellar.siteRay true (rootSite 0) (Term.subst (δ.solutionAt u v₀) π)) ∨
      (∃ s, q.1 = v₂ ∧ g.rayRef j q.2.val = some (LocalisedStellar.siteRay false (rootSite 1) s) ∧
        δ.outputRay u Lcut q =
          LocalisedStellar.siteRay false (rootSite 1) (Term.subst (δ.solutionAt u v₂) s)) ∨
      PlainTerm (δ.outputRay u Lcut q) :=
  composite_outputRay_cases_perStar_at O hd hρ (perStarArrow_of_rcShaped hA hf) hfne hB
    (perStarArrow_of_rcShaped hB hg) hgne hδ u hcut₀ hcut₁ hv₀ hv₁ hv₂ hcases hq

/-- **A composite's output star has the single-leaf arrow shape, over a sort signature** (support;
ledger S0.sequent; H's T3 (b)). Derived from `composite_starShape_perStar_at`. `composite_starShape`
is its instance at the generated types. -/
theorem composite_starShape_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g)
    (hgne : ∃ j, (g j).isSome = true) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hδ : δ.CorrectSaturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) :
    StarShape (rootSite 0) [rootSite 1] (δ.outputStar u Lcut) :=
  composite_starShape_perStar_at O hd hρ (perStarArrow_of_rcShaped hA hf) hfne hB
    (perStarArrow_of_rcShaped hB hg) hgne hδ u hcut₀ hcut₁

end OutputsAt

/-! ### The sorting and the output stars, at the generated types

The base's statements, unchanged: each is the instance of its general form above at the generated
types, with their sort oracle `SortOracle.gen` and their values `genValue`, every generated type
being inhabited (`sortInhabited_gen`). -/

section Outputs

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
  {A B C : CaseSort genSignature.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **A composite's chain is sorted, for per-star arrows** (support; ledger S0.universe):
`compositeSortedPerStarAt` at the generated types, which are inhabited (`sortInhabited_gen`). -/
def compositeSortedPerStar (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) {Lcut : StableSite → Prop} (hcut₀ : ¬ Lcut (rootSite 0))
    (hcut₁ : ¬ Lcut (rootSite 1)) :
    (compositeChainPerStar hρ hf hfne hg hgne).Sorted (arrowLocation κ a c) Lcut :=
  compositeSortedPerStarAt (sortInhabited_gen B) hρ hA hf hfne hB hg hgne hC hcut₀ hcut₁

/-- **The generated types' sorted grounding has plain images** (support; ledger S0.pres):
`plainTerm_sortedGrounding_at` at the generated types, with their sort oracle `SortOracle.gen` and
their values `genValue`. -/
theorem plainTerm_sortedGrounding_gen (Γ : SortCtx genSignature) (θ : Nat → Term signature)
    (y : Nat) : PlainTerm (SortOracle.gen.sortedGrounding Γ θ y) :=
  plainTerm_sortedGrounding_at SortOracle.gen isValue_genValue Γ θ y

/-- **The principal solution of a correct saturated diagram of a composite has plain images, for
per-star arrows** (support; ledger S0.exec): `composite_plain_solutionAt_perStar_at` at the
generated types, with their sort oracle `SortOracle.gen` and their values `genValue`. -/
theorem composite_plain_solutionAt_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) (v : Fin δ.graph.vertexCount)
    (y : Nat) : PlainTerm (δ.solutionAt u v y) :=
  composite_plain_solutionAt_perStar_at SortOracle.gen isValue_genValue hρ hf hfne hB hg hgne hδ u v
    y

/-- **Nothing is frozen in a composite, for per-star arrows** (support; ledger S0.exec; H report l.
189; VH report l. 105): `composite_outputRay_eq_perStar_at` at the generated types, with their sort
oracle `SortOracle.gen` and their values `genValue`. -/
theorem composite_outputRay_eq_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) {q : δ.Port}
    (hq : q ∈ δ.freePorts) :
    δ.outputRay u Lcut q = Term.subst (δ.solutionAt u q.1) ((δ.starAt q.1).2 q.2) :=
  composite_outputRay_eq_perStar_at SortOracle.gen isValue_genValue hρ hf hfne hB hg hgne hδ u hcut₀
    hcut₁ hq

/-- **The output star does not depend on where it is frozen, for per-star arrows** (support; ledger
S0.exec): `composite_outputStar_eq_perStar_at` at the generated types, with their sort oracle
`SortOracle.gen` and their values `genValue`. -/
theorem composite_outputStar_eq_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut Lcut' : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) (hcut₀' : ¬ Lcut' (rootSite 0))
    (hcut₁' : ¬ Lcut' (rootSite 1)) : δ.outputStar u Lcut = δ.outputStar u Lcut' :=
  composite_outputStar_eq_perStar_at SortOracle.gen isValue_genValue hρ hf hfne hB hg hgne hδ u
    hcut₀ hcut₁ hcut₀' hcut₁'

/-- **The ray at a free port of a composite's diagram, for per-star arrows** (support; ledger
S0.exec): `composite_freePort_ray_perStar_at` at the generated types. -/
theorem composite_freePort_ray_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hsat : δ.Saturated)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {v : Fin δ.graph.vertexCount}
    {p : Fin (δ.starAt v).1} (hq : (⟨v, p⟩ : δ.Port) ∈ δ.freePorts) :
    (v = v₀ ∧ f.rayRef k p.val = some ((δ.starAt v).2 p) ∧
        ((∃ π, (δ.starAt v).2 p = LocalisedStellar.siteRay true (rootSite 0) π) ∨
          PlainTerm ((δ.starAt v).2 p))) ∨
      (v = v₂ ∧ g.rayRef j p.val = some ((δ.starAt v).2 p) ∧
        ((∃ s, (δ.starAt v).2 p = LocalisedStellar.siteRay false (rootSite 1) s) ∨
          PlainTerm ((δ.starAt v).2 p))) :=
  composite_freePort_ray_perStar_at hρ hf hfne hg hgne hsat hv₀ hv₁ hv₂ hcases hq

/-- **The output rays of a composite's diagram, classified, for per-star arrows** (support; ledger
S0.exec; H's T3 (b), "Its stars are (σ⁻ ∪ ⋃ g_j⁻)ψ"): `composite_outputRay_cases_perStar_at` at the
generated types, with their sort oracle `SortOracle.gen` and their values `genValue`. -/
theorem composite_outputRay_cases_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1))
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {q : δ.Port} (hq : q ∈ δ.freePorts) :
    (∃ π, q.1 = v₀ ∧ f.rayRef k q.2.val = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
        δ.outputRay u Lcut q =
          LocalisedStellar.siteRay true (rootSite 0) (Term.subst (δ.solutionAt u v₀) π)) ∨
      (∃ s, q.1 = v₂ ∧ g.rayRef j q.2.val = some (LocalisedStellar.siteRay false (rootSite 1) s) ∧
        δ.outputRay u Lcut q =
          LocalisedStellar.siteRay false (rootSite 1) (Term.subst (δ.solutionAt u v₂) s)) ∨
      PlainTerm (δ.outputRay u Lcut q) :=
  composite_outputRay_cases_perStar_at SortOracle.gen isValue_genValue hρ hf hfne hB hg hgne hδ u
    hcut₀ hcut₁ hv₀ hv₁ hv₂ hcases hq

/-- **A composite's output star has the single-leaf arrow shape, for per-star arrows** (support;
ledger S0.sequent; H's T3 (b)): `composite_starShape_perStar_at` at the generated types, with their
sort oracle `SortOracle.gen` and their values `genValue`. -/
theorem composite_starShape_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) :
    StarShape (rootSite 0) [rootSite 1] (δ.outputStar u Lcut) :=
  composite_starShape_perStar_at SortOracle.gen isValue_genValue hρ hf hfne hB hg hgne hδ u hcut₀
    hcut₁

/-- **A composite's chain is sorted** (support; ledger S0.universe): `compositeSortedAt` at the
generated types, which are inhabited (`sortInhabited_gen`). -/
def compositeSorted (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) {Lcut : StableSite → Prop} (hcut₀ : ¬ Lcut (rootSite 0))
    (hcut₁ : ¬ Lcut (rootSite 1)) :
    (compositeChain hρ hA hf hfne hB hg hgne).Sorted (arrowLocation κ a c) Lcut :=
  compositeSortedAt (sortInhabited_gen B) hρ hA hf hfne hB hg hgne hC hcut₀ hcut₁

/-- **The principal solution of a correct saturated diagram of a composite has plain images**
(support; ledger S0.exec): `composite_plain_solutionAt_at` at the generated types, with their sort
oracle `SortOracle.gen` and their values `genValue`. -/
theorem composite_plain_solutionAt (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) (v : Fin δ.graph.vertexCount)
    (y : Nat) : PlainTerm (δ.solutionAt u v y) :=
  composite_plain_solutionAt_at SortOracle.gen isValue_genValue hρ hA hf hfne hB hg hgne hδ u v y

/-- **Nothing is frozen in a composite** (support; ledger S0.exec; H report l. 189; VH report l.
105): `composite_outputRay_eq_at` at the generated types, with their sort oracle `SortOracle.gen`
and their values `genValue`. -/
theorem composite_outputRay_eq (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) {q : δ.Port}
    (hq : q ∈ δ.freePorts) :
    δ.outputRay u Lcut q = Term.subst (δ.solutionAt u q.1) ((δ.starAt q.1).2 q.2) :=
  composite_outputRay_eq_at SortOracle.gen isValue_genValue hρ hA hf hfne hB hg hgne hδ u hcut₀
    hcut₁ hq

/-- **The output star does not depend on where it is frozen** (support; ledger S0.exec):
`composite_outputStar_eq_at` at the generated types, with their sort oracle `SortOracle.gen` and
their values `genValue`. -/
theorem composite_outputStar_eq (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut Lcut' : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) (hcut₀' : ¬ Lcut' (rootSite 0))
    (hcut₁' : ¬ Lcut' (rootSite 1)) : δ.outputStar u Lcut = δ.outputStar u Lcut' :=
  composite_outputStar_eq_at SortOracle.gen isValue_genValue hρ hA hf hfne hB hg hgne hδ u hcut₀
    hcut₁ hcut₀' hcut₁'

/-- **The ray at a free port of a composite's diagram** (support; ledger S0.exec):
`composite_freePort_ray_at` at the generated types. -/
theorem composite_freePort_ray (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hsat : δ.Saturated)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {v : Fin δ.graph.vertexCount}
    {p : Fin (δ.starAt v).1} (hq : (⟨v, p⟩ : δ.Port) ∈ δ.freePorts) :
    (v = v₀ ∧ f.rayRef k p.val = some ((δ.starAt v).2 p) ∧
        ((∃ π, (δ.starAt v).2 p = LocalisedStellar.siteRay true (rootSite 0) π) ∨
          PlainTerm ((δ.starAt v).2 p))) ∨
      (v = v₂ ∧ g.rayRef j p.val = some ((δ.starAt v).2 p) ∧
        ((∃ s, (δ.starAt v).2 p = LocalisedStellar.siteRay false (rootSite 1) s) ∨
          PlainTerm ((δ.starAt v).2 p))) :=
  composite_freePort_ray_at hρ hA hf hfne hB hg hgne hsat hv₀ hv₁ hv₂ hcases hq

/-- **The output rays of a composite's diagram, classified** (support; ledger S0.exec; H's T3 (b),
"Its stars are (σ⁻ ∪ ⋃ g_j⁻)ψ"): `composite_outputRay_cases_at` at the generated types, with their
sort oracle `SortOracle.gen` and their values `genValue`. -/
theorem composite_outputRay_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1))
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {q : δ.Port} (hq : q ∈ δ.freePorts) :
    (∃ π, q.1 = v₀ ∧ f.rayRef k q.2.val = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
        δ.outputRay u Lcut q =
          LocalisedStellar.siteRay true (rootSite 0) (Term.subst (δ.solutionAt u v₀) π)) ∨
      (∃ s, q.1 = v₂ ∧ g.rayRef j q.2.val = some (LocalisedStellar.siteRay false (rootSite 1) s) ∧
        δ.outputRay u Lcut q =
          LocalisedStellar.siteRay false (rootSite 1) (Term.subst (δ.solutionAt u v₂) s)) ∨
      PlainTerm (δ.outputRay u Lcut q) :=
  composite_outputRay_cases_at SortOracle.gen isValue_genValue hρ hA hf hfne hB hg hgne hδ u hcut₀
    hcut₁ hv₀ hv₁ hv₂ hcases hq

/-- **A composite's output star has the single-leaf arrow shape** (support; ledger S0.sequent; H's
T3 (b)): `composite_starShape_at` at the generated types, with their sort oracle `SortOracle.gen`
and their values `genValue`. -/
theorem composite_starShape (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) :
    StarShape (rootSite 0) [rootSite 1] (δ.outputStar u Lcut) :=
  composite_starShape_at SortOracle.gen isValue_genValue hρ hA hf hfne hB hg hgne hδ u hcut₀ hcut₁

end Outputs

/-! ## The relation of a composite's output star, and its variables, over a sort signature

The payloads of an output star, its relation and its variables, over any sort signature `S`: the
payloads and the variables with a sort oracle and a value of each sort, through the plain principal
solutions; the relation also with a code of the sorts, its (⇐) half typing the output star
(`SiteChain.outputStar_starTyped`). -/

section StarRelationAt

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}
  {κ : Nat → Option (CaseSort S.Base)} {a b c : Nat}
  {A B C : CaseSort S.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **The input and the output of a composite's output star, for per-star arrows, over a sort
signature** (support; ledger S0.exec): its `+` ray carries `f`'s input payload under the principal
solution at `f`'s star, and its `−` ray `g`'s output payload under it at `g`'s star.
`composite_outputStar_payloads_perStar` is its instance at the generated types. -/
theorem composite_outputStar_payloads_perStar_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) {v₀ v₁ v₂ : Fin δ.graph.vertexCount}
    {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₁ : δ.map.vertex v₁ = 2)
    (hv₂ : δ.map.vertex v₂ = 2 * j + 1) (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {p₀ q₁ : Nat}
    {π₀ s₀ : Term signature}
    (hp₀ : f.rayRef k p₀ = some (LocalisedStellar.siteRay true (rootSite 0) π₀))
    (hq₁ : g.rayRef j q₁ = some (LocalisedStellar.siteRay false (rootSite 1) s₀)) :
    (∀ i π', (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay true (rootSite 0) π' →
        π' = Term.subst (δ.solutionAt u v₀) π₀) ∧
      ∀ i s', (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay false (rootSite 1) s' →
        s' = Term.subst (δ.solutionAt u v₂) s₀ := by
  refine ⟨fun i π' hi => ?_, fun i s' hi => ?_⟩ <;> rw [LinkDiagram.outputStar_apply] at hi <;>
    rcases composite_outputRay_cases_perStar_at O hd hρ hf hfne hB hg hgne hδ u hcut₀ hcut₁ hv₀ hv₁
      hv₂
      hcases (δ.freePortAt_mem u Lcut i) with ⟨π, -, hr, he⟩ | ⟨s, -, hr, he⟩ | hp
  · rw [he] at hi
    have hππ : π = π₀ := by
      obtain rfl := hf.shape.uniq hr hp₀
      exact (LocalisedStellar.siteRay_inj (Option.some.inj (hr.symm.trans hp₀))).2.2
    rw [← (LocalisedStellar.siteRay_inj hi).2.2, hππ]
  · rw [he] at hi
    exact absurd (LocalisedStellar.siteRay_inj hi).1 (by decide)
  · rw [hi] at hp
    exact absurd hp LocalisedStellar.siteRay_not_plain
  · rw [he] at hi
    exact absurd (LocalisedStellar.siteRay_inj hi).1 (by decide)
  · rw [he] at hi
    have hss : s = s₀ := by
      obtain rfl := hg.shape.uniq hr hq₁
      exact (LocalisedStellar.siteRay_inj (Option.some.inj (hr.symm.trans hq₁))).2.2
    rw [← (LocalisedStellar.siteRay_inj hi).2.2, hss]
  · rw [hi] at hp
    exact absurd hp LocalisedStellar.siteRay_not_plain

/-- **The payload of a ray of a star is fixed by its signed site** (support; ledger S0.sequent), for
a star of a constellation of the single-leaf arrow shape, read at a position of the star: one star
holds one ray of each signed site (`ArrowShape.payload_eq`). The per-star form of
`arrow_star_payload_eq`. -/
theorem ArrowShape.star_payload_eq {i o : StableSite} (hf : ArrowShape i o f) {k p : Nat}
    {s : RawStar signature} (hs : f k = some s) {bb : Bool} {ℓ : StableSite}
    {t : Term signature} (hp : f.rayRef k p = some (LocalisedStellar.siteRay bb ℓ t))
    (j : Fin s.1) {t' : Term signature} (hj : s.2 j = LocalisedStellar.siteRay bb ℓ t') :
    t' = t := by
  have h : f.rayRef k j.val = some (LocalisedStellar.siteRay bb ℓ t') := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hj]
  exact hf.payload_eq h hp

/-- **The payload of a ray of a star is fixed by its signed site, over a sort signature** (support;
ledger S0.sequent), for a star of an R_c-shaped arrow. Derived from `ArrowShape.star_payload_eq`, at
the shape of the per-star arrow (`perStarArrow_of_rcShaped`). `arrow_star_payload_eq` is its
instance at the generated types. -/
theorem arrow_star_payload_eq_at (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k p : Nat} {s : RawStar signature} (hs : f k = some s) {bb : Bool} {ℓ : StableSite}
    {t : Term signature} (hp : f.rayRef k p = some (LocalisedStellar.siteRay bb ℓ t))
    (i : Fin s.1) {t' : Term signature} (hi : s.2 i = LocalisedStellar.siteRay bb ℓ t') :
    t' = t :=
  (perStarArrow_of_rcShaped hA hf).shape.star_payload_eq hs hp i hi

/-- **The relation of a composite's output star is the composite of its two stars' relations, for
per-star arrows, over a sort signature** (support; ledger S0.sequent; H's T3 (c), "every ground
input … outputs g(f(v))"; DT report l. 332, `R_{g∘f} = R_g∘R_f`, star by star): a closed sorted
instance `(x, z)` of the output star of the class through the star `k` of `f` and the star `j` of
`g` is a pair with some `y` such that `(x, y)` is an instance of the star of `f` and `(y, z)` one of
the star of `g`. (⇒) by the sorted grounding of the instance composed with the principal solution,
at each of the two stars; (⇐) by principality: the two instances, with the wire taking `y`, solve
the diagram, so factor through the principal solution, whose image the sorted grounding takes to
`(x, z)`. `composite_starJointRel_iff_perStar` is its instance at the generated types. -/
theorem composite_starJointRel_iff_perStar_at (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true) (hC : κ c = some C)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) {v₀ v₁ v₂ : Fin δ.graph.vertexCount}
    {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₁ : δ.map.vertex v₁ = 2)
    (hv₂ : δ.map.vertex v₂ = 2 * j + 1) (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂)
    {sf sg : RawStar signature} (hsf : f k = some sf)
    (hsg : g j = some sg) (w : Nat → Term signature) :
    StarJointRel S (arrowLocation κ a c) (rootSite 0) [rootSite 1]
        (δ.outputStar u Lcut) w ↔
      ∃ y, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
          (pairValues (w 0) y) ∧
        StarJointRel S (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
          (pairValues y (w 1)) := by
  have hk : (f k).isSome = true := by rw [hsf]; rfl
  have hj : (g j).isSome = true := by rw [hsg]; rfl
  obtain ⟨p₀, π₀, hp₀⟩ := hf.shape.input _ hk
  obtain ⟨q₀, t₀, hq₀⟩ := hf.shape.output _ hk
  obtain ⟨p₁, u₀, hp₁⟩ := hg.shape.input _ hj
  obtain ⟨q₁, s₀, hq₁⟩ := hg.shape.output _ hj
  obtain ⟨i₀, hi₀, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsf p₀).symm.trans hp₀)
  obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsf q₀).symm.trans hq₀)
  obtain ⟨i₂, hi₂, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsg p₁).symm.trans hp₁)
  obtain ⟨i₃, hi₃, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsg q₁).symm.trans hq₁)
  obtain ⟨hOin, hOout⟩ := composite_outputStar_payloads_perStar_at O hd hρ hf hfne hB hg hgne hδ u
    hcut₀
    hcut₁ hv₀ hv₁ hv₂ hcases hp₀ hq₁
  have hsol := (composite_solves_iff_perStar hρ hf hfne hg hgne hδ.2 hv₀ hv₁ hv₂ hcases).mp
    (δ.solves_solutionAt u)
  have hlink : Term.subst (δ.solutionAt u v₀) t₀ = Term.subst (δ.solutionAt u v₂) u₀ :=
    (hsol.1 q₀ t₀ hq₀).trans (hsol.2 p₁ u₀ hp₁)
  have hshape := composite_starShape_perStar_at O hd hρ hf hfne hB hg hgne hδ u hcut₀ hcut₁
  obtain ⟨jin, πin, hjin⟩ := hshape.input
  obtain ⟨jout, sout, hjout⟩ := hshape.output (rootSite 1) (List.mem_singleton.mpr rfl)
  have hπin := hOin jin πin hjin
  have hsout := hOout jout sout hjout
  have h10 : v₁ ≠ v₀ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₁] at this
    omega
  have h20 : v₂ ≠ v₀ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₂] at this
    omega
  have h21 : v₂ ≠ v₁ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₁, hv₂] at this
    omega
  constructor
  · rintro ⟨Γ, hΓ, σ, hσ, hin, hout⟩
    obtain ⟨Γf, hΓf⟩ := hf.star_typed hk
    obtain ⟨Γg, hΓg⟩ := hg.star_typed hj
    have hΓfs : ∀ i, RayTyped S (arrowLocation κ a b) Γf (sf.2 i) := fun i =>
      hΓf i.val _ (by rw [rayRef_eq_rayAt hsf, starRayAt_val])
    have hΓgs : ∀ i, RayTyped S (arrowLocation κ b c) Γg (sg.2 i) := fun i =>
      hΓg i.val _ (by rw [rayRef_eq_rayAt hsg, starRayAt_val])
    have hπ₀ : InT S Γf A π₀ :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hΓf _ _ hp₀)
    have ht₀ : InT S Γf B t₀ :=
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hΓf _ _ hq₀)
    have hu₀ : InT S Γg B u₀ :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans hB) (hΓg _ _ hp₁)
    have hs₀ : InT S Γg C s₀ :=
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hC) (hΓg _ _ hq₁)
    let ζ₀ : Nat → Term signature := fun y => Term.subst σ (δ.solutionAt u v₀ y)
    let ζ₂ : Nat → Term signature := fun y => Term.subst σ (δ.solutionAt u v₂ y)
    have hζ₀ : ∀ t : Term signature,
        Term.subst ζ₀ t = Term.subst σ (Term.subst (δ.solutionAt u v₀) t) :=
      fun t => (SourceDualDescent.subst_subst σ _ t).symm
    have hζ₂ : ∀ t : Term signature,
        Term.subst ζ₂ t = Term.subst σ (Term.subst (δ.solutionAt u v₂) t) :=
      fun t => (SourceDualDescent.subst_subst σ _ t).symm
    have hw0 : Term.subst ζ₀ π₀ = w 0 := by
      rw [hζ₀, ← hπin]
      exact hin jin πin hjin
    have hw1 : Term.subst ζ₂ s₀ = w 1 := by
      rw [hζ₂, ← hsout]
      exact hout 0 (by decide) jout sout hjout
    have hvA : IsValue S A (w 0) := by
      rw [← hw0, hζ₀, ← hπin]
      exact isValue_subst_of_closedSorted hσ
        (inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hjin ▸ hΓ jin))
    have hvC : IsValue S C (w 1) := by
      rw [← hw1, hζ₂, ← hsout]
      exact isValue_subst_of_closedSorted hσ
        (inT_of_rayTyped (arrowLocation_sortAt_output.trans hC) (hjout ▸ hΓ jout))
    let ζf := O.sortedGrounding Γf ζ₀
    let ζg := O.sortedGrounding Γg ζ₂
    refine ⟨Term.subst ζf t₀,
      ⟨Γf, hΓfs, ζf, O.closedSorted_sortedGrounding
        (fun _ s _ => ⟨d s, hd s⟩) ζ₀, fun i π hi => ?_, fun n hn i t hi => ?_⟩,
      ⟨Γg, hΓgs, ζg, O.closedSorted_sortedGrounding
        (fun _ s _ => ⟨d s, hd s⟩) ζ₂, fun i u' hi => ?_, fun n hn i s hi => ?_⟩⟩
    · rw [hf.shape.star_payload_eq hsf hp₀ i hi]
      show Term.subst ζf π₀ = w 0
      rw [O.subst_sortedGrounding_of_isValue hπ₀ (by rw [hw0]; exact hvA), hw0]
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      rw [hf.shape.star_payload_eq hsf hq₀ i hi]
      rfl
    · rw [hg.shape.star_payload_eq hsg hp₁ i hi]
      show Term.subst ζg u₀ = Term.subst ζf t₀
      rw [O.subst_sortedGrounding_of_inT hu₀,
        O.subst_sortedGrounding_of_inT ht₀, hζ₀, hζ₂, hlink]
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      rw [hg.shape.star_payload_eq hsg hq₁ i hi]
      show Term.subst ζg s₀ = w 1
      rw [O.subst_sortedGrounding_of_isValue hs₀ (by rw [hw1]; exact hvC), hw1]
  · rintro ⟨y, ⟨Γf', hΓf', θf, hθf, hinf, houtf⟩, ⟨Γg', hΓg', θg, hθg, hing, houtg⟩⟩
    have hθπ : Term.subst θf π₀ = w 0 := hinf i₀ π₀ hi₀
    have hθt : Term.subst θf t₀ = y := houtf 0 (by decide) i₁ t₀ hi₁
    have hθu : Term.subst θg u₀ = y := hing i₂ u₀ hi₂
    have hθs : Term.subst θg s₀ = w 1 := houtg 0 (by decide) i₃ s₀ hi₃
    have hvA : IsValue S A (w 0) := by
      rw [← hθπ]
      exact isValue_subst_of_closedSorted hθf
        (inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hi₀ ▸ hΓf' i₀))
    have hvC : IsValue S C (w 1) := by
      rw [← hθs]
      exact isValue_subst_of_closedSorted hθg
        (inT_of_rayTyped (arrowLocation_sortAt_output.trans hC) (hi₃ ▸ hΓg' i₃))
    let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w' =>
      if w' = v₀ then θf else if w' = v₁ then fun _ => y else θg
    have hξ0 : ξ v₀ = θf := ite_eq_left rfl
    have hξ1 : ξ v₁ = fun _ => y := by
      show (if v₁ = v₀ then θf else if v₁ = v₁ then fun _ => y else θg) = _
      rw [ite_eq_right h10, ite_eq_left rfl]
    have hξ2 : ξ v₂ = θg := by
      show (if v₂ = v₀ then θf else if v₂ = v₁ then fun _ => y else θg) = _
      rw [ite_eq_right h20, ite_eq_right h21]
    have hξ : δ.Solves ξ := by
      refine (composite_solves_iff_perStar hρ hf hfne hg hgne hδ.2 hv₀ hv₁ hv₂ hcases).mpr
        ⟨fun q t hq => ?_, fun q u' hq => ?_⟩
      · obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsf q).symm.trans hq)
        rw [hf.shape.star_payload_eq hsf hq₀ i hi, hξ0, hξ1, hθt]
        rfl
      · obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsg q).symm.trans hq)
        rw [hg.shape.star_payload_eq hsg hp₁ i hi, hξ1, hξ2, hθu]
        rfl
    obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hξ
    obtain ⟨ΓO, hΓO⟩ := SiteChain.outputStar_starTyped (compositeChainPerStar hρ hf hfne hg hgne)
      (compositeSortedPerStarAt ⟨d B, hd B⟩ hρ hA hf hfne hB hg hgne hC hcut₀ hcut₁) O K
      (fun τ => ⟨d τ, hd τ⟩) hδ u
    have hval : ∀ (w' : Fin δ.graph.vertexCount) (t : Term signature),
        Term.subst μ (Term.subst (δ.solutionAt u w') t) = Term.subst (ξ w') t := fun w' t => by
      rw [SourceDualDescent.subst_subst]
      exact Term.subst_congr_hasVar _ _ fun z _ => (hμ w' z).symm
    refine ⟨ΓO, hΓO, O.sortedGrounding ΓO μ,
      O.closedSorted_sortedGrounding (fun _ s _ => ⟨d s, hd s⟩) μ,
      fun i π' hi => ?_, fun n hn i s' hi => ?_⟩
    · have hT : InT S ΓO A π' :=
        inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hi ▸ hΓO i)
      have hv : Term.subst μ π' = w 0 := by rw [hOin i π' hi, hval, hξ0, hθπ]
      rw [O.subst_sortedGrounding_of_isValue hT (by rw [hv]; exact hvA), hv]
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      have hT : InT S ΓO C s' :=
        inT_of_rayTyped (arrowLocation_sortAt_output.trans hC) (hi ▸ hΓO i)
      have hv : Term.subst μ s' = w 1 := by rw [hOout i s' hi, hval, hξ2, hθs]
      rw [O.subst_sortedGrounding_of_isValue hT (by rw [hv]; exact hvC), hv]

/-- **A composite's output star is determinate, for per-star arrows, over a sort signature**
(support; ledger S0.sequent; H's T3 (b), VH report l. 102, "The composite is again determinate"):
every variable of its output payload occurs in its input payload. A variable of `g`'s output payload
under the principal solution comes from a variable of `g`'s output, which occurs in `g`'s input (`g`
determinate); the principal solution equates `g`'s input with `f`'s output, whose variables occur in
`f`'s input (`f` determinate). `composite_output_vars_perStar` is its instance at the generated
types. -/
theorem composite_output_vars_perStar_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) (hfd : Determinate (arrowLocation κ a b) (arrowPlacement a b) f)
    (hgd : Determinate (arrowLocation κ b c) (arrowPlacement b c) g)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) {i : Fin (δ.outputStar u Lcut).1}
    {s' : Term signature}
    (hi : (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay false (rootSite 1) s') {x : Nat}
    (hx : s'.HasVar x) :
    ∃ i' π', (δ.outputStar u Lcut).2 i' = LocalisedStellar.siteRay true (rootSite 0) π' ∧
      π'.HasVar x := by
  obtain ⟨v₀, v₁, v₂, k, j, hv₀, hk, hv₁, hv₂, hj, hcases⟩ :=
    composite_line_perStar hρ hf hfne hg hgne hδ.2
  obtain ⟨sf, hsf⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨sg, hsg⟩ := Option.isSome_iff_exists.mp hj
  obtain ⟨p₀, π₀, hp₀⟩ := hf.shape.input _ hk
  obtain ⟨q₀, t₀, hq₀⟩ := hf.shape.output _ hk
  obtain ⟨p₁, u₀, hp₁⟩ := hg.shape.input _ hj
  obtain ⟨q₁, s₀, hq₁⟩ := hg.shape.output _ hj
  obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsf q₀).symm.trans hq₀)
  obtain ⟨i₃, hi₃, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsg q₁).symm.trans hq₁)
  obtain ⟨hOin, hOout⟩ := composite_outputStar_payloads_perStar_at O hd hρ hf hfne hB hg hgne hδ u
    hcut₀
    hcut₁ hv₀ hv₁ hv₂ hcases hp₀ hq₁
  have hsol := (composite_solves_iff_perStar hρ hf hfne hg hgne hδ.2 hv₀ hv₁ hv₂ hcases).mp
    (δ.solves_solutionAt u)
  have hlink : Term.subst (δ.solutionAt u v₀) t₀ = Term.subst (δ.solutionAt u v₂) u₀ :=
    (hsol.1 q₀ t₀ hq₀).trans (hsol.2 p₁ u₀ hp₁)
  obtain ⟨Γf, hΓf⟩ := hf.star_typed hk
  obtain ⟨Γg, hΓg⟩ := hg.star_typed hj
  have hΓfs : ∀ i, RayTyped S (arrowLocation κ a b) Γf (sf.2 i) := fun i =>
    hΓf i.val _ (by rw [rayRef_eq_rayAt hsf, starRayAt_val])
  have hΓgs : ∀ i, RayTyped S (arrowLocation κ b c) Γg (sg.2 i) := fun i =>
    hΓg i.val _ (by rw [rayRef_eq_rayAt hsg, starRayAt_val])
  have ht₀ : InT S Γf B t₀ :=
    inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hΓf _ _ hq₀)
  have hs₀ : InT S Γg C s₀ :=
    inT_of_rayTyped (arrowLocation_sortAt_output.trans hC) (hΓg _ _ hq₁)
  rw [hOout i s' hi] at hx
  obtain ⟨y, hy, hxy⟩ := exists_hasVar_of_hasVar_subst hx
  obtain ⟨τ, hτ, -⟩ := InTWith.exists_of_hasVar hs₀ hy
  obtain ⟨p, ℓ, t, hℓ, hpt, hty⟩ :=
    hgd j sg hsg Γg hΓgs y τ i₃ hτ (by rw [hi₃]; exact hasVar_siteRay hy)
  obtain rfl := inputSite_arrow_iff.mp hℓ
  rw [hg.shape.star_payload_eq hsg hp₁ p hpt] at hty
  have hx' : (Term.subst (δ.solutionAt u v₀) t₀).HasVar x := by
    rw [hlink]
    exact FreeTermLifts.hasVar_subst.mpr ⟨y, hty, hxy⟩
  obtain ⟨y', hy', hxy'⟩ := exists_hasVar_of_hasVar_subst hx'
  obtain ⟨τ', hτ', -⟩ := InTWith.exists_of_hasVar ht₀ hy'
  obtain ⟨p', ℓ', t', hℓ', hpt', hty'⟩ :=
    hfd k sf hsf Γf hΓfs y' τ' i₁ hτ' (by rw [hi₁]; exact hasVar_siteRay hy')
  obtain rfl := inputSite_arrow_iff.mp hℓ'
  rw [hf.shape.star_payload_eq hsf hp₀ p' hpt'] at hty'
  obtain ⟨jin, πin, hjin⟩ :=
    (composite_starShape_perStar_at O hd hρ hf hfne hB hg hgne hδ u hcut₀ hcut₁).input
  refine ⟨jin, πin, hjin, ?_⟩
  rw [hOin jin πin hjin]
  exact FreeTermLifts.hasVar_subst.mpr ⟨y', hty', hxy'⟩

/-! ### The R_c-shaped forms, over a sort signature

Each derived from its per-star form above. -/

/-- **The input and the output of a composite's output star, over a sort signature** (support;
ledger S0.exec). Derived from `composite_outputStar_payloads_perStar_at`.
`composite_outputStar_payloads` is its instance at the generated types. -/
theorem composite_outputStar_payloads_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g)
    (hgne : ∃ j, (g j).isSome = true) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hδ : δ.CorrectSaturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {Lcut : StableSite → Prop} (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1))
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {p₀ q₁ : Nat} {π₀ s₀ : Term signature}
    (hp₀ : f.rayRef k p₀ = some (LocalisedStellar.siteRay true (rootSite 0) π₀))
    (hq₁ : g.rayRef j q₁ = some (LocalisedStellar.siteRay false (rootSite 1) s₀)) :
    (∀ i π', (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay true (rootSite 0) π' →
        π' = Term.subst (δ.solutionAt u v₀) π₀) ∧
      ∀ i s', (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay false (rootSite 1) s' →
        s' = Term.subst (δ.solutionAt u v₂) s₀ :=
  composite_outputStar_payloads_perStar_at O hd hρ (perStarArrow_of_rcShaped hA hf) hfne hB
    (perStarArrow_of_rcShaped hB hg) hgne hδ u hcut₀ hcut₁ hv₀ hv₁ hv₂ hcases hp₀ hq₁

/-- **The relation of a composite's output star is the composite of its two stars' relations, over a
sort signature** (support; ledger S0.sequent; H's T3 (c); DT report l. 332, `R_{g∘f} = R_g∘R_f`,
star by star). Derived from `composite_starJointRel_iff_perStar_at`. `composite_starJointRel_iff` is
its instance at the generated types. -/
theorem composite_starJointRel_iff_at (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true) (hC : κ c = some C)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) {v₀ v₁ v₂ : Fin δ.graph.vertexCount}
    {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₁ : δ.map.vertex v₁ = 2)
    (hv₂ : δ.map.vertex v₂ = 2 * j + 1) (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂)
    {sf sg : RawStar signature} (hsf : f k = some sf)
    (hsg : g j = some sg) (w : Nat → Term signature) :
    StarJointRel S (arrowLocation κ a c) (rootSite 0) [rootSite 1]
        (δ.outputStar u Lcut) w ↔
      ∃ y, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
          (pairValues (w 0) y) ∧
        StarJointRel S (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
          (pairValues y (w 1)) :=
  composite_starJointRel_iff_perStar_at O K hd hρ hA (perStarArrow_of_rcShaped hA hf) hfne hB
    (perStarArrow_of_rcShaped hB hg) hgne hC hδ u hcut₀ hcut₁ hv₀ hv₁ hv₂ hcases hsf hsg w

/-- **A composite's output star is determinate, over a sort signature** (support; ledger S0.sequent;
H's T3 (b), VH report l. 102, "The composite is again determinate"). Derived from
`composite_output_vars_perStar_at`. `composite_output_vars` is its instance at the generated types.
-/
theorem composite_output_vars_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g)
    (hgne : ∃ j, (g j).isSome = true) (hC : κ c = some C)
    (hfd : Determinate (arrowLocation κ a b) (arrowPlacement a b) f)
    (hgd : Determinate (arrowLocation κ b c) (arrowPlacement b c) g)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) {i : Fin (δ.outputStar u Lcut).1}
    {s' : Term signature}
    (hi : (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay false (rootSite 1) s') {x : Nat}
    (hx : s'.HasVar x) :
    ∃ i' π', (δ.outputStar u Lcut).2 i' = LocalisedStellar.siteRay true (rootSite 0) π' ∧
      π'.HasVar x :=
  composite_output_vars_perStar_at O hd hρ (perStarArrow_of_rcShaped hA hf) hfne hB
    (perStarArrow_of_rcShaped hB hg) hgne hC hfd hgd hδ u hcut₀ hcut₁ hi hx

end StarRelationAt

/-! ### The relation and the variables, at the generated types

The base's statements, unchanged: each is the instance of its general form above at the generated
types, with their sort oracle `SortOracle.gen`, the code of their sorts `SortCode.gen` where the
general form takes one, and their values `genValue`. -/

section StarRelation

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
  {A B C : CaseSort genSignature.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **The input and the output of a composite's output star, for per-star arrows** (support; ledger
S0.exec): `composite_outputStar_payloads_perStar_at` at the generated types, with their sort oracle
`SortOracle.gen` and their values `genValue`. -/
theorem composite_outputStar_payloads_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1))
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {p₀ q₁ : Nat} {π₀ s₀ : Term signature}
    (hp₀ : f.rayRef k p₀ = some (LocalisedStellar.siteRay true (rootSite 0) π₀))
    (hq₁ : g.rayRef j q₁ = some (LocalisedStellar.siteRay false (rootSite 1) s₀)) :
    (∀ i π', (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay true (rootSite 0) π' →
        π' = Term.subst (δ.solutionAt u v₀) π₀) ∧
      ∀ i s', (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay false (rootSite 1) s' →
        s' = Term.subst (δ.solutionAt u v₂) s₀ :=
  composite_outputStar_payloads_perStar_at SortOracle.gen isValue_genValue hρ hf hfne hB hg hgne hδ
    u hcut₀ hcut₁ hv₀ hv₁ hv₂ hcases hp₀ hq₁

/-- **The payload of a ray of a star is fixed by its signed site** (support; ledger S0.sequent):
`arrow_star_payload_eq_at` at the generated types. -/
theorem arrow_star_payload_eq (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k p : Nat} {s : RawStar signature} (hs : f k = some s) {bb : Bool} {ℓ : StableSite}
    {t : Term signature} (hp : f.rayRef k p = some (LocalisedStellar.siteRay bb ℓ t))
    (i : Fin s.1) {t' : Term signature} (hi : s.2 i = LocalisedStellar.siteRay bb ℓ t') :
    t' = t :=
  arrow_star_payload_eq_at hA hf hs hp i hi

/-- **The relation of a composite's output star is the composite of its two stars' relations, for
per-star arrows** (support; ledger S0.sequent; H's T3 (c), "every ground input … outputs g(f(v))";
DT report l. 332, `R_{g∘f} = R_g∘R_f`, star by star): `composite_starJointRel_iff_perStar_at` at the
generated types, with their sort oracle `SortOracle.gen`, the code of their sorts `SortCode.gen` and
their values `genValue`. -/
theorem composite_starJointRel_iff_perStar (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hδ : δ.CorrectSaturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {Lcut : StableSite → Prop} (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1))
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {sf sg : RawStar signature} (hsf : f k = some sf)
    (hsg : g j = some sg) (w : Nat → Term signature) :
    StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
        (δ.outputStar u Lcut) w ↔
      ∃ y, StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
          (pairValues (w 0) y) ∧
        StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
          (pairValues y (w 1)) :=
  composite_starJointRel_iff_perStar_at SortOracle.gen SortCode.gen isValue_genValue hρ hA hf hfne
    hB hg hgne hC hδ u hcut₀ hcut₁ hv₀ hv₁ hv₂ hcases hsf hsg w

/-- **A composite's output star is determinate, for per-star arrows** (support; ledger S0.sequent;
H's T3 (b), VH report l. 102, "The composite is again determinate"):
`composite_output_vars_perStar_at` at the generated types, with their sort oracle `SortOracle.gen`
and their values `genValue`. -/
theorem composite_output_vars_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) (hfd : Determinate (arrowLocation κ a b) (arrowPlacement a b) f)
    (hgd : Determinate (arrowLocation κ b c) (arrowPlacement b c) g)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1))
    {i : Fin (δ.outputStar u Lcut).1} {s' : Term signature}
    (hi : (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay false (rootSite 1) s') {x : Nat}
    (hx : s'.HasVar x) :
    ∃ i' π', (δ.outputStar u Lcut).2 i' = LocalisedStellar.siteRay true (rootSite 0) π' ∧
      π'.HasVar x :=
  composite_output_vars_perStar_at SortOracle.gen isValue_genValue hρ hf hfne hB hg hgne hC hfd hgd
    hδ u hcut₀ hcut₁ hi hx

/-- **The input and the output of a composite's output star** (support; ledger S0.exec):
`composite_outputStar_payloads_at` at the generated types, with their sort oracle `SortOracle.gen`
and their values `genValue`. -/
theorem composite_outputStar_payloads (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1))
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {p₀ q₁ : Nat} {π₀ s₀ : Term signature}
    (hp₀ : f.rayRef k p₀ = some (LocalisedStellar.siteRay true (rootSite 0) π₀))
    (hq₁ : g.rayRef j q₁ = some (LocalisedStellar.siteRay false (rootSite 1) s₀)) :
    (∀ i π', (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay true (rootSite 0) π' →
        π' = Term.subst (δ.solutionAt u v₀) π₀) ∧
      ∀ i s', (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay false (rootSite 1) s' →
        s' = Term.subst (δ.solutionAt u v₂) s₀ :=
  composite_outputStar_payloads_at SortOracle.gen isValue_genValue hρ hA hf hfne hB hg hgne hδ u
    hcut₀ hcut₁ hv₀ hv₁ hv₂ hcases hp₀ hq₁

/-- **The relation of a composite's output star is the composite of its two stars' relations**
(support; ledger S0.sequent; H's T3 (c); DT report l. 332, `R_{g∘f} = R_g∘R_f`, star by star):
`composite_starJointRel_iff_at` at the generated types, with their sort oracle `SortOracle.gen`, the
code of their sorts `SortCode.gen` and their values `genValue`. -/
theorem composite_starJointRel_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hδ : δ.CorrectSaturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {Lcut : StableSite → Prop} (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1))
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 2 * j + 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {sf sg : RawStar signature} (hsf : f k = some sf)
    (hsg : g j = some sg) (w : Nat → Term signature) :
    StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
        (δ.outputStar u Lcut) w ↔
      ∃ y, StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
          (pairValues (w 0) y) ∧
        StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
          (pairValues y (w 1)) :=
  composite_starJointRel_iff_at SortOracle.gen SortCode.gen isValue_genValue hρ hA hf hfne hB hg
    hgne hC hδ u hcut₀ hcut₁ hv₀ hv₁ hv₂ hcases hsf hsg w

/-- **A composite's output star is determinate** (support; ledger S0.sequent; H's T3 (b), VH report
l. 102, "The composite is again determinate"): `composite_output_vars_at` at the generated types,
with their sort oracle `SortOracle.gen` and their values `genValue`. -/
theorem composite_output_vars (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) (hfd : Determinate (arrowLocation κ a b) (arrowPlacement a b) f)
    (hgd : Determinate (arrowLocation κ b c) (arrowPlacement b c) g)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1))
    {i : Fin (δ.outputStar u Lcut).1} {s' : Term signature}
    (hi : (δ.outputStar u Lcut).2 i = LocalisedStellar.siteRay false (rootSite 1) s') {x : Nat}
    (hx : s'.HasVar x) :
    ∃ i' π', (δ.outputStar u Lcut).2 i' = LocalisedStellar.siteRay true (rootSite 0) π' ∧
      π'.HasVar x :=
  composite_output_vars_at SortOracle.gen isValue_genValue hρ hA hf hfne hB hg hgne hC hfd hgd hδ u
    hcut₀ hcut₁ hi hx

end StarRelation

/-! ## Every execution of a composite, over a sort signature

Over any sort signature `S`. The chain's cover, the existence of an execution (under `HMGU`, the
one place it is assumed), the occurrence that two meeting stars key and the solvable pair of a
diagram read no sort, so they take none of the signature's data. The properties of every execution
take the data that the output stars' lemmas above read. Existence stays apart from them: no
property of an execution assumes `HMGU`. -/

section ExecutionsAt

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}
  {κ : Nat → Option (CaseSort S.Base)} {a b c : Nat}
  {A B C : CaseSort S.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **The cut sites of a composite** (support; ledger S0.exec): the roots `2` and `3`. -/
theorem not_cutSites_composite {ℓ : StableSite} (h₂ : ℓ ≠ rootSite 2) (h₃ : ℓ ≠ rootSite 3) :
    ¬ cutSites (.negAtom b) (2, []) (3, []) ℓ :=
  fun hc => hc.elim h₂ h₃

/-- **The choice of a composite's index** (support; ledger S0.exec): the index `j + N·k` names the
star `k` of `f`, the wire and the star `j` of `g`, for `N` a bound of `g`'s support. -/
def compositeChoice (N m i : Nat) : Nat :=
  if i = 0 then 4 * (m / N) else if i = 1 then 2 else 2 * (m % N) + 1

/-- **Every correct saturated diagram of a composite follows the choice of its two stars, for
per-star arrows, over a sort signature** (support; ledger S0.exec): its index is `j + N·k` for its
star `k` of `f` and `j` of `g`, below `M·N` for bounds `M` and `N` of the two supports, and its
choice is solvable. `composite_cover_perStar` is its instance at the generated types. -/
theorem composite_cover_perStar_at (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PerStarArrow κ a b f)
    (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {M N : Nat} (hM : f.SupportBelow M) (hN : g.SupportBelow N)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated) :
    ∃ m, (m < M * N ∧ (f (m / N)).isSome = true ∧ (g (m % N)).isSome = true ∧
        ∃ θ, (compositeChainPerStar hρ hf hfne hg hgne).ChainSolves θ (compositeChoice N m)) ∧
      ∀ v, δ.map.vertex v =
        compositeChoice N m ((compositeChainPerStar hρ hf hfne hg hgne).slot (δ.map.vertex v)) := by
  let C := compositeChainPerStar hρ hf hfne hg hgne
  obtain ⟨v₀, v₁, v₂, k, j, hv₀, hk, hv₁, hv₂, hj, hcases⟩ :=
    composite_line_perStar hρ hf hfne hg hgne hδ.2
  have hkM := hM k hk
  have hjN := hN j hj
  have hN0 : 0 < N := by omega
  have hmk : (j + N * k) / N = k := by
    rw [Nat.add_mul_div_left _ _ hN0, Nat.div_eq_of_lt hjN, Nat.zero_add]
  have hmj : (j + N * k) % N = j := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjN]
  have hs₀ : C.slot (δ.map.vertex v₀) = 0 := by
    show oneCutSlot _ = 0
    rw [hv₀, oneCutSlot_arrow]
  have hs₁ : C.slot (δ.map.vertex v₁) = 1 := by
    show oneCutSlot _ = 1
    rw [hv₁]
    rfl
  have hs₂ : C.slot (δ.map.vertex v₂) = 2 := by
    show oneCutSlot _ = 2
    rw [hv₂, oneCutSlot_second]
  have hch0 : compositeChoice N (j + N * k) 0 = δ.map.vertex v₀ := by
    rw [hv₀]
    simp [compositeChoice, hmk]
  have hch1 : compositeChoice N (j + N * k) 1 = δ.map.vertex v₁ := by
    rw [hv₁]
    simp [compositeChoice]
  have hch2 : compositeChoice N (j + N * k) 2 = δ.map.vertex v₂ := by
    rw [hv₂]
    simp [compositeChoice, hmj]
  refine ⟨j + N * k, ⟨?_, by rw [hmk]; exact hk, by rw [hmj]; exact hj, ?_⟩, fun v => ?_⟩
  · have h := Nat.mul_le_mul_left N (show k + 1 ≤ M by omega)
    rw [Nat.mul_add_one, Nat.mul_comm N M] at h
    omega
  · obtain ⟨θ, hθ⟩ := C.exists_chainSolves hδ.2 hδ.1
    refine ⟨θ, fun i hi p t q u hR hL => ?_⟩
    have hi' : i + 1 < 3 := hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [hch0] at hR
      rw [hch1] at hL
      have h := hθ v₀ v₁ (by rw [hs₀, hs₁]) p t q u hR hL
      rw [hs₀, hs₁] at h
      exact h
    · rw [hch1] at hR
      rw [hch2] at hL
      have h := hθ v₁ v₂ (by rw [hs₁, hs₂]) p t q u hR hL
      rw [hs₁, hs₂] at h
      exact h
  · rcases hcases v with rfl | rfl | rfl
    · show _ = compositeChoice N _ (oneCutSlot _)
      rw [show oneCutSlot (δ.map.vertex v) = 0 from hs₀, hch0]
    · show _ = compositeChoice N _ (oneCutSlot _)
      rw [show oneCutSlot (δ.map.vertex v) = 1 from hs₁, hch1]
    · show _ = compositeChoice N _ (oneCutSlot _)
      rw [show oneCutSlot (δ.map.vertex v) = 2 from hs₂, hch2]

/-- **A composite of per-star arrows has an execution, over a sort signature** (support; ledger
S0.exec; HD4e, issuecomment-7327782545, "Under HMGU existence by SiteChain keyed by solvable
pairs"), under `HMGU`: its classes are indexed by the solvable pairs of a star of `f` and a star of
`g`, below the product of the two supports' bounds. `composite_exists_execution_perStar` is its
instance at the generated types. -/
theorem composite_exists_execution_perStar_at (hMGU : HMGU) (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true) :
    ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E := by
  obtain ⟨M, hM⟩ := hf.support
  obtain ⟨N, hN⟩ := hg.support
  let C := compositeChainPerStar hρ hf hfne hg hgne
  refine C.exists_execution_of_choices hMGU _ (show 0 < 3 by decide) (M := M * N)
    (compositeChoice N)
    (fun m => m < M * N ∧ (f (m / N)).isSome = true ∧ (g (m % N)).isSome = true ∧
      ∃ θ, C.ChainSolves θ (compositeChoice N m))
    (fun m ⟨hm, hfm, hgm, hθ⟩ => ⟨hm, fun i hi => ?_, hθ⟩) (fun m m' hm hm' h => ?_)
    (fun δ hδ => composite_cover_perStar_at hρ hf hfne hg hgne hM hN hδ)
  · have hi' : i < 3 := hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact ⟨compositeUnion_isSome_first hfm, oneCutSlot_arrow _⟩
    · exact ⟨compositeUnion_isSome_wire, by simp [compositeChoice]; rfl⟩
    · exact ⟨compositeUnion_isSome_second hgm, oneCutSlot_second _⟩
  · have h0 := h 0 (show 0 < 3 by decide)
    have h2 := h 2 (show 2 < 3 by decide)
    simp only [compositeChoice] at h0 h2
    have e₁ : m / N = m' / N := by simp at h0; omega
    have e₂ : m % N = m' % N := by simp at h2; omega
    rw [← Nat.mod_add_div m N, ← Nat.mod_add_div m' N, e₁, e₂]

/-- **The variables of every execution of a composite, for per-star arrows, over a sort signature**
(support; ledger S0.sequent; VH report l. 102, "The composite is again determinate"): for
determinate `f` and `g`, in each star of every execution, the variables of its output payload occur
in its input payload (`composite_output_vars_perStar_at`, carried along the `Variant`).
`composite_execution_vars_perStar` is its instance at the generated types. -/
theorem composite_execution_vars_perStar_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) (hfd : Determinate (arrowLocation κ a b) (arrowPlacement a b) f)
    (hgd : Determinate (arrowLocation κ b c) (arrowPlacement b c) g)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))))
    (o : E.Occurrence) {i : Fin (E.starAt o).1} {t : Term signature}
    (hi : (E.starAt o).2 i = LocalisedStellar.siteRay false (rootSite 1) t) {x : Nat}
    (hx : t.HasVar x) :
    ∃ i' π, (E.starAt o).2 i' = LocalisedStellar.siteRay true (rootSite 0) π ∧ π.HasVar x := by
  have hcut₀ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 0) :=
    not_cutSites_composite (by decide) (by decide)
  have hcut₁ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 1) :=
    not_cutSites_composite (by decide) (by decide)
  obtain ⟨u, π', ρ, hρ'⟩ := hvar o
  have hO : ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))).2 (π'.forward i) =
      LocalisedStellar.siteRay false (rootSite 1) (Term.rename ρ.forward t) := by
    rw [← hρ', hi]
    rfl
  obtain ⟨i₁, π₁, hi₁, hπ₁⟩ := composite_output_vars_perStar_at O hd hρ hf hfne hB hg hgne hC hfd
    hgd
    (hcs o) u hcut₀ hcut₁ hO (hx.rename ρ.forward)
  have hback : Term.rename ρ.forward ((E.starAt o).2 (π'.backward i₁)) =
      LocalisedStellar.siteRay true (rootSite 0) π₁ := by
    rw [hρ', π'.rightInv, hi₁]
  refine ⟨π'.backward i₁, Term.rename ρ.backward π₁, eq_siteRay_of_rename hback, ?_⟩
  have h := hπ₁.rename ρ.backward
  rwa [ρ.leftInv] at h

/-- **Every execution of a composite, star by star, for per-star arrows, over a sort signature**
(support; ledger S0.exec): for every representative and every principal solution that `IsExecution`
admits, each star of the execution is, up to `Variant`, the output star of a class through a star
`k` of `f` and a star `j` of `g`; it has the single-leaf arrow shape, and its relation is that of
`k` followed by that of `j` (`composite_starJointRel_iff_perStar_at`). Two occurrences whose classes
pass through the same two stars are one. Neither factor need be determinate.
`composite_execution_stars_perStar` is its instance at the generated types. -/
theorem composite_execution_stars_perStar_at (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true) (hC : κ c = some C)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated) (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o')
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, [])))) :
    (∀ o : E.Occurrence, ∃ (k j : Nat) (sf sg : RawStar signature)
      (v₀ v₂ : Fin (rep o).graph.vertexCount), f k = some sf ∧ g j = some sg ∧
      (rep o).map.vertex v₀ = 4 * k ∧ (rep o).map.vertex v₂ = 2 * j + 1 ∧
      StarShape (rootSite 0) [rootSite 1] (E.starAt o) ∧
      (∀ w, StarJointRel S (arrowLocation κ a c) (rootSite 0) [rootSite 1]
          (E.starAt o) w ↔
        ∃ y, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
            (pairValues (w 0) y) ∧
          StarJointRel S (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
            (pairValues y (w 1)))) ∧
    ∀ (o o' : E.Occurrence) (k j : Nat) (v₀ v₂ : Fin (rep o).graph.vertexCount)
      (v₀' v₂' : Fin (rep o').graph.vertexCount), (rep o).map.vertex v₀ = 4 * k →
      (rep o).map.vertex v₂ = 2 * j + 1 → (rep o').map.vertex v₀' = 4 * k →
      (rep o').map.vertex v₂' = 2 * j + 1 → o = o' := by
  have hcut₀ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 0) :=
    not_cutSites_composite (by decide) (by decide)
  have hcut₁ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 1) :=
    not_cutSites_composite (by decide) (by decide)
  refine ⟨fun o => ?_, fun o o' k j v₀ v₂ v₀' v₂' h₀ h₂ h₀' h₂' => ?_⟩
  · obtain ⟨u, hu⟩ := hvar o
    obtain ⟨v₀, v₁, v₂, k, j, hv₀, hk, hv₁, hv₂, hj, hcases⟩ :=
      composite_line_perStar hρ hf hfne hg hgne (hcs o).2
    obtain ⟨sf, hsf⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨sg, hsg⟩ := Option.isSome_iff_exists.mp hj
    refine ⟨k, j, sf, sg, v₀, v₂, hsf, hsg, hv₀, hv₂,
      (composite_starShape_perStar_at O hd hρ hf hfne hB hg hgne (hcs o) u hcut₀ hcut₁).variant
        hu.symm,
      fun w => ?_⟩
    rw [← composite_starJointRel_iff_perStar_at O K hd hρ hA hf hfne hB hg hgne hC (hcs o) u hcut₀
      hcut₁ hv₀
      hv₁ hv₂ hcases hsf hsg w]
    exact ⟨StarJointRel.variant S hu, StarJointRel.variant S hu.symm⟩
  · refine hiso o o' ((compositeChainPerStar hρ hf hfne hg hgne).isoRel_of_sameSlots (hcs o).2
      (hcs o').2 fun w w' hww' => ?_)
    -- the star in each slot of a class is fixed by the class's stars of `f` and `g`
    have hslot : ∀ (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD), δ.Saturated →
        ∀ (x₀ x₂ w : Fin δ.graph.vertexCount), δ.map.vertex x₀ = 4 * k →
          δ.map.vertex x₂ = 2 * j + 1 →
          δ.map.vertex w =
            compositeChoice (j + 1) (j + (j + 1) * k) (oneCutSlot (δ.map.vertex w)) := by
      intro δ hsat x₀ x₂ w hx₀ hx₂
      have hmk : (j + (j + 1) * k) / (j + 1) = k := by
        rw [Nat.add_mul_div_left _ _ (show 0 < j + 1 by omega),
          Nat.div_eq_of_lt (Nat.lt_succ_self j),
          Nat.zero_add]
      have hmj : (j + (j + 1) * k) % (j + 1) = j := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_self j)]
      rcases compositeUnion_slot_of_isSome (δ.map.vertexDefined w) with
        ⟨h0, -⟩ | ⟨h1, hw⟩ | ⟨h2, -⟩
      · have hwx : w = x₀ := (compositeChainPerStar hρ hf hfne hg hgne).vertex_eq_of_slot hsat
          (show oneCutSlot _ = oneCutSlot _ by rw [h0, hx₀, oneCutSlot_arrow])
        rw [h0, hwx, hx₀]
        simp [compositeChoice, hmk]
      · rw [h1, hw]
        simp [compositeChoice]
      · have hwx : w = x₂ := (compositeChainPerStar hρ hf hfne hg hgne).vertex_eq_of_slot hsat
          (show oneCutSlot _ = oneCutSlot _ by rw [h2, hx₂, oneCutSlot_second])
        rw [h2, hwx, hx₂]
        simp [compositeChoice, hmj]
    have e := hslot (rep o) (hcs o).2 v₀ v₂ w h₀ h₂
    have e' := hslot (rep o') (hcs o').2 v₀' v₂' w' h₀' h₂'
    rw [e, e']
    exact congrArg (compositeChoice (j + 1) (j + (j + 1) * k)) hww'

/-- **Two stars with a common value key an occurrence of every execution, for per-star arrows, over
a sort signature** (support; ledger S0.exec): when an instance of the star `k` of `f` and one of the
star `j` of `g` meet at `y`, the path through them and the wire is a correct saturated diagram, so
the class of a representative, which passes through the same two stars.
`composite_exists_occurrence_perStar` is its instance at the generated types. -/
theorem composite_exists_occurrence_perStar_at (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true) {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hcov : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated →
      ∃ o, δ.IsoRel (rep o))
    {k j : Nat} (hk : (f k).isSome = true) (hj : (g j).isSome = true) {y : Term signature}
    {θf θg : Nat → Term signature}
    (hθf : ∀ q t, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      Term.subst θf t = y)
    (hθg : ∀ q u, g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u) →
      Term.subst θg u = y) :
    ∃ (o : E.Occurrence) (v₀ v₂ : Fin (rep o).graph.vertexCount),
      (rep o).map.vertex v₀ = 4 * k ∧ (rep o).map.vertex v₂ = 2 * j + 1 := by
  let C := compositeChainPerStar hρ hf hfne hg hgne
  let ch : Nat → Nat := fun i => if i = 0 then 4 * k else if i = 1 then 2 else 2 * j + 1
  have e0 : ch 0 = 4 * k := by simp [ch]
  have e1 : ch 1 = 2 := by simp [ch]
  have e2 : ch 2 = 2 * j + 1 := by simp [ch]
  let θ : Nat → Nat → Term signature := fun i =>
    if i = 0 then θf else if i = 1 then fun _ => y else θg
  have t0 : θ 0 = θf := by simp [θ]
  have t1 : θ 1 = fun _ => y := by simp [θ]
  have t2 : θ 2 = θg := by simp [θ]
  have hc : C.Choice ch := fun i hi => by
    have hi' : i < 3 := hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [e0]
      exact ⟨compositeUnion_isSome_first hk, oneCutSlot_arrow k⟩
    · rw [e1]
      exact ⟨compositeUnion_isSome_wire, rfl⟩
    · rw [e2]
      exact ⟨compositeUnion_isSome_second hj, oneCutSlot_second j⟩
  have hθ : C.ChainSolves θ ch := by
    intro i hi p t q u hR hL
    have hi' : i + 1 < 3 := hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [e0] at hR
      rw [e1] at hL
      obtain ⟨-, rfl⟩ := composite_lPort_wire_perStar.mp hL
      rw [t0, t1, hθf p t (composite_rPort_first_perStar.mp hR)]
      rfl
    · rw [e1] at hR
      rw [e2] at hL
      obtain ⟨-, rfl⟩ := composite_rPort_wire_perStar.mp hR
      rw [t1, t2, hθg q u (composite_lPort_second_perStar.mp hL)]
      rfl
  obtain ⟨δ, hδ, hv⟩ := C.exists_chainDiagram (show 0 < 3 by decide) hc hθ
  obtain ⟨o, ho⟩ := hcov δ hδ
  obtain ⟨line, h₁, -⟩ := C.exists_line hδ.2
  obtain ⟨line', h₁', -⟩ := C.exists_line (hcs o).2
  have hss := C.sameSlots_of_isoRel (hcs o).2 ho
  refine ⟨o, line' 0, line' 2, ?_, ?_⟩
  · rw [← hss (line 0) (line' 0)
      (by rw [h₁ 0 (show _ < 3 by decide), h₁' 0 (show _ < 3 by decide)]), hv,
      h₁ 0 (show _ < 3 by decide), e0]
  · rw [← hss (line 2) (line' 2)
      (by rw [h₁ 2 (show _ < 3 by decide), h₁' 2 (show _ < 3 by decide)]), hv,
      h₁ 2 (show _ < 3 by decide), e2]

/-- **Nothing is frozen in a composite's executions, for per-star arrows, over a sort signature**
(generated; ledger G1.comp, given S0.*, S1.wire; H report l. 189; VH report l. 105; TFb report l.
377, "0 frozen rays"): the executions of the wired cut, frozen at its cut sites, are exactly its
executions with no freezing, since every output star is the same under both
(`composite_outputStar_eq_perStar_at`). `composite_nothing_frozen_perStar` is its instance at the
generated types. -/
theorem composite_nothing_frozen_perStar_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    (E : RawConstellation signature) :
    WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E ↔
      IsExecution DualD (fun _ => False)
        (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g)) E := by
  have key : ∀ δ : LinkDiagram
      (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g))
      DualD, δ.CorrectSaturated →
      ∀ u : ScopedEquation.PrincipalFamilySolution δ.equation,
        δ.outputStar u (cutSites (.negAtom b) (2, []) (3, [])) = δ.outputStar u (fun _ => False) :=
    fun δ hδ u => composite_outputStar_eq_perStar_at O hd hρ hf hfne hB hg hgne hδ u
      (not_cutSites_composite (by decide) (by decide))
      (not_cutSites_composite (by decide) (by decide)) id id
  constructor
  · rintro ⟨rep, hcs, hiso, hcov, hvar⟩
    refine ⟨rep, hcs, hiso, hcov, fun o => ?_⟩
    obtain ⟨u, hu⟩ := hvar o
    exact ⟨u, by rw [← key (rep o) (hcs o) u]; exact hu⟩
  · rintro ⟨rep, hcs, hiso, hcov, hvar⟩
    refine ⟨rep, hcs, hiso, hcov, fun o => ?_⟩
    obtain ⟨u, hu⟩ := hvar o
    exact ⟨u, by rw [key (rep o) (hcs o) u]; exact hu⟩

/-! ### The R_c-shaped forms, over a sort signature

Each derived from its per-star form above, an R_c-shaped arrow being a per-star arrow
(`perStarArrow_of_rcShaped`). -/

/-- **Every correct saturated diagram of a composite follows the choice of its two stars, over a
sort signature** (support; ledger S0.exec). Derived from `composite_cover_perStar_at`.
`composite_cover` is its instance at the generated types. -/
theorem composite_cover_at (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true) {M N : Nat}
    (hM : f.SupportBelow M) (hN : g.SupportBelow N)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated) :
    ∃ m, (m < M * N ∧ (f (m / N)).isSome = true ∧ (g (m % N)).isSome = true ∧
        ∃ θ, (compositeChain hρ hA hf hfne hB hg hgne).ChainSolves θ (compositeChoice N m)) ∧
      ∀ v, δ.map.vertex v =
        compositeChoice N m ((compositeChain hρ hA hf hfne hB hg hgne).slot (δ.map.vertex v)) :=
  composite_cover_perStar_at hρ (perStarArrow_of_rcShaped hA hf) hfne
    (perStarArrow_of_rcShaped hB hg) hgne hM hN hδ

/-- **A composite's cut has an execution, over a sort signature** (support; ledger S0.exec), under
`HMGU`: its classes are indexed by the solvable pairs of a star of `f` and a star of `g`. Derived
from `composite_exists_execution_perStar_at`. `composite_exists_execution` is its instance at the
generated types. -/
theorem composite_exists_execution_at (hMGU : HMGU) (hρ : CompositeRelocations ρ₀ ρ₁)
    (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g)
    (hgne : ∃ j, (g j).isSome = true) :
    ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E :=
  composite_exists_execution_perStar_at hMGU hρ (perStarArrow_of_rcShaped hA hf) hfne
    (perStarArrow_of_rcShaped hB hg) hgne

/-- **The variables of every execution of a composite, over a sort signature** (support; ledger
S0.sequent; VH report l. 102, "The composite is again determinate"). Derived from
`composite_execution_vars_perStar_at`. `composite_execution_vars` is its instance at the generated
types. -/
theorem composite_execution_vars_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g)
    (hgne : ∃ j, (g j).isSome = true) (hC : κ c = some C)
    (hfd : Determinate (arrowLocation κ a b) (arrowPlacement a b) f)
    (hgd : Determinate (arrowLocation κ b c) (arrowPlacement b c) g)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))))
    (o : E.Occurrence) {i : Fin (E.starAt o).1} {t : Term signature}
    (hi : (E.starAt o).2 i = LocalisedStellar.siteRay false (rootSite 1) t) {x : Nat}
    (hx : t.HasVar x) :
    ∃ i' π, (E.starAt o).2 i' = LocalisedStellar.siteRay true (rootSite 0) π ∧ π.HasVar x :=
  composite_execution_vars_perStar_at O hd hρ (perStarArrow_of_rcShaped hA hf) hfne hB
    (perStarArrow_of_rcShaped hB hg) hgne hC hfd hgd hcs hvar o hi hx

/-- **Every execution of a composite, star by star, over a sort signature** (support; ledger
S0.exec): for every representative and every principal solution that `IsExecution` admits, each star
of the execution is, up to `Variant`, the output star of a class through a star `k` of `f` and a
star `j` of `g`; it has the single-leaf arrow shape, and its relation is that of `k` followed by
that of `j`. Two occurrences whose classes pass through the same two stars are one. Derived from
`composite_execution_stars_perStar_at`. `composite_execution_stars` is its instance at the generated
types. -/
theorem composite_execution_stars_at (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true) (hC : κ c = some C)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated) (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o')
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, [])))) :
    (∀ o : E.Occurrence, ∃ (k j : Nat) (sf sg : RawStar signature)
      (v₀ v₂ : Fin (rep o).graph.vertexCount), f k = some sf ∧ g j = some sg ∧
      (rep o).map.vertex v₀ = 4 * k ∧ (rep o).map.vertex v₂ = 2 * j + 1 ∧
      StarShape (rootSite 0) [rootSite 1] (E.starAt o) ∧
      (∀ w, StarJointRel S (arrowLocation κ a c) (rootSite 0) [rootSite 1]
          (E.starAt o) w ↔
        ∃ y, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
            (pairValues (w 0) y) ∧
          StarJointRel S (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
            (pairValues y (w 1)))) ∧
    ∀ (o o' : E.Occurrence) (k j : Nat) (v₀ v₂ : Fin (rep o).graph.vertexCount)
      (v₀' v₂' : Fin (rep o').graph.vertexCount), (rep o).map.vertex v₀ = 4 * k →
      (rep o).map.vertex v₂ = 2 * j + 1 → (rep o').map.vertex v₀' = 4 * k →
      (rep o').map.vertex v₂' = 2 * j + 1 → o = o' :=
  composite_execution_stars_perStar_at O K hd hρ hA (perStarArrow_of_rcShaped hA hf) hfne hB
    (perStarArrow_of_rcShaped hB hg) hgne hC hcs hiso hvar

/-- **Two stars with a common value key an occurrence of every execution, over a sort signature**
(support; ledger S0.exec). Derived from `composite_exists_occurrence_perStar_at`.
`composite_exists_occurrence` is its instance at the generated types. -/
theorem composite_exists_occurrence_at (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hcov : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated →
      ∃ o, δ.IsoRel (rep o))
    {k j : Nat} (hk : (f k).isSome = true) (hj : (g j).isSome = true) {y : Term signature}
    {θf θg : Nat → Term signature}
    (hθf : ∀ q t, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      Term.subst θf t = y)
    (hθg : ∀ q u, g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u) →
      Term.subst θg u = y) :
    ∃ (o : E.Occurrence) (v₀ v₂ : Fin (rep o).graph.vertexCount),
      (rep o).map.vertex v₀ = 4 * k ∧ (rep o).map.vertex v₂ = 2 * j + 1 :=
  composite_exists_occurrence_perStar_at hρ (perStarArrow_of_rcShaped hA hf) hfne
    (perStarArrow_of_rcShaped hB hg) hgne hcs hcov hk hj hθf hθg

/-- **Nothing is frozen in a composite's executions, over a sort signature** (generated; ledger
G1.comp, given S0.*, S1.wire; H report l. 189; VH report l. 105; TFb report l. 377, "0 frozen
rays"). Derived from `composite_nothing_frozen_perStar_at`. `composite_nothing_frozen` is its
instance at the generated types. -/
theorem composite_nothing_frozen_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g)
    (hgne : ∃ j, (g j).isSome = true)
    (E : RawConstellation signature) :
    WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E ↔
      IsExecution DualD (fun _ => False)
        (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g)) E :=
  composite_nothing_frozen_perStar_at O hd hρ (perStarArrow_of_rcShaped hA hf) hfne hB
    (perStarArrow_of_rcShaped hB hg) hgne E

/-! ### Every execution of a composite of per-star arrows: its occurrences, their relations

HD4e's "stronger operational cut target" (issuecomment-7327782545): for per-star arrows, with no
split condition, every execution's occurrences are the solvable pairs of a star of `f` and a star of
`g`, each once, and each occurrence's relation is the existential join of its pair's; the per-star
arrows are closed under composition by execution; and executions exist under `HMGU`. Then the
R_c-shaped and the case-defined forms, as specialisations: Lemma A without determinacy
(`composite_execution_shaped_at`), Lemma A (`composite_execution_at`) and composition on the
classes of the members satisfying the copy law (`composite_copyMembers_at`), which read IC6 over a
signature (`arrowSequent_iff_exhaustiveAt_at`), so a value of each sort, and, for the last, an exact
singleton-sort classifier (`equivC_caseArrow_iff_at`); and the composition of every member whose
relation is functional (`composite_functionalMembers_at`), with D1-a over a signature. -/

/-- **The star `k` of `f` and the star `j` of `g` form a solvable pair** (support; ledger S0.exec;
HD4e, issuecomment-7327782545, "existence by SiteChain keyed by solvable pairs"): `f`'s output
payload at `k` and `g`'s input payload at `j` unify, their variables apart
(`LocalisedStellar.Unifiable`). These are the cut's two equations through the wire, `t = X` at `k`
and `X = u` at `j`, jointly solvable: a solution of both sends `t` and `u` to one term, and two
substitutions that do so solve both, the wire taking that term. -/
def SolvablePair (f g : RawConstellation signature) (k j : Nat) : Prop :=
  ∃ q t q' u, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) ∧
    g.rayRef j q' = some (LocalisedStellar.siteRay true (rootSite 0) u) ∧
    LocalisedStellar.Unifiable t u

/-- **A correct saturated diagram of a composite passes through a solvable pair, over a sort
signature** (support; ledger S0.exec): its star `k` of `f` and its star `j` of `g` form a solvable
pair, a solution of the diagram equating `f`'s output with `g`'s input through the wire
(`composite_solves_iff_perStar`). `composite_solvablePair_perStar` is its instance at the generated
types. -/
theorem composite_solvablePair_perStar_at (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hδ : δ.CorrectSaturated) {v₀ v₂ : Fin δ.graph.vertexCount} {k j : Nat}
    (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₂ : δ.map.vertex v₂ = 2 * j + 1) :
    SolvablePair f g k j := by
  obtain ⟨w₀, w₁, w₂, k', j', hw₀, hk', hw₁, hw₂, hj', hcases⟩ :=
    composite_line_perStar hρ hf hfne hg hgne hδ.2
  have e₀ : v₀ = w₀ := (compositeChainPerStar hρ hf hfne hg hgne).vertex_eq_of_slot hδ.2
    (show oneCutSlot _ = oneCutSlot _ by rw [hv₀, hw₀, oneCutSlot_arrow, oneCutSlot_arrow])
  have e₂ : v₂ = w₂ := (compositeChainPerStar hρ hf hfne hg hgne).vertex_eq_of_slot hδ.2
    (show oneCutSlot _ = oneCutSlot _ by rw [hv₂, hw₂, oneCutSlot_second, oneCutSlot_second])
  have hkk : k' = k := by
    have h := hv₀
    rw [e₀, hw₀] at h
    omega
  have hjj : j' = j := by
    have h := hv₂
    rw [e₂, hw₂] at h
    omega
  subst hkk hjj
  obtain ⟨ξ, hξ⟩ := δ.solves_of_correct hδ.1
  obtain ⟨h₁, h₂⟩ := (composite_solves_iff_perStar hρ hf hfne hg hgne hδ.2 hw₀ hw₁ hw₂ hcases).mp hξ
  obtain ⟨q, t, hq⟩ := hf.shape.output _ hk'
  obtain ⟨q', u, hq'⟩ := hg.shape.input _ hj'
  exact ⟨q, t, q', u, hq, hq', ξ w₀, ξ w₂, (h₁ q t hq).trans (h₂ q' u hq')⟩

/-- **A solvable pair is a pair of stars that meet at a closed sorted intermediate value, for
per-star arrows, over a sort signature** (support; ledger S0.exec; the review of #503: "Prove the
closed sorted intermediate-value characterization of SolvablePair"; HD3a, issuecomment-7327598315,
the compatible key at `n = 2`: "∃ x_0,...,x_n of their respective sorts, ∀i
R_{i,k_i}(x_{i-1},x_i)"): over a sort signature with a sort oracle and a value of each sort, the
star `k` of `f : A → B` and the star `j` of `g : B → C` form a solvable pair exactly when some
closed value `y` of `B` is output by the star `k`, from some input, and admitted by the star `j`, to
some output, each a tuple of the star's relation (`StarJointRel`).
- (⇒) The two substitutions that unify `f`'s output payload with `g`'s input payload, each grounded
  under its star's sort context (`SortOracle.sortedGrounding`), are closed and sorted, and send the
  two payloads, terms of `T_B`, to one value: the projection at `B` of their common image.
- (⇐) The two closed sorted substitutions unify the two payloads.
The intermediate value need not be unique, and an occurrence does not count it: each solvable pair
is one occurrence of every execution (`composite_execution_pairs_perStar_at`), whatever the number
of its intermediate values (`CaseTyped.OccurrenceCalibration`). Of the sorts only `κ b` is read.
`solvablePair_iff_intermediateValue` is its instance at the generated types. -/
theorem solvablePair_iff_intermediateValue_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hB : κ b = some B) (hf : PerStarArrow κ a b f)
    (hg : PerStarArrow κ b c g) {k j : Nat} :
    SolvablePair f g k j ↔ ∃ sf sg, f k = some sf ∧ g j = some sg ∧
      ∃ y, IsValue S B y ∧
        (∃ x, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
          (pairValues x y)) ∧
        ∃ z, StarJointRel S (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
          (pairValues y z) := by
  constructor
  · rintro ⟨q, t, q', u, hq, hq', α, β, hαβ⟩
    have hk := RawConstellation.isSome_of_rayRef hq
    have hj := RawConstellation.isSome_of_rayRef hq'
    obtain ⟨sf, hsf⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨sg, hsg⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨Γf, hΓf⟩ := hf.star_typed hk
    obtain ⟨Γg, hΓg⟩ := hg.star_typed hj
    obtain ⟨p, π, hp⟩ := hf.shape.input _ hk
    obtain ⟨q₁, s, hq₁⟩ := hg.shape.output _ hj
    have ht : InT S Γf B t :=
      inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hΓf _ _ hq)
    have hu : InT S Γg B u :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans hB) (hΓg _ _ hq')
    have hσ := O.closedSorted_sortedGrounding (Γ := Γf)
      (fun _ s₀ _ => ⟨d s₀, hd s₀⟩) α
    have hσ' := O.closedSorted_sortedGrounding (Γ := Γg)
      (fun _ s₀ _ => ⟨d s₀, hd s₀⟩) β
    have hy : Term.subst (O.sortedGrounding Γg β) u =
        Term.subst (O.sortedGrounding Γf α) t := by
      rw [O.subst_sortedGrounding_of_inT hu,
        O.subst_sortedGrounding_of_inT ht, hαβ]
    refine ⟨sf, sg, hsf, hsg, _, isValue_subst_of_closedSorted hσ ht,
      ⟨Term.subst (O.sortedGrounding Γf α) π, Γf,
        fun i => hΓf i.val _ (by rw [rayRef_eq_rayAt hsf, starRayAt_val]), _, hσ,
        fun i π' hi => ?_, fun n hn i t' hi => ?_⟩,
      ⟨Term.subst (O.sortedGrounding Γg β) s, Γg,
        fun i => hΓg i.val _ (by rw [rayRef_eq_rayAt hsg, starRayAt_val]), _, hσ',
        fun i u' hi => ?_, fun n hn i s' hi => ?_⟩⟩
    · rw [hf.shape.star_payload_eq hsf hp i hi]
      rfl
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      rw [hf.shape.star_payload_eq hsf hq i hi]
      rfl
    · rw [hg.shape.star_payload_eq hsg hq' i hi]
      exact hy
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      rw [hg.shape.star_payload_eq hsg hq₁ i hi]
      rfl
  · rintro ⟨sf, sg, hsf, hsg, y, -, ⟨x, _, _, σ, _, _, hout⟩, z, _, _, σ', _, hin', _⟩
    have hk : (f k).isSome = true := by rw [hsf]; rfl
    have hj : (g j).isSome = true := by rw [hsg]; rfl
    obtain ⟨q, t, hq⟩ := hf.shape.output _ hk
    obtain ⟨q', u, hq'⟩ := hg.shape.input _ hj
    obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsf q).symm.trans hq)
    obtain ⟨i', hi', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsg q').symm.trans hq')
    exact ⟨q, t, q', u, hq, hq', σ, σ', (hout 0 (by decide) i t hi).trans (hin' i' u hi').symm⟩

/-- **Every execution of a composite of per-star arrows: its occurrences are the solvable pairs,
over a sort signature** (support; ledger S0.exec; HD4e, issuecomment-7327782545: "For any such
execution p;M, per-output-star joint relation is the existential join of its factor-star relations,
and each compatible pair occurs once"): for every representative and principal solution that
`IsExecution` admits, the pair `(k, j)` of the star of `f` and the star of `g` that an occurrence's
class passes through (`pair`) is a bijection from the occurrences onto the solvable pairs
(`SolvablePair`): distinct occurrences have distinct pairs (`composite_execution_stars_perStar_at`),
an occurrence's pair is solvable (`composite_solvablePair_perStar_at`), and every solvable pair is
an occurrence's (`composite_exists_occurrence_perStar_at`). Each occurrence's star has the
single-leaf arrow shape, and its relation is the existential join of its pair's two star relations.
Actual occurrences are counted, not shadows or distinct residual terms: two occurrences may carry
equal stars. No split condition on `f` or `g`, and no functionality.
`composite_execution_pairs_perStar` is its instance at the generated types. -/
theorem composite_execution_pairs_perStar_at (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true) (hC : κ c = some C)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated) (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o')
    (hcov : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated →
      ∃ o, δ.IsoRel (rep o))
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, [])))) :
    ∃ pair : E.Occurrence → Nat × Nat,
      (∀ o, ∃ v₀ v₂ : Fin (rep o).graph.vertexCount,
        (rep o).map.vertex v₀ = 4 * (pair o).1 ∧ (rep o).map.vertex v₂ = 2 * (pair o).2 + 1) ∧
      (∀ o o', pair o = pair o' → o = o') ∧
      (∀ k j, SolvablePair f g k j ↔ ∃ o, pair o = (k, j)) ∧
      ∀ o, ∃ sf sg, f (pair o).1 = some sf ∧ g (pair o).2 = some sg ∧
        StarShape (rootSite 0) [rootSite 1] (E.starAt o) ∧
        ∀ w, StarJointRel S (arrowLocation κ a c) (rootSite 0) [rootSite 1]
            (E.starAt o) w ↔
          ∃ y, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
              (pairValues (w 0) y) ∧
            StarJointRel S (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
              (pairValues y (w 1)) := by
  obtain ⟨per, uniq⟩ :=
    composite_execution_stars_perStar_at O K hd hρ hA hf hfne hB hg hgne hC hcs hiso hvar
  have hch : ∀ o : E.Occurrence, ∃ kj : Nat × Nat, ∃ (sf sg : RawStar signature)
      (v₀ v₂ : Fin (rep o).graph.vertexCount), f kj.1 = some sf ∧ g kj.2 = some sg ∧
      (rep o).map.vertex v₀ = 4 * kj.1 ∧ (rep o).map.vertex v₂ = 2 * kj.2 + 1 ∧
      StarShape (rootSite 0) [rootSite 1] (E.starAt o) ∧
      ∀ w, StarJointRel S (arrowLocation κ a c) (rootSite 0) [rootSite 1]
          (E.starAt o) w ↔
        ∃ y, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
            (pairValues (w 0) y) ∧
          StarJointRel S (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
            (pairValues y (w 1)) := fun o => by
    obtain ⟨k, j, sf, sg, v₀, v₂, hsf, hsg, hv₀, hv₂, hsh, hrel⟩ := per o
    exact ⟨(k, j), sf, sg, v₀, v₂, hsf, hsg, hv₀, hv₂, hsh, hrel⟩
  refine ⟨fun o => Classical.choose (hch o), fun o => ?_, fun o o' h => ?_,
    fun k j => ⟨fun hs => ?_, fun ⟨o, ho⟩ => ?_⟩, fun o => ?_⟩
  · obtain ⟨-, -, v₀, v₂, -, -, hv₀, hv₂, -⟩ := Classical.choose_spec (hch o)
    exact ⟨v₀, v₂, hv₀, hv₂⟩
  · obtain ⟨-, -, v₀, v₂, -, -, hv₀, hv₂, -⟩ := Classical.choose_spec (hch o)
    obtain ⟨-, -, v₀', v₂', -, -, hv₀', hv₂', -⟩ := Classical.choose_spec (hch o')
    have h' : Classical.choose (hch o') = Classical.choose (hch o) := h.symm
    rw [h'] at hv₀' hv₂'
    exact uniq o o' _ _ v₀ v₂ v₀' v₂' hv₀ hv₂ hv₀' hv₂'
  · -- a solvable pair: an occurrence through it, whose pair it then is
    obtain ⟨q, t, q', u, hq, hq', α, β, hαβ⟩ := hs
    obtain ⟨o, v₀, v₂, hv₀, hv₂⟩ := composite_exists_occurrence_perStar_at hρ hf hfne hg hgne hcs
      hcov (RawConstellation.isSome_of_rayRef hq) (RawConstellation.isSome_of_rayRef hq')
      (y := Term.subst α t) (θf := α) (θg := β)
      (fun q₁ t₁ h₁ => by rw [hf.shape.payload_eq h₁ hq])
      (fun q₁ u₁ h₁ => by rw [hg.shape.payload_eq h₁ hq', hαβ])
    refine ⟨o, show Classical.choose (hch o) = (k, j) from ?_⟩
    obtain ⟨-, -, v₀', v₂', -, -, hv₀', hv₂', -⟩ := Classical.choose_spec (hch o)
    have e₀ : v₀' = v₀ := (compositeChainPerStar hρ hf hfne hg hgne).vertex_eq_of_slot (hcs o).2
      (show oneCutSlot _ = oneCutSlot _ by rw [hv₀', hv₀, oneCutSlot_arrow, oneCutSlot_arrow])
    have e₂ : v₂' = v₂ := (compositeChainPerStar hρ hf hfne hg hgne).vertex_eq_of_slot (hcs o).2
      (show oneCutSlot _ = oneCutSlot _ by rw [hv₂', hv₂, oneCutSlot_second, oneCutSlot_second])
    rw [e₀, hv₀] at hv₀'
    rw [e₂, hv₂] at hv₂'
    exact Prod.ext (by omega) (by omega)
  · -- an occurrence's pair is solvable
    obtain ⟨-, -, v₀, v₂, -, -, hv₀, hv₂, -⟩ := Classical.choose_spec (hch o)
    have h := composite_solvablePair_perStar_at hρ hf hfne hg hgne (hcs o) hv₀ hv₂
    have ho' : Classical.choose (hch o) = (k, j) := ho
    rw [ho'] at h
    exact h
  · obtain ⟨sf, sg, -, -, hsf, hsg, -, -, hsh, hrel⟩ := Classical.choose_spec (hch o)
    exact ⟨sf, sg, hsf, hsg, hsh, hrel⟩

/-- **A composite of per-star arrows is a per-star arrow, with relation `R_g ∘ R_f`, over a sort
signature** (generated; ledger G1.comp, given S0.*, S1.wire; HD4e, issuecomment-7327782545): for
per-star arrows `f : A → B` and `g : B → C` between sorts of the signature, with a star each, every
execution of the wired cut, for every representative and principal solution that `IsExecution`
admits, is a per-star arrow `A → C`: each star has the single-leaf arrow shape
(`composite_execution_stars_perStar_at`), the execution is typed at `⊢ A^⊥, C`
(`SiteChain.typed_of_execution`, with `compositeSortedPerStarAt`), and it has finite support
(`SiteChain.supportBelow_of_choices`). Its relation is `R_g ∘ R_f`: star by star, the existential
join (`composite_starJointRel_iff_perStar_at`), and two instances that meet key an occurrence
(`composite_exists_occurrence_perStar_at`). Neither factor's guards need be disjoint, nor `R_f`
functional: per-star arrows are closed under composition by execution. Not claimed: that the
composite is R_c-shaped (its guards may overlap, as `CaseTyped.PerStarCalibration` shows),
exhaustive, or a member. `composite_execution_perStarArrow` is its instance at the generated types.
-/
theorem composite_execution_perStarArrow_at (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A)
    (hb : κ b = some B) (hc : κ c = some C) (hf : PerStarArrow κ a b f)
    (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) :
    PerStarArrow κ a c E ∧
      ∀ x z, ArrowRel S (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z := by
  have hcut₀ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 0) :=
    not_cutSites_composite (by decide) (by decide)
  have hcut₁ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 1) :=
    not_cutSites_composite (by decide) (by decide)
  let Ch := compositeChainPerStar hρ hf hfne hg hgne
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := id hE
  obtain ⟨per, -⟩ := composite_execution_stars_perStar_at O K hd hρ ha hf hfne hb hg hgne hc hcs
    hiso hvar
  -- the shape
  have hJS : JointShape (rootSite 0) [rootSite 1] E := JointShape.of_starShape fun k s hk => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hsh, -⟩ := per ⟨k, by rw [hk]; rfl⟩
    rwa [starAt_eq_of_eq_some hk] at hsh
  have hAS : ArrowShape (rootSite 0) (rootSite 1) E :=
    ⟨fun h => (hJS.sign h).imp id fun ⟨hc', hℓ⟩ => ⟨hc', List.mem_singleton.mp hℓ⟩, hJS.input,
      fun k hk => hJS.output k hk _ (List.mem_singleton.mpr rfl), hJS.uniq⟩
  -- typing and support
  have hET : Typed S (arrowLocation κ a c) E :=
    Ch.typed_of_execution (compositeSortedPerStarAt ⟨d B, hd B⟩ hρ ha hf hfne hb hg hgne hc hcut₀
      hcut₁)
      O K (fun τ => ⟨d τ, hd τ⟩) hE
  obtain ⟨M, hM⟩ := hf.support
  obtain ⟨N, hN⟩ := hg.support
  have hsupp : ∃ n, E.SupportBelow n :=
    Ch.supportBelow_of_choices (M := M * N) (compositeChoice N)
      (fun m => m < M * N ∧ (f (m / N)).isSome = true ∧ (g (m % N)).isSome = true ∧
        ∃ θ, Ch.ChainSolves θ (compositeChoice N m))
      (fun m h => h.1) (fun δ hδ => composite_cover_perStar_at hρ hf hfne hg hgne hM hN hδ) hE
  refine ⟨⟨hsupp, hET, hAS⟩, fun x z => ?_⟩
  -- the relation
  refine (jointRel_singleton_iff hAS (pairValues x z)).symm.trans ?_
  constructor
  · rintro ⟨k, s, hk, hs⟩
    obtain ⟨k', j', sf, sg, -, -, hsf, hsg, -, -, -, hrel'⟩ := per ⟨k, by rw [hk]; rfl⟩
    rw [starAt_eq_of_eq_some hk] at hrel'
    obtain ⟨y, hxy, hyz⟩ := (hrel' _).mp hs
    exact ⟨y, (jointRel_singleton_iff hf.shape (pairValues x y)).mp ⟨k', sf, hsf, hxy⟩,
      (jointRel_singleton_iff hg.shape (pairValues y z)).mp ⟨j', sg, hsg, hyz⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    obtain ⟨k, sf, hsf, hxy'⟩ := (jointRel_singleton_iff hf.shape (pairValues x y)).mpr hxy
    obtain ⟨j, sg, hsg, hyz'⟩ := (jointRel_singleton_iff hg.shape (pairValues y z)).mpr hyz
    obtain ⟨-, -, θf, -, -, houtf⟩ := id hxy'
    obtain ⟨-, -, θg, -, hing, -⟩ := id hyz'
    have hk : (f k).isSome = true := by rw [hsf]; rfl
    have hj : (g j).isSome = true := by rw [hsg]; rfl
    obtain ⟨o, v₀, v₂, hv₀, hv₂⟩ := composite_exists_occurrence_perStar_at hρ hf hfne hg hgne
      hcs hcov hk hj (y := y) (θf := θf) (θg := θg)
      (fun q t hq => by
        obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsf q).symm.trans hq)
        exact houtf 0 (by decide) i t hi)
      (fun q u hq => by
        obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsg q).symm.trans hq)
        exact hing i u hi)
    obtain ⟨k', j', sf', sg', v₀', v₂', hsf', hsg', hv₀', hv₂', -, hrel'⟩ := per o
    have hvv₀ : v₀' = v₀ := Ch.vertex_eq_of_slot (hcs o).2
      (show oneCutSlot _ = oneCutSlot _ by rw [hv₀, hv₀', oneCutSlot_arrow, oneCutSlot_arrow])
    have hvv₂ : v₂' = v₂ := Ch.vertex_eq_of_slot (hcs o).2
      (show oneCutSlot _ = oneCutSlot _ by rw [hv₂, hv₂', oneCutSlot_second, oneCutSlot_second])
    have hkk : k' = k := by
      have := hv₀'.symm.trans (hvv₀ ▸ hv₀)
      omega
    have hjj : j' = j := by
      have := hv₂'.symm.trans (hvv₂ ▸ hv₂)
      omega
    rw [hkk, hsf] at hsf'
    rw [hjj, hsg] at hsg'
    cases hsf'
    cases hsg'
    exact ⟨o.val, E.starAt o, (Option.some_get o.property).symm, (hrel' _).mpr ⟨y, hxy', hyz'⟩⟩

/-- **Composition of per-star arrows, operationally, over a sort signature** (generated; ledger
G1.comp, given S0.*, S1.wire, with L.hMGU for existence; HD4e, issuecomment-7327782545, the
"stronger operational cut target": "extend #496's per-star geometry/grounding/actualisation lemmas
from RcShaped factors to merely finite typed per-star ArrowShape … with no split disjointness on M …
Under HMGU existence by SiteChain keyed by solvable pairs. For any such execution p;M,
per-output-star joint relation is the existential join of its factor-star relations, and each
compatible pair occurs once"): for per-star arrows `f : A → B` and `g : B → C` between sorts of the
signature, with a star each,
- *existence*: with principal unifiers, for every choice of relocations of the composite, the wired
  cut has an execution (`composite_exists_execution_perStar_at`);
- for *every* composite `E` (`CompositeExecution`), with every representative that `IsExecution`
  admits behind it:
  - `E` is a per-star arrow `A → C` whose relation is `R_g ∘ R_f`
    (`composite_execution_perStarArrow_at`);
  - its occurrences correspond one to one to the solvable pairs of a star of `f` and a star of `g`
    (`SolvablePair`), and each occurrence's star relation is the existential join of its pair's two
    star relations (`composite_execution_pairs_perStar_at`).
`HMGU` is a hypothesis of existence only, kept apart, so that nothing holds by vacuity. Actual
occurrences are counted. Composition stays operational: `E` is an execution of the wired cut.
`composite_perStarArrows` is its instance at the generated types. -/
theorem composite_perStarArrows_at (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C) (hf : PerStarArrow κ a b f)
    (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true) :
    (HMGU → ∀ σ₀ σ₁ : SiteRelocation, CompositeRelocations σ₀ σ₁ →
      ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (σ₀.relocate f) (σ₁.relocate g) E) ∧
    ∀ E, CompositeExecution b f g E →
      PerStarArrow κ a c E ∧
      (∀ x z, ArrowRel S (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z) ∧
      ∃ pair : E.Occurrence → Nat × Nat, (∀ o o', pair o = pair o' → o = o') ∧
        (∀ k j, SolvablePair f g k j ↔ ∃ o, pair o = (k, j)) ∧
        ∀ o, ∃ sf sg, f (pair o).1 = some sf ∧ g (pair o).2 = some sg ∧
          ∀ w, StarJointRel S (arrowLocation κ a c) (rootSite 0) [rootSite 1]
              (E.starAt o) w ↔
            ∃ y, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
                (pairValues (w 0) y) ∧
              StarJointRel S (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
                (pairValues y (w 1)) := by
  refine ⟨fun hMGU σ₀ σ₁ hσ => composite_exists_execution_perStar_at hMGU hσ hf hfne hg hgne,
    fun E ⟨σ₀, σ₁, hσ, hE⟩ => ?_⟩
  obtain ⟨hEp, hrel⟩ := composite_execution_perStarArrow_at O K hd hσ ha hb hc hf hfne hg hgne hE
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := id hE
  obtain ⟨pair, -, hinj, hsolv, hrels⟩ :=
    composite_execution_pairs_perStar_at O K hd hσ ha hf hfne hb hg hgne hc hcs hiso hcov hvar
  refine ⟨hEp, hrel, pair, hinj, hsolv, fun o => ?_⟩
  obtain ⟨sf, sg, hsf, hsg, -, h⟩ := hrels o
  exact ⟨sf, sg, hsf, hsg, h⟩

/-- **Lemma A without determinacy, over a sort signature** (generated; ledger G1.comp, given S0.*,
S1.wire; H's T3, H report ll. 258–271; VH report §1.2; VDT report l. 214 and repair R6, l. 296; DT
report l. 332): for R_c-shaped members `f : A → B` and `g : B → C` with `R_f` functional, and
relocations of the composite, every execution of the wired cut, for every representative and
principal solution that `IsExecution` admits, is an R_c-shaped member of `⊢ A^⊥, C` whose relation
is `R_g ∘ R_f`.
- *Its shape, typing, support and relation*: a per-star arrow `A → C` with relation `R_g ∘ R_f`
  (`composite_execution_perStarArrow_at`, an R_c-shaped arrow being a per-star arrow): each star is,
  up to `Variant`, the output star of a class through a star of `f` and a star of `g`, with one
  input and one output, typed at `⊢ A^⊥, C`, finitely many; star by star, the relation is the join,
  and a pair of `R_g ∘ R_f` keys an occurrence.
- *Disjoint guards*, in VDT's per-input wording (R6): two guards that unify have a common closed
  instance `x`, which both classes relate through their stars of `f`, so the stars of `f` are one
  (`arrow_guards_apart`); `R_f` is functional, so `x`'s output `y` is one, which both stars of `g`
  take, so they are one; so are the classes. Only this needs `R_f` functional, the copy law (VDT
  report l. 214: "360 pairs of copy-satisfying members"), not determinacy (TFb report l. 379:
  "disjointness needs a determinate first factor", an instance).
- *Exhaustiveness*, from the relation, `f` and `g` being exhaustive (IC6 on R_c-shaped arrows over
  a signature, `arrowSequent_iff_exhaustiveAt_at`); *membership*, by IC6 again.
No principal unifiers are assumed. Its data: a sort oracle, a code of the sorts and a value of each
sort. `composite_execution_shaped` is its instance at the generated types. -/
theorem composite_execution_shaped_at (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A)
    (hb : κ b = some B) (hc : κ c = some C) (hfs : RcShaped κ (arrowPlacement a b) f)
    (hfm : arrowSequent κ a b f)
    (hffun : ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
      ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y')
    (hgs : RcShaped κ (arrowPlacement b c) g) (hgm : arrowSequent κ b c g)
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) :
    RcShaped κ (arrowPlacement a c) E ∧ arrowSequent κ a c E ∧
      ∀ x z, ArrowRel S (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z := by
  have hfne : ∃ k, (f k).isSome = true := exists_occurs_of_rcShaped hfs
  have hgne : ∃ j, (g j).isSome = true := exists_occurs_of_rcShaped hgs
  have hfsh := arrowShape_of_rcShaped ha hb hfs
  have hgsh := arrowShape_of_rcShaped hb hc hgs
  have hfex := (arrowSequent_iff_exhaustiveAt_at hd ha hb hfs).mp hfm
  have hgex := (arrowSequent_iff_exhaustiveAt_at hd hb hc hgs).mp hgm
  -- the shape, the typing, the support and the relation: per-star arrows compose (HF4)
  obtain ⟨⟨hsupp, hET, hAS⟩, hrel⟩ := composite_execution_perStarArrow_at O K hd hρ ha hb hc
    (perStarArrow_of_rcShaped ha hfs) hfne (perStarArrow_of_rcShaped hb hgs) hgne hE
  obtain ⟨rep, hcs, hiso, -, hvar⟩ := id hE
  obtain ⟨per, uniq⟩ := composite_execution_stars_at O K hd hρ ha hfs hfne hb hgs hgne hc hcs hiso
    hvar
  -- a star
  have hEne : ∃ k, (E k).isSome = true := by
    obtain ⟨v, hv⟩ : SortInhabited S A := ⟨d A, hd A⟩
    obtain ⟨y, hxy⟩ := (exhaustiveAt_iff_arrowRel hfsh).mp hfex v hv
    have hyB := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb) hxy).2
    obtain ⟨z, hyz⟩ := (exhaustiveAt_iff_arrowRel hgsh).mp hgex y hyB
    obtain ⟨k, s, -, hk, -⟩ := (hrel v z).mpr ⟨y, hxy, hyz⟩
    exact ⟨k, by rw [hk]; rfl⟩
  -- disjoint guards: for each closed input, the output instance meets at most one guard (R6)
  have hdisj : ∀ {k k' p p' : Nat} {π π' : Term signature}, k ≠ k' →
      E.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      E.rayRef k' p' = some (LocalisedStellar.siteRay true (rootSite 0) π') →
      ¬ LocalisedStellar.Unifiable π π' := by
    intro k k' p p' π π' hne h h' hu
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h')
    obtain ⟨κ₁, j₁, sf₁, sg₁, v₀₁, v₂₁, hsf₁, hsg₁, hv₀₁, hv₂₁, hsh, hrel₁⟩ :=
      per ⟨k, by rw [hs]; rfl⟩
    obtain ⟨κ₂, j₂, sf₂, sg₂, v₀₂, v₂₂, hsf₂, hsg₂, hv₀₂, hv₂₂, hsh', hrel₂⟩ :=
      per ⟨k', by rw [hs']; rfl⟩
    rw [starAt_eq_of_eq_some hs] at hsh hrel₁
    rw [starAt_eq_of_eq_some hs'] at hsh' hrel₂
    obtain ⟨Γ, hΓ⟩ := hET k s hs
    obtain ⟨Γ', hΓ'⟩ := hET k' s' hs'
    rw [rayRef_eq_rayAt hs] at h
    rw [rayRef_eq_rayAt hs'] at h'
    obtain ⟨jg, hjg, -⟩ := exists_of_starRayAt h
    obtain ⟨jg', hjg', -⟩ := exists_of_starRayAt h'
    have hg₀ : InT S Γ A π :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hjg ▸ hΓ jg)
    have hg₀' : InT S Γ' A π' :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hjg' ▸ hΓ' jg')
    obtain ⟨α, β, hαβ⟩ := hu
    have hθ := O.closedSorted_sortedGrounding (Γ := Γ)
      (fun _ s₀ _ => ⟨d s₀, hd s₀⟩) α
    have hθ' := O.closedSorted_sortedGrounding (Γ := Γ')
      (fun _ s₀ _ => ⟨d s₀, hd s₀⟩) β
    have heq : Term.subst (O.sortedGrounding Γ α) π =
        Term.subst (O.sortedGrounding Γ' β) π' := by
      rw [O.subst_sortedGrounding_of_inT hg₀,
        O.subst_sortedGrounding_of_inT hg₀', hαβ]
    obtain ⟨w, hw, hwg⟩ := hsh.exists_starJointRel S hΓ hθ
    obtain ⟨w', hw', hwg'⟩ := hsh'.exists_starJointRel S hΓ' hθ'
    have hw0 : w 0 = w' 0 := by rw [← hwg jg π hjg, ← hwg' jg' π' hjg', heq]
    obtain ⟨y, hxy, hyz⟩ := (hrel₁ w).mp hw
    obtain ⟨y', hxy', hyz'⟩ := (hrel₂ w').mp hw'
    -- one star of `f`: both guards meet `w 0`
    have hk₁ : (f κ₁).isSome = true := by rw [hsf₁]; rfl
    have hk₂ : (f κ₂).isSome = true := by rw [hsf₂]; rfl
    obtain ⟨p₁, π₁, hp₁⟩ := arrow_input_exists ha hfs hk₁
    obtain ⟨p₂, π₂, hp₂⟩ := arrow_input_exists ha hfs hk₂
    obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsf₁ p₁).symm.trans hp₁)
    obtain ⟨i₂, hi₂, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsf₂ p₂).symm.trans hp₂)
    obtain ⟨-, -, θ₁, -, hin₁, -⟩ := id hxy
    obtain ⟨-, -, θ₂, -, hin₂, -⟩ := id hxy'
    have hκ : κ₁ = κ₂ := Decidable.byContradiction fun hne' => arrow_guards_apart ha hfs hne' hp₁
      hp₂ ⟨θ₁, θ₂, by rw [hin₁ i₁ π₁ hi₁, hin₂ i₂ π₂ hi₂, hw0]; rfl⟩
    subst hκ
    rw [hsf₁] at hsf₂
    cases hsf₂
    -- one output: `R_f` is functional
    have hyy : y = y' := hffun (w 0) y y'
      ((jointRel_singleton_iff hfsh (pairValues (w 0) y)).mp ⟨κ₁, sf₁, hsf₁, hxy⟩)
      ((jointRel_singleton_iff hfsh (pairValues (w 0) y')).mp
        ⟨κ₁, sf₁, hsf₁, by rw [hw0]; exact hxy'⟩)
    subst hyy
    -- one star of `g`: both guards meet `y`
    have hj₁ : (g j₁).isSome = true := by rw [hsg₁]; rfl
    have hj₂ : (g j₂).isSome = true := by rw [hsg₂]; rfl
    obtain ⟨q₁, u₁, hq₁⟩ := arrow_input_exists hb hgs hj₁
    obtain ⟨q₂, u₂, hq₂⟩ := arrow_input_exists hb hgs hj₂
    obtain ⟨l₁, hl₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsg₁ q₁).symm.trans hq₁)
    obtain ⟨l₂, hl₂, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsg₂ q₂).symm.trans hq₂)
    obtain ⟨-, -, ϑ₁, -, hing₁, -⟩ := id hyz
    obtain ⟨-, -, ϑ₂, -, hing₂, -⟩ := id hyz'
    have hjj : j₁ = j₂ := Decidable.byContradiction fun hne' => arrow_guards_apart hb hgs hne' hq₁
      hq₂ ⟨ϑ₁, ϑ₂, by rw [hing₁ l₁ u₁ hl₁, hing₂ l₂ u₂ hl₂]; rfl⟩
    subst hjj
    exact hne (congrArg Subtype.val
      (uniq ⟨k, _⟩ ⟨k', _⟩ κ₁ j₁ v₀₁ v₂₁ v₀₂ v₂₂ hv₀₁ hv₂₁ hv₀₂ hv₂₂))
  have hshaped : RcShaped κ (arrowPlacement a c) E :=
    rcShaped_of_arrowShape ha hc hAS hET hsupp hEne hdisj
  have hEexh : ExhaustiveAt S (arrowLocation κ a c) (rootSite 0) A E :=
    (exhaustiveAt_iff_arrowRel hAS).mpr fun v hv => by
      obtain ⟨y, hxy⟩ := (exhaustiveAt_iff_arrowRel hfsh).mp hfex v hv
      have hyB := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
        (arrowLocation_sortAt_output.trans hb) hxy).2
      obtain ⟨z, hyz⟩ := (exhaustiveAt_iff_arrowRel hgsh).mp hgex y hyB
      exact ⟨z, (hrel v z).mpr ⟨y, hxy, hyz⟩⟩
  exact ⟨hshaped, (arrowSequent_iff_exhaustiveAt_at hd ha hc hshaped).mpr hEexh, hrel⟩

/-- **Lemma A, for every execution of a composite, over a sort signature** (generated; ledger
G1.comp, given S0.*, S1.wire; H's T3, H report ll. 258–271; VH report §1.2; TFb report ll. 376–379;
VDT report l. 214 and repair R6, l. 296; DT report l. 332): for case-defined `f : A → B` and
`g : B → C` and relocations of the composite, every execution of the wired cut, for every
representative and principal solution that `IsExecution` admits, is a case-defined arrow `A → C`
whose relation is `R_g ∘ R_f`: an R_c-shaped member with that relation
(`composite_execution_shaped_at`, `R_f` being functional, `caseArrow_functional_at`), and
determinate, each star's output variables occurring in its input (`composite_execution_vars_at`,
from `f`'s and `g`'s determinacy). No principal unifiers are assumed. `composite_execution` is its
instance at the generated types, and `CaseTyped.Naturals.Composition` takes it at N. -/
theorem composite_execution_at (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hf : CaseArrow κ a b f) (hg : CaseArrow κ b c g) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) :
    CaseArrow κ a c E ∧
      ∀ x z, ArrowRel S (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z := by
  have hfs : RcShaped κ (arrowPlacement a b) f := hf.1.toRcShaped
  have hgs : RcShaped κ (arrowPlacement b c) g := hg.1.toRcShaped
  have hfne : ∃ k, (f k).isSome = true := exists_occurs_of_rcShaped hfs
  have hgne : ∃ j, (g j).isSome = true := exists_occurs_of_rcShaped hgs
  obtain ⟨hshaped, hmem, hrel⟩ := composite_execution_shaped_at O K hd hρ ha hb hc hfs hf.2
    (caseArrow_functional_at ha hb hf).2.2 hgs hg.2 hE
  obtain ⟨rep, hcs, hiso, -, hvar⟩ := id hE
  obtain ⟨per, -⟩ := composite_execution_stars_at O K hd hρ ha hfs hfne hb hgs hgne hc hcs hiso hvar
  have hdet : Determinate (arrowLocation κ a c) (arrowPlacement a c) E := by
    intro k s hk Γ hΓ x τ i hx hxi
    have hk' : (E k).isSome = true := by rw [hk]; rfl
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hsh, -⟩ := per ⟨k, hk'⟩
    have hs : E.starAt ⟨k, hk'⟩ = s := starAt_eq_of_eq_some hk
    subst hs
    rcases hΓ i with ⟨cc, ℓ, t, hti, -, -⟩ | hpad
    · rw [hti] at hxi
      obtain ⟨_, hxt⟩ := hxi
      rcases hsh.sign hti with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
      · exact ⟨i, rootSite 0, t, inputSite_arrow_iff.mpr rfl, hti, hxt⟩
      · rw [List.mem_singleton] at hℓ
        subst hℓ
        obtain ⟨i', π, hi', hπ⟩ := composite_execution_vars_at O hd hρ ha hfs hfne hb hgs hgne hc
          hf.1.determinate hg.1.determinate hcs hvar ⟨k, hk'⟩ hti hxt
        exact ⟨i', rootSite 0, π, inputSite_arrow_iff.mpr rfl, hi', hπ⟩
    · rw [hpad.2.1 x hxi] at hx
      cases hx
  exact ⟨⟨⟨hshaped, hdet⟩, hmem⟩, hrel⟩

/-- **Composition on the classes of the members satisfying the copy law, over a sort signature**
(generated; ledger G1.comp, given S0.*, S1.wire; DT report §1.10, ll. 330–332: "M_c^gen(A,B) =
{members satisfying the copy law}/≃_c. Composition by execution is well defined on these classes";
VDT report l. 214, "360 pairs of copy-satisfying members, 217 of them with one-value fresh
variables. Each composite is a valid split, finite, with nothing frozen, and R_{g∘f} = R_g∘R_f", and
repair R6, l. 296): for R_c-shaped members `f : A → B` and `g : B → C` whose relations are
functional (the copy law, by `copy_law`), every composite `E` of `f` and `g`
- is an R_c-shaped member of `⊢ A^⊥, C` with relation `R_g ∘ R_f` (`composite_execution_shaped_at`);
- and is `≃_c` to every composite of case-defined arrows `f₁ ≃_c f` and `g₁ ≃_c g`, which exist,
  `f°` and `g°` among them (`equivC_caseArrow_iff_at`, DT's admissible partner, which takes the
  signature's exact singleton-sort classifier `u`, `hu`).
So composition by execution on any representatives satisfying the copy law gives the class of the
case-defined composite. `E` itself need not be determinate: a fresh output variable of a one-value
type may pass through. Every member is R_c-shaped (D1-a), and `composite_functionalMembers` drops
the shape hypotheses. `composite_copyMembers` is its instance at the generated types. -/
theorem composite_copyMembers_at (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    {u : CaseSort S.Base → Bool} (hu : ∀ τ, OneValueSort S τ ↔ u τ = true)
    (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hfs : RcShaped κ (arrowPlacement a b) f) (hfm : arrowSequent κ a b f)
    (hffun : ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
      ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y')
    (hgs : RcShaped κ (arrowPlacement b c) g) (hgm : arrowSequent κ b c g)
    (hgfun : ∀ y z z', ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z →
      ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z' → z = z')
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) :
    RcShaped κ (arrowPlacement a c) E ∧ arrowSequent κ a c E ∧
      (∀ x z, ArrowRel S (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z) ∧
      (∃ f₁, CaseArrow κ a b f₁ ∧ EquivC (arrowLocation κ a b) f f₁) ∧
      (∃ g₁, CaseArrow κ b c g₁ ∧ EquivC (arrowLocation κ b c) g g₁) ∧
      ∀ f₁ g₁ E₁, CaseArrow κ a b f₁ → CaseArrow κ b c g₁ → EquivC (arrowLocation κ a b) f f₁ →
        EquivC (arrowLocation κ b c) g g₁ → CompositeExecution b f₁ g₁ E₁ →
        EquivC (arrowLocation κ a c) E E₁ := by
  have hfne : ∃ k, (f k).isSome = true := exists_occurs_of_rcShaped hfs
  have hgne : ∃ j, (g j).isSome = true := exists_occurs_of_rcShaped hgs
  obtain ⟨hEs, hEm, hErel⟩ := composite_execution_shaped_at O K hd hρ ha hb hc hfs hfm hffun hgs hgm
    hE
  refine ⟨hEs, hEm, hErel, (equivC_caseArrow_iff_at O hd hu ha hb hfs hfne).mpr ⟨?_, hffun⟩,
    (equivC_caseArrow_iff_at O hd hu hb hc hgs hgne).mpr ⟨?_, hgfun⟩,
    fun f₁ g₁ E₁ hf₁ hg₁ hff₁ hgg₁ ⟨σ₀, σ₁, hσ, hE₁⟩ => ?_⟩
  · exact (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hfs)).mp
      ((arrowSequent_iff_exhaustiveAt_at hd ha hb hfs).mp hfm)
  · exact (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hb hc hgs)).mp
      ((arrowSequent_iff_exhaustiveAt_at hd hb hc hgs).mp hgm)
  obtain ⟨hE₁c, hE₁rel⟩ := composite_execution_at O K hd hσ ha hb hc hf₁ hg₁ hE₁
  have hfr := (equivC_iff_arrowRel O ha hb hfs hf₁.1.toRcShaped hfne
    (exists_occurs_of_rcShaped hf₁.1.toRcShaped)).mp hff₁
  have hgr := (equivC_iff_arrowRel O hb hc hgs hg₁.1.toRcShaped hgne
    (exists_occurs_of_rcShaped hg₁.1.toRcShaped)).mp hgg₁
  refine (equivC_iff_arrowRel O ha hc hEs hE₁c.1.toRcShaped
    (exists_occurs_of_rcShaped hEs) (exists_occurs_of_rcShaped hE₁c.1.toRcShaped)).mpr
    fun x z => ?_
  rw [hErel, hE₁rel]
  exact ⟨fun ⟨y, h₁, h₂⟩ => ⟨y, (hfr x y).mp h₁, (hgr y z).mp h₂⟩,
    fun ⟨y, h₁, h₂⟩ => ⟨y, (hfr x y).mpr h₁, (hgr y z).mpr h₂⟩⟩

/-- **Composition of the members whose relations are functional, over a sort signature** (generated;
ledger G1.comp, given S0.* and S1.wire, with L.hMGU for existence; DT report §1.10, ll. 330–332,
"Composition by execution is well defined on these classes"; VDT report l. 214, and repair R6,
l. 296; the review of #496: "State the combined public corollary for all functional members (using
#494): existence under HMGU, membership, functional output relation, and congruence for arbitrary
representatives"; IK report §1.4, ll. 266–272, at N): for members `f : A → B` and `g : B → C` of the
arrows' sequents, between sorts of the signature, whose relations are functional,
- *existence*: with principal unifiers, for every choice of relocations of the composite, the wired
  cut has an execution (`composite_exists_execution_at`, which asks only R_c-shaped non-empty
  factors);
- *membership*: every composite `E` is a member of `⊢ A^⊥, C`, with relation `R_g ∘ R_f`
  (`composite_execution_shaped_at`), which is functional, two functional relations composing to
  one;
- *congruence for arbitrary representatives*: for any `f' ≃_c f` and `g' ≃_c g`, every composite of
  `f'` and `g'` is `≃_c` to every composite of `f` and `g`. `f'` and `g'` are members, by the
  sequent's tests (`arrowSequent_of_equivC_at`), with the relations of `f` and `g` (D1-b), so
  `R_{f'}` is functional too, and their composites have the relation `R_g ∘ R_f`.

D1-a over a signature (`rcShaped_of_arrowSequent_at`) gives the shape that
`composite_execution_shaped_at` and `composite_exists_execution_at` ask, and a member has a star
(`exists_occurs_of_rcShaped`). `HMGU` is a hypothesis of existence only, kept explicit; membership
and congruence hold of every execution that there is. Composition stays operational: every composite
is an execution of the wired cut, and `R_g ∘ R_f` describes it, without replacing it. Its data: a
sort oracle, a code of the sorts and a value of each sort; no classifier, since the composites are
read through Lemma A without determinacy, not through `composite_copyMembers_at`.
`composite_functionalMembers` is its instance at the generated types. -/
theorem composite_functionalMembers_at (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hfm : arrowSequent κ a b f)
    (hffun : ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
      ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y')
    (hgm : arrowSequent κ b c g)
    (hgfun : ∀ y z z', ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z →
      ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z' → z = z') :
    (HMGU → ∀ σ₀ σ₁ : SiteRelocation, CompositeRelocations σ₀ σ₁ →
      ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (σ₀.relocate f) (σ₁.relocate g) E) ∧
    (∀ E, CompositeExecution b f g E → arrowSequent κ a c E ∧
      (∀ x z, ArrowRel S (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z) ∧
      ∀ x z z', ArrowRel S (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z →
        ArrowRel S (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z' → z = z') ∧
    ∀ f' g' E E', EquivC (arrowLocation κ a b) f f' → EquivC (arrowLocation κ b c) g g' →
      CompositeExecution b f g E → CompositeExecution b f' g' E' →
      EquivC (arrowLocation κ a c) E E' := by
  have hfs := rcShaped_of_arrowSequent_at hd ha hb hfm
  have hgs := rcShaped_of_arrowSequent_at hd hb hc hgm
  -- a composite of members, the first with a functional relation: a member with relation
  -- `R_g ∘ R_f`
  have hcomp : ∀ {f₀ g₀ E₀ : RawConstellation signature}, arrowSequent κ a b f₀ →
      (∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f₀ x y →
        ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f₀ x y' → y = y') →
      arrowSequent κ b c g₀ →
      CompositeExecution b f₀ g₀ E₀ → RcShaped κ (arrowPlacement a c) E₀ ∧ arrowSequent κ a c E₀ ∧
        ∀ x z, ArrowRel S (arrowLocation κ a c) (rootSite 0) (rootSite 1) E₀ x z ↔
          ∃ y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f₀ x y ∧
            ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g₀ y z :=
    fun hf₀ hf₀fun hg₀ ⟨_, _, hσ, hE₀⟩ =>
      composite_execution_shaped_at O K hd hσ ha hb hc (rcShaped_of_arrowSequent_at hd ha hb hf₀)
        hf₀ hf₀fun (rcShaped_of_arrowSequent_at hd hb hc hg₀) hg₀ hE₀
  refine ⟨fun hMGU σ₀ σ₁ hσ => composite_exists_execution_at hMGU hσ ha hfs
      (exists_occurs_of_rcShaped hfs) hb hgs (exists_occurs_of_rcShaped hgs),
    fun E hE => ?_, fun f' g' E E' hff' hgg' hE hE' => ?_⟩
  · obtain ⟨-, hEm, hErel⟩ := hcomp hfm hffun hgm hE
    refine ⟨hEm, hErel, fun x z z' h h' => ?_⟩
    obtain ⟨y, hxy, hyz⟩ := (hErel x z).mp h
    obtain ⟨y', hxy', hyz'⟩ := (hErel x z').mp h'
    obtain rfl := hffun x y y' hxy hxy'
    exact hgfun y z z' hyz hyz'
  · -- `f'` and `g'` are members with the relations of `f` and `g`
    have hf'm := arrowSequent_of_equivC_at hd ha hb hfm hff'.symm
    have hg'm := arrowSequent_of_equivC_at hd hb hc hgm hgg'.symm
    have hf's := rcShaped_of_arrowSequent_at hd ha hb hf'm
    have hg's := rcShaped_of_arrowSequent_at hd hb hc hg'm
    have hfr := (equivC_iff_arrowRel O ha hb hfs hf's (exists_occurs_of_rcShaped hfs)
      (exists_occurs_of_rcShaped hf's)).mp hff'
    have hgr := (equivC_iff_arrowRel O hb hc hgs hg's (exists_occurs_of_rcShaped hgs)
      (exists_occurs_of_rcShaped hg's)).mp hgg'
    obtain ⟨hEs, -, hErel⟩ := hcomp hfm hffun hgm hE
    obtain ⟨hE's, -, hE'rel⟩ := hcomp hf'm
      (fun x y y' h h' => hffun x y y' ((hfr x y).mpr h) ((hfr x y').mpr h')) hg'm hE'
    refine (equivC_iff_arrowRel O ha hc hEs hE's (exists_occurs_of_rcShaped hEs)
      (exists_occurs_of_rcShaped hE's)).mpr fun x z => ?_
    rw [hErel, hE'rel]
    exact ⟨fun ⟨y, h₁, h₂⟩ => ⟨y, (hfr x y).mp h₁, (hgr y z).mp h₂⟩,
      fun ⟨y, h₁, h₂⟩ => ⟨y, (hfr x y).mpr h₁, (hgr y z).mpr h₂⟩⟩

end ExecutionsAt

/-! ### Every execution of a composite, at the generated types

The base's statements, unchanged: each is the instance of its general form above at the generated
types, with their sort oracle `SortOracle.gen`, the code of their sorts `SortCode.gen`, their values
`genValue` and their exact classifier `unitLike` (`oneValueSort_iff_unitLike`), where the general
form takes them. -/

section Executions

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
  {A B C : CaseSort genSignature.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **Every correct saturated diagram of a composite follows the choice of its two stars, for
per-star arrows** (support; ledger S0.exec): `composite_cover_perStar_at` at the generated types. -/
theorem composite_cover_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true) {M N : Nat}
    (hM : f.SupportBelow M) (hN : g.SupportBelow N)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated) :
    ∃ m, (m < M * N ∧ (f (m / N)).isSome = true ∧ (g (m % N)).isSome = true ∧
        ∃ θ, (compositeChainPerStar hρ hf hfne hg hgne).ChainSolves θ (compositeChoice N m)) ∧
      ∀ v, δ.map.vertex v =
        compositeChoice N m ((compositeChainPerStar hρ hf hfne hg hgne).slot (δ.map.vertex v)) :=
  composite_cover_perStar_at hρ hf hfne hg hgne hM hN hδ

/-- **A composite of per-star arrows has an execution** (support; ledger S0.exec; HD4e,
issuecomment-7327782545, "Under HMGU existence by SiteChain keyed by solvable pairs"), under
`HMGU`: `composite_exists_execution_perStar_at` at the generated types. -/
theorem composite_exists_execution_perStar (hMGU : HMGU) (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true) :
    ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E :=
  composite_exists_execution_perStar_at hMGU hρ hf hfne hg hgne

/-- **The variables of every execution of a composite, for per-star arrows** (support; ledger
S0.sequent; VH report l. 102, "The composite is again determinate"):
`composite_execution_vars_perStar_at` at the generated types, with their sort oracle
`SortOracle.gen` and their values `genValue`. -/
theorem composite_execution_vars_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) (hfd : Determinate (arrowLocation κ a b) (arrowPlacement a b) f)
    (hgd : Determinate (arrowLocation κ b c) (arrowPlacement b c) g)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))))
    (o : E.Occurrence) {i : Fin (E.starAt o).1} {t : Term signature}
    (hi : (E.starAt o).2 i = LocalisedStellar.siteRay false (rootSite 1) t) {x : Nat}
    (hx : t.HasVar x) :
    ∃ i' π, (E.starAt o).2 i' = LocalisedStellar.siteRay true (rootSite 0) π ∧ π.HasVar x :=
  composite_execution_vars_perStar_at SortOracle.gen isValue_genValue hρ hf hfne hB hg hgne hC hfd
    hgd hcs hvar o hi hx

/-- **Every execution of a composite, star by star, for per-star arrows** (support; ledger S0.exec):
`composite_execution_stars_perStar_at` at the generated types, with their sort oracle
`SortOracle.gen`, the code of their sorts `SortCode.gen` and their values `genValue`. -/
theorem composite_execution_stars_perStar (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated) (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o')
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, [])))) :
    (∀ o : E.Occurrence, ∃ (k j : Nat) (sf sg : RawStar signature)
      (v₀ v₂ : Fin (rep o).graph.vertexCount), f k = some sf ∧ g j = some sg ∧
      (rep o).map.vertex v₀ = 4 * k ∧ (rep o).map.vertex v₂ = 2 * j + 1 ∧
      StarShape (rootSite 0) [rootSite 1] (E.starAt o) ∧
      (∀ w, StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
          (E.starAt o) w ↔
        ∃ y, StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
            (pairValues (w 0) y) ∧
          StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
            (pairValues y (w 1)))) ∧
    ∀ (o o' : E.Occurrence) (k j : Nat) (v₀ v₂ : Fin (rep o).graph.vertexCount)
      (v₀' v₂' : Fin (rep o').graph.vertexCount), (rep o).map.vertex v₀ = 4 * k →
      (rep o).map.vertex v₂ = 2 * j + 1 → (rep o').map.vertex v₀' = 4 * k →
      (rep o').map.vertex v₂' = 2 * j + 1 → o = o' :=
  composite_execution_stars_perStar_at SortOracle.gen SortCode.gen isValue_genValue hρ hA hf hfne hB
    hg hgne hC hcs hiso hvar

/-- **Two stars with a common value key an occurrence of every execution, for per-star arrows**
(support; ledger S0.exec): `composite_exists_occurrence_perStar_at` at the generated types. -/
theorem composite_exists_occurrence_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hcov : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated →
      ∃ o, δ.IsoRel (rep o))
    {k j : Nat} (hk : (f k).isSome = true) (hj : (g j).isSome = true) {y : Term signature}
    {θf θg : Nat → Term signature}
    (hθf : ∀ q t, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      Term.subst θf t = y)
    (hθg : ∀ q u, g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u) →
      Term.subst θg u = y) :
    ∃ (o : E.Occurrence) (v₀ v₂ : Fin (rep o).graph.vertexCount),
      (rep o).map.vertex v₀ = 4 * k ∧ (rep o).map.vertex v₂ = 2 * j + 1 :=
  composite_exists_occurrence_perStar_at hρ hf hfne hg hgne hcs hcov hk hj hθf hθg

/-- **Nothing is frozen in a composite's executions, for per-star arrows** (generated; ledger
G1.comp, given S0.*, S1.wire; H report l. 189; VH report l. 105; TFb report l. 377, "0 frozen
rays"): the executions of the wired cut, frozen at its cut sites, are exactly its executions with
no freezing. `composite_nothing_frozen_perStar_at` at the generated types, with their sort oracle
`SortOracle.gen` and their values `genValue`. -/
theorem composite_nothing_frozen_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true)
    (E : RawConstellation signature) :
    WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E ↔
      IsExecution DualD (fun _ => False)
        (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g)) E :=
  composite_nothing_frozen_perStar_at SortOracle.gen isValue_genValue hρ hf hfne hB hg hgne E

/-- **Every correct saturated diagram of a composite follows the choice of its two stars** (support;
ledger S0.exec): `composite_cover_at` at the generated types. -/
theorem composite_cover (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true) {M N : Nat}
    (hM : f.SupportBelow M) (hN : g.SupportBelow N)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hδ : δ.CorrectSaturated) :
    ∃ m, (m < M * N ∧ (f (m / N)).isSome = true ∧ (g (m % N)).isSome = true ∧
        ∃ θ, (compositeChain hρ hA hf hfne hB hg hgne).ChainSolves θ (compositeChoice N m)) ∧
      ∀ v, δ.map.vertex v =
        compositeChoice N m ((compositeChain hρ hA hf hfne hB hg hgne).slot (δ.map.vertex v)) :=
  composite_cover_at hρ hA hf hfne hB hg hgne hM hN hδ

/-- **A composite's cut has an execution** (support; ledger S0.exec), under `HMGU`:
`composite_exists_execution_at` at the generated types. -/
theorem composite_exists_execution (hMGU : HMGU) (hρ : CompositeRelocations ρ₀ ρ₁)
    (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g)
    (hgne : ∃ j, (g j).isSome = true) :
    ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E :=
  composite_exists_execution_at hMGU hρ hA hf hfne hB hg hgne

/-- **The variables of every execution of a composite** (support; ledger S0.sequent; VH report l.
102, "The composite is again determinate"): `composite_execution_vars_at` at the generated types,
with their sort oracle `SortOracle.gen` and their values `genValue`. -/
theorem composite_execution_vars (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) (hfd : Determinate (arrowLocation κ a b) (arrowPlacement a b) f)
    (hgd : Determinate (arrowLocation κ b c) (arrowPlacement b c) g)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))))
    (o : E.Occurrence) {i : Fin (E.starAt o).1} {t : Term signature}
    (hi : (E.starAt o).2 i = LocalisedStellar.siteRay false (rootSite 1) t) {x : Nat}
    (hx : t.HasVar x) :
    ∃ i' π, (E.starAt o).2 i' = LocalisedStellar.siteRay true (rootSite 0) π ∧ π.HasVar x :=
  composite_execution_vars_at SortOracle.gen isValue_genValue hρ hA hf hfne hB hg hgne hC hfd hgd
    hcs hvar o hi hx

/-- **Every execution of a composite, star by star** (support; ledger S0.exec):
`composite_execution_stars_at` at the generated types, with their sort oracle `SortOracle.gen`, the
code of their sorts `SortCode.gen` and their values `genValue`. -/
theorem composite_execution_stars (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    (hC : κ c = some C) {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated) (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o')
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, [])))) :
    (∀ o : E.Occurrence, ∃ (k j : Nat) (sf sg : RawStar signature)
      (v₀ v₂ : Fin (rep o).graph.vertexCount), f k = some sf ∧ g j = some sg ∧
      (rep o).map.vertex v₀ = 4 * k ∧ (rep o).map.vertex v₂ = 2 * j + 1 ∧
      StarShape (rootSite 0) [rootSite 1] (E.starAt o) ∧
      (∀ w, StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
          (E.starAt o) w ↔
        ∃ y, StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
            (pairValues (w 0) y) ∧
          StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
            (pairValues y (w 1)))) ∧
    ∀ (o o' : E.Occurrence) (k j : Nat) (v₀ v₂ : Fin (rep o).graph.vertexCount)
      (v₀' v₂' : Fin (rep o').graph.vertexCount), (rep o).map.vertex v₀ = 4 * k →
      (rep o).map.vertex v₂ = 2 * j + 1 → (rep o').map.vertex v₀' = 4 * k →
      (rep o').map.vertex v₂' = 2 * j + 1 → o = o' :=
  composite_execution_stars_at SortOracle.gen SortCode.gen isValue_genValue hρ hA hf hfne hB hg hgne
    hC hcs hiso hvar

/-- **Two stars with a common value key an occurrence of every execution** (support; ledger
S0.exec): `composite_exists_occurrence_at` at the generated types. -/
theorem composite_exists_occurrence (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hcov : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated →
      ∃ o, δ.IsoRel (rep o))
    {k j : Nat} (hk : (f k).isSome = true) (hj : (g j).isSome = true) {y : Term signature}
    {θf θg : Nat → Term signature}
    (hθf : ∀ q t, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      Term.subst θf t = y)
    (hθg : ∀ q u, g.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u) →
      Term.subst θg u = y) :
    ∃ (o : E.Occurrence) (v₀ v₂ : Fin (rep o).graph.vertexCount),
      (rep o).map.vertex v₀ = 4 * k ∧ (rep o).map.vertex v₂ = 2 * j + 1 :=
  composite_exists_occurrence_at hρ hA hf hfne hB hg hgne hcs hcov hk hj hθf hθg

/-- **Nothing is frozen in a composite's executions** (generated; ledger G1.comp, given S0.*,
S1.wire; H report l. 189; VH report l. 105; TFb report l. 377, "0 frozen rays"): the executions of
the wired cut, frozen at its cut sites, are exactly its executions with no freezing.
`composite_nothing_frozen_at` at the generated types, with their sort oracle `SortOracle.gen` and
their values `genValue`. -/
theorem composite_nothing_frozen (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true)
    (E : RawConstellation signature) :
    WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E ↔
      IsExecution DualD (fun _ => False)
        (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g)) E :=
  composite_nothing_frozen_at SortOracle.gen isValue_genValue hρ hA hf hfne hB hg hgne E

/-- **A correct saturated diagram of a composite passes through a solvable pair** (support; ledger
S0.exec): `composite_solvablePair_perStar_at` at the generated types. -/
theorem composite_solvablePair_perStar (hρ : CompositeRelocations ρ₀ ρ₁)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hδ : δ.CorrectSaturated) {v₀ v₂ : Fin δ.graph.vertexCount} {k j : Nat}
    (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₂ : δ.map.vertex v₂ = 2 * j + 1) :
    SolvablePair f g k j :=
  composite_solvablePair_perStar_at hρ hf hfne hg hgne hδ hv₀ hv₂

/-- **A solvable pair is a pair of stars that meet at a closed sorted intermediate value, for
per-star arrows** (support; ledger S0.exec; the review of #503: "Prove the closed sorted
intermediate-value characterization of SolvablePair"; HD3a, issuecomment-7327598315, the compatible
key at `n = 2`: "∃ x_0,...,x_n of their respective sorts, ∀i R_{i,k_i}(x_{i-1},x_i)"): at the
generated types, the star `k` of `f : A → B` and the star `j` of `g : B → C` form a solvable pair
exactly when some closed value `y` of `B` is output by the star `k`, from some input, and admitted
by the star `j`, to some output, each a tuple of the star's relation (`StarJointRel`). The
intermediate value need not be unique, and an occurrence does not count it
(`CaseTyped.OccurrenceCalibration`). Of the sorts only `κ b` is read.
`solvablePair_iff_intermediateValue_at` at the generated types, with their sort oracle
`SortOracle.gen` and their values `genValue`. -/
theorem solvablePair_iff_intermediateValue (hB : κ b = some B) (hf : PerStarArrow κ a b f)
    (hg : PerStarArrow κ b c g) {k j : Nat} :
    SolvablePair f g k j ↔ ∃ sf sg, f k = some sf ∧ g j = some sg ∧
      ∃ y, IsValue genSignature B y ∧
        (∃ x, StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
          (pairValues x y)) ∧
        ∃ z, StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
          (pairValues y z) :=
  solvablePair_iff_intermediateValue_at SortOracle.gen isValue_genValue hB hf hg

/-- **Every execution of a composite of per-star arrows: its occurrences are the solvable pairs**
(support; ledger S0.exec; HD4e, issuecomment-7327782545: "For any such execution p;M, per-output-
star joint relation is the existential join of its factor-star relations, and each compatible pair
occurs once"): for every representative and principal solution that `IsExecution` admits, the pair
of the star of `f` and the star of `g` that an occurrence's class passes through is a bijection
from the occurrences onto the solvable pairs (`SolvablePair`), and each occurrence's relation is
the existential join of its pair's two star relations. Actual occurrences are counted. No split
condition on `f` or `g`, and no functionality. `composite_execution_pairs_perStar_at` at the
generated types, with their sort oracle `SortOracle.gen`, the code of their sorts `SortCode.gen` and
their values `genValue`. -/
theorem composite_execution_pairs_perStar (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true) (hC : κ c = some C)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated) (hiso : ∀ o o', (rep o).IsoRel (rep o') → o = o')
    (hcov : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated →
      ∃ o, δ.IsoRel (rep o))
    (hvar : ∀ o, ∃ u : ScopedEquation.PrincipalFamilySolution (rep o).equation,
      (E.starAt o).Variant ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, [])))) :
    ∃ pair : E.Occurrence → Nat × Nat,
      (∀ o, ∃ v₀ v₂ : Fin (rep o).graph.vertexCount,
        (rep o).map.vertex v₀ = 4 * (pair o).1 ∧ (rep o).map.vertex v₂ = 2 * (pair o).2 + 1) ∧
      (∀ o o', pair o = pair o' → o = o') ∧
      (∀ k j, SolvablePair f g k j ↔ ∃ o, pair o = (k, j)) ∧
      ∀ o, ∃ sf sg, f (pair o).1 = some sf ∧ g (pair o).2 = some sg ∧
        StarShape (rootSite 0) [rootSite 1] (E.starAt o) ∧
        ∀ w, StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
            (E.starAt o) w ↔
          ∃ y, StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
              (pairValues (w 0) y) ∧
            StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
              (pairValues y (w 1)) :=
  composite_execution_pairs_perStar_at SortOracle.gen SortCode.gen isValue_genValue hρ hA hf hfne hB
    hg hgne hC hcs hiso hcov hvar

/-- **A composite of per-star arrows is a per-star arrow, with relation `R_g ∘ R_f`** (generated;
ledger G1.comp, given S0.*, S1.wire; HD4e, issuecomment-7327782545): for per-star arrows
`f : A → B` and `g : B → C` between generated types, with a star each, every execution of the wired
cut, for every representative and principal solution that `IsExecution` admits, is a per-star arrow
`A → C` whose relation is `R_g ∘ R_f`. Not claimed: that the composite is R_c-shaped (its guards may
overlap, as `CaseTyped.PerStarCalibration` shows), exhaustive, or a member.
`composite_execution_perStarArrow_at` at the generated types, with their sort oracle
`SortOracle.gen`, the code of their sorts `SortCode.gen` and their values `genValue`. -/
theorem composite_execution_perStarArrow (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A)
    (hb : κ b = some B) (hc : κ c = some C) (hf : PerStarArrow κ a b f)
    (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) :
    PerStarArrow κ a c E ∧
      ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z :=
  composite_execution_perStarArrow_at SortOracle.gen SortCode.gen isValue_genValue hρ ha hb hc hf
    hfne hg hgne hE

/-- **Composition of per-star arrows, operationally** (generated; ledger G1.comp, given S0.*,
S1.wire, with L.hMGU for existence; HD4e, issuecomment-7327782545, the "stronger operational cut
target": "extend #496's per-star geometry/grounding/actualisation lemmas from RcShaped factors to
merely finite typed per-star ArrowShape … with no split disjointness on M … Under HMGU existence by
SiteChain keyed by solvable pairs. For any such execution p;M, per-output-star joint relation is the
existential join of its factor-star relations, and each compatible pair occurs once"): for
per-star arrows `f : A → B` and `g : B → C` between generated types, with a star each,
- *existence*: with principal unifiers, for every choice of relocations of the composite, the wired
  cut has an execution;
- for *every* composite `E` (`CompositeExecution`): `E` is a per-star arrow `A → C` whose relation
  is `R_g ∘ R_f`; its occurrences correspond one to one to the solvable pairs of a star of `f` and a
  star of `g` (`SolvablePair`), and each occurrence's star relation is the existential join of its
  pair's two star relations.
`HMGU` is a hypothesis of existence only, kept apart, so that nothing holds by vacuity.
`composite_perStarArrows_at` at the generated types, with their sort oracle `SortOracle.gen`, the
code of their sorts `SortCode.gen` and their values `genValue`. -/
theorem composite_perStarArrows (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true) :
    (HMGU → ∀ σ₀ σ₁ : SiteRelocation, CompositeRelocations σ₀ σ₁ →
      ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (σ₀.relocate f) (σ₁.relocate g) E) ∧
    ∀ E, CompositeExecution b f g E →
      PerStarArrow κ a c E ∧
      (∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z) ∧
      ∃ pair : E.Occurrence → Nat × Nat, (∀ o o', pair o = pair o' → o = o') ∧
        (∀ k j, SolvablePair f g k j ↔ ∃ o, pair o = (k, j)) ∧
        ∀ o, ∃ sf sg, f (pair o).1 = some sf ∧ g (pair o).2 = some sg ∧
          ∀ w, StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
              (E.starAt o) w ↔
            ∃ y, StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] sf
                (pairValues (w 0) y) ∧
              StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1] sg
                (pairValues y (w 1)) :=
  composite_perStarArrows_at SortOracle.gen SortCode.gen isValue_genValue ha hb hc hf hfne hg hgne

/-- **Lemma A without determinacy** (generated; ledger G1.comp, given S0.*, S1.wire; H's T3, H
report ll. 258–271; VH report §1.2; VDT report l. 214 and repair R6, l. 296; DT report l. 332): for
R_c-shaped members `f : A → B` and `g : B → C` between generated types with `R_f` functional, and
relocations of the composite, every execution of the wired cut, for every representative and
principal solution that `IsExecution` admits, is an R_c-shaped member of `⊢ A^⊥, C` whose relation
is `R_g ∘ R_f`. No principal unifiers are assumed. `composite_execution_shaped_at` at the generated
types, with their sort oracle `SortOracle.gen`, the code of their sorts `SortCode.gen` and their
values `genValue`. -/
theorem composite_execution_shaped (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A)
    (hb : κ b = some B) (hc : κ c = some C) (hfs : RcShaped κ (arrowPlacement a b) f)
    (hfm : arrowSequent κ a b f)
    (hffun : ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
      ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y')
    (hgs : RcShaped κ (arrowPlacement b c) g) (hgm : arrowSequent κ b c g)
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) :
    RcShaped κ (arrowPlacement a c) E ∧ arrowSequent κ a c E ∧
      ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z :=
  composite_execution_shaped_at SortOracle.gen SortCode.gen isValue_genValue hρ ha hb hc hfs hfm
    hffun hgs hgm hE

/-- **Lemma A, for every execution of a composite** (generated; ledger G1.comp, given S0.*, S1.wire;
H's T3, H report ll. 258–271; VH report §1.2; TFb report ll. 376–379; VDT report l. 214 and repair
R6, l. 296; DT report l. 332): for case-defined `f : A → B` and `g : B → C` between generated types
and relocations of the composite, every execution of the wired cut, for every representative and
principal solution that `IsExecution` admits, is a case-defined arrow `A → C` whose relation is
`R_g ∘ R_f`. No principal unifiers are assumed. `composite_execution_at` at the generated types,
with their sort oracle `SortOracle.gen`, the code of their sorts `SortCode.gen` and their values
`genValue`. -/
theorem composite_execution (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A)
    (hb : κ b = some B) (hc : κ c = some C) (hf : CaseArrow κ a b f) (hg : CaseArrow κ b c g)
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) :
    CaseArrow κ a c E ∧
      ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z :=
  composite_execution_at SortOracle.gen SortCode.gen isValue_genValue hρ ha hb hc hf hg hE

/-- **Composition on the classes of the members satisfying the copy law** (generated; ledger
G1.comp, given S0.*, S1.wire; DT report §1.10, ll. 330–332: "M_c^gen(A,B) = {members satisfying the
copy law}/≃_c. Composition by execution is well defined on these classes"; VDT report l. 214, "360
pairs of copy-satisfying members, 217 of them with one-value fresh variables. Each composite is a
valid split, finite, with nothing frozen, and R_{g∘f} = R_g∘R_f", and repair R6, l. 296): for
R_c-shaped members `f : A → B` and `g : B → C` between generated types whose relations are
functional (the copy law, by `copyLaw_holds`), every composite `E` of `f` and `g`
- is an R_c-shaped member of `⊢ A^⊥, C` with relation `R_g ∘ R_f`;
- and is `≃_c` to every composite of case-defined arrows `f₁ ≃_c f` and `g₁ ≃_c g`, which exist,
  `f°` and `g°` among them (DT's admissible partner).
`E` itself need not be determinate: a fresh output variable of a one-value type may pass through.
Every member is R_c-shaped (D1-a), and `composite_functionalMembers` drops the shape hypotheses.
`composite_copyMembers_at` at the generated types, with their sort oracle `SortOracle.gen`, the code
of their sorts `SortCode.gen`, their values `genValue` and their exact classifier `unitLike`
(`oneValueSort_iff_unitLike`). -/
theorem composite_copyMembers (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A)
    (hb : κ b = some B) (hc : κ c = some C) (hfs : RcShaped κ (arrowPlacement a b) f)
    (hfm : arrowSequent κ a b f)
    (hffun : ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
      ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y')
    (hgs : RcShaped κ (arrowPlacement b c) g) (hgm : arrowSequent κ b c g)
    (hgfun : ∀ y z z', ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z →
      ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z' → z = z')
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) :
    RcShaped κ (arrowPlacement a c) E ∧ arrowSequent κ a c E ∧
      (∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z) ∧
      (∃ f₁, CaseArrow κ a b f₁ ∧ EquivC (arrowLocation κ a b) f f₁) ∧
      (∃ g₁, CaseArrow κ b c g₁ ∧ EquivC (arrowLocation κ b c) g g₁) ∧
      ∀ f₁ g₁ E₁, CaseArrow κ a b f₁ → CaseArrow κ b c g₁ → EquivC (arrowLocation κ a b) f f₁ →
        EquivC (arrowLocation κ b c) g g₁ → CompositeExecution b f₁ g₁ E₁ →
        EquivC (arrowLocation κ a c) E E₁ :=
  composite_copyMembers_at SortOracle.gen SortCode.gen isValue_genValue oneValueSort_iff_unitLike hρ
    ha hb hc hfs hfm hffun hgs hgm hgfun hE

/-- **Composition of the members whose relations are functional** (generated; ledger G1.comp,
given S0.* and S1.wire, with L.hMGU for existence; DT report §1.10, ll. 330–332, "Composition by
execution is well defined on these classes"; VDT report l. 214, and repair R6, l. 296; the review
of #496: "State the combined public corollary for all functional members (using #494): existence
under HMGU, membership, functional output relation, and congruence for arbitrary
representatives"): for members `f : A → B` and `g : B → C` of the arrows' sequents, between
generated types, whose relations are functional,
- *existence*: with principal unifiers, for every choice of relocations of the composite, the
  wired cut has an execution (`composite_exists_execution`, which asks only R_c-shaped non-empty
  factors);
- *membership*: every composite `E` is a member of `⊢ A^⊥, C`, with relation `R_g ∘ R_f`
  (`composite_execution_shaped`), which is functional, two functional relations composing to one;
- *congruence for arbitrary representatives*: for any `f' ≃_c f` and `g' ≃_c g`, every composite
  of `f'` and `g'` is `≃_c` to every composite of `f` and `g`. `f'` and `g'` are members, by the
  sequent's tests (`arrowSequent_of_equivC`), with the relations of `f` and `g` (D1-b), so their
  relations are functional too, and their composites have the relation `R_g ∘ R_f`.

D1-a (`rcShaped_of_arrowSequent`, #494) gives the shape that Lemma A without determinacy and
`composite_exists_execution` ask, and a member has a star (`exists_occurs_of_rcShaped`). `HMGU` is
a hypothesis of existence only, kept explicit; membership and congruence hold of every execution
that there is. Composition stays operational: every composite is an execution of the wired cut,
and `R_g ∘ R_f` describes it, without replacing it. `composite_functionalMembers_at` at the
generated types, with their sort oracle `SortOracle.gen`, the code of their sorts `SortCode.gen` and
their values `genValue`. -/
theorem composite_functionalMembers (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    (hfm : arrowSequent κ a b f)
    (hffun : ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
      ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y')
    (hgm : arrowSequent κ b c g)
    (hgfun : ∀ y z z', ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z →
      ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z' → z = z') :
    (HMGU → ∀ σ₀ σ₁ : SiteRelocation, CompositeRelocations σ₀ σ₁ →
      ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (σ₀.relocate f) (σ₁.relocate g) E) ∧
    (∀ E, CompositeExecution b f g E → arrowSequent κ a c E ∧
      (∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
          ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z) ∧
      ∀ x z z', ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z →
        ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z' → z = z') ∧
    ∀ f' g' E E', EquivC (arrowLocation κ a b) f f' → EquivC (arrowLocation κ b c) g g' →
      CompositeExecution b f g E → CompositeExecution b f' g' E' →
      EquivC (arrowLocation κ a c) E E' :=
  composite_functionalMembers_at SortOracle.gen SortCode.gen isValue_genValue ha hb hc hfm hffun
    hgm hgfun

end Executions

/-! ## The identity `[+i(x), −o(x)]`

Its constellation and its rays, which read no sort; then its typing, that it is a case-defined
arrow, and its relation, over a sort signature and at the generated types. -/

section Identity

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a : Nat}
  {A : CaseSort genSignature.Base}

/-- **`Fixtures.idArrow` is the identity written out in `compositionUnits`** (support; ledger
S0.sequent), by definition. -/
theorem idArrow_eq_listStar : Fixtures.idArrow = RawConstellation.ofList [listStar
    [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) X]] :=
  rfl

theorem idArrow_apply {k : Nat} {s : RawStar signature} (h : Fixtures.idArrow k = some s) :
    k = 0 ∧ s = listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) X] := by
  rw [idArrow_eq_listStar] at h
  match k, h with
  | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
  | k + 1, h => simp [RawConstellation.ofList] at h

theorem rayRef_idArrow {k p : Nat} {x : Term signature} (h : Fixtures.idArrow.rayRef k p = some x) :
    k = 0 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) X) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) X)) := by
  rw [idArrow_eq_listStar, rayRef_ofList_listStar] at h
  by_cases hk : k = 0
  · rw [ite_eq_left hk] at h
    refine ⟨hk, ?_⟩
    match p, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    | n + 2, h => simp at h
  · rw [ite_eq_right hk] at h
    cases h

end Identity

/-! ### The identity, over a sort signature

Its typing asks the sort of its variable inhabited (`idArrow_typed_at`); that it is a case-defined
arrow reads IC6 over a signature, so a value of each sort (`caseArrow_idArrow_at`); and its relation
is the diagonal over any signature, with no datum (`arrowRel_idArrow_at`): a value of the diagonal
witnesses the sort's inhabitedness. -/

section IdentityAt

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}
  {κ : Nat → Option (CaseSort S.Base)} {a : Nat} {A : CaseSort S.Base}

/-- **The identity's star is typed, over a sort signature**, its variable at `A` (support; ledger
S0.universe), when `A` is inhabited: Z2 asks it of the variable's sort. `idArrow_typed` is its
instance at the generated types. -/
theorem idArrow_typed_at (ha : κ a = some A) (hinhA : SortInhabited S A) :
    ∀ j, RayTyped S (arrowLocation κ a a) (fun y => if y = 0 then some A else none)
      ((listStar [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (rootSite 1) X]).2 j)
  | ⟨0, _⟩ => .inl ⟨true, rootSite 0, X, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨A, arrowLocation_sortAt_input.trans ha, inT_X hinhA⟩⟩
  | ⟨1, _⟩ => .inl ⟨false, rootSite 1, X, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨A, arrowLocation_sortAt_output.trans ha, inT_X hinhA⟩⟩
  | ⟨n + 2, h⟩ => absurd h (by simp [listStar])

/-- **The identity is a case-defined arrow `A → A`, over a sort signature** (generated; ledger
G1.comp, given S0.*): one star, R_c-shaped (`rcShaped_of_arrowShape`), determinate, its one variable
being its input, and exhaustive, so a member (IC6 on R_c-shaped arrows). `caseArrow_idArrow` is its
instance at the generated types. -/
theorem caseArrow_idArrow_at (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A) :
    CaseArrow κ a a Fixtures.idArrow := by
  have hoccurs : ∀ {k}, Occurs Fixtures.idArrow k → k = 0 := fun {k} hk => by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    exact (idArrow_apply hs).1
  have h00 : Fixtures.idArrow.rayRef 0 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) X) := by
    rw [idArrow_eq_listStar, rayRef_ofList_listStar]
    rfl
  have h01 : Fixtures.idArrow.rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) X) := by
    rw [idArrow_eq_listStar, rayRef_ofList_listStar]
    rfl
  have hshape : ArrowShape (rootSite 0) (rootSite 1) Fixtures.idArrow :=
    ⟨fun {k p c ℓ u} h => by
        rcases (rayRef_idArrow h).2 with ⟨-, he⟩ | ⟨-, he⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inl ⟨rfl, rfl⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inr ⟨rfl, rfl⟩,
      fun k hk => by
        obtain rfl := hoccurs hk
        exact ⟨0, X, h00⟩,
      fun k hk => by
        obtain rfl := hoccurs hk
        exact ⟨1, X, h01⟩,
      fun {k p p' c ℓ u u'} h h' => by
        rcases (rayRef_idArrow h).2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
          rcases (rayRef_idArrow h').2 with ⟨rfl, he'⟩ | ⟨rfl, he'⟩
        · rfl
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · rfl⟩
  have htyped : Typed S (arrowLocation κ a a) Fixtures.idArrow := fun k s hs => by
    obtain ⟨rfl, rfl⟩ := idArrow_apply hs
    exact ⟨_, idArrow_typed_at ha ⟨d A, hd A⟩⟩
  have hshaped : RcShaped κ (arrowPlacement a a) Fixtures.idArrow :=
    rcShaped_of_arrowShape ha ha hshape htyped ⟨1, fun k hk => by rw [hoccurs hk]; decide⟩
      ⟨0, rfl⟩ fun hne h h' => absurd ((rayRef_idArrow h).1.trans (rayRef_idArrow h').1.symm) hne
  have hdet : Determinate (arrowLocation κ a a) (arrowPlacement a a) Fixtures.idArrow := by
    intro k s hs Γ' _ x τ i _ hxi
    obtain ⟨rfl, rfl⟩ := idArrow_apply hs
    refine ⟨⟨0, by simp [listStar]⟩, rootSite 0, X, inputSite_arrow_iff.mpr rfl, rfl, ?_⟩
    match i, hxi with
    | ⟨0, _⟩, hxi =>
        obtain ⟨_, h⟩ := hxi
        exact h
    | ⟨1, _⟩, hxi =>
        obtain ⟨_, h⟩ := hxi
        exact h
    | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])
  refine ⟨⟨hshaped, hdet⟩, (arrowSequent_iff_exhaustiveAt_at hd ha ha hshaped).mpr fun v hv => ?_⟩
  refine ⟨0, _, fun y => if y = 0 then some A else none, ⟨0, by simp [listStar]⟩, X, rfl,
    idArrow_typed_at ha ⟨d A, hd A⟩, rfl, fun _ => v, fun y s hy => ?_, rfl⟩
  by_cases hy0 : y = 0
  · rw [hy0] at hy
    cases hy
    exact hv
  · simp [hy0] at hy

/-- **The identity's relation is the diagonal of `A`'s values, over a sort signature** (generated;
ledger G1.rel, given S0.*). `arrowRel_idArrow` is its instance at the generated types. -/
theorem arrowRel_idArrow_at (ha : κ a = some A) {x y : Term signature} :
    ArrowRel S (arrowLocation κ a a) (rootSite 0) (rootSite 1) Fixtures.idArrow x y ↔
      x = y ∧ IsValue S A x := by
  constructor
  · intro h
    have hv := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans ha) h).1
    obtain ⟨k, s, Γ, hs, -, p, q, π, t, hp, hq, σ, -, hπ, ht⟩ := h
    obtain ⟨rfl, rfl⟩ := idArrow_apply hs
    have hπX : π = X := by
      match p, hp with
      | ⟨0, _⟩, hp => exact ((LocalisedStellar.siteRay_inj hp).2.2).symm
      | ⟨1, _⟩, hp => exact absurd (LocalisedStellar.siteRay_inj hp).1 (by decide)
      | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])
    have htX : t = X := by
      match q, hq with
      | ⟨0, _⟩, hq => exact absurd (LocalisedStellar.siteRay_inj hq).1 (by decide)
      | ⟨1, _⟩, hq => exact ((LocalisedStellar.siteRay_inj hq).2.2).symm
      | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])
    subst hπX htX
    exact ⟨hπ.symm.trans ht, hv⟩
  · rintro ⟨rfl, hv⟩
    refine ⟨0, _, fun y => if y = 0 then some A else none, rfl, idArrow_typed_at ha ⟨x, hv⟩,
      ⟨0, by simp [listStar]⟩, ⟨1, by simp [listStar]⟩, X, X, rfl, rfl, fun _ => x,
      fun y s hy => ?_, rfl, rfl⟩
    by_cases hy0 : y = 0
    · rw [hy0] at hy
      cases hy
      exact hv
    · simp [hy0] at hy

end IdentityAt

/-! ### The identity at the generated types

The base's statements, unchanged, as instances of the general forms above. -/

section Identity

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a : Nat}
  {A : CaseSort genSignature.Base}

/-- **The identity's star is typed**, its variable at `A` (support; ledger S0.universe):
`idArrow_typed_at` at the generated types, which are inhabited (`sortInhabited_gen`). -/
theorem idArrow_typed (ha : κ a = some A) :
    ∀ j, RayTyped genSignature (arrowLocation κ a a) (fun y => if y = 0 then some A else none)
      ((listStar [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (rootSite 1) X]).2 j) :=
  idArrow_typed_at ha (sortInhabited_gen A)

/-- **The identity is a case-defined arrow `A → A`** (generated; ledger G1.comp, given S0.*):
`caseArrow_idArrow_at` at the generated types, with their values `genValue`. -/
theorem caseArrow_idArrow (ha : κ a = some A) : CaseArrow κ a a Fixtures.idArrow :=
  caseArrow_idArrow_at isValue_genValue ha

/-- **The identity's relation is the diagonal of `A`'s values** (generated; ledger G1.rel, given
S0.*): `arrowRel_idArrow_at` at the generated types. -/
theorem arrowRel_idArrow (ha : κ a = some A) {x y : Term signature} :
    ArrowRel genSignature (arrowLocation κ a a) (rootSite 0) (rootSite 1) Fixtures.idArrow x y ↔
      x = y ∧ IsValue genSignature A x :=
  arrowRel_idArrow_at ha

end Identity

/-! ## The targets, over a sort signature

`CaseTyped.Targets` states the five composition targets at the generated types. Each is proved here
over any sort signature `S` with a sort oracle `O`, a code of its sorts `K` and a value `d s` of
each sort, as the statement that `CaseTyped.Naturals.Targets` names `…At S`; the base does not
import the naturals, so the statements are written out. `HMGU` is a hypothesis of
`compositionExecutions_at`'s existence clause only. The targets' proofs follow, as the instances at
the generated types. -/

section TargetsAt

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **D-3's non-vacuity, over a sort signature** (generated; ledger G1.comp, given S0.*, S1.wire,
L.hMGU): `compositionExecutions` with `S` for `genSignature`, the statement that
`CaseTyped.Naturals.Targets` names `compositionExecutionsAt S`. R00's relocations `rootOut` and
`rootIn`; an execution for every choice of relocations (`composite_exists_execution_at`, the one
clause that reads `HMGU`); and every composite in the members' universe, being a case-defined arrow
(`composite_execution_at`). `compositionExecutions_holds` is its instance at the generated types. -/
theorem compositionExecutions_at (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) :
    HMGU → ∀ (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat)
      (A B C : CaseSort S.Base), κ a = some A → κ b = some B → κ c = some C →
      ∀ f g, CaseArrow κ a b f → CaseArrow κ b c g →
        (∃ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁) ∧
        (∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
          ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E) ∧
        ∀ E, CompositeExecution b f g E → MemberUniverse (arrowLocation κ a c) E := by
  intro hMGU κ a b c A B C ha hb hc f g hf hg
  have hfs := hf.1.toRcShaped
  have hgs := hg.1.toRcShaped
  refine ⟨⟨LocalisedStellar.rootOut, LocalisedStellar.rootIn, compositeRelocations_root⟩,
    fun ρ₀ ρ₁ hρ =>
    composite_exists_execution_at hMGU hρ ha hfs (exists_occurs_of_rcShaped hfs) hb hgs
      (exists_occurs_of_rcShaped hgs), fun E ⟨ρ₀, ρ₁, hρ, hE⟩ => ?_⟩
  have hcase := (composite_execution_at O K hd hρ ha hb hc hf hg hE).1
  exact ⟨hcase.1.typed, hcase.1.support⟩

/-- **Lemma A for case-defined arrows, over a sort signature** (generated; ledger G1.comp, given
S0.*, S1.wire): `compositionLemmaA` with `S` for `genSignature`, the statement that
`CaseTyped.Naturals.Targets` names `compositionLemmaAAt S`. Nothing is frozen
(`composite_nothing_frozen_at`), and every composite is a case-defined arrow with relation
`R_g ∘ R_f` (`composite_execution_at`). No principal unifiers. `compositionLemmaA_holds` is its
instance at the generated types. -/
theorem compositionLemmaA_at (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s)) :
    ∀ (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat)
      (A B C : CaseSort S.Base), κ a = some A → κ b = some B → κ c = some C →
      ∀ f g, CaseArrow κ a b f → CaseArrow κ b c g →
        (∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ → ∀ E,
          WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E ↔
            IsExecution DualD (fun _ => False)
              (cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g)) E) ∧
        ∀ E, CompositeExecution b f g E → CaseArrow κ a c E ∧
          ∀ x z, ArrowRel S (arrowLocation κ a c) (rootSite 0) (rootSite 1) E x z ↔
            ∃ y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ∧
              ArrowRel S (arrowLocation κ b c) (rootSite 0) (rootSite 1) g y z := by
  intro κ a b c A B C ha hb hc f g hf hg
  have hfs := hf.1.toRcShaped
  have hgs := hg.1.toRcShaped
  exact ⟨fun ρ₀ ρ₁ hρ E => composite_nothing_frozen_at O hd hρ ha hfs
      (exists_occurs_of_rcShaped hfs) hb hgs (exists_occurs_of_rcShaped hgs) E,
    fun E ⟨ρ₀, ρ₁, hρ, hE⟩ => composite_execution_at O K hd hρ ha hb hc hf hg hE⟩

/-- **`≃_c` is a congruence for composition, over a sort signature** (generated; ledger G1.comp,
given S0.*, S1.wire): `compositionCongr` with `S` for `genSignature`, the statement that
`CaseTyped.Naturals.Targets` names `compositionCongrAt S`. The composites are case-defined arrows
with relations `R_g ∘ R_f` and `R_g' ∘ R_f'` (Lemma A, `composite_execution_at`); D1-b
(`equivC_iff_arrowRel`) turns `f ≃_c f'` and `g ≃_c g'` into equal relations, so the composites'
relations are equal, and D1-b again turns that into `≃_c`. `compositionCongr_holds` is its instance
at the generated types. -/
theorem compositionCongr_at (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s)) :
    ∀ (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat)
      (A B C : CaseSort S.Base), κ a = some A → κ b = some B → κ c = some C →
      ∀ f f' g g', CaseArrow κ a b f → CaseArrow κ a b f' → CaseArrow κ b c g →
        CaseArrow κ b c g' → EquivC (arrowLocation κ a b) f f' →
        EquivC (arrowLocation κ b c) g g' →
        ∀ E E', CompositeExecution b f g E → CompositeExecution b f' g' E' →
          EquivC (arrowLocation κ a c) E E' := by
  intro κ a b c A B C ha hb hc f f' g g' hf hf' hg hg' hff' hgg' E E' ⟨ρ₀, ρ₁, hρ, hE⟩
    ⟨ρ₀', ρ₁', hρ', hE'⟩
  obtain ⟨hEc, hErel⟩ := composite_execution_at O K hd hρ ha hb hc hf hg hE
  obtain ⟨hE'c, hE'rel⟩ := composite_execution_at O K hd hρ' ha hb hc hf' hg' hE'
  have hfr := (equivC_iff_arrowRel O ha hb hf.1.toRcShaped hf'.1.toRcShaped
    (exists_occurs_of_rcShaped hf.1.toRcShaped) (exists_occurs_of_rcShaped hf'.1.toRcShaped)).mp
    hff'
  have hgr := (equivC_iff_arrowRel O hb hc hg.1.toRcShaped hg'.1.toRcShaped
    (exists_occurs_of_rcShaped hg.1.toRcShaped) (exists_occurs_of_rcShaped hg'.1.toRcShaped)).mp
    hgg'
  refine (equivC_iff_arrowRel O ha hc hEc.1.toRcShaped hE'c.1.toRcShaped
    (exists_occurs_of_rcShaped hEc.1.toRcShaped) (exists_occurs_of_rcShaped hE'c.1.toRcShaped)).mpr
    fun x z => ?_
  rw [hErel, hE'rel]
  exact ⟨fun ⟨y, h₁, h₂⟩ => ⟨y, (hfr x y).mp h₁, (hgr y z).mp h₂⟩,
    fun ⟨y, h₁, h₂⟩ => ⟨y, (hfr x y).mpr h₁, (hgr y z).mpr h₂⟩⟩

/-- **The identity is a unit up to `≃_c`, over a sort signature** (generated; ledger G1.comp, given
S0.*, S1.wire): `compositionUnits` with `S` for `genSignature`, the statement that
`CaseTyped.Naturals.Targets` names `compositionUnitsAt S`. The identity is a case-defined arrow
(`caseArrow_idArrow_at`) whose relation is the diagonal of the values (`arrowRel_idArrow_at`); a
composite with it has the relation of `f` (Lemma A), every pair of `R_f` being of values
(`isValue_of_arrowRel`), so it is `≃_c` to `f` (D1-b). `compositionUnits_holds` is its instance at
the generated types. -/
theorem compositionUnits_at (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s)) :
    ∀ (κ : Nat → Option (CaseSort S.Base)) (a b : Nat)
      (A B : CaseSort S.Base), κ a = some A → κ b = some B →
      ∀ ι : RawConstellation signature,
        ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
          LocalisedStellar.siteRay false (rootSite 1) X]] →
        CaseArrow κ a a ι ∧ ∀ f, CaseArrow κ a b f →
          (∀ E, CompositeExecution a ι f E → EquivC (arrowLocation κ a b) E f) ∧
          ∀ E, CompositeExecution b f ι E → EquivC (arrowLocation κ a b) E f := by
  intro κ a b A B ha hb ι hι
  subst hι
  have hid : ∀ {e : Nat} {D : CaseSort S.Base}, κ e = some D →
      CaseArrow κ e e (RawConstellation.ofList [listStar [LocalisedStellar.siteRay true
        (rootSite 0) X, LocalisedStellar.siteRay false (rootSite 1) X]]) :=
    fun he => caseArrow_idArrow_at hd he
  refine ⟨hid ha, fun f hf => ⟨fun E ⟨ρ₀, ρ₁, hρ, hE⟩ => ?_, fun E ⟨ρ₀, ρ₁, hρ, hE⟩ => ?_⟩⟩
  · obtain ⟨hEc, hErel⟩ := composite_execution_at O K hd hρ ha ha hb (hid ha) hf hE
    refine (equivC_iff_arrowRel O ha hb hEc.1.toRcShaped hf.1.toRcShaped
      (exists_occurs_of_rcShaped hEc.1.toRcShaped) (exists_occurs_of_rcShaped hf.1.toRcShaped)).mpr
      fun x z => ?_
    rw [hErel]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      obtain ⟨rfl, -⟩ := (arrowRel_idArrow_at ha).mp hxy
      exact hyz
    · intro hxz
      exact ⟨x, (arrowRel_idArrow_at ha).mpr ⟨rfl, (isValue_of_arrowRel
        (arrowLocation_sortAt_input.trans ha) (arrowLocation_sortAt_output.trans hb) hxz).1⟩, hxz⟩
  · obtain ⟨hEc, hErel⟩ := composite_execution_at O K hd hρ ha hb hb hf (hid hb) hE
    refine (equivC_iff_arrowRel O ha hb hEc.1.toRcShaped hf.1.toRcShaped
      (exists_occurs_of_rcShaped hEc.1.toRcShaped) (exists_occurs_of_rcShaped hf.1.toRcShaped)).mpr
      fun x z => ?_
    rw [hErel]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      obtain ⟨rfl, -⟩ := (arrowRel_idArrow_at hb).mp hyz
      exact hxy
    · intro hxz
      exact ⟨z, hxz, (arrowRel_idArrow_at hb).mpr ⟨rfl, (isValue_of_arrowRel
        (arrowLocation_sortAt_input.trans ha) (arrowLocation_sortAt_output.trans hb) hxz).2⟩⟩

/-- **Composition is associative up to `≃_c`, over a sort signature** (generated; ledger G1.comp,
given S0.*, S1.wire): `compositionAssoc` with `S` for `genSignature`, the statement that
`CaseTyped.Naturals.Targets` names `compositionAssocAt S`. Each composite is a case-defined arrow,
its relation the composite of its factors' (Lemma A, applied to the composites too); relational
composition is associative; D1-b. `compositionAssoc_holds` is its instance at the generated types.
-/
theorem compositionAssoc_at (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s)) :
    ∀ (κ : Nat → Option (CaseSort S.Base)) (a b c e : Nat)
      (A B C D : CaseSort S.Base), κ a = some A → κ b = some B → κ c = some C →
      κ e = some D → ∀ f g h, CaseArrow κ a b f → CaseArrow κ b c g → CaseArrow κ c e h →
        ∀ E₁ E₂ E₃ E₄, CompositeExecution b f g E₁ → CompositeExecution c E₁ h E₂ →
          CompositeExecution c g h E₃ → CompositeExecution b f E₃ E₄ →
          EquivC (arrowLocation κ a e) E₂ E₄ := by
  intro κ a b c e A B C D ha hb hc he f g h hf hg hh E₁ E₂ E₃ E₄ ⟨ρ₀, ρ₁, hρ, h₁⟩
    ⟨ρ₀', ρ₁', hρ', h₂⟩ ⟨σ₀, σ₁, hσ, h₃⟩ ⟨σ₀', σ₁', hσ', h₄⟩
  obtain ⟨hE₁, hR₁⟩ := composite_execution_at O K hd hρ ha hb hc hf hg h₁
  obtain ⟨hE₂, hR₂⟩ := composite_execution_at O K hd hρ' ha hc he hE₁ hh h₂
  obtain ⟨hE₃, hR₃⟩ := composite_execution_at O K hd hσ hb hc he hg hh h₃
  obtain ⟨hE₄, hR₄⟩ := composite_execution_at O K hd hσ' ha hb he hf hE₃ h₄
  refine (equivC_iff_arrowRel O ha he hE₂.1.toRcShaped hE₄.1.toRcShaped
    (exists_occurs_of_rcShaped hE₂.1.toRcShaped) (exists_occurs_of_rcShaped hE₄.1.toRcShaped)).mpr
    fun x w => ?_
  rw [hR₂, hR₄]
  constructor
  · rintro ⟨z, hxz, hzw⟩
    obtain ⟨y, hxy, hyz⟩ := (hR₁ x z).mp hxz
    exact ⟨y, hxy, (hR₃ y w).mpr ⟨z, hyz, hzw⟩⟩
  · rintro ⟨y, hxy, hyw⟩
    obtain ⟨z, hyz, hzw⟩ := (hR₃ y w).mp hyw
    exact ⟨z, (hR₁ x z).mpr ⟨y, hxy, hyz⟩, hzw⟩

end TargetsAt

/-! ## The targets

`CaseTyped.Targets`' five composition targets, each the instance of its general form above at the
generated types, with their sort oracle `SortOracle.gen`, the code of their sorts `SortCode.gen`
and their values `genValue`. -/

/-- **`compositionExecutions`, proved** (generated; ledger G1.comp, given S0.*, S1.wire, L.hMGU):
`compositionExecutions_at` at the generated types. R00's relocations `rootOut` and `rootIn`; an
execution for every choice of relocations (`composite_exists_execution`); and every composite in the
members' universe, being a case-defined arrow (`composite_execution`). -/
theorem compositionExecutions_holds : compositionExecutions :=
  compositionExecutions_at SortOracle.gen SortCode.gen isValue_genValue

/-- **`compositionLemmaA`, proved** (generated; ledger G1.comp, given S0.*, S1.wire):
`compositionLemmaA_at` at the generated types. Nothing is frozen (`composite_nothing_frozen`), and
every composite is a case-defined arrow with relation `R_g ∘ R_f` (`composite_execution`). No
principal unifiers. -/
theorem compositionLemmaA_holds : compositionLemmaA :=
  compositionLemmaA_at SortOracle.gen SortCode.gen isValue_genValue

/-- **`compositionCongr`, proved** (generated; ledger G1.comp, given S0.*, S1.wire):
`compositionCongr_at` at the generated types. The composites are case-defined arrows with relations
`R_g ∘ R_f` and `R_g' ∘ R_f'` (Lemma A); D1-b (`equivC_iff_arrowRel`) turns `f ≃_c f'` and
`g ≃_c g'` into equal relations, so the composites' relations are equal, and D1-b again turns that
into `≃_c`. -/
theorem compositionCongr_holds : compositionCongr :=
  compositionCongr_at SortOracle.gen SortCode.gen isValue_genValue

/-- **`compositionUnits`, proved** (generated; ledger G1.comp, given S0.*, S1.wire):
`compositionUnits_at` at the generated types. The identity is a case-defined arrow
(`caseArrow_idArrow`) whose relation is the diagonal of the values (`arrowRel_idArrow`); a composite
with it has the relation of `f` (Lemma A), every pair of `R_f` being of values
(`isValue_of_arrowRel`), so it is `≃_c` to `f` (D1-b). -/
theorem compositionUnits_holds : compositionUnits :=
  compositionUnits_at SortOracle.gen SortCode.gen isValue_genValue

/-- **`compositionAssoc`, proved** (generated; ledger G1.comp, given S0.*, S1.wire):
`compositionAssoc_at` at the generated types. Each composite is a case-defined arrow, its relation
the composite of its factors' (Lemma A, applied to the composites too); relational composition is
associative; D1-b. -/
theorem compositionAssoc_holds : compositionAssoc :=
  compositionAssoc_at SortOracle.gen SortCode.gen isValue_genValue

end TranscendentalSyntax.MLL.CaseTyped
