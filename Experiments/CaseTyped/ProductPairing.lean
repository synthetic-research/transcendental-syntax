import Experiments.CaseTyped.ProductExecutions
import Experiments.CaseTyped.LiteralCopyLaw
import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.Exactness
import Experiments.CaseTyped.CutDischarge

/-!
# R_c⁺: pairing by execution, and the laws of the product (TFb's R7)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is TFb's R7 as the review of #511, item 6, sets
it: "construct pairing of independently supplied case-defined f,g by actual execution, establish
compatible branch-pair occurrence correspondence, closure, witness independence, β/η and the
product universal property in #498's bundled quotient"; the universal property is
`CaseTyped.ProductUniversal`'s. The pairing `⟨f, g⟩ : A → B × C` of two case-defined arrows
`f : A → B` and `g : A → C`, supplied independently, is an actual execution of supplied syntax:
the copy `Diag_A`, then `f × g`, the joint refinement of the executed `f ∘ π₁` and `g ∘ π₂`. Every
result about executions holds for every execution, whatever its representatives, principal
unifiers and solutions; existence is under explicit `HMGU`, in statements of its own. After the
review of #519 (item 7), what this module shared with `CaseTyped.ProductExecutions` is read there
once, and the lemmas here are its instances, their statements unchanged. After the review of #527
(item 6), `f × g` and the pairing are also proved for per-star factors (`PerStarArrow`: typed,
finite arrows with no condition on their splits) with a star each: shape, typing, support and
relation; the keyed correspondences, as actual maps of occurrences; and the splits, apart.
Uniqueness by relation stays under `RcShaped`. Factors with no star are apart: the ordinary
pairing has no execution there, and the selected pairing, the same construction with each cut's
execution selected, is the ordinary one when both factors have a star and the empty constellation
when one has none.

**What it proves.**
- *`f × g`, supplied* (`ProdOf`): an execution `G₁` of `f ∘ π₁`, one `G₂` of `g ∘ π₂`, and a joint
  refinement of the two, as `ProdTwice` is for `f × f` (`prodOf_self_iff`). For R_c-shaped
  `f : A → B` and `g : A → C` with a star each, an `f × g` exists under `HMGU` (`exists_prodOf`),
  and every one has the shape of an arrow from `(5, [])` to `(1, [])`, is typed at
  `{(5, []) : A × A, (1, []) : B × C}` (`prodOfLoc`) with finite support, has disjoint guards, and
  relates `pair(c, d)` to `pair(e₁, e₂)` exactly when `(c, e₁) ∈ R_f` and `(d, e₂) ∈ R_g`
  (`prodOf_execution`): both are `CaseTyped.ProductExecutions`' lemmas for `f × g` unfolded
  (`exists_jointProjections`, `jointProjections_execution`), at the output `(1, [])`, which rest
  on its joint refinement of two operands with their own locations and output sorts (its `_two`
  lemmas). Its occurrences are in bijection with all the ordered pairs of a star of `f` and a star
  of `g`, each occurrence's relation the pair's independent product (`prodOf_bijection`,
  `ProdStarRel`): #511's `prodTwice_bijection`, for two arrows, by relations.
- *The pairing, by execution* (`PairingExecution`): `E` is an execution of the cut of the supplied
  `Diag_A`, `[+(0)(x), −(4)(pair(x, x))]`, against an `f × g`, wired from `(4, [])` to `(5, [])`;
  the cut's atom is immaterial (`pairingExecution_cutAtom`). The cut is
  `CaseTyped.ProductExecutions`' diagonal-in cut (`diagInCut`, `DiagInTyping`) with the output at
  `(1, [])`, of any sort, and the composite at the arrows' location (`diagInTyping_arrow`): a
  sorted hub chain (`pairingCutChain`, `pairingCutSorted`, `jointShape_typed_pairingCut`) whose
  classes have the shape of an arrow (`pairingCut_starShape`) and relate `x` to `w` exactly when
  `x` is a value of `A` and `(pair(x, x), w)` is a tuple of their star of `F`
  (`pairingCut_starJointRel_iff`). It has an execution under `HMGU`
  (`pairingCut_exists_execution`); every execution is keyed, star by star, by the stars of `F`
  whose guard meets the diagonal (`pairingCut_execution_keys`), and is a typed, finite arrow with
  disjoint guards whose relation is `F`'s on the diagonal (`pairingCut_execution`). Each of these
  is the instance of its general form there (`diagInAtChain` to `diagInAt_execution`).
- *Existence*, under `HMGU`: an `f × g`, and, for every `f × g`, an execution of its cut against
  `Diag_A`, so a pairing execution (`pairing_exists_execution`; at the fixed typing,
  `exists_pairingExecution`). `HMGU` enters in these statements only.
- *Every pairing execution* is an arrow from `(0, [])` to `(1, [])`, typed at the arrows' location
  of `⊢ A^⊥, B × C` with finite support, with disjoint guards, relating `x` to `pair(e₁, e₂)`
  exactly when `(x, e₁) ∈ R_f` and `(x, e₂) ∈ R_g` (`pairing_execution`).
- *The compatible branch-pair occurrence correspondence* (`pairing_bijection`): for every `f × g`
  and every execution of its cut against `Diag_A`, a bijection of the execution's occurrences with
  the ordered pairs `(k, l)` of a star of `f` and a star of `g` that are compatible, their joint
  relation `PairStarRel` having a tuple: their guards meet at a closed value of `A`. Each
  occurrence's relation is its pair's joint relation, and its pair is the only one with that
  relation. The pairs of `f × g` that are not compatible have no occurrence: the diagonal keeps the
  compatible ones only.
- *The two correspondences' shared machinery* (the review of #519, item 7): a key that carries one
  family of relations to another, injectively and onto, is the bijection that the relations
  characterise (`exists_bijection_of_relations`, generic); the composite key of `f × g`, the joint
  refinement's key followed by the projections' keys, is injective, onto, and carries each
  occurrence's relation to its pair's independent product (`prodOf_keys`); a pair of stars is
  named by its relation, through one tuple (`prodStarRel_key_unique`, `pairStarRel_key_unique`);
  and the joint relation is the product relation on the diagonal (`prodStarRel_diag_iff`).
  `prodOf_bijection` is `prodOf_keys` read through the first, and `pairing_bijection` is the
  diagonal cut's key followed by `prodOf_keys`.
- *For per-star factors* (the review of #527, item 6): `f : A → B` and `g : A → C` per-star
  arrows with a star each, and no condition on their splits.
  - *`f × g`* exists under `HMGU` (`exists_prodOf_perStar`); every one has the shape of an arrow
    from `(5, [])` to `(1, [])`, is typed at `prodOfLoc` with finite support, has a star, and has
    the relation `R_f × R_g` (`prodOf_execution_perStar`): an equality of relations.
    `prodOf_execution` adds the splits, for R_c-shaped factors.
  - *Its keyed correspondence* (`prodOf_keys_perStar`): a map from the occurrences of `f × g` to
    the pairs of an occurrence of `f` and one of `g`, injective and onto all the pairs, each
    occurrence's joint relation equal to its pair's independent product (`ProdStarRel`), which
    has a tuple for every pair. A correspondence of occurrences, with an equality of relations
    at each key. `prodOf_keys` is its R_c-shaped case.
  - *Its splits* (`prodOf_splitsWellShaped_iff`): well-shaped exactly when `f`'s and `g`'s are.
  - *The pairing's cut* (`pairingCut_execution_perStar`): every execution against a typed, finite
    `F` of the joint shape with a star is typed, finite and of the joint shape, with `F`'s
    relation on the diagonal. `pairingCut_execution` adds the splits.
  - *The pairing exists* under `HMGU` (`pairing_exists_execution_perStar`): an `f × g`, an
    execution of its cut against `Diag_A` for every one, and so a pairing execution.
  - *Every pairing execution is a per-star arrow* `A → B × C`, relating `x` to `pair(e₁, e₂)`
    exactly when `f` relates `x` to `e₁` and `g` relates `x` to `e₂`
    (`pairing_execution_perStarArrow`): an equality of relations. It may have no star, two
    factors with no compatible pair. `pairing_execution` adds the splits.
  - *Its keyed correspondence* (`pairing_keys_perStar`): for every `f × g` and every execution of
    its cut against `Diag_A`, a map from the execution's occurrences to the compatible pairs,
    those whose joint relation `PairStarRel` has a tuple, injective and onto them, each
    occurrence's joint relation equal to its pair's. A correspondence of occurrences, with an
    equality of relations at each key. It does not say that a pair is named by its relation:
    with a duplicated star, two keys have one relation. That uniqueness is
    `pairStarRel_key_unique`'s, under `RcShaped`, and `pairing_bijection` is this correspondence
    read through it (`exists_bijection_of_relations`).
  - *Its splits* (`pairing_splitsWellShaped_iff`): well-shaped exactly when two compatible pairs
    whose joint relations have tuples at one input are one pair. So an ill-split factor may give
    an ill-split pairing.
  - `JointShape.starShape`: a constellation of the joint shape has it star by star.
- *Empty factors: the ordinary pairing* (the review of #527, item 6), read on the cut's own
  diagrams, not through selected composition. When `f` has no star, every ordinary execution of
  `f ∘ π_j` has a star, the projection linked to the wire, whose site rays are the projection's
  input's alone: it holds no output (`projCut_execution_of_empty`, from
  `CaseTyped.ProductExecutions`' cut with no star). That star is no arrow star, and a joint
  refinement's operands are made of arrow stars: *there is no ordinary `f × g`, and no ordinary
  pairing execution, when a factor has no star* (`not_prodOf_of_empty`,
  `not_pairingExecution_of_empty`). The ordinary pairing is not empty there: it is undefined.
- *Empty factors: the selected pairing* (`SelectedProdOf`, `SelectedPairingExecution`): the same
  construction with each of its three cuts' executions selected (`CaseTyped.CutDischarge`'s
  `IsSelectedExecution`). Every saturated diagram of an upstream hub chain discharges its cut
  (`upChain_cutDischarged`), and no diagram of an upstream cut with no star does
  (`upCut_not_cutDischarged_of_empty`); so the selected execution of a projection's cut, or of
  the diagonal's, is the ordinary one when the arrow side has a star (`projCut_selected_iff`,
  `diagInAt_selected_iff`), and the empty constellation when it has none
  (`projCut_selected_iff_eq_empty`, `diagInCut_selected_iff_eq_empty`). *Nonempty
  conservativity*: for per-star factors with a star each, the selected `f × g` and the selected
  pairing are the ordinary ones (`selectedProdOf_iff`, `selectedPairingExecution_iff`).
  *Absorption*: when a factor has no star, every selected `f × g` and every selected pairing
  execution is the empty constellation (`selectedProdOf_eq_empty`,
  `selectedPairingExecution_eq_empty`). Neither takes `HMGU`. *Existence*, apart: with a factor
  with no star, the empty constellation is a selected pairing execution as soon as both
  projections' cuts have selected executions made of arrow stars
  (`selectedPairingExecution_empty`); and under `HMGU` a selected pairing execution exists for
  per-star factors, with a star or with none (`exists_selectedPairingExecution`).
- *Closure* (at `genSignature`). For R_c-shaped members `f` and `g`, every pairing execution is an
  R_c-shaped member of `⊢ A^⊥, B × C` with the relation above (`pairing_rcShaped_member`). For
  case-defined `f` and `g` it is itself a case-defined arrow, with relation
  `{(x, pair(f x, g x))}` (`pairing_caseArrow`): literally determinate, not only `≃_c` to a
  determinate arrow, so #492's `freshNormal` is not needed. Determinacy is read star by star: the
  output's variables of each star lie in its input (`CaseTyped.HubChains`' `OutputVarsInInput`,
  kept by variants), from the stars of `f` and `g` through the lines of the projections' cuts
  (`HubChain.Line.outputVarsInInput`, `projCut_outputVarsInInput`), the joint refinement
  (`outputVarsInInput_jointStar`, `prodOf_outputVarsInInput`, with `CaseTyped.Grounding`'s
  `hasVar_pairTerm`) and the diagonal cut (`pairingCut_outputVarsInInput`); then
  `determinate_iff_outputs`.
- *Witness independence* (`pairing_congr`; at the fixed typing, `pairing_congr_arrowTyping`): for
  case-defined `f ≃_c f'` and `g ≃_c g'`, every pairing execution of `f` and `g`, for every
  `f × g`, is `≃_c` to every pairing execution of `f'` and `g'`. With `f' = f` and `g' = g`, any
  two pairing executions are `≃_c`. Through D1-b (`equivC_iff_arrowRel`): their relations agree.
- *The projections* from `B × C` at the arrows' placement (`CaseTyped.ProductExecutions`'
  `projArrow`, the supplied `projFirstStar` and `projSecondStar` there, with its typing and its
  relation, `pair(b, c)` to `b`, and to `c`, `arrowRel_projArrow`) are case-defined arrows
  `B × C → B` and `B × C → C` (`caseArrow_projArrow`, `caseArrow_projArrow_false`,
  `caseArrow_projArrow_true`).
- *β, for every execution* (`pairing_beta`): for case-defined `f : A → B` and `g : A → C` at the
  fixed typing (`arrowTyping`), every composite by execution (`CompositeExecution`) of every
  pairing execution with `π₁` is `≃_c` to `f`, and with `π₂` to `g`.
- *η, for every execution* (`pairing_eta`): for a case-defined `h : A → B × C`, every pairing
  execution of any composite of `h` with `π₁` and any composite of `h` with `π₂` is `≃_c` to `h`.
- *The laws are not vacuous* (`pairingLaws_executions`): under `HMGU`, every pairing execution has
  composites with both projections, and `h` has composites with both and a pairing of them. *η's
  existence is universal in the supplied composites* (`exists_pairingExecution_of_composites`,
  `pairingEta_executions`; the review of #519, item 4): under `HMGU`, every composite of `h` with
  `π₁` and every composite of `h` with `π₂` have an `E₁ × E₂`, an execution of its cut against
  `Diag_A` for every one, and so a pairing execution; and `h` has such composites.

**Source contract.** The #58 records by comment id, and the reports of the Gate 0 notes, cited by
the plan's labels (§0).
- TFb's record 7230026267, §2: ll. 57–58, "The universal properties: product, coproduct, terminal
  1. Existence is by membership, and uniqueness by separation."; l. 59, "The constructions
  themselves (projections, pairing, injections, copairing, !) are written down as syntax, so they
  are supplied."; l. 63, "β by execution: π_i∘⟨f₁, f₂⟩ ≃_c f_i. This is ~ps only when f_i's guards
  are already the common refinement."; l. 65, "η by the repaired η-ref". TFb's report, ll.
  165–168, R7, as `CaseTyped.Execution` cites it.
- DT's report: l. 273, "f×f is the joint refinement of the executed f∘π₁ and f∘π₂ (TFb R7), which
  is supplied"; l. 58, "Diag_B∘f and (f×f)∘Diag_A are analogous, with outputs pair(t_k, t_k) and
  pair(t_k, t̃_k)". The DT/GC record 7236434619: §3, ll. 98–101, "Still supplied: δ, ε and Diag,
  written as syntax; f⅋f and the joint refinement f×f; the wiring"; §2, ll. 85–86, on members
  under GC's `Ex_sl`: "× is monoidal, not a product: |Hom(1, 2×2)| = 15 ≠ 3²", and "The comonoid
  morphisms are exactly the functions, and they form M_c^gen".
- VDT's report, l. 220: "the joint refinement needs one output per star", which arrows have.
- The review of #511, item 6, quoted above, with "FinSet is an independent reference, not a
  substitute for operational pairing" and "No Markov-category, unrestricted raw copy/discard, or
  higher-type claim"; the review of #507, §6: "R7 pairing β/η and the product UP for the bundled
  case-defined category (#498), with actual execution existence. … Keep the distinction between
  derived observational structure and supplied copying/product syntax. No HMGU discharge
  claimed."
- The review of #519: item 4, "expose ∀ E₁ E₂ supplied projection composites, ∃ P pairing them, by
  existing closure/existence, so η nonvacuity is visibly universal in those witnesses too"; item 2,
  "Occurrence keys are relative to fixed factor presentations; do not infer cross-EquivC occurrence
  equality or literal NF/pad provenance"; and item 7, the consolidation: "Consolidate the
  generalized two-output-sort joint-refinement and diagonal-in cut APIs in ProductExecutions,
  derive old one-location/self specializations without statement changes. Keep #511 literal NF
  API; relational key characterization is not a replacement for literal provenance. Factor the
  key-composition machinery shared by prodOf_bijection and pairing_bijection into small generic
  correspondence helpers."
- The review of #527 (6164192233), item 6: "Do not generalize pairing_bijection verbatim to
  arbitrary per-star factors: relation-based uniqueness is FALSE for duplicated or overlapping
  equal-relation branches. Split the next interface into a provenance-keyed correspondence valid
  for per-star factors (actual map, injection, coverage of compatible pairs, exact per-key joint
  relation), then relation-characterized uniqueness only under RcShaped. Likewise separate typed
  shape/support/relational adequacy from SplitsWellShaped closure; an ill-split factor may give an
  ill-split result. Reuse jointProjections, hub cuts and key machinery, not a new semantics. Treat
  empty factors separately with explicit selection/absorption and nonempty conservativity if
  needed; do not infer ordinary execution emptiness from selected composition."; "Pairing in the
  function quotient remains sound; no cartesian product for all relational members or ContextEquiv
  congruence for pairing claimed." The selection is #512's supplied rule (`CaseTyped.CutDischarge`;
  #58 record 7327471280, H3c.2: "on any cut with both nonempty per-star shaped factors every
  saturated diagram discharges").

**What is not claimed.**
- An `HMGU` discharge. Existence is under `HMGU`, an explicit hypothesis, in `exists_prodOf`,
  `pairingCut_exists_execution`, `pairing_exists_execution`, `exists_pairingExecution`,
  `pairingLaws_executions`, `exists_pairingExecution_of_composites` and `pairingEta_executions`
  only; every other statement quantifies over the executions there are. β and η take no `HMGU`.
- β up to `~ps`, or the pairing as one constellation: β is `≃_c` (TFb's l. 63: `~ps` only when the
  guards are already the common refinement), and what the pairing determines is its class.
- That `×` is a product among members. A member's relation need not be a function, and among
  members under `Ex_sl`, `×` is monoidal, not a product (the DT/GC record, l. 85). The pairing of
  two R_c-shaped members is a member (`pairing_rcShaped_member`), but the laws and the universal
  property are for case-defined arrows, the functions (l. 86).
- A monoidal or Markov-category structure: `f × g` serves the pairing here; its functoriality, the
  monoidal coherences and copying beyond D-5's laws (`CaseTyped.ProductCopyLaw`) are not proved
  here. Nor coproducts, the terminal object, the injections, copairing or `!`, which TFb's R7 also
  lists.
- Anything beyond the generated types: closure, witness independence, β and η are at
  `genSignature`; the execution lemmas hold over any signature with a sort oracle, a sort code and
  inhabited sorts.
- The `⅋` form: `(f ⅋ g) ∘ δ_A` through `copyStar` puts `B` and `C` at two leaves, not `B × C` at
  one, and is not built.
- Literal provenance. The correspondences' keys are relative to the factors' presentations and
  characterised by relations. They say nothing of an occurrence's literal normal form or of its
  pads, give no equality of occurrences across `≃_c` presentations, and do not replace #511's
  literal normal-form interfaces (`CaseTyped.ProductLiteralCopyLaw`'s `prodTwice_bijection`,
  `diagIn_bijection`), which are untouched.
- For per-star factors: uniqueness by relation, which is false for a duplicated star
  (`CaseTyped.PerStarPairingCalibration`'s `calPairing_duplicatedStar`), so `pairing_bijection`
  and `prodOf_bijection` stay under `RcShaped`; well-shaped splits of the result
  (`pairing_splitsWellShaped_iff` says when); that the result is a member, or any law. Closure
  among members, witness independence, β, η and the universal property stay for R_c-shaped
  members and case-defined arrows, as above. No product among all relational members, no
  universal property outside the case-defined arrows, no congruence of a contextual equivalence
  for pairing, and no invariant on joint patterns.
- For factors with no star: that the ordinary pairing is the empty constellation (it has no
  execution); anything of the selected pairing beyond conservativity, absorption and existence;
  that the selection is the sources', which it is not (#512's supplied experimental rule).

**Choices made here.**
- *The `×` form.* The brief's "the copy δ_A, then f and g on the two copies" is read through the
  supplied `Diag_A` (`diagStar`) and the joint refinement, which put `B × C` at the one output leaf
  `(1, [])` of `⊢ A^⊥, B × C`, where `M_c^gen`'s arrows sit; `copyStar`'s `⅋` form would put `B`
  and `C` at two leaves.
- *No relocation.* `f` and `g` keep their sites: the two projections' cuts, executed apart, and
  the joint refinement's scopes keep the copies apart, as `ProdTwice` does for `f × f`. The brief's
  "relocated" is read as that separation.
- *The sites.* `f × g` from `(5, [])` to `(1, [])`, through the projections' hub at `(6, [])`;
  `Diag_A`'s output at `(4, [])`, wired to `(5, [])`; the pairing from `(0, [])` to `(1, [])`, the
  arrows' placement, as are the projections (`projArrow`) and the composites of β and η, cut at
  the atom `1`.
- *Compatibility is relational*: two stars are compatible when their joint relation has a tuple.
  The correspondences are characterised by relations, each occurrence's pair the only one with its
  relation, rather than by syntactic keys.
- *Witness independence and η through D1-b*: both compare relations, by `equivC_iff_arrowRel` and
  its form at the fixed typing, `equivC_iff_arrowRel_arrowTyping`; η reads `R_h`'s outputs as
  pairs of values (`isValue_prod_inv`).
- *The consolidation* (the review of #519, item 7), names and statements unchanged. Moved out: the
  joint refinement of two operands with their own locations and output sorts, and `projArrow` with
  its typing and relation, to `CaseTyped.ProductExecutions`; `OutputVarsInInput`, its variant
  transport and the line's lemma to `CaseTyped.HubChains`; `hasVar_pairTerm` to
  `CaseTyped.Grounding`. Kept here, as instances: the pairing's cut, of
  `CaseTyped.ProductExecutions`' general diagonal-in cut. Kept here: the correspondences' helpers,
  whose two consumers are here; `caseArrow_projArrow`, which needs the determinacy criterion and
  IC6, which `CaseTyped.ProductExecutions` does not import; and `projCut_outputVarsInInput`,
  `outputVarsInInput_jointStar` and `prodOf_outputVarsInInput`, with one consumer each.
- *The per-star forms sit beside the R_c-shaped ones* (the review of #527, item 6), with the
  suffix `_perStar`; `pairing_execution_perStarArrow` names its conclusion. `prodOf_keys` and
  `pairing_exists_execution` are now their per-star forms at `perStarArrow_of_rcShaped`,
  `pairing_execution` is `pairing_execution_perStarArrow` with the splits, and
  `pairing_bijection` is `pairing_keys_perStar` read through `exists_bijection_of_relations` with
  `pairStarRel_key_unique`. No statement changed.
- *A keyed correspondence is a map with its properties*, injective, onto and exact at each key,
  not an `IndexBijection`: the inverse would be by choice, and the statement that the relations
  characterise the bijection is the R_c-shaped one.
- *What is true of the splits is an equivalence*, for `f × g` in the factors' splits, and for the
  pairing in the compatible pairs, in place of a closure theorem.
- *The selected pairing selects all three cuts*, both projections' and the diagonal's. With a
  factor with no star the projections' selection gives the empty `f × g`, and the diagonal's
  selection the empty pairing; an ordinary execution of the diagonal's cut against the empty
  `f × g` would not be empty.
- *A factor is empty when it has no star* (`∀ k, ¬ Occurs f k`): nothing else is asked of it.

**Choice.** `Classical.choice` enters through executions: `WiredCutExecution` uses it through R00's
`freezeRay` (`CaseTyped.Execution`), and so do `ProdOf` and `PairingExecution`, which mention it;
through the keys of executions, taken by `Classical.choose` (`HubChain.execution_keys`,
`projCut_execution_keys`); through `CompositeExecution` (`SiteRelocation.relocate`), D1-b
(`equivC_iff_arrowRel`) and IC6 (`arrowSequent_iff_exhaustiveAt`); and through
`IndexBijection.ofBijective`, which inverts a bijection by choice. Its users here: `ProdOf`,
`prodOf_self_iff`, `PairingExecution`, `pairingExecution_cutAtom`, `pairingCutChain`,
`pairingCutSorted`, `pairingCut_starShape`, `pairingCut_starJointRel_iff`,
`pairingCut_exists_execution`, `pairingCut_execution_keys`, `pairingCut_execution`,
`exists_prodOf`, `prodOf_execution`, `pairing_exists_execution`, `pairing_execution`,
`exists_bijection_of_relations`, `prodOf_keys`, `prodOf_bijection`, `pairing_bijection`,
`projCut_outputVarsInInput`, `prodOf_outputVarsInInput`, `pairingCut_outputVarsInInput`,
`pairing_rcShaped_member`, `pairing_caseArrow`, `pairing_congr`, `caseArrow_projArrow`,
`caseArrow_projArrow_false`, `caseArrow_projArrow_true`, `pairing_caseArrow_arrowTyping`,
`pairing_congr_arrowTyping`, `exists_pairingExecution`, `pairing_beta`, `pairing_eta`,
`pairingLaws_executions`, `exists_pairingExecution_of_composites` and `pairingEta_executions`;
and, of the declarations for per-star and empty factors, all but two:
`pairingCut_execution_perStar`, `exists_prodOf_perStar`, `prodOf_execution_perStar`,
`pairing_exists_execution_perStar`, `pairing_execution_perStarArrow`, `prodOf_keys_perStar`,
`prodOf_splitsWellShaped_iff`, `pairing_keys_perStar`, `pairing_splitsWellShaped_iff`,
`upChain_cutDischarged`, `projCut_execution_of_empty`, `not_prodOf_of_empty`,
`not_pairingExecution_of_empty`, `SelectedProdOf`, `SelectedPairingExecution` (through
`IsSelectedExecution`), `projCut_selected_iff`, `projCut_selected_iff_eq_empty`,
`diagInAt_selected_iff`, `diagInCut_selected_iff_eq_empty`, `selectedProdOf_iff`,
`selectedPairingExecution_iff`, `selectedProdOf_eq_empty`, `selectedPairingExecution_eq_empty`,
`selectedPairingExecution_empty` and `exists_selectedPairingExecution`.
Choice-free: `prodOfLoc`, `diagInTyping_arrow`, `jointShape_typed_pairingCut`, `PairStarRel`,
`ProdStarRel`, `prodStarRel_diag_iff`, `prodStarRel_key_unique`, `pairStarRel_key_unique`,
`outputVarsInInput_jointStar`, `JointShape.starShape` and `upCut_not_cutDischarged_of_empty`.

**Ledger** (plan §4). Scope: base. A support row's item is the first id of its docstring's tag.
- Supplied here: `ProdOf` (S1.syntax): R7's product syntax for two arrows. The copy stays
  `CaseTyped.Execution`'s `diagStar`, and the projections its `projFirstStar` and
  `projSecondStar`.
- Generated here:
  - `pairing_rcShaped_member`, `pairing_caseArrow`, `pairing_congr`,
    `pairing_caseArrow_arrowTyping`, `pairing_congr_arrowTyping`, `pairing_beta` and `pairing_eta`
    (G1.comp, given S0.*, S1.syntax and S1.wire);
  - `exists_pairingExecution`, `pairingLaws_executions`, `exists_pairingExecution_of_composites`
    and `pairingEta_executions` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
  - `caseArrow_projArrow` (G1.comp, given S0.* and S1.syntax).
- Support, proved:
  - `PairingExecution`, `pairingExecution_cutAtom`, `pairingCutChain`,
    `pairingCut_exists_execution`, `pairingCut_execution_keys`, `pairingCut_execution`,
    `pairing_execution`, `prodOf_keys`, `prodOf_bijection`, `pairing_bijection`,
    `projCut_outputVarsInInput` and `pairingCut_outputVarsInInput` (S0.exec);
  - `pairingCut_starShape`, `pairingCut_starJointRel_iff`, `prodOf_execution`, `PairStarRel`,
    `ProdStarRel`, `prodStarRel_diag_iff`, `prodStarRel_key_unique`, `pairStarRel_key_unique`,
    `outputVarsInInput_jointStar` and `prodOf_outputVarsInInput` (S0.sequent);
  - `jointShape_typed_pairingCut` and `pairingCutSorted` (S0.universe);
  - `prodOf_self_iff`, `exists_prodOf` and `pairing_exists_execution` (S1.syntax);
  - `caseArrow_projArrow_false` and `caseArrow_projArrow_true` (G1.comp);
  - `prodOfLoc` and `diagInTyping_arrow` (S0.interface);
  - `exists_bijection_of_relations` (no item).
- Support, proved, after the review of #527, item 6:
  - the per-star forms, each with its R_c-shaped form's values: `pairingCut_execution_perStar`,
    `pairing_execution_perStarArrow`, `prodOf_keys_perStar` and `pairing_keys_perStar` (S0.exec);
    `prodOf_execution_perStar` (S0.sequent); `exists_prodOf_perStar` and
    `pairing_exists_execution_perStar` (S1.syntax);
  - `prodOf_splitsWellShaped_iff` and `pairing_splitsWellShaped_iff` (S0.H3c);
    `JointShape.starShape` (S0.sequent);
  - the empty factors: `upChain_cutDischarged`, `upCut_not_cutDischarged_of_empty`,
    `projCut_execution_of_empty`, `not_pairingExecution_of_empty`, `SelectedPairingExecution`,
    `projCut_selected_iff`, `projCut_selected_iff_eq_empty`, `diagInAt_selected_iff`,
    `diagInCut_selected_iff_eq_empty`, `selectedPairingExecution_iff`,
    `selectedPairingExecution_eq_empty`, `selectedPairingExecution_empty` and
    `exists_selectedPairingExecution` (S0.exec); `not_prodOf_of_empty`, `SelectedProdOf`,
    `selectedProdOf_iff` and `selectedProdOf_eq_empty` (S1.syntax). The selection itself is
    supplied in `CaseTyped.CutDischarge` (`IsSelectedExecution`, S0.exec); nothing is supplied
    here for it.
- Moved out in the consolidation, with their rows: the five `_two` lemmas of the joint refinement
  and the `projArrow` family, to `CaseTyped.ProductExecutions`; `OutputVarsInInput`,
  `OutputVarsInInput.variant` and `HubChain.Line.outputVarsInInput`, to `CaseTyped.HubChains`;
  `hasVar_pairTerm`, to `CaseTyped.Grounding`.

**Imports.** `CaseTyped.ProductExecutions`, for the projections' cuts (`projCut`, `projChain`,
`projHub`, `projCut_execution_keys`, `projCut_execution`), the joint refinement of two operands
and `f × g` unfolded (`exists_jointProjections`, `jointProjections_execution`,
`jointRefinement_star_two`, `jointStar_ray_cases`, `jointAt_solves`), the general diagonal-in cut
(`diagInCut`, `DiagInTyping`, `diagInAtChain`, `diagInAtSorted` and the `diagInAt` lemmas), their
per-star forms (`_perStar`), the cut with no star (`upCut_exists_freeCutPort_of_empty`,
`upCut_outputStar_siteRay_of_empty`), the
projections at the arrows' placement (`projArrow`, `projSort`, `arrowRel_projArrow`) and
`ArrowShape.of_jointShape`; through it `CaseTyped.HubChains` (`HubChain.execution_keys`,
`OutputVarsInInput`, `HubChain.Line.outputVarsInInput`, `twoRayStar_isSome`) and
`CaseTyped.Grounding` (`hasVar_pairTerm`). `CaseTyped.LiteralCopyLaw`, for
`determinate_iff_outputs`.
`CaseTyped.ArrowCategory`, for the fixed typing (`arrowTyping`, `composite_arrowTyping`,
`exists_composite_arrowTyping`, `equivC_iff_arrowRel_arrowTyping`, `valueFunction_arrowRel`);
through it D1-b (`equivC_iff_arrowRel`), IC6 (`arrowSequent_iff_exhaustiveAt`,
`exhaustiveAt_iff_arrowRel`), `isValue_of_arrowRel`, `exists_occurs_of_rcShaped`,
`rcShaped_of_arrowShape` and `pairTerm_inj`. `CaseTyped.Exactness`, for `isValue_prod_inv`. Core's
`Function.Injective` and `Function.Surjective`, and the main library's `IndexBijection`.
`CaseTyped.CutDischarge`, for the selected pairing: `IsSelectedExecution`,
`LinkDiagram.CutDischarged` and `LinkDiagram.cutDischarged_iff`,
`isSelectedExecution_iff_of_discharged` and `isSelectedExecution_iff_eq_empty`. No calibration
module is imported, and no foundation module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## The supplied syntax: `f × g`, and the pairing by execution -/

/-- **`F` is `f × g`** (supplied; ledger S1.syntax; DT report l. 273: "f×f is the joint refinement
of the executed f∘π₁ and f∘π₂ (TFb R7), which is supplied"; TFb record 7230026267 §2, l. 59: "The
constructions themselves (projections, pairing, injections, copairing, !) are written down as
syntax, so they are supplied"): a joint refinement, from `p` to `o'`, of an execution of `f ∘ π₁`
and one of `g ∘ π₂` (B21's wired cut), each cutting the projection's output `w`, where the cut
formula `A` sits, against the arrow's input `w'`; `o₁` and `o₂` are `f`'s and `g`'s outputs.
`ProdTwice` with two arrows: `ProdOf A p w w' o o o' f f F` is `ProdTwice A p w w' o o' f F`
(`prodOf_self_iff`). As there, `f` and `g` keep their sites, and the joint refinement keeps their
variables apart by scopes; no relocation enters. -/
def ProdOf (A : Formula) (p : StableSite) (w w' : SequentVertex) (o₁ o₂ o' : StableSite)
    (f g F : RawConstellation signature) : Prop :=
  ∃ G₁ G₂, WiredCutExecution A w w' (projFirstStar p (.address w)) f G₁ ∧
    WiredCutExecution A w w' (projSecondStar p (.address w)) g G₂ ∧
    IsJointRefinement p o₁ o₂ o' G₁ G₂ F

/-- **`f × f` is `ProdTwice`** (support; ledger S1.syntax), by definition. Its proof is `Iff.rfl`;
`Classical.choice` enters through the executions both sides mention. -/
theorem prodOf_self_iff {A : Formula} {p : StableSite} {w w' : SequentVertex}
    {o o' : StableSite} {f F : RawConstellation signature} :
    ProdOf A p w w' o o o' f f F ↔ ProdTwice A p w w' o o' f F :=
  Iff.rfl

/-- **`E` is an execution of the pairing `⟨f, g⟩`** (support; ledger S0.exec; TFb's R7, TFb
report l. 168; the review of #511, item 6: "construct pairing of independently supplied
case-defined f,g by actual execution"): for some `f × g` from `(5, [])` to `(1, [])`
(`ProdOf`, `f` and `g` at the arrows' placement, their projections from `(5, [])` to `(6, [])`,
each cut against the arrow's input `(0, [])`), `E` executes the wired cut of the copy
`Diag_A = [+(0)(x), −(4)(pair(x, x))]`, from `(0, [])` to `(4, [])`, against `f × g`, at
`(4, [])` and `(5, [])` (B21, `WiredCutExecution`): `⟨f, g⟩ = (f × g) ∘ Diag_A`. Every cut is
written with the atom `a`; R00's wiring reads only the cut formula's leaves, so the atom is
immaterial (`pairingExecution_cutAtom`). The pairing lands at the arrows' placement of
`⊢ A^⊥, B × C`: its input `(0, [])` and its output `(1, [])`. -/
def PairingExecution (a : Nat) (f g E : RawConstellation signature) : Prop :=
  ∃ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F ∧
    WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E

/-- **The atom of the pairing's cuts is immaterial** (support; ledger S0.exec): R00's wiring and
the cut sites read the cut formula's leaves only, so the two are equal by definition, as for
composites (`compositeExecution_cutAtom`). -/
theorem pairingExecution_cutAtom (a a' : Nat) (f g E : RawConstellation signature) :
    PairingExecution a f g E ↔ PairingExecution a' f g E :=
  Iff.rfl

/-! ## The pairing's cut: `Diag_A` against a joint shape at `A × A → τ`

`CaseTyped.ProductExecutions` reads the diagonal-in cut `F ∘ Diag_A` once, for a typed `F` of the
shape of an arrow from `(5, [])` to any output site (its `DiagInAt` section, `DiagInTyping`). The
pairing's cut is its case with the output at `(1, [])`, of any sort `τ` (`τ = B × C` for `f × g`),
and the composite typed at the arrows' location of `⊢ A^⊥, τ` (`diagInTyping_arrow`); the lemmas
below are that case, their statements unchanged, as `(f × f) ∘ Diag_A`'s are the case of the output
`(3, [])`. -/

/-- **The location of `f × g`**, `{(5, []) : A × A, (1, []) : τ}` (support; ledger S0.interface).
-/
abbrev prodOfLoc (A τ : CaseSort S.Base) : Location S :=
  (Location.single (rootSite 5) (.prod A A)).union (Location.single (rootSite 1) τ)

section PairingCut

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A τ : CaseSort S.Base}
  {F : RawConstellation signature}

/-- **The typing of the pairing's cut** (support; ledger S0.interface): `F` at
`{(5, []) : A × A, (1, []) : τ}`, the composite at the arrows' location of `⊢ A^⊥, τ`, and the
output `(1, [])` of sort `τ`: `CaseTyped.ProductExecutions`' `DiagInTyping` there. -/
theorem diagInTyping_arrow (hA : κ a = some A) (hτ : κ b = some τ) :
    DiagInTyping (prodOfLoc A τ) (arrowLocation κ a b) (rootSite 1) A τ where
  apart := ⟨by decide, by decide, by decide⟩
  srcSites := .inl rfl
  srcIn := union_single_sortAt_left
  srcOut := union_single_sortAt_right (by decide)
  inSites := arrowLocation_sites.mpr (.inl rfl)
  inSort := arrowLocation_sortAt_input.trans hA
  outSites := arrowLocation_sites.mpr (.inr rfl)
  outSort := arrowLocation_sortAt_output.trans hτ

/-- **The pairing's cut is a hub chain** (support; ledger S0.exec), for any `F` of the shape of an
arrow from `(5, [])` to `(1, [])`, typed: `F`, the wire, `Diag_A`. `diagInAtChain` at the output
`(1, [])`. -/
abbrev pairingCutChain (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hT : Typed S (prodOfLoc A τ) F) (hne : ∃ c, Occurs F c) : HubChain (diagInCut a F) :=
  diagInAtChain ⟨by decide, by decide, by decide⟩ hJ hT hne

/-- **A star of `F`, typed for the pairing's cut** (support; ledger S0.universe; the review of #493,
§1: "the proof must type the actual wire payload at A×A"): its input in `T_{A×A}`, its other rays
typed at the arrows' location of `⊢ A^⊥, τ`. `jointShape_typed_diagInAt` at the arrows' location. -/
theorem jointShape_typed_pairingCut (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) {c : Nat} {Γ : SortCtx S}
    (hΓ : ∀ p x, F.rayRef c p = some x → RayTyped S (prodOfLoc A τ) Γ x) :
    (∀ p π, F.rayRef c p = some (LocalisedStellar.siteRay true (.address (5, [])) π) →
      InT S Γ (.prod A A) π) ∧
    ∀ p x, F.rayRef c p = some x →
      (∀ π, x ≠ LocalisedStellar.siteRay true (.address (5, [])) π) →
        RayTyped S (arrowLocation κ a b) Γ x :=
  jointShape_typed_diagInAt union_single_sortAt_left (union_single_sortAt_right (by decide))
    (arrowLocation_sites.mpr (.inr rfl)) (arrowLocation_sortAt_output.trans hτ) hJ hΓ

/-- **The pairing's cut is sorted** (support; ledger S0.universe): both boundaries of sort `A × A`,
the wire's payload typed at `A × A` from the copy, not at the atom `a`'s sort. `diagInAtSorted` at
`diagInTyping_arrow`. -/
abbrev pairingCutSorted (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) :
    (pairingCutChain (a := a) hJ hT hne).C.Sorted (arrowLocation κ a b)
      (cutSites (.negAtom a) (4, []) (5, [])) :=
  diagInAtSorted hinh (diagInTyping_arrow hA hτ) hJ hT hne

/-- **The output star of a class of the pairing's cut has the shape of an arrow from `(0, [])` to
`(1, [])`** (support; ledger S0.sequent): its free rays are `Diag_A`'s `+(0)(x)` and its star of
`F`'s output. `diagInAt_starShape` at `diagInTyping_arrow`. -/
theorem pairingCut_starShape (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hτ : κ b = some τ) (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hT : Typed S (prodOfLoc A τ) F) (hne : ∃ c, Occurs F c)
    {δ : LinkDiagram (diagInCut a F) DualD} (hsat : δ.Saturated)
    (l : (pairingCutChain hJ hT hne).Line δ)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    StarShape (rootSite 0) [rootSite 1]
      (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) :=
  diagInAt_starShape O K hinh (diagInTyping_arrow hA hτ) hJ hT hne hsat l u

/-- **The joint tuples of a class of the pairing's cut, from its star of `F`** (support; ledger
S0.sequent; DT report l. 58, in `×` form): `(x, w)` exactly when `x` is a value of `A` and
`(pair(x, x), w)` a tuple of the star, under every principal solution. `diagInAt_starJointRel_iff`
at `diagInTyping_arrow`. -/
theorem pairingCut_starJointRel_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) {δ : LinkDiagram (diagInCut a F) DualD} (hsat : δ.Saturated)
    (l : (pairingCutChain hJ hT hne).Line δ)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {c : Nat}
    (hc : δ.map.vertex l.v₀ = 2 * c + 1) {s : RawStar signature} (hs : F c = some s)
    (v : Nat → Term signature) :
    StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1]
        (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) v ↔
      IsValue S A (v 0) ∧ StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s
        (pairValues (pairTerm (v 0) (v 0)) (v 1)) :=
  diagInAt_starJointRel_iff O K hinh (diagInTyping_arrow hA hτ) hJ hT hne hsat l u hc hs v

/-- **The pairing's cut has an execution** (support; ledger S0.exec, L.hMGU), under `HMGU`, for a
finite `F`: the classes of the stars of `F` whose guard meets the diagonal, by
`HubChain.exists_execution`. `diagInAt_exists_execution` at the output `(1, [])`. -/
theorem pairingCut_exists_execution (hMGU : HMGU) (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hU : UniverseOne (prodOfLoc A τ) F) (hne : ∃ c, Occurs F c) :
    ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, [])
      (diagStar (rootSite 0) (rootSite 4)) F E :=
  diagInAt_exists_execution hMGU ⟨by decide, by decide, by decide⟩ hJ hU hne

/-- **Every execution of the pairing's cut, star by star: the per-key normal form** (support;
ledger S0.exec, S0.sequent): for every representative and principal solution that `IsExecution`
admits, its stars correspond one to one, by an injective key, to the stars of `F` whose input
meets the diagonal; each has the shape of an arrow from `(0, [])` to `(1, [])`, and its tuples are
`(x, w)` with `(pair(x, x), w)` a tuple of its star of `F`. The key is taken by
`Classical.choose`. `diagInAt_execution_keys` at `diagInTyping_arrow`. -/
theorem pairingCut_execution_keys (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    ∃ key : E.Occurrence → Nat, (∀ o o', key o = key o' → o = o') ∧
      (∀ c s x w, F c = some s → StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s
        (pairValues (pairTerm x x) w) → ∃ o, key o = c) ∧
      ∀ o, ∃ s, F (key o) = some s ∧ StarShape (rootSite 0) [rootSite 1] (E.starAt o) ∧
        ∀ v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v ↔
          IsValue S A (v 0) ∧ StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s
            (pairValues (pairTerm (v 0) (v 0)) (v 1)) :=
  diagInAt_execution_keys O K hinh (diagInTyping_arrow hA hτ) hJ hT hne hE

/-- **Every execution of the pairing's cut is a typed, finite arrow from `A` to `τ`, whose
relation is `F`'s on the diagonal, with no split condition on `F`** (support; ledger S0.exec,
S0.sequent, S0.universe; the review of #527, item 6: "separate typed shape/support/relational
adequacy from SplitsWellShaped closure"): for `F` of the shape of an arrow from `(5, [])` to
`(1, [])`, typed and finite, with a star, every execution has the joint shape with the input
`(0, [])` and the output `(1, [])`, is typed at the arrows' location of `⊢ A^⊥, τ` with finite
support, and `(x, w)` is in its relation exactly when `x` is a value of `A` and `(pair(x, x), w)`
is in `F`'s. It may have no star. `diagInAt_execution_perStar` at `diagInTyping_arrow`. -/
theorem pairingCut_execution_perStar (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hU : UniverseOne (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    JointShape (rootSite 0) [rootSite 1] E ∧ MemberUniverse (arrowLocation κ a b) E ∧
      ∀ v, JointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] E v ↔
        IsValue S A (v 0) ∧ JointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] F
          (pairValues (pairTerm (v 0) (v 0)) (v 1)) :=
  diagInAt_execution_perStar O K hinh (diagInTyping_arrow hA hτ) hJ hU hne hE

/-- **Every execution of the pairing's cut is a typed, finite arrow from `A` to `τ` with disjoint
guards, whose relation is `F`'s on the diagonal** (support; ledger S0.exec, S0.sequent,
S0.universe, S0.H3c): for `F` of the shape of an arrow from `(5, [])` to `(1, [])`, typed and
finite, with well-shaped splits, every execution has the joint shape with the input `(0, [])` and
the output `(1, [])`, is typed at the arrows' location of `⊢ A^⊥, τ` with finite support, has
well-shaped splits (two of its stars realising one input meet `F` at one star, by `F`'s splits),
and `(x, w)` is in its relation exactly when `x` is a value of `A` and `(pair(x, x), w)` is in
`F`'s. `diagInAt_execution` at `diagInTyping_arrow`. -/
theorem pairingCut_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hτ : κ b = some τ) (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hU : UniverseOne (prodOfLoc A τ) F) (hsp : SplitsWellShaped (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    JointShape (rootSite 0) [rootSite 1] E ∧ MemberUniverse (arrowLocation κ a b) E ∧
      SplitsWellShaped (arrowLocation κ a b) E ∧
      ∀ v, JointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] E v ↔
        IsValue S A (v 0) ∧ JointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] F
          (pairValues (pairTerm (v 0) (v 0)) (v 1)) :=
  diagInAt_execution O K hinh (diagInTyping_arrow hA hτ) hJ hU hsp hne hE

end PairingCut

/-! ## `f × g`: it exists, and every one is a joint shape with the independent product relation -/

section ProdOfExecutions

variable {κ₁ κ₂ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C : CaseSort S.Base}
  {f g : RawConstellation signature}

/-- **`f × g` exists** (support; ledger S1.syntax, L.hMGU; DT report l. 273, with two arrows): under
`HMGU`, an execution of `f ∘ π₁` and one of `g ∘ π₂`, whose stars are arrow stars, and a joint
refinement of the two (`exists_jointRefinement`), for R_c-shaped `f : A → B` and `g : A → C` with a
star each, at one input atom `a` and one output atom `b`. `CaseTyped.ProductExecutions`'
`exists_jointProjections` at the output `(1, [])`. -/
theorem exists_prodOf (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k) :
    ∃ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F := by
  obtain ⟨G₁, G₂, F, hG₁, hG₂, hF⟩ :=
    exists_jointProjections hMGU O K hinh hA₁ hB hf hfne hA₂ hC hg hgne (rootSite 1)
  exact ⟨F, G₁, G₂, hG₁, hG₂, hF⟩

/-- **Every `f × g` is a non-empty, typed, finite single-leaf arrow from `A × A` to `B × C` with
disjoint guards, whose relation is `R_f × R_g`** (support; ledger S0.sequent, S0.universe, S0.H3c;
`prodTwice_execution` with two arrows): for every execution of `f ∘ π₁` and of `g ∘ π₂` and every
joint refinement of the two, whatever its principal unifiers and variants, `f × g` has the shape of
an arrow from `(5, [])` to `(1, [])`, is typed at `{(5, []) : A × A, (1, []) : B × C}` with finite
support, has well-shaped splits and a star, and `(x, w)` is in its relation exactly when
`x = pair(c, d)` and `w = pair(e₁, e₂)` with `(c, e₁) ∈ R_f` and `(d, e₂) ∈ R_g`, the two factors
independent: every ordered pair of stars of `f` and of `g` is matched, the diagonal ones and the
others alike. `CaseTyped.ProductExecutions`' `jointProjections_execution` at `prodOfLoc A (B × C)`
and the output `(1, [])`. -/
theorem prodOf_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k)
    {F : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F) :
    JointShape (rootSite 5) [rootSite 1] F ∧ UniverseOne (prodOfLoc A (.prod B C)) F ∧
      SplitsWellShaped (prodOfLoc A (.prod B C)) F ∧ (∃ c, Occurs F c) ∧
      ∀ v, JointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] F v ↔
        ∃ c d e₁ e₂, v 0 = pairTerm c d ∧ v 1 = pairTerm e₁ e₂ ∧
          ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f c e₁ ∧
          ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g d e₂ := by
  obtain ⟨G₁, G₂, hG₁, hG₂, hJR⟩ := hF
  exact jointProjections_execution O K hinh hA₁ hB hf hfne hA₂ hC hg hgne
    (L₂ := prodOfLoc A (.prod B C)) (Or.inl rfl) union_single_sortAt_left (Or.inr rfl)
    (union_single_sortAt_right (by decide)) hG₁ hG₂ hJR

/-- **`f × g` exists, for per-star arrows** (support; ledger S1.syntax, L.hMGU; the review of
#527, item 6): under `HMGU`, for per-star arrows `f : A → B` and `g : A → C` with a star each
(`PerStarArrow`: finite, typed, of the arrow shape star by star, with no split condition), an
execution of `f ∘ π₁`, one of `g ∘ π₂`, and a joint refinement of the two.
`CaseTyped.ProductExecutions`' `exists_jointProjections_perStar` at the output `(1, [])`. `HMGU`
enters in existence only. -/
theorem exists_prodOf_perStar (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : PerStarArrow κ₁ a b f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : PerStarArrow κ₂ a b g) (hgne : ∃ k, Occurs g k) :
    ∃ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F := by
  obtain ⟨G₁, G₂, F, hG₁, hG₂, hF⟩ :=
    exists_jointProjections_perStar hMGU O K hinh hA₁ hB hf hfne hA₂ hC hg hgne (rootSite 1)
  exact ⟨F, G₁, G₂, hG₁, hG₂, hF⟩

/-- **Every `f × g` of per-star arrows is a non-empty, typed, finite single-leaf arrow from
`A × A` to `B × C`, whose relation is `R_f × R_g`** (support; ledger S0.sequent, S0.universe; the
review of #527, item 6: "separate typed shape/support/relational adequacy from SplitsWellShaped
closure; an ill-split factor may give an ill-split result"): for per-star arrows `f : A → B` and
`g : A → C` with a star each, every execution of `f ∘ π₁` and of `g ∘ π₂` and every joint
refinement of the two, whatever its principal unifiers and variants, `f × g` has the shape of an
arrow from `(5, [])` to `(1, [])`, is typed at `{(5, []) : A × A, (1, []) : B × C}` with finite
support, has a star, and `(x, w)` is in its relation exactly when `x = pair(c, d)` and
`w = pair(e₁, e₂)` with `(c, e₁) ∈ R_f` and `(d, e₂) ∈ R_g`. An equality of relations. Its splits
are well-shaped exactly when both factors' are (`prodOf_splitsWellShaped_iff`), so nothing about
them is concluded here. `CaseTyped.ProductExecutions`' `jointProjections_execution_perStar` at
`prodOfLoc A (B × C)` and the output `(1, [])`. -/
theorem prodOf_execution_perStar (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : PerStarArrow κ₁ a b f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : PerStarArrow κ₂ a b g) (hgne : ∃ k, Occurs g k)
    {F : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F) :
    JointShape (rootSite 5) [rootSite 1] F ∧ UniverseOne (prodOfLoc A (.prod B C)) F ∧
      (∃ c, Occurs F c) ∧
      ∀ v, JointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] F v ↔
        ∃ c d e₁ e₂, v 0 = pairTerm c d ∧ v 1 = pairTerm e₁ e₂ ∧
          ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f c e₁ ∧
          ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g d e₂ := by
  obtain ⟨G₁, G₂, hG₁, hG₂, hJR⟩ := hF
  exact jointProjections_execution_perStar O K hinh hA₁ hB hf hfne hA₂ hC hg hgne
    (L₂ := prodOfLoc A (.prod B C)) (Or.inl rfl) union_single_sortAt_left (Or.inr rfl)
    (union_single_sortAt_right (by decide)) hG₁ hG₂ hJR

end ProdOfExecutions

/-! ## The pairing's executions: existence, shape and relation -/

section PairingExecutions

variable {κ₁ κ₂ κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C : CaseSort S.Base}
  {f g : RawConstellation signature}

/-- **The pairing's constructions exist, for per-star arrows** (support; ledger S1.syntax, S1.wire,
L.hMGU; the review of #527, item 6), under `HMGU`: for per-star arrows `f : A → B` and
`g : A → C` with a star each, an `f × g` (`exists_prodOf_perStar`), and, for every `f × g`, an
execution of its cut against `Diag_A` (`pairingCut_exists_execution`); so a pairing execution
(`PairingExecution`). `HMGU` is a hypothesis of existence only: every other statement about the
pairing of per-star arrows quantifies over the executions there are. -/
theorem pairing_exists_execution_perStar (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : PerStarArrow κ₁ a b f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : PerStarArrow κ₂ a b g) (hgne : ∃ k, Occurs g k) :
    (∃ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
        f g F) ∧
      (∀ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) f g F →
        ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
          F E) ∧
      ∃ E, PairingExecution a f g E := by
  have hex : ∀ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
      (rootSite 1) f g F →
      ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
        F E := fun F hF => by
    obtain ⟨hJ, hU, hFne, -⟩ :=
      prodOf_execution_perStar O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
    exact pairingCut_exists_execution hMGU hJ hU hFne
  obtain ⟨F, hF⟩ := exists_prodOf_perStar hMGU O K hinh hA₁ hB hf hfne hA₂ hC hg hgne
  obtain ⟨E, hE⟩ := hex F hF
  exact ⟨⟨F, hF⟩, hex, E, F, hF, hE⟩

/-- **The pairing's constructions exist** (support; ledger S1.syntax, S1.wire, L.hMGU), under
`HMGU`: an `f × g` (`exists_prodOf`), and, for every `f × g`, an execution of its cut against
`Diag_A` (`pairingCut_exists_execution`); so a pairing execution (`PairingExecution`). `HMGU`
enters here only. `pairing_exists_execution_perStar` at R_c-shaped arrows. -/
theorem pairing_exists_execution (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k) :
    (∃ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
        f g F) ∧
      (∀ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) f g F →
        ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
          F E) ∧
      ∃ E, PairingExecution a f g E :=
  pairing_exists_execution_perStar hMGU O K hinh hA₁ hB (perStarArrow_of_rcShaped hA₁ hf) hfne
    hA₂ hC (perStarArrow_of_rcShaped hA₂ hg) hgne

/-- **Every pairing execution of per-star arrows is a per-star arrow `A → B × C`, whose relation
pairs `R_f` and `R_g` on one input** (support; ledger S0.exec, S0.sequent, S0.universe; the review
of #527, item 6: "separate typed shape/support/relational adequacy from SplitsWellShaped closure;
an ill-split factor may give an ill-split result"): for per-star arrows `f : A → B` and
`g : A → C` with a star each, every `f × g` and every execution of its cut against `Diag_A`,
whatever the representatives and principal solutions, is a per-star arrow (`PerStarArrow`): the
arrows' shape from `(0, [])` to `(1, [])`, typed at the arrows' location of `⊢ A^⊥, B × C`, with
finite support; and `(x, y)` is in its relation exactly when `y = pair(e₁, e₂)` with
`(x, e₁) ∈ R_f` and `(x, e₂) ∈ R_g`. An equality of relations. It may have no star: two factors
with no compatible pair, their guards meeting at no closed value. No split condition is asked, and
none is concluded: the pairing's splits are well-shaped exactly when distinct compatible pairs
share no input (`pairing_splitsWellShaped_iff`), which `pairing_execution` has for R_c-shaped
factors. So per-star arrows are closed under pairing by execution, as under composition
(`composite_execution_perStarArrow`). No `HMGU`. -/
theorem pairing_execution_perStarArrow (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : PerStarArrow κ₁ a b f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : PerStarArrow κ₂ a b g) (hgne : ∃ k, Occurs g k)
    (hA : κ a = some A) (hBC : κ b = some (.prod B C)) {E : RawConstellation signature}
    (hE : PairingExecution a f g E) :
    PerStarArrow κ a b E ∧
      ∀ x y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) E x y ↔
        ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧
          ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f x e₁ ∧
          ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g x e₂ := by
  obtain ⟨F, hF, hE⟩ := hE
  obtain ⟨hJ, hU, hFne, hrelF⟩ :=
    prodOf_execution_perStar O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
  obtain ⟨hJE, hUE, hrelE⟩ := pairingCut_execution_perStar O K hinh hA hBC hJ hU hFne hE
  have hAS := ArrowShape.of_jointShape hJE
  refine ⟨⟨hUE.2, hUE.1, hAS⟩, fun x y => ?_⟩
  show ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) E (pairValues x y 0)
    (pairValues x y 1) ↔ _
  rw [← jointRel_singleton_iff hAS (pairValues x y), hrelE, hrelF]
  constructor
  · rintro ⟨-, c, d, e₁, e₂, hv0, hv1, hc, hd⟩
    have hv0' : pairTerm x x = pairTerm c d := hv0
    obtain ⟨rfl, rfl⟩ := pairTerm_inj hv0'
    exact ⟨e₁, e₂, hv1, hc, hd⟩
  · rintro ⟨e₁, e₂, hy, h₁, h₂⟩
    exact ⟨(isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₁)
      (arrowLocation_sortAt_output.trans hB) h₁).1, x, x, e₁, e₂, rfl, hy, h₁, h₂⟩

/-- **Every pairing execution is a typed, finite single-leaf arrow from `A` to `B × C` with
disjoint guards, whose relation pairs `R_f` and `R_g` on one input** (support; ledger S0.exec,
S0.sequent, S0.universe, S0.H3c): for every `f × g` and every execution of its cut against
`Diag_A`, whatever the representatives and principal solutions, the arrows' shape from `(0, [])`
to `(1, [])`, typed at the arrows' location of `⊢ A^⊥, B × C` with finite support, well-shaped
splits, and `(x, y)` in its relation exactly when `y = pair(e₁, e₂)` with `(x, e₁) ∈ R_f` and
`(x, e₂) ∈ R_g`. The shape, the typing, the support and the relation are
`pairing_execution_perStarArrow`'s, at R_c-shaped arrows; the well-shaped splits are added here,
through `f × g`'s (`prodOf_execution`) and the diagonal cut's (`pairingCut_execution`). -/
theorem pairing_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k) (hA : κ a = some A)
    (hBC : κ b = some (.prod B C)) {E : RawConstellation signature}
    (hE : PairingExecution a f g E) :
    ArrowShape (rootSite 0) (rootSite 1) E ∧ MemberUniverse (arrowLocation κ a b) E ∧
      SplitsWellShaped (arrowLocation κ a b) E ∧
      ∀ x y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) E x y ↔
        ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧
          ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f x e₁ ∧
          ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g x e₂ := by
  obtain ⟨hP, hrel⟩ := pairing_execution_perStarArrow O K hinh hA₁ hB
    (perStarArrow_of_rcShaped hA₁ hf) hfne hA₂ hC (perStarArrow_of_rcShaped hA₂ hg) hgne hA hBC hE
  obtain ⟨F, hF, hE⟩ := hE
  obtain ⟨hJ, hU, hsp, hFne, -⟩ := prodOf_execution O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
  exact ⟨hP.shape, ⟨hP.typed, hP.support⟩,
    (pairingCut_execution O K hinh hA hBC hJ hU hsp hFne hE).2.2.1, hrel⟩

end PairingExecutions

/-! ## Item 2: the occurrence correspondences, of `f × g` and of the pairing

Both are bijections characterised by relations, and they share their machinery (the review of
#519, item 7: "Factor the key-composition machinery shared by prodOf_bijection and
pairing_bijection into small generic correspondence helpers"):
- a key that carries one family of relations to another, injectively and onto, is the bijection
  that the relations characterise, when the second family names its indices
  (`exists_bijection_of_relations`);
- the composite key of `f × g`, the joint refinement's key onto the pairs of the projections'
  stars followed by the projections' keys onto the stars of `f` and of `g` (`prodOf_keys`);
- a pair of stars is named by its relation, through one tuple (`prodStarRel_key_unique`,
  `pairStarRel_key_unique`), and the joint relation is the product relation on the diagonal
  (`prodStarRel_diag_iff`).
The keys are relative to the factors' presentations. They are not #511's literal normal forms
(`CaseTyped.ProductLiteralCopyLaw`'s `prodTwice_bijection`, `diagIn_bijection`), which stay as they
are: a relation does not record a star's literal provenance. -/

variable (S) in
/-- **The joint relation of a pair of arrow stars** (support; ledger S0.sequent): the tuples
`(x, pair(e₁, e₂))` with `(x, e₁)` a tuple of the first star, at `L₁`, and `(x, e₂)` of the
second, at `L₂`, both at the arrows' sites. Two stars are *compatible* when it has a tuple: their
guards meet at a closed value, which both realise. -/
def PairStarRel (L₁ L₂ : Location S) (s₁ s₂ : RawStar signature) (v : Nat → Term signature) :
    Prop :=
  ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧
    StarJointRel S L₁ (rootSite 0) [rootSite 1] s₁ (pairValues (v 0) e₁) ∧
    StarJointRel S L₂ (rootSite 0) [rootSite 1] s₂ (pairValues (v 0) e₂)

variable (S) in
/-- **The joint relation of a star of `f × g`** (support; ledger S0.sequent): the tuples
`(pair(c, d), pair(e₁, e₂))` with `(c, e₁)` a tuple of the first star, at `L₁`, and `(d, e₂)` of
the second, at `L₂`, the two factors independent. -/
def ProdStarRel (L₁ L₂ : Location S) (s₁ s₂ : RawStar signature) (v : Nat → Term signature) :
    Prop :=
  ∃ c d e₁ e₂, v 0 = pairTerm c d ∧ v 1 = pairTerm e₁ e₂ ∧
    StarJointRel S L₁ (rootSite 0) [rootSite 1] s₁ (pairValues c e₁) ∧
    StarJointRel S L₂ (rootSite 0) [rootSite 1] s₂ (pairValues d e₂)

/-- **A key that carries one family of relations to another, injectively and onto, is the
bijection that the relations characterise** (support; no ledger item): for relations `R a` and
`Q b` over one type of tuples, a map `fw` with `R a = Q (fw a)` that is injective and onto, and
`Q` naming its indices (two indices with one relation are one), there is a bijection `e` such
that each `a` has the relation of `e a`, and `e a = b` exactly when `a` and `b` have one relation.
So `e` is unique. Generic: nothing here is about stars. -/
theorem exists_bijection_of_relations {α β γ : Type} {R : α → γ → Prop} {Q : β → γ → Prop}
    (fw : α → β) (hrel : ∀ a v, R a v ↔ Q (fw a) v) (hinj : Function.Injective fw)
    (hsurj : Function.Surjective fw) (hsep : ∀ b b', (∀ v, Q b v ↔ Q b' v) → b = b') :
    ∃ e : IndexBijection α β, ∀ a, (∀ v, R a v ↔ Q (e.forward a) v) ∧
      ∀ b, e.forward a = b ↔ ∀ v, (R a v ↔ Q b v) :=
  ⟨IndexBijection.ofBijective fw hinj hsurj, fun a => ⟨hrel a, fun _ =>
    ⟨fun h => h ▸ hrel a, fun h => hsep _ _ fun v => (hrel a v).symm.trans (h v)⟩⟩⟩

/-- **The joint relation is the product relation on the diagonal** (support; ledger S0.sequent):
`(pair(x, x), w)` is a tuple of the independent product of two stars exactly when `(x, w)` is one
of their joint relation, `pair` being injective. What the diagonal cut does to a star of
`f × g`. -/
theorem prodStarRel_diag_iff {L₁ L₂ : Location S} {s₁ s₂ : RawStar signature}
    (x w : Term signature) :
    ProdStarRel S L₁ L₂ s₁ s₂ (pairValues (pairTerm x x) w) ↔
      PairStarRel S L₁ L₂ s₁ s₂ (pairValues x w) := by
  constructor
  · rintro ⟨c, d, e₁, e₂, h0, hv1, hc, hd⟩
    have h0' : pairTerm x x = pairTerm c d := h0
    obtain ⟨rfl, rfl⟩ := pairTerm_inj h0'
    exact ⟨e₁, e₂, hv1, hc, hd⟩
  · rintro ⟨e₁, e₂, hv1, h₁, h₂⟩
    exact ⟨x, x, e₁, e₂, rfl, hv1, h₁, h₂⟩

/-- **A constellation of the joint shape has it star by star** (support; ledger S0.sequent): the
converse of `CaseTyped.JointRelations`' `JointShape.of_starShape`, a star's rays read through
`rayRef`. What `splitsWellShaped_of_inputs` asks of a per-star arrow, whose shape is stated on the
constellation. No choice. -/
theorem JointShape.starShape {i : StableSite} {os : List StableSite}
    {Φ : RawConstellation signature} (h : JointShape i os Φ) {k : Nat} {s : RawStar signature}
    (hs : Φ k = some s) : StarShape i os s where
  sign {j c ℓ u} hj :=
    h.sign (k := k) (p := j.val) (by rw [rayRef_eq_rayAt hs, starRayAt_val, hj])
  input := by
    obtain ⟨p, π, hp⟩ := h.input k (by unfold Occurs; rw [hs]; rfl)
    obtain ⟨j, hj, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
    exact ⟨j, π, hj⟩
  output o ho := by
    obtain ⟨p, t, hp⟩ := h.output k (by unfold Occurs; rw [hs]; rfl) o ho
    obtain ⟨j, hj, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
    exact ⟨j, t, hj⟩
  uniq {j j' c ℓ u u'} hj hj' :=
    Fin.ext (h.uniq (k := k) (by rw [rayRef_eq_rayAt hs, starRayAt_val, hj])
      (by rw [rayRef_eq_rayAt hs, starRayAt_val, hj']))

section Correspondence

variable {κ₁ κ₂ κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C : CaseSort S.Base}
  {f g : RawConstellation signature}

/-- **The independent product relation names its pair of stars** (support; ledger S0.sequent): two
pairs of a star of `f` and a star of `g`, R_c-shaped, whose product relations share a tuple are
one pair: each factor's two stars realise one input, so they are one
(`eq_of_starJointRel_input`). No assumption that equal relations identify occurrences: a tuple is
asked. -/
theorem prodStarRel_key_unique (hA₁ : κ₁ a = some A) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hA₂ : κ₂ a = some A) (hg : RcShaped κ₂ (arrowPlacement a b) g)
    {kl kl' : f.Occurrence × g.Occurrence} {v : Nat → Term signature}
    (h : ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
      (g.starAt kl.2) v)
    (h' : ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl'.1)
      (g.starAt kl'.2) v) : kl = kl' := by
  obtain ⟨c, d, e₁, e₂, h0, -, hk, hl⟩ := h
  obtain ⟨c', d', e₁', e₂', h0', -, hk', hl'⟩ := h'
  obtain ⟨hc, hd⟩ := pairTerm_inj (h0.symm.trans h0')
  exact Prod.ext
    (Subtype.ext (eq_of_starJointRel_input hA₁ hf (Option.some_get kl.1.property).symm
      (Option.some_get kl'.1.property).symm hk hk' hc))
    (Subtype.ext (eq_of_starJointRel_input hA₂ hg (Option.some_get kl.2.property).symm
      (Option.some_get kl'.2.property).symm hl hl' hd))

/-- **The joint relation names its pair of stars** (support; ledger S0.sequent): two pairs of a
star of `f` and a star of `g`, R_c-shaped, whose joint relations share a tuple are one pair
(`eq_of_starJointRel_input`, on each factor). -/
theorem pairStarRel_key_unique (hA₁ : κ₁ a = some A) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hA₂ : κ₂ a = some A) (hg : RcShaped κ₂ (arrowPlacement a b) g)
    {kl kl' : f.Occurrence × g.Occurrence} {v : Nat → Term signature}
    (h : PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
      (g.starAt kl.2) v)
    (h' : PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl'.1)
      (g.starAt kl'.2) v) : kl = kl' := by
  obtain ⟨e₁, e₂, -, hk, hl⟩ := h
  obtain ⟨e₁', e₂', -, hk', hl'⟩ := h'
  exact Prod.ext
    (Subtype.ext (eq_of_starJointRel_input hA₁ hf (Option.some_get kl.1.property).symm
      (Option.some_get kl'.1.property).symm hk hk' rfl))
    (Subtype.ext (eq_of_starJointRel_input hA₂ hg (Option.some_get kl.2.property).symm
      (Option.some_get kl'.2.property).symm hl hl' rfl))

/-- **The keyed correspondence of `f × g`, for per-star arrows** (support; ledger S0.exec; the
review of #527, item 6: "a provenance-keyed correspondence valid for per-star factors (actual map,
injection, coverage …, exact per-key joint relation)"): for per-star arrows `f : A → B` and
`g : A → C` with a star each, every execution of `f ∘ π₁` and of `g ∘ π₂` and every joint
refinement of the two, whatever its principal unifiers and variants, the joint refinement's key
onto the pairs of the projections' stars (`IsJointRefinement`), followed by the projections' keys
onto the stars of `f` and of `g` (`projCut_execution_keys_perStar`), is a map of `F`'s occurrences
to the pairs of a star of `f` and a star of `g` that is injective, by the three keys' injectivity;
onto *all* pairs, since the projections' guards `pair(π_k, y)` and `pair(x, γ_l)` always meet; and
that carries each occurrence's relation to its pair's independent product
(`jointRefinement_star_two`). And every pair's product relation has a tuple, each star of `f` and
of `g` having one. A correspondence of occurrences, by provenance: the key is the pair of stars
that the occurrence's joint star and its two lines pass through, so two equal stars of `f` key
different occurrences, with one relation. That the pair is the only one with its relation
(`prodOf_bijection`) needs R_c-shaped factors (`prodStarRel_key_unique`), and is false here:
`CaseTyped.PerStarPairingCalibration`. -/
theorem prodOf_keys_perStar (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : PerStarArrow κ₁ a b f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : PerStarArrow κ₂ a b g) (hgne : ∃ k, Occurs g k)
    {F : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F) :
    ∃ fw : F.Occurrence → f.Occurrence × g.Occurrence,
      Function.Injective fw ∧ Function.Surjective fw ∧
      (∀ c v, StarJointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] (F.starAt c)
          v ↔ ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
            (f.starAt (fw c).1) (g.starAt (fw c).2) v) ∧
      ∀ kl : f.Occurrence × g.Occurrence, ∃ v,
        ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
          (g.starAt kl.2) v := by
  obtain ⟨G₁, G₂, hG₁, hG₂, h₁, h₂, key₂, hinj₂, hcov₂, hstar₂⟩ := hF
  obtain ⟨-, hU₁, -⟩ := projCut_execution_perStar O K hinh false hA₁ hB hf hfne hG₁
  obtain ⟨-, hU₂, -⟩ := projCut_execution_perStar O K hinh true hA₂ hC hg hgne hG₂
  have hσ₁ : (projLoc A B).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁ : (projLoc A B).sortAt (rootSite 1) = some B := union_single_sortAt_right (by decide)
  have hσ₁' : (projLoc A C).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁' : (projLoc A C).sortAt (rootSite 1) = some C := union_single_sortAt_right (by decide)
  have hσ₂ : (prodOfLoc A (.prod B C)).sortAt (rootSite 5) = some (.prod A A) :=
    union_single_sortAt_left
  have hτ₂ : (prodOfLoc A (.prod B C)).sortAt (rootSite 1) = some (.prod B C) :=
    union_single_sortAt_right (by decide)
  have per₂ := jointRefinement_star_two O K hinh (L₂ := prodOfLoc A (.prod B C)) hσ₁ hτ₁ hσ₁'
    hτ₁' (Or.inl rfl) hσ₂ (Or.inr rfl) hτ₂ hU₁.1 hU₂.1 hstar₂
  obtain ⟨key₁, hinj₁, hon₁, hper₁⟩ :=
    projCut_execution_keys_perStar O K hinh false hA₁ hB hf hfne hG₁
  obtain ⟨key₁', hinj₁', hon₁', hper₁'⟩ :=
    projCut_execution_keys_perStar O K hinh true hA₂ hC hg hgne hG₂
  have hf1 : ∀ o₁, (f (key₁ o₁)).isSome = true := fun o₁ => by
    obtain ⟨s, hs, -⟩ := hper₁ o₁
    rw [hs]
    rfl
  have hg1 : ∀ o₂, (g (key₁' o₂)).isSome = true := fun o₂ => by
    obtain ⟨s, hs, -⟩ := hper₁' o₂
    rw [hs]
    rfl
  let fw : F.Occurrence → f.Occurrence × g.Occurrence := fun c =>
    (⟨key₁ (key₂ c).1, hf1 _⟩, ⟨key₁' (key₂ c).2, hg1 _⟩)
  have hvalf : ∀ {s : RawStar signature} {k : Nat} {x e₁ : Term signature}, f k = some s →
      StarJointRel S (arrowLocation κ₁ a b) (rootSite 0) [rootSite 1] s (pairValues x e₁) →
      IsValue S A x := fun {s k x e₁} hs h =>
    (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₁)
      (arrowLocation_sortAt_output.trans hB)
      ((jointRel_singleton_iff hf.shape (pairValues x e₁)).mp
        ⟨k, s, hs, h⟩)).1
  have hvalg : ∀ {s : RawStar signature} {k : Nat} {x e₂ : Term signature}, g k = some s →
      StarJointRel S (arrowLocation κ₂ a b) (rootSite 0) [rootSite 1] s (pairValues x e₂) →
      IsValue S A x := fun {s k x e₂} hs h =>
    (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₂)
      (arrowLocation_sortAt_output.trans hC)
      ((jointRel_singleton_iff hg.shape (pairValues x e₂)).mp
        ⟨k, s, hs, h⟩)).1
  -- every star of `f` and of `g` has a tuple, read off a star of the projections' executions
  have hftuple : ∀ k : f.Occurrence, ∃ x e, StarJointRel S (arrowLocation κ₁ a b) (rootSite 0)
      [rootSite 1] (f.starAt k) (pairValues x e) := fun k => by
    obtain ⟨o₁, ho₁⟩ := hon₁ k.val k.property
    obtain ⟨sf, hsf, hsh, hrel₁⟩ := hper₁ o₁
    obtain ⟨Γ, hΓ⟩ := hU₁.1 o₁.val (G₁.starAt o₁) (Option.some_get o₁.property).symm
    obtain ⟨w, hw, -⟩ := hsh.exists_starJointRel S (RayTyped.restrictCtx hΓ)
      (O.closedSorted_sortedGrounding (fun x s hx => sortInhabited_of_restrictCtx hΓ hx) Term.var)
    obtain ⟨c, -, -, -, hc⟩ := (hrel₁ w).mp hw
    rw [ho₁] at hsf
    exact ⟨c, w 1, by rw [starAt_eq_of_eq_some hsf]; exact hc⟩
  have hgtuple : ∀ l : g.Occurrence, ∃ x e, StarJointRel S (arrowLocation κ₂ a b) (rootSite 0)
      [rootSite 1] (g.starAt l) (pairValues x e) := fun l => by
    obtain ⟨o₂, ho₂⟩ := hon₁' l.val l.property
    obtain ⟨sg, hsg, hsh, hrel₁'⟩ := hper₁' o₂
    obtain ⟨Γ, hΓ⟩ := hU₂.1 o₂.val (G₂.starAt o₂) (Option.some_get o₂.property).symm
    obtain ⟨w, hw, -⟩ := hsh.exists_starJointRel S (RayTyped.restrictCtx hΓ)
      (O.closedSorted_sortedGrounding (fun x s hx => sortInhabited_of_restrictCtx hΓ hx) Term.var)
    obtain ⟨c, -, -, -, hc⟩ := (hrel₁' w).mp hw
    rw [ho₂] at hsg
    exact ⟨c, w 1, by rw [starAt_eq_of_eq_some hsg]; exact hc⟩
  -- the relation of each occurrence, through the two keys
  have hrelF : ∀ c v, StarJointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1]
      (F.starAt c) v ↔ ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
        (f.starAt (fw c).1) (g.starAt (fw c).2) v := by
    intro c v
    obtain ⟨-, -, hrel₂⟩ := per₂ c
    obtain ⟨sf, hsf, -, hrel₁⟩ := hper₁ (key₂ c).1
    obtain ⟨sg, hsg, -, hrel₁'⟩ := hper₁' (key₂ c).2
    have hfs : f.starAt (fw c).1 = sf := starAt_eq_of_eq_some hsf
    have hgs : g.starAt (fw c).2 = sg := starAt_eq_of_eq_some hsg
    rw [hrel₂]
    unfold ProdStarRel
    rw [hfs, hgs]
    constructor
    · rintro ⟨e₁, e₂, hv1, hG₁, hG₂⟩
      obtain ⟨c₁, d₁, -, hcd, hc⟩ := (hrel₁ _).mp hG₁
      obtain ⟨c₂, d₂, -, hcd', hc'⟩ := (hrel₁' _).mp hG₂
      have e₀ : pairTerm c₁ d₁ = pairTerm d₂ c₂ := hcd.symm.trans hcd'
      obtain ⟨-, e₀₂⟩ := pairTerm_inj e₀
      refine ⟨c₁, d₁, e₁, e₂, hcd, hv1, hc, ?_⟩
      rw [e₀₂]
      exact hc'
    · rintro ⟨c₁, d₁, e₁, e₂, hv0, hv1, hc, hd⟩
      exact ⟨e₁, e₂, hv1, (hrel₁ _).mpr ⟨c₁, d₁, hvalg hsg hd, hv0, hc⟩,
        (hrel₁' _).mpr ⟨d₁, c₁, hvalf hsf hc, hv0, hd⟩⟩
  have hinj : Function.Injective fw := by
    intro c c' h
    have e₁ : (key₂ c).1 = (key₂ c').1 :=
      hinj₁ _ _ (congrArg Subtype.val (congrArg Prod.fst h))
    have e₂ : (key₂ c).2 = (key₂ c').2 :=
      hinj₁' _ _ (congrArg Subtype.val (congrArg Prod.snd h))
    exact hinj₂ _ _ (Prod.ext e₁ e₂)
  have hsurj : ∀ kl : f.Occurrence × g.Occurrence, ∃ c, fw c = kl := by
    rintro ⟨k, l⟩
    obtain ⟨x₁, e₁, hk⟩ := hftuple k
    obtain ⟨x₂, e₂, hl⟩ := hgtuple l
    obtain ⟨o₁, ho₁⟩ := hon₁ k.val k.property
    obtain ⟨o₂, ho₂⟩ := hon₁' l.val l.property
    obtain ⟨sf, hsf, -, hrel₁⟩ := hper₁ o₁
    obtain ⟨sg, hsg, -, hrel₁'⟩ := hper₁' o₂
    rw [ho₁] at hsf
    rw [ho₂] at hsg
    have hk' : StarJointRel S (arrowLocation κ₁ a b) (rootSite 0) [rootSite 1] sf
        (pairValues x₁ e₁) := by
      rw [← starAt_eq_of_eq_some hsf]
      exact hk
    have hl' : StarJointRel S (arrowLocation κ₂ a b) (rootSite 0) [rootSite 1] sg
        (pairValues x₂ e₂) := by
      rw [← starAt_eq_of_eq_some hsg]
      exact hl
    have hG₁ : StarJointRel S (projLoc A B) (rootSite 5) [rootSite 1] (G₁.starAt o₁)
        (pairValues (pairTerm x₁ x₂) e₁) := (hrel₁ _).mpr ⟨x₁, x₂, hvalg hsg hl', rfl, hk'⟩
    have hG₂ : StarJointRel S (projLoc A C) (rootSite 5) [rootSite 1] (G₂.starAt o₂)
        (pairValues (pairTerm x₁ x₂) e₂) := (hrel₁' _).mpr ⟨x₂, x₁, hvalf hsf hk', rfl, hl'⟩
    obtain ⟨π₁, t₁, ha₁⟩ := h₁ o₁
    obtain ⟨π₂, t₂, ha₂⟩ := h₂ o₂
    obtain ⟨-, -, α₁, -, hα₁, -⟩ := (starJointRel_arrowStar_iff ha₁ _).mp hG₁
    obtain ⟨-, -, α₂, -, hα₂, -⟩ := (starJointRel_arrowStar_iff ha₂ _).mp hG₂
    obtain ⟨c, hc⟩ := hcov₂ o₁ o₂ π₁ t₁ π₂ t₂ ha₁ ha₂ ⟨α₁, α₂, hα₁.trans hα₂.symm⟩
    refine ⟨c, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · show key₁ (key₂ c).1 = k.val
      rw [hc]
      exact ho₁
    · show key₁' (key₂ c).2 = l.val
      rw [hc]
      exact ho₂
  exact ⟨fw, hinj, hsurj, hrelF, fun kl => by
    obtain ⟨x₁, e₁, hk⟩ := hftuple kl.1
    obtain ⟨x₂, e₂, hl⟩ := hgtuple kl.2
    exact ⟨pairValues (pairTerm x₁ x₂) (pairTerm e₁ e₂), x₁, x₂, e₁, e₂, rfl, rfl, hk, hl⟩⟩

/-- **The composite key of `f × g`** (support; ledger S0.exec): for every execution of `f ∘ π₁`
and of `g ∘ π₂` and every joint refinement of the two, whatever its principal unifiers and
variants, the joint refinement's key onto the pairs of the projections' stars
(`IsJointRefinement`), followed by the projections' keys onto the stars of `f` and of `g`
(`projCut_execution_keys`), is a map of `F`'s occurrences to the pairs of a star of `f` and a star
of `g` that is injective, by the three keys' injectivity; onto, every pair being matched, since
the projections' guards `pair(π_k, y)` and `pair(x, γ_l)` always meet; and that carries each
occurrence's relation to its pair's independent product (`jointRefinement_star_two`). And every
pair's product relation has a tuple, each star of `f` and of `g` having one. The key composition
that `prodOf_bijection` and `pairing_bijection` share. `prodOf_keys_perStar` at R_c-shaped
arrows. -/
theorem prodOf_keys (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k)
    {F : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F) :
    ∃ fw : F.Occurrence → f.Occurrence × g.Occurrence,
      Function.Injective fw ∧ Function.Surjective fw ∧
      (∀ c v, StarJointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] (F.starAt c)
          v ↔ ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
            (f.starAt (fw c).1) (g.starAt (fw c).2) v) ∧
      ∀ kl : f.Occurrence × g.Occurrence, ∃ v,
        ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
          (g.starAt kl.2) v :=
  prodOf_keys_perStar O K hinh hA₁ hB (perStarArrow_of_rcShaped hA₁ hf) hfne hA₂ hC
    (perStarArrow_of_rcShaped hA₂ hg) hgne hF

/-- **`f × g` has well-shaped splits exactly when `f` and `g` have** (support; ledger S0.H3c; the
review of #527, item 6: "separate typed shape/support/relational adequacy from SplitsWellShaped
closure; an ill-split factor may give an ill-split result"): for per-star arrows `f : A → B` and
`g : A → C` with a star each and every `f × g`, whatever its executions, principal unifiers and
variants. What is true of the splits of `f × g` in place of their closure, which
`prodOf_execution` has for R_c-shaped factors.
- (⇐) Two occurrences that realise one input `pair(c, d)` have pairs whose stars of `f` realise
  `c` and whose stars of `g` realise `d` (`prodOf_keys_perStar`), so one pair
  (`eq_of_starJointRel_of_splits`, on each factor), so they are one; and a typed constellation of
  the shape in which that holds has well-shaped splits (`splitsWellShaped_of_inputs`).
- (⇒) Two stars of `f` that realise one input `c`, each with one star of `g`, which realises some
  `d`, key two occurrences of `f × g` that realise `pair(c, d)`: they are one, by `f × g`'s
  splits, so the two stars are one. Likewise for `g`, with a star of `f`.
So an ill-split factor gives an ill-split `f × g`, and only that does. -/
theorem prodOf_splitsWellShaped_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : PerStarArrow κ₁ a b f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : PerStarArrow κ₂ a b g) (hgne : ∃ k, Occurs g k)
    {F : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F) :
    SplitsWellShaped (prodOfLoc A (.prod B C)) F ↔
      SplitsWellShaped (arrowLocation κ₁ a b) f ∧ SplitsWellShaped (arrowLocation κ₂ a b) g := by
  obtain ⟨hJ, hU, -, -⟩ := prodOf_execution_perStar O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
  obtain ⟨fw, hinj, hsurj, hrel, htup⟩ :=
    prodOf_keys_perStar O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
  have hσF : (prodOfLoc A (.prod B C)).sortAt (rootSite 5) = some (.prod A A) :=
    union_single_sortAt_left
  have hctF : (prodOfLoc A (.prod B C)).IsCaseTyped (rootSite 5) := ⟨_, .inl rfl, hσF⟩
  have hct₁ := (arrowLocation_isCaseTyped hA₁ hB).1
  have hct₂ := (arrowLocation_isCaseTyped hA₂ hC).1
  -- a star's joint relation reads its tuple at `0` and `1`
  have pv : ∀ (w : Nat → Term signature) (n : Nat), n < [rootSite 1].length + 1 →
      w n = pairValues (w 0) (w 1) n := fun w n hn => by
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl
  constructor
  · intro hsp
    -- two pairs whose product relations share an input are one
    have hone : ∀ {kl kl' : f.Occurrence × g.Occurrence} {v v' : Nat → Term signature},
        ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
          (g.starAt kl.2) v →
        ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl'.1)
          (g.starAt kl'.2) v' → v 0 = v' 0 → kl = kl' := fun {kl kl' v v'} h h' h0 => by
      obtain ⟨c, rfl⟩ := hsurj kl
      obtain ⟨c', rfl⟩ := hsurj kl'
      exact congrArg fw (Subtype.ext (eq_of_starJointRel_of_splits hsp hJ hctF
        (Option.some_get c.property).symm (Option.some_get c'.property).symm
        ((hrel c v).mpr h) ((hrel c' v').mpr h') h0))
    refine ⟨splitsWellShaped_of_inputs O (arrowLocation_sortAt_input.trans hA₁)
      (fun k s hs => hf.shape.jointShape.starShape hs) hf.typed
      fun k k' s s' w w' hs hs' hw hw' h0 => ?_,
      splitsWellShaped_of_inputs O (arrowLocation_sortAt_input.trans hA₂)
      (fun k s hs => hg.shape.jointShape.starShape hs) hg.typed
      fun l l' s s' w w' hs hs' hw hw' h0 => ?_⟩
    · obtain ⟨l₀, hl₀⟩ := hgne
      have hk : (f k).isSome = true := by rw [hs]; rfl
      have hk' : (f k').isSome = true := by rw [hs']; rfl
      obtain ⟨-, -, d, -, e₂, -, -, -, hl⟩ := htup (⟨k, hk⟩, ⟨l₀, hl₀⟩)
      have e := hone (kl := (⟨k, hk⟩, ⟨l₀, hl₀⟩)) (kl' := (⟨k', hk'⟩, ⟨l₀, hl₀⟩))
        (v := pairValues (pairTerm (w 0) d) (pairTerm (w 1) e₂))
        (v' := pairValues (pairTerm (w' 0) d) (pairTerm (w' 1) e₂))
        ⟨w 0, d, w 1, e₂, rfl, rfl, by
          rw [starAt_eq_of_eq_some hs]
          exact (starJointRel_congr_on_prefix (pv w)).mp hw, hl⟩
        ⟨w' 0, d, w' 1, e₂, rfl, rfl, by
          rw [starAt_eq_of_eq_some hs']
          exact (starJointRel_congr_on_prefix (pv w')).mp hw', hl⟩
        (by show pairTerm (w 0) d = pairTerm (w' 0) d; rw [h0])
      exact congrArg (fun kl : f.Occurrence × g.Occurrence => kl.1.val) e
    · obtain ⟨k₀, hk₀⟩ := hfne
      have hl : (g l).isSome = true := by rw [hs]; rfl
      have hl' : (g l').isSome = true := by rw [hs']; rfl
      obtain ⟨-, c, -, e₁, -, -, -, hk, -⟩ := htup (⟨k₀, hk₀⟩, ⟨l, hl⟩)
      have e := hone (kl := (⟨k₀, hk₀⟩, ⟨l, hl⟩)) (kl' := (⟨k₀, hk₀⟩, ⟨l', hl'⟩))
        (v := pairValues (pairTerm c (w 0)) (pairTerm e₁ (w 1)))
        (v' := pairValues (pairTerm c (w' 0)) (pairTerm e₁ (w' 1)))
        ⟨c, w 0, e₁, w 1, rfl, rfl, hk, by
          rw [starAt_eq_of_eq_some hs]
          exact (starJointRel_congr_on_prefix (pv w)).mp hw⟩
        ⟨c, w' 0, e₁, w' 1, rfl, rfl, hk, by
          rw [starAt_eq_of_eq_some hs']
          exact (starJointRel_congr_on_prefix (pv w')).mp hw'⟩
        (by show pairTerm c (w 0) = pairTerm c (w' 0); rw [h0])
      exact congrArg (fun kl : f.Occurrence × g.Occurrence => kl.2.val) e
  · rintro ⟨hsp₁, hsp₂⟩
    refine splitsWellShaped_of_inputs O hσF (fun c s hs => hJ.starShape hs) hU.1
      fun c c' s s' w w' hs hs' hw hw' h0 => ?_
    have hc : (F c).isSome = true := by rw [hs]; rfl
    have hc' : (F c').isSome = true := by rw [hs']; rfl
    obtain ⟨c₁, d₁, e₁, e₂, hw0, -, hk, hl⟩ := (hrel ⟨c, hc⟩ w).mp (by
      rw [starAt_eq_of_eq_some hs]
      exact hw)
    obtain ⟨c₁', d₁', e₁', e₂', hw0', -, hk', hl'⟩ := (hrel ⟨c', hc'⟩ w').mp (by
      rw [starAt_eq_of_eq_some hs']
      exact hw')
    obtain ⟨ec, ed⟩ := pairTerm_inj (hw0.symm.trans (h0.trans hw0'))
    have e₁ := eq_of_starJointRel_of_splits hsp₁ hf.shape.jointShape hct₁
      (Option.some_get (fw ⟨c, hc⟩).1.property).symm
      (Option.some_get (fw ⟨c', hc'⟩).1.property).symm hk hk' ec
    have e₂ := eq_of_starJointRel_of_splits hsp₂ hg.shape.jointShape hct₂
      (Option.some_get (fw ⟨c, hc⟩).2.property).symm
      (Option.some_get (fw ⟨c', hc'⟩).2.property).symm hl hl' ed
    exact congrArg Subtype.val (hinj (Prod.ext (Subtype.ext e₁) (Subtype.ext e₂)))

/-- **Every `f × g`'s occurrences correspond one to one to all the ordered pairs of branches of
`f` and `g`, each occurrence's relation the pair's independent product** (support; ledger
S0.exec; `prodTwice_bijection` with two arrows, by relations): for every execution of `f ∘ π₁` and
of `g ∘ π₂` and every joint refinement of the two, whatever its principal unifiers and variants, a
bijection of `F`'s occurrences with the pairs `(k, l)` of a star of `f` and a star of `g`, such
that the relation of each occurrence's star is `ProdStarRel` of its pair; the bijection is
characterised by that, so it is unique. Every pair is matched, compatible or not: the projections'
guards `pair(π_k, y)` and `pair(x, γ_l)` always meet. Only the pairing's diagonal cut restricts the
pairs to the compatible ones (`pairing_bijection`). The bijection is the composite key
(`prodOf_keys`), read through `exists_bijection_of_relations`; its pair is the only one with the
occurrence's relation by `prodStarRel_key_unique`. -/
theorem prodOf_bijection (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k)
    {F : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F) :
    ∃ e : IndexBijection F.Occurrence (f.Occurrence × g.Occurrence),
      ∀ c, (∀ v, StarJointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] (F.starAt c)
          v ↔ ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
            (f.starAt (e.forward c).1) (g.starAt (e.forward c).2) v) ∧
        ∀ kl, e.forward c = kl ↔
          ∀ v, (StarJointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] (F.starAt c)
            v ↔ ProdStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
              (g.starAt kl.2) v) := by
  obtain ⟨fw, hinj, hsurj, hrel, htup⟩ := prodOf_keys O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
  exact exists_bijection_of_relations
    (R := fun c v => StarJointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1]
      (F.starAt c) v)
    (Q := fun (kl : f.Occurrence × g.Occurrence) v => ProdStarRel S (arrowLocation κ₁ a b)
      (arrowLocation κ₂ a b) (f.starAt kl.1) (g.starAt kl.2) v)
    fw hrel hinj hsurj fun kl kl' h => by
      obtain ⟨v, hv⟩ := htup kl
      exact prodStarRel_key_unique hA₁ hf hA₂ hg hv ((h v).mp hv)

/-- **The keyed correspondence of the pairing, for per-star arrows** (support; ledger S0.exec; the
review of #527, item 6: "Split the next interface into a provenance-keyed correspondence valid for
per-star factors (actual map, injection, coverage of compatible pairs, exact per-key joint
relation), then relation-characterized uniqueness only under RcShaped"): for per-star arrows
`f : A → B` and `g : A → C` with a star each, every `f × g` and every execution `E` of its cut
against `Diag_A`, whatever the representatives, principal unifiers and solutions and variants, the
pairing cut's key onto the stars of `f × g` whose guard meets the diagonal
(`pairingCut_execution_keys`), followed by the composite key of `f × g`
(`prodOf_keys_perStar`), is a map of `E`'s occurrences to the *compatible* pairs `(k, l)` of a star
of `f` and a star of `g`, those whose joint relation `PairStarRel` has a tuple, their guards
meeting at a closed value of `A`. It is injective; it covers every compatible pair; and each
occurrence's relation is exactly its pair's joint relation (`prodStarRel_diag_iff`). A
correspondence of occurrences, by provenance, not by relations: two equal stars of `f` that meet
one star of `g` key two occurrences with one relation, so a pair is not named by its relation.
Uniqueness by relation is `pairing_bijection`, for R_c-shaped factors only; it is false for a
duplicated star (`CaseTyped.PerStarPairingCalibration`). The pairs of `f × g` that are not
compatible have no occurrence. No `HMGU`. -/
theorem pairing_keys_perStar (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : PerStarArrow κ₁ a b f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : PerStarArrow κ₂ a b g) (hgne : ∃ k, Occurs g k) (hA : κ a = some A)
    (hBC : κ b = some (.prod B C)) {F E : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F)
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
      F E) :
    ∃ fw : E.Occurrence → {kl : f.Occurrence × g.Occurrence //
        ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
          (g.starAt kl.2) v},
      Function.Injective fw ∧ Function.Surjective fw ∧
      ∀ o v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v ↔
        PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
          (f.starAt (fw o).1.1) (g.starAt (fw o).1.2) v := by
  obtain ⟨hJ, hU, hFne, -⟩ := prodOf_execution_perStar O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
  obtain ⟨key₃, hinj₃, hon₃, hper₃⟩ := pairingCut_execution_keys O K hinh hA hBC hJ hU.1 hFne hE
  obtain ⟨-, hEU, -⟩ := pairingCut_execution_perStar O K hinh hA hBC hJ hU hFne hE
  obtain ⟨fw, hfwinj, hfwsurj, hfwrel, -⟩ :=
    prodOf_keys_perStar O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
  have hF3 : ∀ o, (F (key₃ o)).isSome = true := fun o => by
    obtain ⟨s, hs, -⟩ := hper₃ o
    rw [hs]
    rfl
  let c₃ : E.Occurrence → F.Occurrence := fun o => ⟨key₃ o, hF3 o⟩
  -- the relation of each occurrence: its star of `f × g`'s, on the diagonal
  have hrelE : ∀ o v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1]
      (E.starAt o) v ↔ PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
        (f.starAt (fw (c₃ o)).1) (g.starAt (fw (c₃ o)).2) v := by
    intro o v
    obtain ⟨s₃, hs₃, -, hrel₃⟩ := hper₃ o
    have hFs : F.starAt (c₃ o) = s₃ := starAt_eq_of_eq_some hs₃
    rw [hrel₃, ← hFs, hfwrel, prodStarRel_diag_iff]
    constructor
    · rintro ⟨-, e₁, e₂, hv1, hf', hg'⟩
      exact ⟨e₁, e₂, hv1, hf', hg'⟩
    · rintro ⟨e₁, e₂, hv1, hf', hg'⟩
      exact ⟨(isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₁)
        (arrowLocation_sortAt_output.trans hB)
        ((jointRel_singleton_iff hf.shape (pairValues (v 0) e₁)).mp
          ⟨_, _, (Option.some_get (fw (c₃ o)).1.property).symm, hf'⟩)).1, e₁, e₂, hv1, hf', hg'⟩
  -- every occurrence names a compatible pair
  have hcompat : ∀ o, ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
      (f.starAt (fw (c₃ o)).1) (g.starAt (fw (c₃ o)).2) v := fun o => by
    obtain ⟨-, -, hsh, -⟩ := hper₃ o
    obtain ⟨Γ, hΓ⟩ := hEU.1 o.val (E.starAt o) (Option.some_get o.property).symm
    obtain ⟨w, hw, -⟩ := hsh.exists_starJointRel S (RayTyped.restrictCtx hΓ)
      (O.closedSorted_sortedGrounding (fun x s hx => sortInhabited_of_restrictCtx hΓ hx) Term.var)
    exact ⟨w, (hrelE o w).mp hw⟩
  refine ⟨fun o => ⟨fw (c₃ o), hcompat o⟩, fun o o' h => ?_, fun kl => ?_, hrelE⟩
  · exact hinj₃ o o' (congrArg Subtype.val (hfwinj (congrArg Subtype.val h)))
  · obtain ⟨kl, v, e₁, e₂, hv1, hfk, hgl⟩ := kl
    obtain ⟨c, rfl⟩ := hfwsurj kl
    have hFc : StarJointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] (F.starAt c)
        (pairValues (pairTerm (v 0) (v 0)) (v 1)) :=
      (hfwrel c _).mpr ((prodStarRel_diag_iff (v 0) (v 1)).mpr ⟨e₁, e₂, hv1, hfk, hgl⟩)
    obtain ⟨o, ho⟩ := hon₃ c.val (F.starAt c) (v 0) (v 1) (Option.some_get c.property).symm hFc
    exact ⟨o, Subtype.ext (congrArg fw (Subtype.ext ho))⟩

/-- **Every pairing execution's occurrences correspond one to one to the compatible pairs of
branches of `f` and `g`, each occurrence's relation the pair's joint relation** (support; ledger
S0.exec; the review of #511, item 6: "establish compatible branch-pair occurrence correspondence"):
for every `f × g` and every execution of its cut against `Diag_A`, whatever the representatives,
principal unifiers and solutions and variants, a bijection of the occurrences with the pairs
`(k, l)` of a star of `f` and a star of `g` whose guards meet at a closed value (`PairStarRel` has a
tuple), such that the relation of each occurrence's star is its pair's joint relation; and the
bijection is characterised by that, so it is unique. It is the keyed correspondence of the pairing
(`pairing_keys_perStar`, at R_c-shaped arrows): the composite of the pairing cut's key, onto the
stars of `f × g` whose guard meets the diagonal (`pairingCut_execution_keys`), with the composite
key of `f × g`, the joint refinement's key onto the pairs of the projections' stars, and the
projections' onto the stars of `f` and of `g`; read through `exists_bijection_of_relations`, a
pair being named by its joint relation (`pairStarRel_key_unique`). That last step is what needs
R_c-shaped factors: for per-star factors the keyed correspondence holds and uniqueness by relation
fails (the review of #527, item 6). Only the diagonal cut restricts the pairs: `f × g` has all of
them (`prodOf_bijection`). #511's interfaces are for `f × f`, whose diagonal pairs are `(k, k)`;
here every compatible pair survives, the guards of `f` and of `g` being unrelated. -/
theorem pairing_bijection (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k) (hA : κ a = some A)
    (hBC : κ b = some (.prod B C)) {F E : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F)
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
      F E) :
    ∃ e : IndexBijection E.Occurrence {kl : f.Occurrence × g.Occurrence //
        ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
          (g.starAt kl.2) v},
      ∀ o, (∀ v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v ↔
          PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
            (f.starAt (e.forward o).1.1) (g.starAt (e.forward o).1.2) v) ∧
        ∀ kl, e.forward o = kl ↔
          ∀ v, (StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v ↔
            PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1.1)
              (g.starAt kl.1.2) v) := by
  obtain ⟨fw, hinj, hsurj, hrel⟩ := pairing_keys_perStar O K hinh hA₁ hB
    (perStarArrow_of_rcShaped hA₁ hf) hfne hA₂ hC (perStarArrow_of_rcShaped hA₂ hg) hgne hA hBC
    hF hE
  exact exists_bijection_of_relations
    (R := fun o v => StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1]
      (E.starAt o) v)
    (Q := fun (kl : {kl : f.Occurrence × g.Occurrence //
        ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
          (g.starAt kl.2) v}) v =>
      PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1.1)
        (g.starAt kl.1.2) v)
    fw hrel hinj hsurj fun kl kl' h => by
      obtain ⟨v, hv⟩ := kl.2
      exact Subtype.ext (pairStarRel_key_unique hA₁ hf hA₂ hg hv ((h v).mp hv))

/-- **The pairing has well-shaped splits exactly when distinct compatible pairs share no input**
(support; ledger S0.H3c; the review of #527, item 6: "an ill-split factor may give an ill-split
result"): for per-star arrows `f : A → B` and `g : A → C` with a star each, every `f × g` and
every execution `E` of its cut against `Diag_A`, `E` has well-shaped splits exactly when two pairs
of a star of `f` and a star of `g` whose joint relations (`PairStarRel`) have tuples at one input
are one pair. What is true of the pairing's splits in place of their closure, which
`pairing_execution` has for R_c-shaped factors, where a pair is named by one tuple
(`pairStarRel_key_unique`). Through the keyed correspondence (`pairing_keys_perStar`), with
`eq_of_starJointRel_of_splits` one way and `splitsWellShaped_of_inputs` the other. So an
ill-split factor gives an ill-split pairing when two of its stars that share an input both meet
a star of the other factor there, and only then: where the other factor is undefined, nothing of
the overlap is left. -/
theorem pairing_splitsWellShaped_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : PerStarArrow κ₁ a b f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : PerStarArrow κ₂ a b g) (hgne : ∃ k, Occurs g k)
    (hA : κ a = some A) (hBC : κ b = some (.prod B C)) {F E : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F)
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
      F E) :
    SplitsWellShaped (arrowLocation κ a b) E ↔
      ∀ (kl kl' : f.Occurrence × g.Occurrence) (v v' : Nat → Term signature),
        PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
          (g.starAt kl.2) v →
        PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl'.1)
          (g.starAt kl'.2) v' → v 0 = v' 0 → kl = kl' := by
  obtain ⟨hJ, hU, hFne, -⟩ := prodOf_execution_perStar O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
  obtain ⟨hJE, hEU, -⟩ := pairingCut_execution_perStar O K hinh hA hBC hJ hU hFne hE
  obtain ⟨fw, hinj, hsurj, hrel⟩ :=
    pairing_keys_perStar O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hA hBC hF hE
  have hctE := (arrowLocation_isCaseTyped hA hBC).1
  constructor
  · intro hsp kl kl' v v' h h' h0
    obtain ⟨o, ho⟩ := hsurj ⟨kl, v, h⟩
    obtain ⟨o', ho'⟩ := hsurj ⟨kl', v', h'⟩
    have e := eq_of_starJointRel_of_splits hsp hJE hctE (Option.some_get o.property).symm
      (Option.some_get o'.property).symm ((hrel o v).mpr (by rw [ho]; exact h))
      ((hrel o' v').mpr (by rw [ho']; exact h')) h0
    have e' : fw o = fw o' := congrArg fw (Subtype.ext e)
    rw [ho, ho'] at e'
    exact congrArg Subtype.val e'
  · intro hall
    refine splitsWellShaped_of_inputs O (arrowLocation_sortAt_input.trans hA)
      (fun k s hs => hJE.starShape hs) hEU.1 fun k k' s s' w w' hs hs' hw hw' h0 => ?_
    have hk : (E k).isSome = true := by rw [hs]; rfl
    have hk' : (E k').isSome = true := by rw [hs']; rfl
    have e := hall (fw ⟨k, hk⟩).1 (fw ⟨k', hk'⟩).1 w w'
      ((hrel ⟨k, hk⟩ w).mp (by rw [starAt_eq_of_eq_some hs]; exact hw))
      ((hrel ⟨k', hk'⟩ w').mp (by rw [starAt_eq_of_eq_some hs']; exact hw')) h0
    exact congrArg Subtype.val (hinj (Subtype.ext e))

end Correspondence

/-! ## Item 3, literal determinacy: output variables, through the three cuts -/

/-- **A joint star of two determinate arrow stars has its output's variables in its guard**
(support; ledger S0.sequent): the first output's variables are the first guard's, under the
first scope's image, and the second's the second guard's, whose image is the first's, the
unifier solving their equation. No choice. -/
theorem outputVarsInInput_jointStar {p o' : StableSite} {π₁ π₂ t₁ t₂ : Term signature}
    (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂))
    (h₁ : ∀ x, t₁.HasVar x → π₁.HasVar x) (h₂ : ∀ x, t₂.HasVar x → π₂.HasVar x) :
    OutputVarsInInput p o' (jointStar p o' u t₁ t₂) := by
  intro j j' π t hj hj' x hx
  rcases jointStar_ray_cases u t₁ t₂ j with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] at hj
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hj
    rcases jointStar_ray_cases u t₁ t₂ j' with ⟨-, he'⟩ | ⟨-, he'⟩ <;> rw [he'] at hj'
    · exact absurd (LocalisedStellar.siteRay_inj hj').1 (by decide)
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hj'
      rcases hasVar_pairTerm.mp hx with hx | hx
      · obtain ⟨y, hy, hxy⟩ := exists_hasVar_of_hasVar_subst hx
        exact FreeTermLifts.hasVar_subst.mpr ⟨y, h₁ y hy, hxy⟩
      · obtain ⟨y, hy, hxy⟩ := exists_hasVar_of_hasVar_subst hx
        rw [jointAt_solves u]
        exact FreeTermLifts.hasVar_subst.mpr ⟨y, h₂ y hy, hxy⟩
  · exact absurd (LocalisedStellar.siteRay_inj hj).1 (by decide)

section Determinacy

variable {κ₁ κ₂ κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C τ : CaseSort S.Base}
  {f g F : RawConstellation signature}

/-- **Every execution of `f ∘ π_j` of a determinate `f` has its output's variables in its guard**
(support; ledger S0.exec): the line's first star is a star of `f`, whose output's variables lie in
its input, the right port, and the projection's left port `x` or `y` lies in `pair(x, y)`. For
every representative and principal solution, through `HubChain.execution_keys`. -/
theorem projCut_outputVarsInInput (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (j : Bool) (hA : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    (hfd : ∀ k p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x)
    {G : RawConstellation signature}
    (hG : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G) (o : G.Occurrence) :
    OutputVarsInInput (rootSite 5) (rootSite 1) (G.starAt o) := by
  have hP : ∀ (δ : LinkDiagram (projCut a j f) DualD) (l : (projChain j hA hf hne).Line δ)
      (u : ScopedEquation.PrincipalFamilySolution δ.equation), δ.CorrectSaturated →
      OutputVarsInInput (rootSite 5) (rootSite 1)
        (δ.outputStar u (cutSites (.negAtom a) (6, []) (0, []))) := by
    intro δ l u hδ
    obtain ⟨k, hk, -⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
    refine l.outputVarsInInput (projSorted hinh j hA hB hf hne) O K hinh hδ.2 u
      (fun p π h => ?_) (fun p t h => ?_) (fun p tR q t hR h x hx => ?_)
      (fun q tL p g' hL h x hx => ?_)
    · rw [hk] at h
      obtain ⟨hx, -⟩ := upChain_free₀.mp h
      rcases arrow_rays hA hf hx with ⟨π', he, -⟩ | ⟨t', he, -⟩ | hp
      · exact absurd (LocalisedStellar.siteRay_inj he).2.1 (by decide)
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · exact LocalisedStellar.siteRay_not_plain hp
    · obtain ⟨-, he⟩ := upChain_freeHub.mp h
      exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · rw [hk] at hR h
      exact hfd k p q tR t (upChain_rPort_arrow.mp hR) (upChain_free₀.mp h).1 x hx
    · obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
      obtain ⟨-, he⟩ := upChain_freeHub.mp h
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
      have hx' : j.toNat = x := hx
      subst hx'
      rw [hasVar_pairTerm]
      cases j
      · exact .inl rfl
      · exact .inr rfl
  obtain ⟨key, -, hkey, -⟩ := (projChain j hA hf hne).execution_keys hG
    (fun _ s => OutputVarsInInput (rootSite 5) (rootSite 1) s) hP
    (fun _ s s' hv h => h.variant hv)
  exact (hkey o).2.2

/-- **Every star of every `f × g` of determinate `f` and `g` has its output's variables in its
guard** (support; ledger S0.sequent): it is a variant of the joint star of two stars of the
projections' executions (`projCut_outputVarsInInput`, `outputVarsInInput_jointStar`). -/
theorem prodOf_outputVarsInInput (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k)
    (hfd : ∀ k p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x)
    (hgd : ∀ k p q π t, g.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      g.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x)
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F) (c : F.Occurrence) :
    OutputVarsInInput (rootSite 5) (rootSite 1) (F.starAt c) := by
  obtain ⟨G₁, G₂, hG₁, hG₂, -, -, key, -, -, hstar⟩ := hF
  obtain ⟨π₁, t₁, π₂, t₂, ⟨p₁, q₁, hp₁, hq₁, -⟩, ⟨p₂, q₂, hp₂, hq₂, -⟩, u, hv⟩ := hstar c
  have v₁ := projCut_outputVarsInInput O K hinh false hA₁ hB hf hfne hfd hG₁ (key c).1
  have v₂ := projCut_outputVarsInInput O K hinh true hA₂ hC hg hgne hgd hG₂ (key c).2
  exact (outputVarsInInput_jointStar u (fun x hx => v₁ p₁ q₁ π₁ t₁ hp₁ hq₁ x hx)
    (fun x hx => v₂ p₂ q₂ π₂ t₂ hp₂ hq₂ x hx)).variant hv

/-- **Every execution of the pairing's cut against an `F` whose stars have their output's
variables in their guards has the same** (support; ledger S0.exec): the line's first star is a
star of `F`, its right port its guard, and `Diag_A`'s left port `pair(x, x)` has the variables of
its free payload `x`. `diagInAt_outputVarsInInput` at `diagInTyping_arrow`. -/
theorem pairingCut_outputVarsInInput (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c)
    (hFv : ∀ c : F.Occurrence, OutputVarsInInput (rootSite 5) (rootSite 1) (F.starAt c))
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E)
    (o : E.Occurrence) : OutputVarsInInput (rootSite 0) (rootSite 1) (E.starAt o) :=
  diagInAt_outputVarsInInput O K hinh (diagInTyping_arrow hA hτ) hJ hT hne hFv hE o

end Determinacy

/-! ## Item 3: every pairing execution is a case-defined arrow, with relation `(f x, g x)` -/

section Closure

variable {κ₁ κ₂ κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B C : CaseSort genSignature.Base} {f g E : RawConstellation signature}

/-- **Every pairing execution of R_c-shaped members is an R_c-shaped member of `⊢ A^⊥, B × C`,
with relation `{(x, pair(e₁, e₂)) : (x, e₁) ∈ R_f, (x, e₂) ∈ R_g}`** (generated; ledger G1.comp,
given S0.*, S1.syntax, S1.wire; the review of #511, item 6, "closure"): for R_c-shaped members
`f : A → B` and `g : A → C`, every pairing execution, whatever its `f × g`, representatives and
principal solutions, is R_c-shaped (`rcShaped_of_arrowShape`: the shape, the typing, finite
support, a star at a value of `A`, which both relations reach, and pairwise disjoint guards from
its well-shaped splits) and exhaustive, so a member (IC6 on R_c-shaped arrows,
`arrowSequent_iff_exhaustiveAt`), every value of `A` being reached by both total relations. No
determinacy is used. -/
theorem pairing_rcShaped_member (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hfm : arrowSequent κ₁ a b f) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgm : arrowSequent κ₂ a b g)
    (hA : κ a = some A) (hBC : κ b = some (.prod B C)) (hE : PairingExecution a f g E) :
    RcShaped κ (arrowPlacement a b) E ∧ arrowSequent κ a b E ∧
      ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) E x y ↔
        ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧
          ArrowRel genSignature (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f x e₁ ∧
          ArrowRel genSignature (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g x e₂ := by
  obtain ⟨hAS, hU, hsp, hrel⟩ := pairing_execution SortOracle.gen SortCode.gen sortInhabited_gen
    hA₁ hB hf (exists_occurs_of_rcShaped hf) hA₂ hC hg (exists_occurs_of_rcShaped hg) hA hBC hE
  have hftot := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hA₁ hB hf)).mp
    ((arrowSequent_iff_exhaustiveAt hA₁ hB hf).mp hfm)
  have hgtot := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hA₂ hC hg)).mp
    ((arrowSequent_iff_exhaustiveAt hA₂ hC hg).mp hgm)
  obtain ⟨x₀, hx₀⟩ := sortInhabited_gen A
  obtain ⟨e₁, he₁⟩ := hftot x₀ hx₀
  obtain ⟨e₂, he₂⟩ := hgtot x₀ hx₀
  obtain ⟨k, s, -, hs, -⟩ := (hrel x₀ (pairTerm e₁ e₂)).mpr ⟨e₁, e₂, rfl, he₁, he₂⟩
  have hEne : ∃ k, Occurs E k := ⟨k, by show (E k).isSome = true; rw [hs]; rfl⟩
  have hcti := (arrowLocation_isCaseTyped hA hBC).1
  have hshaped : RcShaped κ (arrowPlacement a b) E :=
    rcShaped_of_arrowShape hA hBC hAS hU.1 hU.2 hEne fun {k k' p p' π π'} hne h h' =>
      hsp.disjoint k k' (rootSite 0) ⟨hcti, ⟨p, π, h⟩, k', fun e => hne e.symm, ⟨p', π', h'⟩⟩
        ⟨hcti, ⟨p', π', h'⟩, k, hne, ⟨p, π, h⟩⟩ hne p p' π π' h h'
  refine ⟨hshaped, (arrowSequent_iff_exhaustiveAt hA hBC hshaped).mpr
    ((exhaustiveAt_iff_arrowRel hAS).mpr fun x hx => ?_), hrel⟩
  obtain ⟨y₁, hy₁⟩ := hftot x hx
  obtain ⟨y₂, hy₂⟩ := hgtot x hx
  exact ⟨_, (hrel x _).mpr ⟨y₁, y₂, rfl, hy₁, hy₂⟩⟩

/-- **Every pairing execution of case-defined arrows is itself a case-defined arrow `A → B × C`,
with relation `{(x, pair(f x, g x))}`** (generated; ledger G1.comp, given S0.*, S1.syntax,
S1.wire; the review of #511, item 6, "closure"; TFb record 7230026267 §2, l. 58: "Existence is by
membership"): an R_c-shaped member (`pairing_rcShaped_member`), and literally determinate, not
only `≃_c` to a determinate arrow (#492's `freshNormal` is not needed): a variable of an output
payload goes back, through `Diag_A`'s `pair(x, x)`, to the guard of its star of `f × g`, and
through the joint star to the guard of one of its stars of `f ∘ π₁` or `g ∘ π₂`, and through the
projection to a star of `f` or `g`, which is determinate
(`pairingCut_outputVarsInInput`, `prodOf_outputVarsInInput`, `projCut_outputVarsInInput`, with
`determinate_iff_outputs`). For every `f × g`, every representative and every principal
solution. -/
theorem pairing_caseArrow (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : CaseArrow κ₁ a b f)
    (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C) (hg : CaseArrow κ₂ a b g) (hA : κ a = some A)
    (hBC : κ b = some (.prod B C)) (hE : PairingExecution a f g E) :
    CaseArrow κ a b E ∧
      ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) E x y ↔
        ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧
          ArrowRel genSignature (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f x e₁ ∧
          ArrowRel genSignature (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g x e₂ := by
  have hfs := hf.1.toRcShaped
  have hgs := hg.1.toRcShaped
  obtain ⟨hshaped, hmem, hrel⟩ :=
    pairing_rcShaped_member hA₁ hB hfs hf.2 hA₂ hC hgs hg.2 hA hBC hE
  refine ⟨⟨⟨hshaped, ?_⟩, hmem⟩, hrel⟩
  refine (determinate_iff_outputs hA hBC hshaped).mpr ?_
  intro k p q π t hp hq x hx
  obtain ⟨F, hF, hE'⟩ := hE
  have hfne := exists_occurs_of_rcShaped hfs
  have hgne := exists_occurs_of_rcShaped hgs
  have hFv := prodOf_outputVarsInInput SortOracle.gen SortCode.gen sortInhabited_gen hA₁ hB hfs
    hfne hA₂ hC hgs hgne ((determinate_iff_outputs hA₁ hB hfs).mp hf.1.determinate)
    ((determinate_iff_outputs hA₂ hC hgs).mp hg.1.determinate) hF
  obtain ⟨hJ, hU, -, hFne, -⟩ := prodOf_execution SortOracle.gen SortCode.gen sortInhabited_gen
    hA₁ hB hfs hfne hA₂ hC hgs hgne hF
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hp)
  have hEv := pairingCut_outputVarsInInput SortOracle.gen SortCode.gen sortInhabited_gen hA hBC hJ
    hU.1 hFne hFv hE' ⟨k, by rw [hs]; rfl⟩
  rw [starAt_eq_of_eq_some hs] at hEv
  obtain ⟨j, hj, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  obtain ⟨j', hj', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
  exact hEv j j' π t hj hj' x hx

/-- **Item 4, witness independence: any two pairing executions are `≃_c`, and their class does not
depend on the factors' representatives** (generated; ledger G1.comp, given S0.*, S1.syntax,
S1.wire; the review of #511, item 6): for case-defined `f ≃_c f'` and `g ≃_c g'`, every pairing
execution of `f` and `g`, for every `f × g`, is `≃_c` to every pairing execution of `f'` and `g'`,
at `⊢ A^⊥, B × C`. With `f = f'` and `g = g'`, any two executions are `≃_c`. All four relations
read through D1-b (`equivC_iff_arrowRel`): the pairings' relations pair those of their factors,
which `≃_c` keeps. -/
theorem pairing_congr {f' g' E' : RawConstellation signature} (hA₁ : κ₁ a = some A)
    (hB : κ₁ b = some B) (hf : CaseArrow κ₁ a b f) (hf' : CaseArrow κ₁ a b f')
    (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C) (hg : CaseArrow κ₂ a b g)
    (hg' : CaseArrow κ₂ a b g') (hA : κ a = some A) (hBC : κ b = some (.prod B C))
    (hff : EquivC (arrowLocation κ₁ a b) f f') (hgg : EquivC (arrowLocation κ₂ a b) g g')
    (hE : PairingExecution a f g E) (hE' : PairingExecution a f' g' E') :
    EquivC (arrowLocation κ a b) E E' := by
  obtain ⟨hEc, hrel⟩ := pairing_caseArrow hA₁ hB hf hA₂ hC hg hA hBC hE
  obtain ⟨hE'c, hrel'⟩ := pairing_caseArrow hA₁ hB hf' hA₂ hC hg' hA hBC hE'
  have hfr := (equivC_iff_arrowRel SortOracle.gen hA₁ hB hf.1.toRcShaped hf'.1.toRcShaped
    (exists_occurs_of_rcShaped hf.1.toRcShaped) (exists_occurs_of_rcShaped hf'.1.toRcShaped)).mp
    hff
  have hgr := (equivC_iff_arrowRel SortOracle.gen hA₂ hC hg.1.toRcShaped hg'.1.toRcShaped
    (exists_occurs_of_rcShaped hg.1.toRcShaped) (exists_occurs_of_rcShaped hg'.1.toRcShaped)).mp
    hgg
  refine (equivC_iff_arrowRel SortOracle.gen hA hBC hEc.1.toRcShaped hE'c.1.toRcShaped
    (exists_occurs_of_rcShaped hEc.1.toRcShaped)
    (exists_occurs_of_rcShaped hE'c.1.toRcShaped)).mpr fun x y => ?_
  rw [hrel, hrel']
  exact ⟨fun ⟨e₁, e₂, hy, h₁, h₂⟩ => ⟨e₁, e₂, hy, (hfr x e₁).mp h₁, (hgr x e₂).mp h₂⟩,
    fun ⟨e₁, e₂, hy, h₁, h₂⟩ => ⟨e₁, e₂, hy, (hfr x e₁).mpr h₁, (hgr x e₂).mpr h₂⟩⟩

end Closure

/-! ## The projections as case-defined arrows -/

section Projections

variable {B C : CaseSort genSignature.Base}

/-- **The projection `π_j` is a case-defined arrow `B × C → B` or `→ C`** (generated; ledger
G1.comp, given S0.* and S1.syntax): one star, R_c-shaped (`rcShaped_of_arrowShape`),
determinate, its output variable occurring in `pair(x, y)`, and exhaustive, every value of `B × C`
being a pair of values (`isValue_prod_inv`), so a member (IC6 on R_c-shaped arrows). -/
theorem caseArrow_projArrow (j : Bool) :
    CaseArrow (arrowTyping (.prod B C) (projSort j B C)) 0 1 (projArrow j) := by
  have hoccurs : ∀ {k}, Occurs (projArrow j) k → k = 0 := fun hk => twoRayStar_isSome hk
  have h00 : (projArrow j).rayRef 0 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) (pairTerm X (.var 1))) :=
    twoRayStar_rayRef_zero
  have h01 : (projArrow j).rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) (.var j.toNat)) :=
    twoRayStar_rayRef_one
  have hshape : ArrowShape (rootSite 0) (rootSite 1) (projArrow j) :=
    ⟨fun {k p c ℓ u} h => by
        rcases (twoRayStar_rayRef h).2 with ⟨-, he⟩ | ⟨-, he⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inl ⟨rfl, rfl⟩
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact .inr ⟨rfl, rfl⟩,
      fun k hk => by
        obtain rfl := hoccurs hk
        exact ⟨0, _, h00⟩,
      fun k hk => by
        obtain rfl := hoccurs hk
        exact ⟨1, _, h01⟩,
      fun {k p p' c ℓ u u'} h h' => by
        rcases (twoRayStar_rayRef h).2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
          rcases (twoRayStar_rayRef h').2 with ⟨rfl, he'⟩ | ⟨rfl, he'⟩
        · rfl
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
            (LocalisedStellar.siteRay_inj he').1) (by decide)
        · rfl⟩
  have htyped : Typed genSignature (arrowLocation (arrowTyping (.prod B C) (projSort j B C)) 0 1)
      (projArrow j) := fun k s hs => by
    obtain ⟨rfl, rfl⟩ := projArrow_apply hs
    exact ⟨_, projArrow_typed j⟩
  have hshaped : RcShaped (arrowTyping (.prod B C) (projSort j B C)) (arrowPlacement 0 1)
      (projArrow j) :=
    rcShaped_of_arrowShape rfl rfl hshape htyped ⟨1, fun k hk => by rw [hoccurs hk]; decide⟩
      ⟨0, rfl⟩ fun hne h h' =>
        absurd ((twoRayStar_rayRef h).1.trans (twoRayStar_rayRef h').1.symm) hne
  refine ⟨⟨hshaped, ?_⟩, (arrowSequent_iff_exhaustiveAt rfl rfl hshaped).mpr
    ((exhaustiveAt_iff_arrowRel hshape).mpr fun v hv => ?_)⟩
  · refine (determinate_iff_outputs rfl rfl hshaped).mpr ?_
    intro k p q π t hp hq x hx
    rcases (twoRayStar_rayRef hp).2 with ⟨-, he⟩ | ⟨-, he⟩
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
      rcases (twoRayStar_rayRef hq).2 with ⟨-, he'⟩ | ⟨-, he'⟩
      · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he'
        have hx' : j.toNat = x := hx
        subst hx'
        rw [hasVar_pairTerm]
        cases j
        · exact .inl rfl
        · exact .inr rfl
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  · obtain ⟨c, d, rfl, hc, hd⟩ := isValue_prod_inv hv
    exact ⟨_, (arrowRel_projArrow j _ _).mpr ⟨c, d, rfl, hc, hd, rfl⟩⟩

end Projections

/-! ## Item 5: β and η, for every execution -/

section Laws

variable {A B C : CaseSort genSignature.Base} {f g h P E E₁ E₂ : RawConstellation signature}

/-- **The pairing at the fixed typing is a case-defined arrow, with relation `(f x, g x)`**
(generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire): `pairing_caseArrow` at
`arrowTyping A B`, `arrowTyping A C` and `arrowTyping A (B × C)`, the input atom `0` and the
output atom `1`. -/
theorem pairing_caseArrow_arrowTyping (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hg : CaseArrow (arrowTyping A C) 0 1 g) (hP : PairingExecution 0 f g P) :
    CaseArrow (arrowTyping A (.prod B C)) 0 1 P ∧
      ∀ x y, ArrowRel genSignature (arrowLocation (arrowTyping A (.prod B C)) 0 1) (rootSite 0)
          (rootSite 1) P x y ↔
        ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧
          ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1)
            f x e₁ ∧
          ArrowRel genSignature (arrowLocation (arrowTyping A C) 0 1) (rootSite 0) (rootSite 1)
            g x e₂ :=
  pairing_caseArrow rfl rfl hf rfl rfl hg rfl rfl hP

/-- **Witness independence at the fixed typing** (generated; ledger G1.comp, given S0.*,
S1.syntax, S1.wire): `pairing_congr` at `arrowTyping A B`, `arrowTyping A C` and
`arrowTyping A (B × C)`: for case-defined `f ≃_c f'` and `g ≃_c g'`, every pairing execution of
`f` and `g` is `≃_c` to every pairing execution of `f'` and `g'`. -/
theorem pairing_congr_arrowTyping {f' g' P' : RawConstellation signature}
    (hf : CaseArrow (arrowTyping A B) 0 1 f) (hf' : CaseArrow (arrowTyping A B) 0 1 f')
    (hg : CaseArrow (arrowTyping A C) 0 1 g) (hg' : CaseArrow (arrowTyping A C) 0 1 g')
    (hff : EquivC (arrowLocation (arrowTyping A B) 0 1) f f')
    (hgg : EquivC (arrowLocation (arrowTyping A C) 0 1) g g') (hP : PairingExecution 0 f g P)
    (hP' : PairingExecution 0 f' g' P') :
    EquivC (arrowLocation (arrowTyping A (.prod B C)) 0 1) P P' :=
  pairing_congr rfl rfl hf hf' rfl rfl hg hg' rfl rfl hff hgg hP hP'

/-- **Pairings exist, with principal unifiers** (generated; ledger G1.comp, given S0.*, S1.syntax,
S1.wire and L.hMGU): for case-defined `f : A → B` and `g : A → C` at the fixed typing, an `f × g`,
an execution of its cut against `Diag_A` for every `f × g`, and so a pairing execution
(`pairing_exists_execution`). `HMGU` enters here, and in the existence of the composites of the
laws (`pairingLaws_executions`), only. -/
theorem exists_pairingExecution (hMGU : HMGU) (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hg : CaseArrow (arrowTyping A C) 0 1 g) :
    (∃ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
        f g F) ∧
      (∀ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) f g F →
        ∃ E, WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
          F E) ∧
      ∃ P, PairingExecution 0 f g P :=
  pairing_exists_execution hMGU SortOracle.gen SortCode.gen sortInhabited_gen rfl rfl
    hf.1.toRcShaped (exists_occurs_of_rcShaped hf.1.toRcShaped) rfl rfl hg.1.toRcShaped
    (exists_occurs_of_rcShaped hg.1.toRcShaped)

/-- **`π₁` is a case-defined arrow `B × C → B`** (support; ledger G1.comp):
`caseArrow_projArrow` with `projSort` read off. -/
theorem caseArrow_projArrow_false :
    CaseArrow (arrowTyping (.prod B C) B) 0 1 (projArrow false) :=
  caseArrow_projArrow (C := C) false

/-- **`π₂` is a case-defined arrow `B × C → C`** (support; ledger G1.comp):
`caseArrow_projArrow` with `projSort` read off. -/
theorem caseArrow_projArrow_true :
    CaseArrow (arrowTyping (.prod B C) C) 0 1 (projArrow true) :=
  caseArrow_projArrow (B := B) true

/-- **β: `π₁ ∘ ⟨f, g⟩ ≃_c f` and `π₂ ∘ ⟨f, g⟩ ≃_c g`, for every execution** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire; TFb record 7230026267 §2, l. 63, "β by execution:
π_i∘⟨f₁, f₂⟩ ≃_c f_i"; the review of #511, item 6): for case-defined `f : A → B` and
`g : A → C`, every pairing execution `P` and every composite of `P` with `π₁` (resp. `π₂`), by
execution (`CompositeExecution`), is `≃_c` to `f` (resp. `g`). Lemma A gives the composite's
relation, `R_{π₁} ∘ R_P = {(x, e₁) : (x, pair(e₁, e₂)) ∈ R_P}`, which is `R_f`, `R_g` being total
(`g` a member); D1-b gives `≃_c`. Only `≃_c` is claimed: on the nose it holds only when `f`'s
guards are already the common refinement (TFb record, l. 63). Existence is
`pairingLaws_executions`. -/
theorem pairing_beta (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hg : CaseArrow (arrowTyping A C) 0 1 g) (hP : PairingExecution 0 f g P) :
    (∀ E, CompositeExecution 1 P (projArrow false) E →
        EquivC (arrowLocation (arrowTyping A B) 0 1) E f) ∧
      ∀ E, CompositeExecution 1 P (projArrow true) E →
        EquivC (arrowLocation (arrowTyping A C) 0 1) E g := by
  obtain ⟨hPc, hPrel⟩ := pairing_caseArrow_arrowTyping hf hg hP
  have hftot := (valueFunction_arrowRel hf).2.1
  have hgtot := (valueFunction_arrowRel hg).2.1
  refine ⟨fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨hEc, hErel⟩ := composite_arrowTyping hPc (caseArrow_projArrow_false (C := C)) hE
    refine (equivC_iff_arrowRel_arrowTyping hEc hf).mpr fun x z => ?_
    rw [hErel]
    constructor
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨e₁, e₂, rfl, h₁, -⟩ := (hPrel x y).mp hy
      obtain ⟨c, d, hcd, -, -, rfl⟩ := (arrowRel_projArrow (C := C) false _ z).mp hyz
      obtain ⟨rfl, -⟩ := pairTerm_inj hcd
      exact h₁
    · intro hz
      obtain ⟨hx, hzB⟩ := (valueFunction_arrowRel hf).1 x z hz
      obtain ⟨e₂, he₂⟩ := hgtot x hx
      have he₂C := ((valueFunction_arrowRel hg).1 x e₂ he₂).2
      exact ⟨pairTerm z e₂, (hPrel x _).mpr ⟨z, e₂, rfl, hz, he₂⟩,
        (arrowRel_projArrow (C := C) false _ z).mpr ⟨z, e₂, rfl, hzB, he₂C, rfl⟩⟩
  · obtain ⟨hEc, hErel⟩ := composite_arrowTyping hPc (caseArrow_projArrow_true (B := B)) hE
    refine (equivC_iff_arrowRel_arrowTyping hEc hg).mpr fun x z => ?_
    rw [hErel]
    constructor
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨e₁, e₂, rfl, -, h₂⟩ := (hPrel x y).mp hy
      obtain ⟨c, d, hcd, -, -, rfl⟩ := (arrowRel_projArrow (B := B) true _ z).mp hyz
      obtain ⟨-, rfl⟩ := pairTerm_inj hcd
      exact h₂
    · intro hz
      obtain ⟨hx, hzC⟩ := (valueFunction_arrowRel hg).1 x z hz
      obtain ⟨e₁, he₁⟩ := hftot x hx
      have he₁B := ((valueFunction_arrowRel hf).1 x e₁ he₁).2
      exact ⟨pairTerm e₁ z, (hPrel x _).mpr ⟨e₁, z, rfl, he₁, hz⟩,
        (arrowRel_projArrow (B := B) true _ z).mpr ⟨e₁, z, rfl, he₁B, hzC, rfl⟩⟩

/-- **η: `⟨π₁ ∘ h, π₂ ∘ h⟩ ≃_c h`, for every execution** (generated; ledger G1.comp, given S0.*,
S1.syntax, S1.wire; TFb record 7230026267 §2, l. 65, "η by the repaired η-ref"; the review of
#511, item 6): for a case-defined `h : A → B × C`, every composite `E₁` of `h` with `π₁` and `E₂`
of `h` with `π₂`, by execution, and every pairing execution of `E₁` and `E₂`, is `≃_c` to `h`.
`E₁` and `E₂` are case-defined (Lemma A), so their pairing is (`pairing_caseArrow`); its relation
is `{(x, pair(b, c)) : (x, pair(b, c')) ∈ R_h, (x, pair(b', c)) ∈ R_h}`, which is `R_h`, `R_h`
being functional and its outputs pairs of values; D1-b gives `≃_c`. Here η comes from D1-b, the
relations' equality, rather than from TFb's η-ref; D1-b's sufficiency rests on F2's correspondence
theorem, whose corollary VH's repaired η-ref is. Existence is `pairingLaws_executions`. -/
theorem pairing_eta (hh : CaseArrow (arrowTyping A (.prod B C)) 0 1 h)
    (h₁ : CompositeExecution 1 h (projArrow false) E₁)
    (h₂ : CompositeExecution 1 h (projArrow true) E₂) (hP : PairingExecution 0 E₁ E₂ P) :
    EquivC (arrowLocation (arrowTyping A (.prod B C)) 0 1) P h := by
  obtain ⟨hE₁c, hE₁rel⟩ := composite_arrowTyping hh (caseArrow_projArrow_false (C := C)) h₁
  obtain ⟨hE₂c, hE₂rel⟩ := composite_arrowTyping hh (caseArrow_projArrow_true (B := B)) h₂
  obtain ⟨hPc, hPrel⟩ := pairing_caseArrow_arrowTyping hE₁c hE₂c hP
  have hfun := (valueFunction_arrowRel hh).2.2
  refine (equivC_iff_arrowRel_arrowTyping hPc hh).mpr fun x y => ?_
  rw [hPrel]
  constructor
  · rintro ⟨e₁, e₂, rfl, hx₁, hx₂⟩
    obtain ⟨y₁, hy₁, hp₁⟩ := (hE₁rel x e₁).mp hx₁
    obtain ⟨y₂, hy₂, hp₂⟩ := (hE₂rel x e₂).mp hx₂
    obtain ⟨c, d, rfl, -, -, rfl⟩ := (arrowRel_projArrow (C := C) false _ _).mp hp₁
    obtain ⟨c', d', rfl, -, -, rfl⟩ := (arrowRel_projArrow (B := B) true _ _).mp hp₂
    obtain ⟨rfl, rfl⟩ := pairTerm_inj (hfun x _ _ hy₁ hy₂)
    exact hy₁
  · intro hy
    obtain ⟨-, hyv⟩ := (valueFunction_arrowRel hh).1 x y hy
    obtain ⟨c, d, rfl, hc, hd⟩ := isValue_prod_inv hyv
    exact ⟨c, d, rfl, (hE₁rel x c).mpr ⟨_, hy, (arrowRel_projArrow (C := C) false _ _).mpr
      ⟨c, d, rfl, hc, hd, rfl⟩⟩, (hE₂rel x d).mpr ⟨_, hy,
      (arrowRel_projArrow (B := B) true _ _).mpr ⟨c, d, rfl, hc, hd, rfl⟩⟩⟩

/-- **The laws' constructions exist, with principal unifiers** (generated; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU): for case-defined `f`, `g` and `h`, every pairing execution
of `f` and `g` has a composite with each projection, and `h` has composites with both projections
and a pairing of them; so neither β nor η, quantified over every execution, holds by vacuity. -/
theorem pairingLaws_executions (hMGU : HMGU) (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hg : CaseArrow (arrowTyping A C) 0 1 g) (hh : CaseArrow (arrowTyping A (.prod B C)) 0 1 h) :
    (∀ P, PairingExecution 0 f g P →
        (∃ E, CompositeExecution 1 P (projArrow false) E) ∧
          ∃ E, CompositeExecution 1 P (projArrow true) E) ∧
      ∃ E₁ E₂ P, CompositeExecution 1 h (projArrow false) E₁ ∧
        CompositeExecution 1 h (projArrow true) E₂ ∧ PairingExecution 0 E₁ E₂ P := by
  refine ⟨fun P hP => ?_, ?_⟩
  · have hPc := (pairing_caseArrow_arrowTyping hf hg hP).1
    exact ⟨exists_composite_arrowTyping hMGU hPc (caseArrow_projArrow_false (C := C)),
      exists_composite_arrowTyping hMGU hPc (caseArrow_projArrow_true (B := B))⟩
  · obtain ⟨E₁, h₁⟩ := exists_composite_arrowTyping hMGU hh (caseArrow_projArrow_false (C := C))
    obtain ⟨E₂, h₂⟩ := exists_composite_arrowTyping hMGU hh (caseArrow_projArrow_true (B := B))
    obtain ⟨-, -, P, hP⟩ := exists_pairingExecution hMGU (composite_arrowTyping hh
      (caseArrow_projArrow_false (C := C)) h₁).1
      (composite_arrowTyping hh (caseArrow_projArrow_true (B := B)) h₂).1
    exact ⟨E₁, E₂, P, h₁, h₂, hP⟩

/-- **η's pairings exist, for every pair of supplied projection composites** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #519, item 4: "expose ∀ E₁ E₂
supplied projection composites, ∃ P pairing them, by existing closure/existence, so η nonvacuity is
visibly universal in those witnesses too"): for a case-defined `h : A → B × C` and *every*
composite `E₁` of `h` with `π₁` and `E₂` of `h` with `π₂`, by execution, supplied with whatever
relocations, representatives and principal solutions, an `E₁ × E₂` exists, every `E₁ × E₂` has an
execution of its cut against `Diag_A`, and so a pairing execution of `E₁` and `E₂` exists. `E₁` and
`E₂` are case-defined (Lemma A, `composite_arrowTyping`), so this is `exists_pairingExecution` at
them. *Where `HMGU` is used*: in the executions of `E₁ ∘ π₁` and `E₂ ∘ π₂`
(`projCut_exists_execution`), the principal unifiers of the joint refinement
(`exists_jointRefinement`) and the execution of the diagonal cut (`pairingCut_exists_execution`).
The composites are supplied, so their existence is not asked here. η itself, `pairing_eta`, holds
of every such pairing and takes no `HMGU`. -/
theorem exists_pairingExecution_of_composites (hMGU : HMGU)
    (hh : CaseArrow (arrowTyping A (.prod B C)) 0 1 h)
    (h₁ : CompositeExecution 1 h (projArrow false) E₁)
    (h₂ : CompositeExecution 1 h (projArrow true) E₂) :
    (∃ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
        E₁ E₂ F) ∧
      (∀ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) E₁ E₂ F →
        ∃ P, WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
          F P) ∧
      ∃ P, PairingExecution 0 E₁ E₂ P :=
  exists_pairingExecution hMGU
    (composite_arrowTyping hh (caseArrow_projArrow_false (C := C)) h₁).1
    (composite_arrowTyping hh (caseArrow_projArrow_true (B := B)) h₂).1

/-- **η is not vacuous, at every pair of supplied composites** (generated; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU; the review of #519, item 4): with principal unifiers, a
case-defined `h : A → B × C` has a composite with each projection
(`exists_composite_arrowTyping`), and *every* composite `E₁` of `h` with `π₁` and *every*
composite `E₂` of `h` with `π₂` have a pairing execution (`exists_pairingExecution_of_composites`);
`pairingLaws_executions` gives one such triple, this gives a pairing at each pair of composites.
So η, `pairing_eta`, which is quantified over every pair of composites and every pairing of them
and takes no `HMGU`, is vacuous at none of them. `HMGU` enters in existence only: of the
composites, and of each pairing, as `exists_pairingExecution_of_composites` records. -/
theorem pairingEta_executions (hMGU : HMGU) (hh : CaseArrow (arrowTyping A (.prod B C)) 0 1 h) :
    (∃ E₁, CompositeExecution 1 h (projArrow false) E₁) ∧
      (∃ E₂, CompositeExecution 1 h (projArrow true) E₂) ∧
      ∀ E₁ E₂, CompositeExecution 1 h (projArrow false) E₁ →
        CompositeExecution 1 h (projArrow true) E₂ → ∃ P, PairingExecution 0 E₁ E₂ P :=
  ⟨exists_composite_arrowTyping hMGU hh (caseArrow_projArrow_false (C := C)),
    exists_composite_arrowTyping hMGU hh (caseArrow_projArrow_true (B := B)),
    fun _ _ h₁ h₂ => (exists_pairingExecution_of_composites hMGU hh h₁ h₂).2.2⟩

end Laws

/-! ## Empty factors: what the ordinary pairing gives, and the selected pairing

The review of #527, item 6: "Treat empty factors separately with explicit selection/absorption and
nonempty conservativity if needed; do not infer ordinary execution emptiness from selected
composition". `ProdOf` and `PairingExecution` are ordinary wired-cut executions. When a factor has
no star, the ordinary execution of its projection's cut is not empty: it has a star, the
projection linked to the wire, whose free end at the cut is frozen into a pad
(`projCut_execution_of_empty`). That star has no output, so it is no arrow star, and the joint
refinement, whose domain is the arrow stars, does not exist: *there is no ordinary `f × g` and no
ordinary pairing execution* (`not_prodOf_of_empty`, `not_pairingExecution_of_empty`). This is read
on the cut's own diagrams, not through selected composition.

The selected pairing is the same construction with each of its three cuts' executions selected
(`CaseTyped.CutDischarge`'s `IsSelectedExecution`, #512's supplied selection rule):
`SelectedProdOf` and `SelectedPairingExecution`. It is the ordinary pairing when both factors
have a star (`selectedProdOf_iff`, `selectedPairingExecution_iff`), and the empty constellation
when a factor has none (`selectedProdOf_eq_empty`, `selectedPairingExecution_eq_empty`); it
exists under `HMGU` in every case (`exists_selectedPairingExecution`). -/

section CutDischargeUp

variable {a : Nat} {w w' : SequentVertex} {ℓh : StableSite} {g h : Term signature}
  {Φ : RawConstellation signature}

/-- **Every saturated diagram of an upstream hub chain discharges its cut** (support; ledger
S0.exec; #58 record 7327471280, H3c.2: "on any cut with both nonempty per-star shaped factors
every saturated diagram discharges"): for the hub chain `hub ⊎ K ⊎ Φ` (`upChain`) of an arrow
side with a star, a saturated diagram is a line (`HubChain.exists_line`), whose free ports are the
rays of its star of `Φ` off its input, at sites apart from the cut, and the hub's input
(`HubChain.Line.mem_freePorts_iff`); none is at a cut site. What nonempty conservativity rests on,
for the projections' cuts and the diagonal cut, as `selectedConservativeNonempty_holds` does for
composition. -/
theorem upChain_cutDischarged (hΦ : UpArrow w w' ℓh Φ) (hne : ∃ j, Occurs Φ j)
    (hww : (StableSite.address w) ≠ .address w') (hℓw : ℓh ≠ .address w)
    (hℓw' : ℓh ≠ .address w') (hg : PlainTerm g) (hh : PlainTerm h)
    {δ : LinkDiagram (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ) DualD}
    (hsat : δ.Saturated) : δ.CutDischarged (cutSites (.negAtom a) w w') := by
  obtain ⟨l⟩ := HubChain.exists_line (H := upChain (a := a) hΦ hne hww hℓw hℓw' hg hh) hsat
  intro q hq b ℓ ⟨t, ht⟩ hcut
  have hr := δ.rayRef_starAt q.1 q.2
  rw [ht] at hr
  rcases (l.mem_freePorts_iff hsat).mp hq with ⟨h0, hR⟩ | ⟨h2, hL⟩
  · obtain ⟨k, hk, -⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
    have hv : δ.map.vertex q.1 = 2 * k + 1 := (congrArg δ.map.vertex h0).trans hk
    rw [hv, upCut_rayRef_arrow] at hr
    rcases hΦ.rays _ _ _ hr with ⟨π, he, -⟩ | ⟨ℓ', t', he, -, h₁ℓ, h₂ℓ, -⟩ | hp
    · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
      exact hR t (by rw [hk]; exact upChain_rPort_arrow.mpr hr)
    · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact hcut.elim h₁ℓ h₂ℓ
    · exact LocalisedStellar.siteRay_not_plain hp
  · have hv : δ.map.vertex q.1 = 0 := (congrArg δ.map.vertex h2).trans l.hub₂
    rw [hv] at hr
    have hr' : (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).rayRef 0 q.2.val =
        some (LocalisedStellar.siteRay b ℓ t) := hr
    rcases upCut_rayRef_cases hr' with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, ⟨-, he⟩ | ⟨hp, he⟩⟩
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
    · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact hcut.elim hℓw hℓw'
    · exact hL h (upChain_lPort_hub.mpr ⟨hp, rfl⟩)

/-- **No diagram of an upstream cut union whose arrow side has no star discharges the cut**
(support; ledger S0.exec): every diagram leaves a ray free at a cut site
(`CaseTyped.ProductExecutions`' `upCut_exists_freeCutPort_of_empty`). What absorption rests on,
with no `HMGU` and no site chain. No choice. -/
theorem upCut_not_cutDischarged_of_empty (hΦ : ∀ j, ¬ Occurs Φ j)
    (hww : (StableSite.address w) ≠ .address w') (hℓw : ℓh ≠ .address w)
    (hℓw' : ℓh ≠ .address w') (hg : PlainTerm g) (hh : PlainTerm h)
    (δ : LinkDiagram (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ) DualD) :
    ¬ δ.CutDischarged (cutSites (.negAtom a) w w') := by
  obtain ⟨v, p, c, ℓ, t, hr, hnu, hcut⟩ :=
    upCut_exists_freeCutPort_of_empty hΦ hww hℓw hℓw' hg hh δ
  exact fun hd => (δ.cutDischarged_iff _).mp hd v p c ℓ t hr hnu hcut

end CutDischargeUp

section EmptyFactors

variable {a : Nat} {f g : RawConstellation signature}

/-- **Every ordinary execution of `f ∘ π_j`, for an `f` with no star, has a star, and its stars
hold no output** (support; ledger S0.exec; the review of #527, item 6: "do not infer ordinary
execution emptiness from selected composition"): the projection linked to the wire is a correct
saturated diagram (`upCut_exists_correctSaturated_of_empty`), so every execution, whatever its
representatives and principal solutions, has a star; and the only site rays of its stars are `+`
rays at `(5, [])`, the projection's input, the wire's free end at `(0, [])` being frozen into a pad
(`upCut_outputStar_siteRay_of_empty`). So the ordinary execution is not empty, and none of its
stars is an arrow star: it has no `−` ray at all. No `HMGU`, and no hypothesis on `f` but that it
has no star. -/
theorem projCut_execution_of_empty (j : Bool) (hf : ∀ k, ¬ Occurs f k)
    {G : RawConstellation signature}
    (hG : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G) :
    (∃ k, Occurs G k) ∧ ∀ (o : G.Occurrence) (q : Fin (G.starAt o).1) (c : Bool)
      (ℓ : StableSite) (t : Term signature),
      (G.starAt o).2 q = LocalisedStellar.siteRay c ℓ t → c = true ∧ ℓ = rootSite 5 := by
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := hG
  refine ⟨?_, fun o q c ℓ t hq => ?_⟩
  · obtain ⟨δ, hδ⟩ := upCut_exists_correctSaturated_of_empty (a := a) (w := (6, []))
      (w' := (0, [])) (ℓh := rootSite 5) (g := pairTerm X (.var 1)) (h := .var j.toNat) hf
      (by decide) (by decide) (by decide) plainTerm_pairXY (.var j.toNat)
    obtain ⟨o, -⟩ := hcov δ hδ
    exact ⟨o.val, o.property⟩
  · obtain ⟨u, e, ρ, hρ⟩ := hvar o
    have h' : ((rep o).outputStar u (cutSites (.negAtom a) (6, []) (0, []))).2 (e.forward q) =
        LocalisedStellar.siteRay c ℓ (Term.rename ρ.forward t) := by
      rw [← hρ, hq, LocalisedStellar.rename_siteRay]
    exact upCut_outputStar_siteRay_of_empty (a := a) (w := (6, [])) (w' := (0, []))
      (ℓh := rootSite 5) (g := pairTerm X (.var 1)) (h := .var j.toNat) hf (rep o) u _ h'

/-- **There is no ordinary `f × g` when a factor has no star** (support; ledger S1.syntax; the
review of #527, item 6): for any `f` and `g` of which one has no star, at any output sites, no
constellation is an `f × g` (`ProdOf`). Every execution of the empty factor's projection has a
star with no output (`projCut_execution_of_empty`), which is no arrow star, and a joint refinement
asks that every star of its operands be one (`IsJointRefinement`; VDT report l. 220: "the joint
refinement needs one output per star"). What the ordinary construction gives, exactly: nothing,
where the selected one gives the empty constellation (`selectedProdOf_eq_empty`). No `HMGU`. -/
theorem not_prodOf_of_empty (hfg : (∀ k, ¬ Occurs f k) ∨ ∀ k, ¬ Occurs g k)
    {o₁ o₂ o' : StableSite} {F : RawConstellation signature} :
    ¬ ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) o₁ o₂ o' f g F := by
  rintro ⟨G₁, G₂, hG₁, hG₂, h₁, h₂, -⟩
  rcases hfg with hf | hg
  · obtain ⟨⟨k, hk⟩, hrays⟩ := projCut_execution_of_empty false hf hG₁
    obtain ⟨π, t, p, q, -, hq, -⟩ := h₁ ⟨k, hk⟩
    exact absurd (hrays ⟨k, hk⟩ q false o₁ t hq).1 (by decide)
  · obtain ⟨⟨k, hk⟩, hrays⟩ := projCut_execution_of_empty true hg hG₂
    obtain ⟨π, t, p, q, -, hq, -⟩ := h₂ ⟨k, hk⟩
    exact absurd (hrays ⟨k, hk⟩ q false o₂ t hq).1 (by decide)

/-- **There is no ordinary pairing execution when a factor has no star** (support; ledger S0.exec;
the review of #527, item 6): `PairingExecution a f g E` holds of no `E`, there being no `f × g`
(`not_prodOf_of_empty`). So the statements about every pairing execution hold of an empty factor
by vacuity, and say nothing: the empty case is the selected pairing's
(`selectedPairingExecution_eq_empty`). No `HMGU`. -/
theorem not_pairingExecution_of_empty (hfg : (∀ k, ¬ Occurs f k) ∨ ∀ k, ¬ Occurs g k)
    {E : RawConstellation signature} : ¬ PairingExecution a f g E :=
  fun ⟨_, hF, _⟩ => not_prodOf_of_empty hfg hF

end EmptyFactors

/-- **`F` is a selected `f × g`** (support; ledger S1.syntax; the review of #527, item 6:
"explicit selection/absorption"): `ProdOf` with the selected execution
(`CaseTyped.CutDischarge`'s `IsSelectedExecution`, the supplied selection rule of #512) in place
of the ordinary one at both projections' cuts; the joint refinement is `ProdOf`'s. Nothing else
changes: the same projections, cut sites and wiring. -/
def SelectedProdOf (A : Formula) (p : StableSite) (w w' : SequentVertex) (o₁ o₂ o' : StableSite)
    (f g F : RawConstellation signature) : Prop :=
  ∃ G₁ G₂,
    IsSelectedExecution DualD (cutSites A w w')
      (cutUnion A w w' (projFirstStar p (.address w)) f) G₁ ∧
    IsSelectedExecution DualD (cutSites A w w')
      (cutUnion A w w' (projSecondStar p (.address w)) g) G₂ ∧
    IsJointRefinement p o₁ o₂ o' G₁ G₂ F

/-- **`E` is a selected execution of the pairing `⟨f, g⟩`** (support; ledger S0.exec; the review
of #527, item 6): `PairingExecution` with each of its three cuts' executions selected: a selected
`f × g` (`SelectedProdOf`), and a selected execution of its cut against `Diag_A`. The sites are
`PairingExecution`'s. It is the ordinary pairing when both factors have a star
(`selectedPairingExecution_iff`) and the empty constellation when one has none
(`selectedPairingExecution_eq_empty`). -/
def SelectedPairingExecution (a : Nat) (f g E : RawConstellation signature) : Prop :=
  ∃ F, SelectedProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
      (rootSite 1) f g F ∧
    IsSelectedExecution DualD (cutSites (.negAtom a) (4, []) (5, []))
      (cutUnion (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F) E

section Selected

variable {κ₁ κ₂ κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C : CaseSort S.Base}
  {f g : RawConstellation signature}

/-- **A selected execution of `f ∘ π_j` is an execution, for a per-star arrow with a star**
(support; ledger S0.exec): every saturated diagram of the cut discharges it
(`upChain_cutDischarged`), so the two predicates agree (`isSelectedExecution_iff_of_discharged`).
No sort is read, and no `HMGU`. -/
theorem projCut_selected_iff (j : Bool) (hf : PerStarArrow κ a b f) (hne : ∃ k, Occurs f k)
    {G : RawConstellation signature} :
    IsSelectedExecution DualD (cutSites (.negAtom a) (6, []) (0, [])) (projCut a j f) G ↔
      WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G :=
  isSelectedExecution_iff_of_discharged fun _ hδ =>
    upChain_cutDischarged (upArrow_of_perStarArrow hf) hne (by decide) (by decide) (by decide)
      plainTerm_pairXY (.var j.toNat) hδ.2

/-- **The selected execution of `f ∘ π_j` is the empty constellation, for an `f` with no star**
(support; ledger S0.exec): no diagram of the cut discharges it
(`upCut_not_cutDischarged_of_empty`), so the one selected execution is empty
(`isSelectedExecution_iff_eq_empty`). No `HMGU`; the ordinary execution has a star
(`projCut_execution_of_empty`). -/
theorem projCut_selected_iff_eq_empty (j : Bool) (hf : ∀ k, ¬ Occurs f k)
    {G : RawConstellation signature} :
    IsSelectedExecution DualD (cutSites (.negAtom a) (6, []) (0, [])) (projCut a j f) G ↔
      G = emptyConstellation signature :=
  isSelectedExecution_iff_eq_empty fun δ _ =>
    upCut_not_cutDischarged_of_empty hf (by decide) (by decide) (by decide) plainTerm_pairXY
      (.var j.toNat) δ

/-- **A selected execution of `F ∘ Diag_A` is an execution, for a typed `F` of the joint shape
with a star** (support; ledger S0.exec): every saturated diagram of the diagonal-in cut discharges
it (`upChain_cutDischarged`). At any output site, as `diagInAtChain`. No `HMGU`. -/
theorem diagInAt_selected_iff {LF : Location S} {o : StableSite} {F : RawConstellation signature}
    (ho : o ≠ .address (4, []) ∧ o ≠ .address (5, []) ∧ o ≠ rootSite 0)
    (hJ : JointShape (rootSite 5) [o] F) (hT : Typed S LF F) (hne : ∃ c, Occurs F c)
    {E : RawConstellation signature} :
    IsSelectedExecution DualD (cutSites (.negAtom a) (4, []) (5, [])) (diagInCut a F) E ↔
      WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E :=
  isSelectedExecution_iff_of_discharged fun _ hδ =>
    upChain_cutDischarged (upArrow_of_jointShape hJ hT ho) hne (by decide) (by decide) (by decide)
      (.var 0) plainTerm_pairXX hδ.2

/-- **The selected execution of `F ∘ Diag_A` is the empty constellation, for an `F` with no star**
(support; ledger S0.exec): no diagram of the cut discharges it
(`upCut_not_cutDischarged_of_empty`). No `HMGU`. -/
theorem diagInCut_selected_iff_eq_empty {F : RawConstellation signature}
    (hF : ∀ c, ¬ Occurs F c) {E : RawConstellation signature} :
    IsSelectedExecution DualD (cutSites (.negAtom a) (4, []) (5, [])) (diagInCut a F) E ↔
      E = emptyConstellation signature :=
  isSelectedExecution_iff_eq_empty fun δ _ =>
    upCut_not_cutDischarged_of_empty hF (by decide) (by decide) (by decide) (.var 0)
      plainTerm_pairXX δ

/-- **Nonempty conservativity of the selected `f × g`** (support; ledger S1.syntax; the review of
#527, item 6: "nonempty conservativity"): for per-star arrows `f` and `g` with a star each, at any
output sites, the selected `f × g` are the ordinary ones: `F` is a selected `f × g` exactly when
it is an `f × g`. Both projections' cuts discharge (`projCut_selected_iff`). No sort is read, and
no `HMGU`. -/
theorem selectedProdOf_iff (hf : PerStarArrow κ₁ a b f) (hfne : ∃ k, Occurs f k)
    (hg : PerStarArrow κ₂ a b g) (hgne : ∃ k, Occurs g k) {o₁ o₂ o' : StableSite}
    {F : RawConstellation signature} :
    SelectedProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) o₁ o₂ o' f g F ↔
      ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) o₁ o₂ o' f g F := by
  constructor
  · rintro ⟨G₁, G₂, h₁, h₂, hJ⟩
    exact ⟨G₁, G₂, (projCut_selected_iff false hf hfne).mp h₁,
      (projCut_selected_iff true hg hgne).mp h₂, hJ⟩
  · rintro ⟨G₁, G₂, h₁, h₂, hJ⟩
    exact ⟨G₁, G₂, (projCut_selected_iff false hf hfne).mpr h₁,
      (projCut_selected_iff true hg hgne).mpr h₂, hJ⟩

/-- **Nonempty conservativity of the selected pairing** (support; ledger S0.exec; the review of
#527, item 6: "nonempty conservativity"): for per-star arrows `f : A → B` and `g : A → C` with a
star each, the selected pairing executions are the ordinary ones: `E` is a selected execution of
`⟨f, g⟩` exactly when it is a pairing execution. The projections' cuts discharge
(`selectedProdOf_iff`); so `f × g` is an ordinary one, of the joint shape, typed, with a star
(`prodOf_execution_perStar`), and its cut against `Diag_A` discharges (`diagInAt_selected_iff`).
So every statement about the pairing executions of per-star arrows with a star each holds of the
selected ones. No `HMGU`: the sorts are read for `f × g`'s shape only. -/
theorem selectedPairingExecution_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : PerStarArrow κ₁ a b f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : PerStarArrow κ₂ a b g) (hgne : ∃ k, Occurs g k)
    {E : RawConstellation signature} :
    SelectedPairingExecution a f g E ↔ PairingExecution a f g E := by
  constructor
  · rintro ⟨F, hSF, hSE⟩
    have hF := (selectedProdOf_iff hf hfne hg hgne).mp hSF
    obtain ⟨hJ, hU, hFne, -⟩ :=
      prodOf_execution_perStar O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
    exact ⟨F, hF, (diagInAt_selected_iff ⟨by decide, by decide, by decide⟩ hJ hU.1 hFne).mp hSE⟩
  · rintro ⟨F, hF, hE⟩
    obtain ⟨hJ, hU, hFne, -⟩ :=
      prodOf_execution_perStar O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
    exact ⟨F, (selectedProdOf_iff hf hfne hg hgne).mpr hF,
      (diagInAt_selected_iff ⟨by decide, by decide, by decide⟩ hJ hU.1 hFne).mpr hE⟩

/-- **Absorption, for `f × g`: a selected `f × g` with an empty factor is the empty
constellation** (support; ledger S1.syntax; the review of #527, item 6: "explicit
selection/absorption"): for any `f` and `g` of which one has no star, at any output sites. The
empty factor's projection has the empty constellation for its one selected execution
(`projCut_selected_iff_eq_empty`), and a joint refinement's stars are keyed, injectively, by pairs
of its operands' stars. No `HMGU`, and no hypothesis on the other factor. -/
theorem selectedProdOf_eq_empty (hfg : (∀ k, ¬ Occurs f k) ∨ ∀ k, ¬ Occurs g k)
    {o₁ o₂ o' : StableSite} {F : RawConstellation signature}
    (hF : SelectedProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) o₁ o₂ o' f g F) :
    F = emptyConstellation signature := by
  obtain ⟨G₁, G₂, hG₁, hG₂, -, -, key, -, -, -⟩ := hF
  funext c
  cases hc : F c with
  | none => rfl
  | some s =>
      have hocc : (F c).isSome = true := by rw [hc]; rfl
      rcases hfg with hf | hg
      · obtain rfl := (projCut_selected_iff_eq_empty false hf).mp hG₁
        exact absurd (key ⟨c, hocc⟩).1.property (not_occurs_empty signature _)
      · obtain rfl := (projCut_selected_iff_eq_empty true hg).mp hG₂
        exact absurd (key ⟨c, hocc⟩).2.property (not_occurs_empty signature _)

/-- **Absorption: a selected pairing execution with an empty factor is the empty constellation**
(support; ledger S0.exec; the review of #527, item 6: "explicit selection/absorption"): for any
`f` and `g` of which one has no star, every selected execution of `⟨f, g⟩` is the empty
constellation: its `f × g` is (`selectedProdOf_eq_empty`), and the diagonal cut of the empty
constellation has the empty constellation for its one selected execution
(`diagInCut_selected_iff_eq_empty`). No `HMGU`, and no hypothesis on the other factor. That one
exists is apart (`selectedPairingExecution_empty`, `exists_selectedPairingExecution`). The
ordinary pairing has no execution there (`not_pairingExecution_of_empty`). -/
theorem selectedPairingExecution_eq_empty (hfg : (∀ k, ¬ Occurs f k) ∨ ∀ k, ¬ Occurs g k)
    {E : RawConstellation signature} (hE : SelectedPairingExecution a f g E) :
    E = emptyConstellation signature := by
  obtain ⟨F, hF, hE⟩ := hE
  obtain rfl := selectedProdOf_eq_empty hfg hF
  exact (diagInCut_selected_iff_eq_empty (not_occurs_empty signature)).mp hE

/-- **With an empty factor, the empty constellation is a selected pairing execution as soon as
both projections' cuts have selected executions of arrow stars** (support; ledger S0.exec): for
supplied selected executions `G₁` of `f ∘ π₁` and `G₂` of `g ∘ π₂` whose stars are arrow stars,
one of `f` and `g` having no star, the empty constellation is a joint refinement of the two, one of
them being empty, and the one selected execution of its own cut against `Diag_A`. No `HMGU`: the
executions are supplied. With both factors empty they are the empty constellation; for a per-star
factor with a star, one exists under `HMGU` (`exists_selectedPairingExecution`). -/
theorem selectedPairingExecution_empty (hfg : (∀ k, ¬ Occurs f k) ∨ ∀ k, ¬ Occurs g k)
    {G₁ G₂ : RawConstellation signature}
    (hG₁ : IsSelectedExecution DualD (cutSites (.negAtom a) (6, []) (0, []))
      (projCut a false f) G₁)
    (h₁ : ∀ k : G₁.Occurrence, ∃ π t, IsArrowStar (rootSite 5) (rootSite 1) (G₁.starAt k) π t)
    (hG₂ : IsSelectedExecution DualD (cutSites (.negAtom a) (6, []) (0, []))
      (projCut a true g) G₂)
    (h₂ : ∀ k : G₂.Occurrence, ∃ π t, IsArrowStar (rootSite 5) (rootSite 1) (G₂.starAt k) π t) :
    SelectedPairingExecution a f g (emptyConstellation signature) := by
  have hemp : ∀ {G : RawConstellation signature}, G = emptyConstellation signature →
      G.Occurrence → False := fun {G} e k => by
    subst e
    exact not_occurs_empty signature _ k.property
  have hno : G₁.Occurrence × G₂.Occurrence → False := fun kk => by
    rcases hfg with hf | hg
    · exact hemp ((projCut_selected_iff_eq_empty false hf).mp hG₁) kk.1
    · exact hemp ((projCut_selected_iff_eq_empty true hg).mp hG₂) kk.2
  have hE : ∀ c : (emptyConstellation signature).Occurrence, False := hemp rfl
  refine ⟨emptyConstellation signature, ⟨G₁, G₂, hG₁, hG₂, h₁, h₂, fun c => (hE c).elim,
    fun c => (hE c).elim, fun k₁ k₂ _ _ _ _ _ _ _ => (hno (k₁, k₂)).elim, fun c => (hE c).elim⟩,
    (diagInCut_selected_iff_eq_empty (not_occurs_empty signature)).mpr rfl⟩

/-- **A selected pairing execution exists, with principal unifiers, whether or not the factors
have a star** (support; ledger S0.exec, L.hMGU; the review of #527, item 6): under `HMGU`, for
per-star arrows `f : A → B` and `g : A → C`, with or without a star, `⟨f, g⟩` has a selected
execution. With a star each it is an ordinary pairing execution
(`pairing_exists_execution_perStar`, `selectedPairingExecution_iff`); otherwise it is the empty
constellation (`selectedPairingExecution_empty`), each projection's cut having a selected
execution of arrow stars: an ordinary one for a factor with a star, under `HMGU`
(`projCut_exists_execution_perStar`, `projCut_isArrowStar_perStar`), and the empty constellation
for a factor with none. `HMGU` is a hypothesis of existence only: conservativity and absorption
take none. Whether a factor has a star is decided by excluded middle. -/
theorem exists_selectedPairingExecution (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : PerStarArrow κ₁ a b f) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : PerStarArrow κ₂ a b g) : ∃ E, SelectedPairingExecution a f g E := by
  -- a selected execution of each projection's cut, of arrow stars
  have hproj : ∀ {κ' : Nat → Option (CaseSort S.Base)} {B' : CaseSort S.Base}
      {f' : RawConstellation signature} (j : Bool), κ' a = some A → κ' b = some B' →
      PerStarArrow κ' a b f' → ∃ G, IsSelectedExecution DualD
        (cutSites (.negAtom a) (6, []) (0, [])) (projCut a j f') G ∧
        ∀ k : G.Occurrence, ∃ π t, IsArrowStar (rootSite 5) (rootSite 1) (G.starAt k) π t :=
    fun {κ' B' f'} j hA' hB' hf' => by
      by_cases hne : ∃ k, Occurs f' k
      · obtain ⟨G, hG⟩ := projCut_exists_execution_perStar hMGU j hf' hne
        exact ⟨G, (projCut_selected_iff j hf' hne).mpr hG,
          projCut_isArrowStar_perStar O K hinh j hA' hB' hf' hne hG⟩
      · exact ⟨emptyConstellation signature,
          (projCut_selected_iff_eq_empty j fun k hk => hne ⟨k, hk⟩).mpr rfl,
          fun k => absurd k.property (not_occurs_empty signature _)⟩
  by_cases hfne : ∃ k, Occurs f k
  · by_cases hgne : ∃ k, Occurs g k
    · obtain ⟨-, -, E, hE⟩ :=
        pairing_exists_execution_perStar hMGU O K hinh hA₁ hB hf hfne hA₂ hC hg hgne
      exact ⟨E, (selectedPairingExecution_iff O K hinh hA₁ hB hf hfne hA₂ hC hg hgne).mpr hE⟩
    · obtain ⟨G₁, hG₁, h₁⟩ := hproj false hA₁ hB hf
      obtain ⟨G₂, hG₂, h₂⟩ := hproj true hA₂ hC hg
      exact ⟨_, selectedPairingExecution_empty (.inr fun k hk => hgne ⟨k, hk⟩) hG₁ h₁ hG₂ h₂⟩
  · obtain ⟨G₁, hG₁, h₁⟩ := hproj false hA₁ hB hf
    obtain ⟨G₂, hG₂, h₂⟩ := hproj true hA₂ hC hg
    exact ⟨_, selectedPairingExecution_empty (.inl fun k hk => hfne ⟨k, hk⟩) hG₁ h₁ hG₂ h₂⟩

end Selected

end TranscendentalSyntax.MLL.CaseTyped
