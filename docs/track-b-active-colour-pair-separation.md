# Track B — active selected-colour source-pair separation

**Research checkpoint — 20 October 2026. Draft PR #127.**

This checkpoint follows the fully verified **colour-silent** 2022
two-classes/one-value collision in PR #125. Here, selected colours
are nonempty and both displayed diagrams have a genuine linking edge.

## Ground source fixture

In [`TrackBActivePairFixture.lean`](../TranscendentalSyntax/TrackBActivePairFixture.lean),
the nullary signature has distinct selected colour heads `c₀`, `c₁`
and an uncoloured neutral symbol `a`. The raw indexed source is

```text
0 ↦ [a,+c₀]    1 ↦ [-c₀]
2 ↦ [a,+c₁]    3 ↦ [-c₁]
```

The selected-colour family contains both `c₀` and `c₁`.
Two one-edge **connected** source diagrams use the source pairs
`(0,1)` and `(2,3)`. Their common constellation is disconnected
*as a dependency graph*, not because either individual diagram is
disconnected. The pair's source index is retained under the diagram
quotient. Do not confuse the equal *uncoloured* neutral residual with
equality of the coloured centre/source stars.

Lean establishes:

- `activeDiagram_templateSimple`: both displayed linked diagrams
  satisfy the 2022-style template-level simple linking rule.
- `activeNoCrossZeroOne` and `activeNoCrossOneZero`:
  the **specific** cross-colour pairs `+c₀,-c₁` and `+c₁,-c₀`
  fail the *semantic source Dual judgment*; these are not merely
  excluded by an application-level graph convention.
- `activePairSourceClassesDistinct`: the two source-labelled diagram
  quotient classes are different.
- `activeNeutralFree`, `activePrincipal`,
  `activePrincipalActualisesNeutral`: each displayed linked diagram
  has a genuine neutral free port, a principal **whole-equation**
  solution, and an identical actualised neutral ground ray `a`.

## Universal template-simple maximality interface

[`TemplateOneLinkSaturation.lean`](../TranscendentalSyntax/TemplateOneLinkSaturation.lean)
proves `templateSimple_oneLink_embedding_is_iso`. Any embedding
into a template-simple target whose **every** link has the embedded
edge's one unordered *source-template ray pair* must be a labelled
diagram isomorphism, irrespective of graph size or representative.
It also proves `connected_partition_invariant`: an edge-preserved
vertex partition of a nonempty connected graph is constant on all
its vertices. Together, they permit a modular proof of two-component
structural saturation once the source duality census is established.

## Universal alpha, ray, and template-link classification — verified

The previously open saturation premises are now formally discharged:

1. [`TrackBActiveGroundRigidity.lean`](../TranscendentalSyntax/TrackBActiveGroundRigidity.lean):
   `active_renameRaw` proves *all* bijective independent source-star
   alpha-renamings of this ground source are literally the identity.
   `active_raw_eq` transfers the result to *every* `DiagramOver`
   representative of its quotient; `active_vertex_label_four`
   classifies all source vertex labels into exactly `0,1,2,3`.
   [Full CI #39448321771](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39448321771) passed.
2. [`TrackBActiveSelectedPort.lean`](../TranscendentalSyntax/TrackBActiveSelectedPort.lean):
   `active_selected_position` gives the **unique selected ray
   position** at each source index, even for independently renamed
   presentations, and `active_edge_selected_positions` transfers it
   to both endpoint positions of every dependency edge.
   [Full CI #39448757474](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39448757474) passed.
3. [`TrackBActiveSelectedValue.lean`](../TranscendentalSyntax/TrackBActiveSelectedValue.lean):
   `active_selected_value` proves the exact four possible semantic
   selected rays are respectively `+c₀,-c₀,+c₁,-c₁`.
   [Full CI #39449590735](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39449590735) passed.
4. [`TrackBActiveColourSeparation.lean`](../TranscendentalSyntax/TrackBActiveColourSeparation.lean):
   `active_edge_preserves_colour_pair` proves source `Dual` preserves
   the *base colour* at both ends of **every** permitted edge. This is
   a first-order semantic proof through renaming, substitution, and
   opposite polarity, not an assumption of no cross edges.
   `active_connected_diagram_same_colour_pair` combines it with the
   generic connected graph walk lemma. Hence **no connected diagram
   over this source quotient can mix the c₀ and c₁ components**.
   [Full CI #39450228591](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39450228591) passed.
5. [`TrackBActivePairCensus.lean`](../TranscendentalSyntax/TrackBActivePairCensus.lean):
   `active_every_edge_two_template_pairs` proves that **every edge
   of every template-simple diagram** uses exactly one of the two
   source-template pairs
   `{(0,1),(1,0)}` or `{(2,1),(3,0)}`.
   Same-template loops are ruled out by the actual 2022-style
   `TemplateSimpleRayLinks` premise, not by 2020 ray injectivity.
   No finite graph bound, manually selected set of diagrams or
   restriction on edge orientation is used.
   [Full CI #39450633202](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39450633202) passed.

## Global active source-class saturation — verified

[`TrackBActiveSaturation.lean`](../TranscendentalSyntax/TrackBActiveSaturation.lean)
proves `active_oneLink_embedding_is_iso`. Given either chosen
connected, one-edge active diagram embedded into **any** admissible
template-simple target, its image contains a vertex from one specific
colour component. The connectedness/duality theorem confines all
target vertices and edges to the same component. The global link-pair
census shows that every target edge has the same one unordered
template pair as the embedded edge. The abstract
`templateSimple_oneLink_embedding_is_iso` theorem therefore upgrades
**every** such embedding to a source-labelled diagram isomorphism.
[Full CI #39451306260](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39451306260) passed.

[`TrackBActiveExecutionCollision.lean`](../TranscendentalSyntax/TrackBActiveExecutionCollision.lean)
then defines an explicit **template-simple source class domain**
`ActiveTemplateClass`, with `ActiveTemplateSaturated` quantified
over **all** classes and extensions in that domain. Lean proves:

- `active_pair_globally_saturated true` and `false`: the two source
  quotient classes are globally saturated in the selected 2022-style
  admissibility domain, with no maximum graph size or hidden
  enumerator.
- `active_pair_correct2022 true` and `false`: each admits a
  **principal whole-equation identity unifier** and is therefore
  correct in the source calculus.
- `active_twoCorrectSaturatedSameOutput`: the two diagram classes
  are **distinct**, **both correct and saturated**, **both have
  nonempty selected-colour active links**, and both actualise their
  unlinked neutral ray to **exactly the same ground `a`**.

[Full Lean/build, import, bridge and axiom CI #39451463607](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39451463607)
**passed** on the complete theorem chain.

`activeSourceIndex_injective`,
`activeOutputValue_not_injective`, and
`activeOutputSupport_iff_singleton` additionally formalize the
**two distinguishable source-class indices → one extensional
value-support element** collapse. This is a selected, explicitly
defined output-index candidate, *not* a claim that the paper's
published `Ex` quotient uses diagram source-classes. The CI for
this final counting extension is [#39451743888](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39451743888).

## Source identity and remaining publication-level obligations

The 2022 definitions used here are
[Eng–Seiller 2022, Definitions 2.11, 2.16, 2.19, 2.23 and 2.27](https://arxiv.org/pdf/2207.08465).
The proof uses exactly the selected-colour source `Dual` semantics,
template-indexed simple ray-link rule, and source-class structural
extension preorder. It **does not** silently substitute 2020
occurrence-level ray injectivity, a finite-model search, or an
interaction execution schedule.

**What is closed:** a genuine **nonempty active selected-colour**
fixture with at least two *distinct* correct structurally
template-simple-saturated source-diagram classes and **equal
principal output value**, including universal source/alpha and
extension proof obligations.

**What remains open:** the published `Ex_A` output-occurrence
identity and its quantitative interpretation. Definition 2.27
writes a set comprehension of actualised stars, while the following
text explains quantitative indexed families. It has not yet been
formally shown that the paper counts **source-diagram quotient
classes** as distinct output indices rather than equal actualised
stars (or another explicitly specified family). For the active
fixture, these alternatives yield different counts for the
two-class subfamily, and the statement about the **full execution
family** requires a separate global quotient/index certificate.
The current paired diagrams supply a sharp source-realized
discriminating example, not a paper-level choice of equivalence.

General representative-level principal-output descent through all
output-star alpha/scope transports, and published orthogonality
`⊥₁`, `⊥fin`, `⊥R`, also remain independent obligations. No
unqualified published `|Ex_A|` cardinality theorem is claimed.

## Verification and audit

The last mathematically complete active saturation theorem is
[`7ce90f9b`](https://github.com/synthetic-research/transcendental-syntax/commit/7ce90f9be6cbce54502aa939876f0f2b84bcd0a4),
with [CI #39451463607](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39451463607)
passing full build/lint, import/source boundary, bridge and axiom
checks including the planted-`sorry` self-test.

CI for the final indexed-support collision theorem and this updated
source audit must be checked at the **final exact branch head**;
do not replace verified statuses with inference from earlier runs.
