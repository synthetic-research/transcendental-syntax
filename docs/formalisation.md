# Formalisation plan and mathematical provenance

Status: **verified restricted Study 20 structural completeness and correctness transport**, not a complete formalisation of Studies 1–58. The sections below describing the initial commit are historical; see the current-status section immediately following.

## Verified Study 20 finite converse and correctness invariance (2026-10-18)

The latest verified result is
`Study20Completeness.finite_connected_diagram_generates`: given an
independently supplied finite source diagram that is connected,
occurrence-index-valid, locally link-compatible and ray-injective,
**with every link joining distinct occurrences**, Lean derives a
complete operational `SpanningCertificate` and proves its generated
diagram equivalent to the **fully reindexed original diagram** under
undirected, unordered link incidence.

`CorrectnessReindexing.correct_iff_reindexed` transports the entire
occurrence-scoped substitution family in both directions, and
`finite_source_generated_correct_iff` proves joint first-order
correctness of the original diagram if and only if it holds for the
constructed output. Correctness is preserved, not assumed.

This closes the restricted finite structural generative-completeness
converse; it does **not** settle same-occurrence internal linking,
the intended full abstract Eng–Seiller calculus, canonical MGU
actualization, indexed execution-witness semantics, or exponential
cut adequacy. See
[Study 20 correspondence completeness](study20-correspondence-completeness.md).

### Historical progression

The following earlier sections capture intermediate milestones and
retain the statements about what was open *at those earlier stages*.
They do not override the newer formal results above.

## Current verified Study 20 milestone (2026-10-18)

For an independently specified source diagram `D` with independent
walk-connectedness, valid occurrence indices, local compatibility of each
source link and occurrence-wise ray injectivity,
`CertifiedTreeExtraction.connected_source_has_certified_tree` proves
existence of an ordered complete original-ray discovery trace and a
`TreeGeneration.CertifiedTree` whose operationally generated diagram
is equal to the independently **reindexed selected spanning-tree
subdiagram**. The result does not assume joint first-order unification.

The supporting proofs are `SourceFreshness`, `TraceLinearity`,
`ReindexedLinearity`, `ReindexedTree`, `TreePrefixFreshness`, and
`TreePrefixUpdate`. The existence theorem **does not yet reconstruct
any unselected original links**, so the full graph-to-stellar diagram
converse remains open. See
[Study 20 certified tree extraction](study20-certified-tree-extraction.md).

## Current verified Study 20 chord phase (2026-10-18)

The machine-checked theorem
`Study20Converse.connected_source_has_spanning_certificate`
constructs a complete `TreeGeneration.SpanningCertificate` for
an independently supplied connected, occurrence-index-valid,
locally compatible and ray-injective finite source diagram **whose
every link joins distinct occurrences**. It combines the earlier
certified spanning tree with a valid sequential certificate for
*every non-tree source link*, using only local compatibility.
`ChordCoverage` proves the source link partition is exhaustive.

The final graph-isomorphism/equivalence proof relating the fully
generated graph to the **fully reindexed input** remains open.
The above is structural certificate existence, not formalised
global first-order correctness preservation or full stellar execution
adequacy. See [certified chord extraction](study20-certified-chords.md).

## Scope of the initial commit

- `Term.lean`: free first-order terms; substitution identities and composition.
- `Stellar.lean`: polarised rays, stars, occurrence-indexed links, and a separate ray-injectivity predicate.
- `Finite.lean`: a **fixed-port** model with individual matchability, structural one-link extension, saturation and joint correctness kept distinct.
- `Examples.lean`: ground inconsistency and shared-variable address checks.

Important: the finite model abstracts the **single-use indexed fragment** from Studies 44–46. It is not sufficient to state the unbounded diagram theorem in Study 20. Its `CanAdd` relation only considers disjoint additions of one link between already indexed ports; all possible new star occurrences are outside its scope.

## Source studies and obligations

| Study | Construction or claim | Formalisation status |
|---|---|---|
| 15–16 | Substitution composition and fixed-diagram unification | Term substitution laws only; MGU theory open |
| 17–20 | Ray injectivity; diagram formation; structural saturation | Basic syntax; unbounded fresh-occurrence semantics open |
| 21–25, 34–48 | Contextual equivalence and saturation-aware composition | Open |
| 30–33, 51–53 | Exponential/comonad and contraction-tree coherence | Open |
| 44–46 | Finite indexed diagrams, link possibility versus joint correctness | Initial bounded model; full interface theorems open |
| 54–56 | Typed derivations and proof structure → addressed stellar vehicles | Open |
| 57 | Scoped addresses, copy freshness, source binder versus star-local variables | Only shared-coordinate term identity; compiler and coherence open |
| 58 | Boundary simulation and weakening via failure of saturation | Open; audit corrected overly general adequacy claim |

## Correctness boundaries

**Structural saturation is not unification correctness.**
An edge can have an individual unifier and remain structurally available
even when adding it would make the *joint* constraints inconsistent. Filtering
such edges before deciding saturation changes the semantics.

**Ray occurrence versus star template.**
The 2022 formalisation and Eng's later thesis do not state the same explicit
injectivity conditions. We begin with the occurrence-wise, one-link-per-ray
discipline from the later thesis (Study 20).

**Finite inventory versus reusable templates.**
The current fixed-port model is suited to elementary statements about bounded
diagrams. Unrestricted stellar semantics requires distinct fresh instances of
the same star template, connectedness, structural extension and actualization.

**Quantitative versus extensional observation.**
We must not silently quotient an indexed family of execution witnesses into
a set of residual stars.

## Next steps

1. Build a genuinely occurrence-indexed, connected diagram semantics with
   fresh template instantiation and the admissible-extension relation.
2. Prove exactness of the active-frontier characterisation from Study 20,
   with its stated hypotheses; then prove that finite saturation is decidable.
3. Add joint first-order unification with an MGU correctness theorem.
4. Derive the actualization and execution rules, including witness identity.
5. Implement the multiplicative compiler from Study 56 and prove its
   address path correctness.
6. Extend to Study 57's scoped promotion addresses and test Study 58's
   restricted dereliction, contraction and weakening fixtures.
7. Only after the compiler and execution agree on concrete reductions,
   attempt contextual or categorical adequacy claims.

This is a proof **research program**, not a claim that all the listed
theorems are already verified by Lean.

## Study 20 extension (occurrence grammar)

`TranscendentalSyntax/FiniteModel/Occurrence.lean` adds a separate model with reusable
source templates and arbitrarily many fresh *indexed occurrences*, plus two
structural extension constructors. Its first main theorem is
`saturated_iff_no_frontier`: absence of any nonempty finite structural
growth history is equivalent to having no unused ray whose source template
has a potential interaction partner.

The potential match is checked under *independent* occurrence substitutions;
existing diagram equations are intentionally not used to veto a structural
extension. It is a relational proposition, **not yet a computable first-order
unifier or decision procedure**.

Current limits: connections within one existing occurrence are not generated;
source-to-diagram joint unification, well-formedness/connectivity proof,
spanning-tree completeness for the abstract diagram notion, actualization,
and quantified correctness results still remain open. The theorem is proved
for this explicit structural growth grammar, not automatically for all
presentations of stellar diagrams.
