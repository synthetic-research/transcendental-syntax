# Documents

This index separates the documents that describe the repository as it is from dated research notes. Files keep their names, so links to them stay stable.

## Current references

| Document | Contents |
| --- | --- |
| [Index of findings](findings.md) | A dated research view, as of 2026-12-08 and main `30a17c6e`: what is established, obstructed and open, by #58's foundational questions. For each finding: its ownership, its scientific contribution, the kind of its evidence, and its significance; hypotheses are labelled as such. The entry point for results, updated at each landing or #58 record that changes a finding; the blueprint stays the declaration and provenance ledger. |
| [Module and API ownership blueprint](module-ownership-blueprint.md) | The theorem-to-source ledger. §2 maps each source result to its declarations, hypotheses and kind of evidence, and its "Not yet formalised" table lists what remains; §3 compares the readings of which ray links a diagram may have; §§4–6 record module ownership, the renames of each batch and the retirements. |
| [Module roles](module-roles.tsv) | Each module's role (public theory, supporting lemma, calibration or experiment), and whether the root `TranscendentalSyntax.lean` imports it. CI checks the libraries against it. |
| [Architecture](architecture.md) | The libraries by mathematical theory: the units, the dependency DAG that CI checks for the imports of the main library and `Calibration`, where calibrations go, the certified family, the models, and the migration's steps with the invariant each keeps. [`module-units.tsv`](module-units.tsv) gives each module its unit, and a moved module's row must agree with its path; [`layering-exceptions.tsv`](layering-exceptions.tsv) lists the imports that still break the DAG, a list that may only shrink; [`declaration-moves.tsv`](declaration-moves.tsv) lists every declaration moved between modules that stay in place, a list that may only grow, and CI checks each move (§8). |
| [Reconstruction](reconstruction.md) | A proposal for review, dated 9 December 2026: rebuild the library in plain mathematical language before the paper is rewritten. It covers the objects (terms, clauses, interactions, completion, execution), the vocabulary, what is rebuilt and how. Once approved, it replaces the architecture document's migration plan. |
| [Research workflow](research-workflow.md) | How targets are planned, reviewed and merged. |
| [The located linear semantics](located-linear-semantics.md) | #58's C3 reconstruction named as a semantics of its own: each choice, how it departs from ES2022, the result that motivated it and the kind of support it has, what is proved in it and what it lacks. Maintained as C3 proceeds. |
| [References](references.md) | The bibliography of *Transcendental Syntax Research*, Studies 1–57: a literature index, not a record of Lean results. |
| Certified unifier: [principal unification](study21-finite-principal-unification.md), [decisions](study21-certified-unification-decisions.md), [termination](study21-unification-termination.md) and [total solver](study21-total-executable-unification.md) | Notes on the `FiniteModel/` unification modules that the `BinaryUnifierCorrespondence` bridge uses. |

## Dated notes

Each note records what was found at its date. Declaration names, statuses and open questions in it may have changed since, and the blueprint has the current ones. The date is the one the note states, or, marked "added", the date of the commit that added a note that states none. The banner column names the kind of banner a note opens with: dated (it cites modules or declarations since renamed or removed, or is a snapshot), retired (it names constructions since retired) or corrected (a later note corrects or supersedes it).

Some notes have a companion Python script in [`scripts/`](../scripts): a bounded check, not a Lean proof, run by hand with `python3 scripts/<name>.py`. CI does not run them.

### Snapshots of the repository

Overviews of the development at their dates.

| Date | Note | Banner |
| --- | --- | --- |
| 18 October 2026 | [Source-first stellar formalisation — Eng–Seiller 2022](source-first-2022.md) | dated |
| 18 October 2026 | [Mathematical module ownership and dependency audit](module-architecture-audit.md) | dated |
| 19 October 2026 | [Transcendental syntax: primary-literature map and post-#23 proof gates](literature-first-post23-2026.md) | dated |
| 26 November 2026 | [The multiplicative phase: foundational report](phase-report-multiplicative.md) | corrected — see companion note |
| 26 November 2026 | [The multiplicative phase report: corrections and strengthenings](phase-report-multiplicative-corrections.md) |  |
| 27 November 2026 | [The foundational phase: interaction, observation and the selection of logical structure](phase-report-foundational.md) |  |

### Primary-source audits

Readings of the sources, and comparisons between their editions.

| Date | Note | Banner |
| --- | --- | --- |
| 20 October 2026 | [Eng–Seiller (2020): stellar resolution, proof-net correctness and execution semantics](eng-seiller-2020-primary-source-audit.md) |  |
| 20 October 2026 | [Eng–Seiller 2022: stellar execution, operational proof dependencies and MLL completeness](eng-seiller-2022-primary-source-audit.md) |  |
| 20 October 2026 | [Eng's thesis: a primary-source audit of the execution contracts and their logical limits](eng-thesis-hal-v2-primary-source-audit.md) |  |
| 18 October 2026 | [Eng thesis §49: direct audit of the 2026 HAL v2 PDF](thesis-2023-fusion-audit.md) | dated |
| 18 October 2026 | [Primary-paper audit: diagram formation, fusion, and actualisation (18 October 2026)](primary-fusion-source-audit.md) | dated, corrected |
| 18 October 2026 | [Diagram definitions: source-selection audit (2020 / 2022 / thesis)](diagram-source-comparison.md) | dated |
| 20 October 2026 | [Cross-source execution and observational separation](cross-source-execution-observation-separation.md) |  |
| 20 October 2026 | [Girard, *Transcendental Syntax I*: source-first mathematical audit](girard-i-2016-primary-source-audit.md) |  |
| 20 October 2026 | [Girard, *Transcendental Syntax II*: coherence, mosaics, and composition](girard-ii-2016-primary-source-audit.md) |  |
| 20 October 2026 | [Girard, *Transcendental Syntax III: Equality*: primary-source audit](girard-iii-2018-primary-source-audit.md) |  |
| 20 October 2026 | [Girard IV: behaviour, visibility and the limits of system-free logical adequation](girard-iv-2022-primary-source-audit.md) |  |
| 20 October 2026 | [2026 primary-source audit: linear realisability, implicative algebras and Isbell nuclei](2026-linear-realisability-isbell-nuclei-primary-audit.md) |  |
| 25 November 2026 | [Theorem Z for the RST model: a derived result](rst-theorem-z.md) |  |

### Fusion, contraction and free rays

Studies of fusion, of the contraction step over ES2022's Φ+φ and of free rays. They predate #104, which built the step directly over Φ+φ.

| Date | Note | Banner |
| --- | --- | --- |
| 18 October 2026 | [Shared-ray fusion: source-variant and ray-port identity audit](fusion-ray-link-identity.md) | dated |
| 19 October 2026 | [Canonical fused source stars: Lean-checked bridge, 19 October 2026](fused-raw-star-bridge.md) | dated |
| 19 October 2026 | [Residual stellar dependency edges: exact proof gate](residual-dependency-edge-gate.md) | dated |
| 19 October 2026 | [Principal fusion and residual duality: a fully checked counterexample](principal-duality-counterexample.md) |  |
| 19 October 2026 | [Source-fidelity comparison: 2022 `Φ + φ` and occurrence expansion](2022-fusion-source-inventory-embedding.md) | dated, retired |
| 19 October 2026 | [Descent from occurrence-expanded fusion to the literal 2022 source inventory](paper2022-strict-descent.md) | dated, retired |
| 19 October 2026 (added) | [PR #46 — Coherent alpha-descent into the 2022 nondeleting constellation](paper2022-coherent-alpha-descent.md) | retired |
| 19 October 2026 | [Source-fidelity #30: descent by instance reflection, not raw-star equality](paper2022-instance-duality-descent.md) | dated, retired |
| 19 October 2026 | [Study 50 — Objective/prefix-only preservation and iterability](paper2022-objective-iterability.md) | retired |
| 19 October 2026 | [Study 51 — Actual free rays of the 2022 fused source and the first actualisation square](paper2022-fused-free-actualisation.md) | dated |
| 19 October 2026 | [Study 52 — Actual free-occurrence equivalence after 2022 Φ+φ fusion](paper2022-real-free-port-equivalence.md) | dated |
| 19 October 2026 | [Study 53 — Principal residual solutions: isolating the first-order MGU obligation](paper2022-principal-residual-existence.md) | dated |
| 19 October 2026 | [Old/new occurrence scope in ES2022 Φ+φ actualisation](paper2022-rescoped-actualisation-values.md) |  |
| 19 October 2026 | [Study — Plain principal unifiers and prefix-only residual source diagrams](plain-principal-prefix-fusion.md) | dated, retired |
| 19 October 2026 | [Prefix-only stellar duality versus internally coloured fusion](prefix-only-duality-source-audit.md) | dated, retired |
| 19 October 2026 | [Study continuation — Fusion preserves occurrence-free rays and their actualised values](fusion-free-ray-compatibility.md) | dated |
| 19 October 2026 | [Study: globally isolated source rays versus diagram-local free occurrences](free-ray-global-local-source-audit.md) |  |
| 19 October 2026 | [Study continuation: repeated star occurrences and descent of free-ray identity](repeated-occurrence-free-ray-descent.md) | dated |
| 19 October 2026 | [Occurrence-indexed actualisation under source-diagram isomorphism](occurrence-actualisation-invariance.md) |  |

### Unification and the certified-unifier bridge

The route from the certified binary unifier to principal unifiers for source equations.

| Date | Note | Banner |
| --- | --- | --- |
| 19 October 2026 | [Study 54 — Scoped first-order unification: elementary MGUs and a complete nullary fragment](scoped-single-equation-unification.md) | dated |
| 19 October 2026 | [Study 55 — Certified binary-unifier bridge for source-scoped terms](scoped-binary-unifier-correspondence.md) |  |
| 19 October 2026 | [Study 56 — Faithful source-term decoding and the exact grammar gate](scoped-binary-source-decoding.md) |  |
| 19 October 2026 | [Study 57 — Universal principality reflection needs no well-formed factor substitutions](binary-principal-factorization-reflection.md) |  |
| 19 October 2026 | [Study 58 — Source-grammar stability inside binary unification](study58-binary-grammar-stability.md) |  |
| 19 October 2026 | [Certified binary unification preserves the source grammar](certified-binary-grammar-closure.md) |  |

### Contraction order and joint observations

Orders of contraction, and what an observer of the free rays can distinguish, mostly for #58's gate B0.

| Date | Note | Banner |
| --- | --- | --- |
| 19 October 2026 | [Equation-order coherence is not execution confluence](source-equation-order-confluence.md) | dated |
| 19 October 2026 | [Two real Φ+φ contractions: an occurrence-provenance diamond](two-step-source-order-provenance.md) | dated |
| 19 October 2026 | [A value-level two-step fusion diamond for ground free rays](ground-valued-two-step-confluence.md) | dated |
| 19 October 2026 | [B0: open-variable principal outputs and joint observational invariance](open-variable-principal-joint-behaviour.md) | dated |
| 20 October 2026 (added) | [Open-variable external contextual test: distinct output support versus shared variables](open-variable-external-support-test.md) |  |
| 20 October 2026 (added) | [Heterogeneous joint observations across real source fusion paths](external-ground-joint-observation.md) |  |
| 19 October 2026 | [Contextual adequacy requires joint sharing constraints](contextual-sharing-counterexample.md) |  |

### Coloured rays, staged colours and hyperexecution

Rays with internal colours, colour erasure, and the thesis's iterated execution.

| Date | Note | Banner |
| --- | --- | --- |
| 19 October 2026 | [Subjective stellar execution: a polarity-erasure separation and a source-defined alternative](subjective-interaction-erasure-gate.md) | corrected |
| 19 October 2026 | [Subjective fusion: polarity reversal, substitution and operational unification](subjective-fusion-rule-disambiguation.md) | dated, corrected |
| 19 October 2026 | [A four-rule semantic audit of polarised unification](polarised-unification-four-rule-audit.md) |  |
| 19 October 2026 | [Source-fidelity test: a three-vertex path obstructs coloured residual links](thesis-fusion-three-vertex-path.md) | corrected |
| 19 October 2026 | [Girard's staged colours versus Eng's recursive underlying erasure](girard-staged-colour-erasure-source-trace.md) |  |
| 19 October 2026 | [Stage-selected unification: a positive principal-solution fragment and an admissibility obstruction](stage-selected-unification-semantics.md) |  |
| 19 October 2026 | [Two intermediate stars: a candidate interaction and the missing diagram invariant](psi-to-psi-fusion-source-audit.md) |  |
| 19 October 2026 | [Matchability versus contextual fusion versus interaction topology](source-matchability-vs-execution.md) |  |
| 19 October 2026 | [Second-stage dependency diagram over the derived constellation](derived-stage-diagram-source-audit.md) |  |
| 19 October 2026 | [A stage transition that creates a new polarised dependency at an existing port](dynamic-port-exposure-stage-identity.md) |  |
| 19 October 2026 | [Eng §49.51's two \[a\] routes: two correct diagrams, one unresolved counting theorem](hyperexecution-two-a-routes-source-audit.md) |  |
| 19 October 2026 | [Hyperexecution §49.52: missing second-iteration clause and delayed negative-f reinsertion](hyperexecution-iteration-selection-index-gate.md) |  |
| 19 October 2026 | [Hyperexecution stage two: structural saturation from a sealed frontier](stage-two-structural-saturation-proof.md) |  |

### Composition interfaces in ES2020's setting

Candidate interfaces on which composing constellations by execution is associative, and counterexamples.

| Date | Note | Banner |
| --- | --- | --- |
| 20 October 2026 | [A total, finite, ray-linear stellar fragment whose execution is still nonassociative](ground-one-port-stellar-contextual-no-go.md) |  |
| 20 October 2026 | [A boundary-indexed associative interface for ground one-port stellar execution](typed-ground-one-port-associative-interface.md) |  |
| 20 October 2026 | [Study 13: two-port stellar execution, unbounded cycles, and a forest-guarded associative interface](two-port-forest-stellar-interface.md) |  |
| 20 October 2026 | [Study 14 — Variable-bearing forests: ray competition, joint unification, and a source-faithful compositional gate](variable-bearing-forest-unification-gates.md) |  |
| 20 October 2026 | [Study 14 — A unification obstruction to the forest-guarded stellar interface](variable-forest-unification-counterexample.md) |  |
| 20 October 2026 | [Study 15 — Associative symbolic composition with deferred unification on source-qualified stellar forests](symbolic-forest-constraint-interface.md) |  |
| 20 October 2026 | [Study 16 — Alternative saturated diagrams, producing-witness multiplicity, and an exact one-port interface](competing-partner-witness-kernel.md) |  |
| 20 October 2026 | [Study 17 — Alternative multi-edge diagrams, joint unifiers, and a factored witness kernel](two-port-fork-witness-semantics.md) |  |
| 20 October 2026 | [Study 18 — Two interacting hubs, competing ports, and a forest witness factorization](two-hub-forest-alternative-witnesses.md) |  |
