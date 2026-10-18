# Study 20 — Certified remaining chords

**Later verified result (2026-10-18):** The equivalence and
semantic transport gaps described toward the end of this document
have since been closed for the precise finite distinct-occurrence
fragment. `Study20Completeness.finite_connected_diagram_generates`
proves equivalence with the **fully reindexed original diagram**;
`CorrectnessReindexing.finite_source_generated_correct_iff`
establishes joint correctness equivalence all the way back to the
original occurrence indices. See
[correspondence-certified completeness](study20-correspondence-completeness.md).
The sections below preserve the historical intermediate proof record.

## Scope and source

This milestone continues the tree-extraction argument from the original
*Transcendental Syntax Research*, Study 20. The preceding proof constructed
a complete spanning tree from an independently supplied connected finite
`OccurrenceDiagram`. The present work certifies the **non-tree source
links** as a finite sequence of valid operational internal extensions.

The formal statement is about this repository's occurrence grammar. It
does not by itself formalise unrestricted Eng–Seiller execution,
actualization, or all same-occurrence linking conventions.

## Main theorem and assumptions

`Study20Converse.connected_source_has_spanning_certificate` proves that
given a finite source diagram `D`, catalogue `Φ`, and the hypotheses:

- `OccurrenceGraph.Connected D`;
- `OccurrenceBounds.ValidIndices D`;
- `SpanningExtraction.LocallyCompatible Φ D`;
- `OccurrenceLinearity.RayInjective D`; and
- for every original source link `e`,
  `e.left.occurrence ≠ e.right.occurrence`,

there exist an actual `TreeGeneration.SpanningCertificate`, an
occurrence discovery order, and a selected original-ray tree trace.

The resulting certificate's chord list is precisely
`ChordSequence.candidates order chosen D.wiring`, i.e. the
orientation-insensitive *unselected* source links translated to
discovery indices and taken in reverse source-list order. Its diagram
equals installation of these translated chords onto the independently
reindexed selected tree.

`Study20Converse.connected_source_operationally_generated` also
derives a `TreeGeneration.Reachable` proof from the one-star seed
to this tree-and-chord diagram.

**Joint unification correctness is not a hypothesis.** Each link
may independently match its source-template partner even when the
total system of link equations is inconsistent.

## Supporting results

- `ChordSelection.remaining_mem_iff`: exact split of source
  links into selected tree links versus remaining candidate chords,
  with tree matching insensitive to edge orientation.
- `ChordSelection.remaining_separated_from_tree`: by the
  original diagram's ray-injectivity, every omitted source chord
  is port-disjoint from every selected tree pair.
- `ChordStart.remaining_endpoints_free`: both translated endpoints
  of each unselected original link are free after generating the
  reindexed spanning tree.
- `ChordCertification.certify_single`: any such edge connecting
  distinct occurrences can be installed as a one-link
  `TreeGeneration.CertifiedChords`.
- `ChordPersistence.free_after_chords`: a ray initially unused
  remains unused after a finite chord sequence not touching it.
  `instances_after_chords` shows chords never change the
  occurrence/template inventory.
- `ChordSequence.translated_avoids`: each source-level
  disjointness inequality survives finite occurrence reindexing.
- `ChordSequenceCertification.certify_all_remaining`: induction
  on the finite source link list constructs a valid
  `TreeGeneration.CertifiedChords` containing **all** remaining
  source links, processed in reverse source order.
- `ChordCoverage.every_source_link_accounted_for`: each
  original source link is either selected (up to orientation)
  or translated into the chord list.
  `candidate_is_unselected` proves no chord in the list is
  fabricated or already selected.

Every theorem above is checked by the pinned Lean 4.24.0
toolchain through the repository's `lake build` CI.

## Exact remaining proof obligation

We have a complete **operational certificate** and exhaustive link
coverage, but have **not** formally proved the extensional
equivalence of the fully generated diagram and the fully reindexed
source graph under unoriented, unordered ray-pair incidence.

To close that gap, define the whole-source reindexing, including
template inventory and every original link. Prove an incidence
equivalence between it and the generated certificate diagram.
Then transport the joint first-order correctness judgment along
this occurrence permutation; no correctness hypothesis is needed
to obtain the structural generation certificate itself.

The hypotheses must not be weakened silently:
`RayInjective` forbids reused ray *positions*, but still permits
a link between two different rays of the same occurrence.
The existing `StructuralStep.internal` grammar forbids such
links. The theorem therefore explicitly requires distinct
source occurrence endpoints.

This is a significant advance over certificate-relative
generative soundness, but it is **not yet** the final
fully isomorphism-certified generative-completeness converse.
