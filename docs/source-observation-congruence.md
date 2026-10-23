# Source observation congruence — a checked acceptance test

**Research question:** Which observable claims are well-defined on the
source quotient of presentations, and which remain compatible with
embedding into an arbitrary additional test constellation?

**Scope:** ES2022 Definition 2.27 and thesis section 49.42, on the
ray-injective correct saturated execution domain. The result
preserves the distinction between sets of entries and the
multiplicity of source diagram classes. See the original
Orthogonality and PresentationExecution modules for source versions.

## Positive — contextual source presentation transport

Calibration/SourceObservationCongruence.lean uses the original
RawConstellation.PresentationEquiv.disjointUnion and the original
rayInjectiveExecutionEntries_presentationEquiv.

Given e : Φ.PresentationEquiv Φ' and ANY context Ψ, the sets of
execution entries of Φ disjointUnion Ψ and Φ' disjointUnion Ψ
are equal. A symmetric result holds with the context on the left.

Consequently, both set-based orthogonality observations
(OrthogonalOne, OrthogonalFin) and class-based observations
(OrthogonalOneClasses, OrthogonalFinClasses) are preserved under
a presentation change in arbitrary union contexts. The latter
use the actual bijections on correct saturated source diagrams
and do NOT identify different classes with the same output.

There is no assumption that Φ and Ψ have no links across the
union. This is **presentation congruence**, NOT a claim that
execution itself respects every alleged composition identity.

## Negative — no quotient-level Roots observer as printed

The source example Φsame = [f(X)] + [f(X)] and
Φapart = [f(X)] + [f(Y)] presents the same constellation,
but RawConstellation.roots 2 produces two inequivalent root stars.
The module proves that NO function from the quotient type
Constellation rootsσ to UnorderedAlphaStar rootsσ can agree with
RawConstellation.roots 2 on *all* raw representatives.

This is an actual source-specific non-descent theorem, relying on
the existing proof OrthogonalityExamples.roots_depends_on_presentation.
It does not assert that a repaired Roots with additional sharing
information or restricted admissible presentations is impossible.

## Implication for the quantum research programme

An admissible source observation must at minimum pass the positive
congruence test for its proposed contexts. A candidate complex
amplitude functor, Born-rule assignment or interference measurement
requires stronger compositional, tensor, discarding and observational
claims than those proved here. In particular:

- The existing execution ENTRY SET is a viable presentation-invariant
  observation under raw disjoint-union contexts.
- Source ROOTS as printed is not a function of the general quotient.
- The class multiplicity and the output-entry set are different
  observables even when each is independently presentation-invariant.
- None of these results determines a complex coefficient system or
  supplies a physical interpretation.

Upstream source tracker: #58. Downstream quantum programme:
synthetic-research/quantum-computation#7. The source formalisation
remains independent of the downstream quantum repository.

All declarations in this study are calibrations (C), not new
unreviewed source primitives.
