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

## Stronger contextual failure: the actual third orthogonality relation

The earlier negative result concerns `RawConstellation.roots 2` as an
isolated value. This has now been strengthened to the **actual
execution-based test** from ES2022 Definition 5.1:

- `roots_orthogonality_no_quotient_test` proves that no predicate
  `Constellation σ → Prop` can reproduce the printed `OrthogonalRoots`
  judgment against the same fixed test `T` on **every** raw presentation.
  The source's `Ψa_Ψb_quotient` equates the presentations;
  `Ψa_orthogonalRoots` and `Ψb_not_orthogonalRoots` distinguish them.
- `roots_classes_no_quotient_test` establishes exactly the same
  impossibility for `OrthogonalRootsClasses`, which counts actual
  correct saturated diagram classes rather than distinct outputs.

These results instantiate and consolidate existing verified source
counterexamples. Their logical consequence is stronger than merely
having two possible root stars: the entire as-printed `⊥^R` test
cannot be made a scalar truth value on the general constellation
quotient while preserving every representative's result.

## Two quotient-level diagnostic policies, neither canonically selected

The calibration compares two mathematically valid **candidate
completions** of the printed Roots test, defined by quantifying over
raw presentations of one `Constellation σ`:

- `MayOrthogonalRoots` holds if **some** representative passes the
  specified Roots test against the chosen raw test constellation.
- `MustOrthogonalRoots` holds if **every** representative passes.

`may_but_not_must_roots` proves the policies disagree for the SAME
source constellation and the SAME test `T`. Thus merely demanding
a quotient-level Boolean observation does not determine whether
existential or universal quantification is appropriate.

`RootSpectrum` instead records the **set of possible Roots stars**
at a fixed bound; `roots_spectrum_nonunique` proves that this
presentation-invariant set has at least two elements for the original
`[f(X)]+[f(X)]` versus `[f(X)]+[f(Y)]` fixture.

These are **diagnostics, not proposed source repairs**. In particular,
May/Must quantify over presentations but do not transport a jointly
chosen variable-sharing policy through arbitrary test contexts.
The spectrum preserves alternatives rather than their cross-context
correlations. None reconstructs the source's specific printed
`Roots` value on every representative, which the no-go rules out.

## What a genuine restricted or enriched repair must specify

A research-quality repair must first fix the carrier and the intended
equivalences. Possible gates to **investigate**, not assert:

1. A restricted family of presentations with a consistent,
   source-justified cross-star variable-sharing policy; prove
   closure under the intended contextual union and tests.
2. An enriched quotient that retains the necessary sharing
   correlations or a labelled scope, together with transport
   coherence and equivalence-invariant test outcomes.
3. A context-indexed observation (joint source equations) that
   preserves the original execution behavior but does not identify
   independent substitution choices as if they were one joint
   substitution.

All must be tested against the existing `Ψa/Ψb` roots counterexample,
the `ContextualSharingCensus` actual execution fixture, and the
`ContextualSharingCounterexample` joint-observation experiment.
A proof of **presentation invariance** is a necessary condition for
quotient descent, not proof of *full abstraction*, adequacy, or quantum
reconstruction.
