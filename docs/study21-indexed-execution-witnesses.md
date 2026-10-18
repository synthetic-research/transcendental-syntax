# Study 21 — Indexed multiplicity of certified structural candidates

## The distinction

The previous Study 21 result computes a unique **alpha-equivalence class**
of ordered indexed residual rays for each well-formed finite stellar
diagram. That theorem does not tell us how many *structurally distinct
interactions* can give that same output.

Counting surviving rays in one diagram is therefore not counting
execution witnesses. Quotienting residuals by alpha-renaming can also
collapse results of different structural candidates; it must not erase
the provenance of the executions that produced them.

## A first verified finite witness census

`TranscendentalSyntax/FiniteModel/IndexedExecutionWitnesses.lean` introduces
`IndexedExecutionWitnesses.Candidate`. It contains a
`TreeGeneration.SpanningCertificate` (an independently certified
spanning-tree construction followed by certified internal chords),
an equality connecting the certificate's templates to the supplied
catalogue, and a proof that its links satisfy
`ScopedUnification.WellFormedLinks`.

`candidate_generated` proves each candidate is reachable from its
own seed by the operational structural grammar; reachability is not
merely assumed by the consumer.

The function `output` uses the already verified, fuel-free
`AlphaClass.actualiseAlpha`. The theorem `output_some_iff_correct`
proves for each candidate that an alpha-result is returned exactly
when its diagram is jointly correct.

Given a **finite supplied list** of candidates, `censusFrom`
produces entries `(originalIndex, residualAlphaClass)` for successful
candidates. It increments the source index even when a candidate
fails, so subsequent successes are not renumbered.

`multiplicity` is the number of successful entries in that census.
`censusFrom_length` and `multiplicity_eq_successful_count`
prove that this is exactly the number of successful input positions.
`census_indices_nodup` establishes that each input index contributes
at most once; alpha-class equality is not used to deduplicate outputs.

The soundness and completeness lemmas
`successful_candidate_correct` and `correct_candidate_counted`
prove that selection corresponds to jointly correct candidates
*inside the supplied finite list*.

## An explicit multiplicity regression

`IndexedWitnessExamples.lean` supplies two different certified
source roots from a catalogue containing two identical one-ray star
templates. Both zero-step certificates are structurally valid.
Their diagrams are different (they select different source template
indices), but their indexed residuals instantiate to the **same**
alpha-class.

The Lean example proves both candidates jointly correct, the two
alpha-outputs equal, and the census multiplicity is two. It also
exhibits an alpha-class `α` for which the census is exactly
`[(0, α), (1, α)]`.

This is the minimal regression demonstrating that alpha-quotienting
the *output* must not quotient the independent *witness positions*.

## What is not established

These theorems apply to a **user-supplied finite collection** of
structurally certified candidates. They do not enumerate all
possible generated diagrams, prove saturation terminates, give
a finite bound on the number of possible structural histories, or
claim this list exhausts unrestricted Eng–Seiller execution witnesses.

The identity is currently *candidate-list position*, not a semantic
isomorphism class of histories. Two certificates can describe
equivalent generated diagrams; deciding when their histories should
be counted separately remains an independent specification choice.

Class-specific fibre counting over arbitrary alpha-quotients is
not yet an executable operation: the current quotient equality is
not implemented as a decidable canonical normal form.

**Next:** specify equality of execution histories (including
occurrence renaming and ordering of independent steps), then prove
completeness of a finite or appropriately indexed generator before
interpreting these candidate counts as full stellar execution
multiplicities.
