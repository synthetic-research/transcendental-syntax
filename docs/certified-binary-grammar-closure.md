# Certified binary unification preserves the source grammar

19 October 2026 · continuation after merged PR #59 · tracked in Issue #30.

## Question

The genuine Eng–Seiller source syntax contains first-order terms with ranked function symbols, optional nested polarities, and occurrences carrying independently scoped variables. The certified executable unifier in this repository instead handles the more permissive binary algebra with constructors `var`, `atom`, and `pair`.

Its binary input encoding represents a source application as

```text
pair(atom (some head), arguments)
arguments ::= atom none | pair(encoded_source_term, arguments)
```

A naked `atom none`, a bare head tag, and an argument spine are not independently representable source terms. Arbitrary binary unifiers can therefore select malformed values, as proved by the earlier counterexample in `BinaryUnifierCorrespondence.lean`. This is not an objection to standard first-order unification: it is a proof obligation introduced by our chosen compiler.

## The actual theorem

The key new theorem `ScopedTerm.alignedDerivation_preserves_source` states:

> If every initial equation compares binary terms of the same structural sort, then every successful certified `FiniteUnification.Derivation` returns a substitution that maps *every encoded source variable* to a valid encoding of a source term.

The structural sorts are:

- **source** — a complete `ScopedTerm σ V` encoding;
- **arguments** — a complete right-associated list of source-term encodings, possibly empty;
- **tag** — a tagged constructor head `atom (some head)`.

The proof is by induction on the *actual proof-carrying derivation*, not an unverified external simulation of its recursive algorithm.

### Rule preservation

- **Identity deletion:** preserves the typed tail.
- **Orientation:** exchanges the two sides of an aligned equation.
- **Pair decomposition:** the key `aligned_pair_decomposition` theorem shows that decomposing two source applications yields two tag equations and two argument spines; decomposing two nonempty argument spines yields two source-term equations and two shorter argument-spine equations. No new variable-at-spine position is introduced.
- **Occurs-checked elimination:** `aligned_var_has_source_rhs` shows that any variable at the left of an aligned equation *must* be an encoded source variable, and the right side *must* be a complete encoded source term. The previously merged `binaryRepresentable_single` proves the elementary substitution preserves the source grammar; the new `atBinaryPosition_subst` and `alignedSystem_transform` transfer alignment to all remaining equations.
- **Substitution composition:** `binaryRepresentable_compose` from PR #59 transfers preservation from the recursive remainder and the current pivot to the composed answer.

This proof works for arbitrary finite source constructor arities and nested signed symbols; neither arity nor polarity is erased by the encoding.

## Consequences

1. **`ScopedEquation.certifiedBinaryMGU_grammar`** proves the formerly conditional `CertifiedBinaryMGURespectsSourceGrammar` for the **actual** `TotalExecutableUnifier.solve`, for every source-solvable equation. If the solver reports impossibility, source solvability contradicts the certified refutation. If it returns a derivation, the typed-derivation theorem applies.
2. **`ScopedEquation.singleMGUExists_fromCertifiedBinary`** invokes the fully checked universal principality reflection of merged PR #57; there are no remaining solver grammar or factorization hypotheses.
3. **`ScopedEquation.principalFamily_exists_certified`** invokes the finite-family induction already proved in `FinitePrincipalMGUExistence.lean`, retaining indexed equations even when their text is identical.
4. **`DiagramOver.principalProblemSolution_exists_certified`** concludes that every correct 2022-style source diagram has a principal solution for its full scoped edge equation family, without an external MGU assumption.

The theorem makes no claim that a 2022 diagram with shared ray endpoints admits a well-defined graph-level contraction, or that general subjective coloured fusion agrees with colour-erased actualisation. Those concerns are separate items in Issue #30.

## Proof and architecture boundaries

This development lives only in the bridge, now in `TranscendentalSyntax/BinaryUnifierGrammar.lean`. The independent source theory and root library continue not to import the legacy `FiniteModel`. The certified binary algorithm itself is unchanged. No `sorry`, `admit`, or additional axioms are required.

The proof uses the established *ordinary equality-based first-order unification* of fully coloured source constructors. It does **not** reinterpret Eng's more general compatibility or execution judgments. Source-level diagram correctness (`correct2022`) is a premise in the final diagram corollary, not a theorem that every diagram is correct.

## Primary reference points

- Eng & Seiller, *Stellar Resolution: Multiplicatives* (2020), particularly the first-order unification and diagram clauses, https://arxiv.org/abs/2007.16077
- Eng & Seiller, *Multiplicative Linear Logic from a Resolution-Based Tile System* (2022), §2, https://arxiv.org/abs/2207.08465
- Eng, *An Exegesis of Transcendental Syntax*, revised edition (2026), §§48–49, https://hal.science/tel-04179276v2
- The repository's independently audited primary-source caveats: https://github.com/synthetic-research/transcendental-syntax/issues/30

The next separate research problem is the **actualisation correspondence across old diagram variable scopes and the new nondeleting Φ+φ residual**. The present unification result removes the principal-solution-existence blocker, but it does not by itself prove that the free-ray values agree across the contraction.
