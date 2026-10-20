# Study 58 — Source-grammar stability inside binary unification

19 October 2026 · follows merged PR #57 · Issue #30 · scope: **algorithmic source-grammar closure**, not subjective stellar semantics.

## Source and implementation basis

- Eng–Seiller, *Stellar Resolution: Multiplicatives* (2020), §§2.1–2.4, especially Definition 2 (ranked first-order terms), Theorem 6 (MGU), Definitions 18–25 (diagram, ray injectivity, occurrence-local free rays and actualisation): https://arxiv.org/abs/2007.16077
- Eng–Seiller, *Multiplicative Linear Logic from a Resolution-Based Tile System* (2022), §§2.1–2.3, especially Definitions 2.21–2.23 and Lemma 2.24 / Theorem 2.25: https://arxiv.org/pdf/2207.08465.pdf
- Eng, *An Exegesis of Transcendental Syntax*, revised HAL v2 (2026), Chapter 7 §§48–49, as audited in Issue #30. The direct HAL download may be blocked; no claim about its uninspected pages is needed here: https://hal.science/tel-04179276v2
- Martelli–Montanari, *An Efficient Unification Algorithm* (1982), §§2–3 for decomposition and variable elimination: https://doi.org/10.1145/357162.357169
- Merged Study 57: https://github.com/synthetic-research/transcendental-syntax/pull/57
- Research/source-fidelity issue: https://github.com/synthetic-research/transcendental-syntax/issues/30

The *2022* proof of Theorem 2.25 reasons about a genuine ranked source term algebra, not a binary implementation algebra with arbitrary pair spines or naked terminator atoms. In our repository this distinction is represented by `ScopedTerm.BinaryRepresentable` in the intentionally isolated `BinaryUnifierCorrespondence.lean`.

## Exact open gate from Study 57

Let `E` be `ScopedTerm.encodeBinary code`, and let `S` be the actual `TotalExecutableUnifier.solve`.

Study 57 establishes:

```text
(binary principal μ of E(s) = E(t))
+ (∀ source variable x, μ(code x) = E(source term))
   => genuine source PrincipalUnifier of s = t
```

The missing theorem `ScopedEquation.CertifiedBinaryMGURespectsSourceGrammar code` says, for every source-solvable equation, that `S` returns a successful substitution `μ` whose values at all source-coded variables belong to the image of `E`. It does **not** quantify over arbitrary binary solutions. Study 56 supplied a counterexample to that stronger and false statement.

Here, one must not confuse three different assertions:

1. **Input is source-encoded**: true by construction.
2. **Some source-representable solution exists**: follows from source solvability.
3. **The solver's chosen principal output is source-representable**: still requires a separate algorithm invariant.

Neither (1) nor (2), nor abstract binary principality on its own, proves (3).

## Three Lean-verified candidate building blocks

All three new lemmas live in the bridge, now in `TranscendentalSyntax/BinaryUnifierGrammar.lean`, because that is the only permitted direct dependency bridge from source syntax to `FiniteModel`.

### A. Preservation under substitution

`ScopedTerm.binaryRepresentable_subst` proves:

```text
(∀ x source-coded, ν(code x) is an encoding)
=> Term.subst ν (E(t)) is an encoding
```

for **every actual source term** `t`, with arbitrary source signature arities and nested polarities. The proof decodes only the images at coded source variables and uses Study 56's exact substitution/encoding correspondence. No global condition on unrelated binary variables is needed.

### B. Preservation under composition

`ScopedTerm.binaryRepresentable_compose` proves:

```text
source-preserving(μ) ∧ source-preserving(ν)
=> source-preserving(FiniteUnification.compose μ ν)
```

This matches the composition order used by `RecursiveUnification.decideBounded`: a successful recursive substitution is composed *after* the current elimination pivot. The property is not merely closure under one substitution: it applies to the output assembled from multiple eliminations.

### C. Preservation under one well-sorted pivot

`ScopedTerm.binaryRepresentable_single` proves:

```text
single(code(v₀,x₀), E(t))
```

is source-preserving at **all** coded variables for every source term `t`. The proof separates the selected variable from all untouched variables. An occurs check is not required for *grammar-preservation*, although it is required for correctness of the associated elimination step.

These lemmas do not constitute the missing global solver-output theorem. In particular, to use C in an arbitrary recursive call, we must first show that the right-hand side selected by that call is a valid **source-term-position** encoding.

## The exact recursive invariant still needed

Study 58 has inspected the actual `RecursiveUnification.decideBounded` implementation. Its successful branches comprise:

| Rule | Solver implementation | Grammar obligation |
|---|---|---|
| Delete reflexive equation | Recurse on the tail with same result | Invariant on tail |
| Orient a variable equation | Swap sides | Preserve the position sort |
| Decompose binary pair | Replace `pair(a,b)=pair(c,d)` with `a=c`, `b=d` | Track that `a,c` and `b,d` have corresponding *subexpression sorts* |
| Eliminate `var x = rhs` | `Term.single` + `transform` + composition | Prove `x` occurs at a **source-term position**, hence `rhs` is an encoding, and all transformed equations retain position-sort alignment |
| Clash or occurs-check failure | Return impossible | Already refuted for a source-solvable input by Study 55 |

The **crucial missing fact** is not general stability under substitution (now proved): it is that the algorithm never *binds a source variable* to a binary auxiliary shape (the naked argument-list terminator, partial list spine, or a bare head-tag atom).

The encoder's grammar is best analyzed as a *many-sorted binary context*: complete source terms are one sort; argument spines of each length are another; and the head-tag/sentinel constructors are structural separators, never legitimate source-term images. A decomposition step may create equations between list spines, which is correct **only** because their sort is tracked; pretending every intermediate binary equation is a pair of complete source terms would be false.

Suggested next formalization:

1. Define an indexed relation of **aligned binary subpositions** induced by two complete source encodings, including their recursively expanded argument-list spines. Make the position sort explicit; keep the head tag and list terminator disjoint.
2. Prove that each algorithm rule preserves alignment on the transformed equation list. In a solvable variable-pivot branch, show the right-hand side has the *source-term* sort, rather than a list-spine sort.
3. Use `binaryRepresentable_single` at the pivot and `binaryRepresentable_compose` on the recursive result. Conclude `CertifiedBinaryMGURespectsSourceGrammar` for the actual `decideBounded`, then obtain `SingleEquationMGUExists` from Study 57.
4. Only then use Study 53's family MGU theorem. The separate **OLD-scope remainder vs NEW residual actualisation value square**, repeated-template output identity, and the conditional objective fragment of 2022 Lemma 2.24 remain independent.

## Why the distinction matters for the research programme

These are elementary algebraic lemmas, not yet an advance toward constructing logic from interaction. They are worth proving because they mark a small, auditable line between an executable certified kernel and the source mathematical calculus, and because the reduction's sortedness gate is falsifiable by a counterexample in the actual solver (unlike vague appeals to ordinary unification folklore).

Do not extrapolate from their success to the 2022 paper's unrestricted fusion/actualisation theorem, Eng's subjective colour operations, stellar hyperexecution, or a mathematical foundation for Synthetic. Those remain different questions and can be researched in parallel.

## Proof status

- **Lean-verified on commit `480c1b69f7882ce825069e12e6d00fcfa040244d`**: grammar stability under source-representable substitution, under composition, and at an explicitly well-sorted elementary pivot. Both full CI workflows passed: [push](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39260436087) and [PR](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39260467237).
- **Not proved**: intermediate-equation sort alignment; full solver-output grammar; unconditional source MGU theorem; full fusion/actualisation equivalence.
