# Track D — Portwise alpha summaries and distinguishing contexts (Issue #64)

**Research gate:** #58 B1.2/D. **Evidence classification:** candidate interface falsification by source-level equation reasoning, with the accompanying Lean theorem; **not** yet a stellar-execution/orthogonality counterexample.

## Specific falsifiable claim

Let an interface `I` record each source ray shape up to its *own* alpha-renaming, without recording cross-ray variable equality. Is `I` sufficient to predict whether a context's simultaneously selected interaction equations have a joint solution?

**Answer:** No, already in a prefix-coloured, first-order, two-link fragment.

Take a source signature with selected unary colour names `p,q` and distinct neutral nullary constants `a,b,c`. Compare

```
Φ = [ +p(X), +q(X), c ]
Ψ = [ +p(X), +q(Y), c ]
T = [ -p(a) ] + [ -q(b) ],   a ≠ b
```

Every corresponding individual port is alpha-equivalent. In particular, `+q(X)` and `+q(Y)` are alpha-equivalent **separately**, but no *single* variable permutation of the complete star turns `Φ` into `Ψ`: `Φ` identifies the two variables, while `Ψ` does not. The candidate interface forgets this equality constraint.

Choose the connected three-occurrence graph with the central star linked to the two ground test stars by its `p` and `q` rays. Both links are individually of opposite selected colour, and no port is reused. The remaining neutral `c` ray is the single local free ray. The underlying equations are:

| Source | First link | Second link | Joint solution |
|---|---|---|---|
| `Φ` | `p(X)=p(a)` | `q(X)=q(b)` | impossible: `a≠b` |
| `Ψ` | `p(X)=p(a)` | `q(Y)=q(b)` | `X↦a, Y↦b` |

The formal source-equation theorem is in [`ContextualPortSharing.lean`](../TranscendentalSyntax/ContextualPortSharing.lean), using the existing `SourceStellar.Term` and `ScopedEquation.Satisfied`, not the legacy `FiniteModel` unifier.

## Exact theorem scope

The Lean file checks:
1. Equality of the specific stars under a per-port lossy ray normalization (on each ray in this fixture there is at most one variable, hence it agrees with the intended per-ray alpha-pattern).
2. Impossibility of a *single* scoped substitution satisfying both of the shared-variable equations.
3. Existence of one joint substitution in the independent-variable case.

This **refutes a candidate contextual interface for the observation of joint equation satisfiability**. The context is not being *defined from the interface*; it is fixed independently, by two ground opposite rays. The result does not depend on any unproved MGU algorithm or source-grammar reflection hypothesis.

## Required stronger next theorem (not claimed)

To meet the literal **#64 exit** for source-calibrated stellar orthogonality, construct the actual `DiagramOver` witnesses on both ambient constellations and prove:

- dependency-link witnesses, connectivity, ray injectivity, and source-appropriate free-ray definition;
- saturation with respect to **all connected extensions**, not merely this pictured graph;
- whether the correctly saturated diagram is selected by the source's execution semantics for `Φ+T` and `Ψ+T`, with explicit witness quotient/multiplicity;
- a distinguishing observation `⊥fin`, `⊥1`, or `⊥R`, parametrically if Track B (#62) has not yet selected a carrier.

The expected candidate is the **root-star observation `[c]`**: under the source-inspired occurrence-local interpretation, the independent-variable path has a correct actualisation `[c]`; the shared-variable path cannot be correct. This is a conjectural execution distinction, not yet a theorem. The stronger 2020 correctness criterion's nonempty-free-ray requirement is intentionally met by including `c`.

## Source and noninterference contract

- Eng–Seiller 2022, §§2.2, 2.11, 2.16, 2.21–2.23: raw finite stars, dual rays, diagrams and edge equations.
- Eng–Seiller 2020, Definition 18 and Notation 19: ray-injective occurrence incidence and occurrence-local free rays.
- #58 canonical contract; #30 source-version discrepancies; #17 theorem provenance.
- Source expressions are **objective-prefix**. No nested colours or thesis §49.50 colour-exposure semantics are needed.
- Not modifying SourceStellar core, Track A fusion, Track B output identity or Track C MLL.

## Falsification lesson

The first lower bound on a compositional mathematical interface is **cross-port variable-sharing information**, in addition to individually visible rays. This supports retaining scoped constraints/provenance during interaction; it does not establish an optimal interface, dependent judgments, or the mathematical foundations of Synthetic.
