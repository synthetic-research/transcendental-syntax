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

## Source-diagram lift — second formal result

[`ContextualDiagramTest.lean`](../TranscendentalSyntax/ContextualDiagramTest.lean) now constructs **the actual three-occurrence source diagrams**, not merely their equation families. The same Boolean-parametrized ambient signature contains the central star and the two ground test stars; there are exactly two selected edges. The source calculus is unmodified.

The proofs establish:

| Claim | Lean declaration |
|---|---|
| Connected presented diagrams, with genuine dependency duality and simple ray links | `diagram` construction and `graphConnected` / `simple` |
| Every selected ray port is used at most once | `rayInjective` |
| Central neutral `c` is an unused **occurrence-local** port in both diagrams | `freeC`, `hasFreeC` |
| The actual source equation on each selected edge matches the displayed `p`/`q` equation | `sourceEquationP`, `sourceEquationQ` |
| Independent variables permit joint equations | `independentCorrect2022`, `independentCorrect2020` |
| Shared variable makes joint equations inconsistent | `sharedNotCorrect2022`, `sharedNotCorrect2020` |
| One explicit contrast in the same selected calculus | `fixedDiagramCorrectnessSeparation` |

The source qualification matters: each diagram satisfies the literal ES2022 **simple ray-link** condition, plus the separately imposed **ray-injective** restriction of ES2020/thesis, using a nonempty local free-ray condition. The result is **still a fixed-diagram correctness difference**, not a full `Ex(Φ+T)` comparison.

### Candidate exhaustion and saturation argument (not yet Lean verified)

In the chosen ray-injective objective fragment, every test-star occurrence has **one ray**. Therefore it cannot connect two central-star occurrences. Central occurrences expose only positive `p` and `q` interaction rays, which have no direct dual to another central occurrence. It follows by connectivity that **each connected diagram contains at most one central occurrence**. A connected diagram containing no central occurrence is a singleton test star, and can be extended by adding a fresh central occurrence. In a connected diagram containing one central occurrence, saturation requires both its `p` and `q` rays to be linked to the two corresponding ground test-star occurrences. All remaining rays are ground neutral `c` and cannot support an extension.

If this exhaustion argument is formalised for the repository's unrestricted finite extension relation, it would establish **one saturated diagram-isomorphism class** for either ambient constellation. That class would be correct for the independent-variable source and incorrect for the shared-variable source. Under an execution semantics that counts correct saturated diagram classes, the resulting output difference would be **one occurrence of `[c]` versus none**. Consequently `⊥₁` and a suitable root-star test could distinguish them, whereas finiteness of outputs alone would not.

**This is presently a proposed theorem and mathematical argument, not a Lean-checked exhaustive enumeration or statement that ES2022's exact execution quotient has been recovered.** The remaining conditions are global saturation/exhaustion, canonical principal actualisation of `[c]`, and source-calibrated execution-witness identity under Track B (#62).

## Required stronger next theorem (not claimed)

To meet the literal **#64 exit** for source-calibrated stellar orthogonality, extend the already constructed source-level `DiagramOver` witnesses and prove:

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
