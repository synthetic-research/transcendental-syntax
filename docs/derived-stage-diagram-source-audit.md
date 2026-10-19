# Second-stage dependency diagram over the derived constellation

**19 October 2026 · source-native formal study, supplementary to PR #26**

## 1. The mathematically important change of base

Eng, *An exegesis of transcendental syntax* (2026 revised thesis), §49.50–49.53, reports that the original constellation

\[
\Phi=[-f(+g(X))]+[X,+f(X)]+[-g(X),+f(X),a]
\]

has a first-stage result

\[
\Psi_1=[+g(X)]+[-g(+g(X)),a].
\]

Eng §49.51 explicitly observes that the newly exposed positive g-ray **cannot** be linked in the *fixed original dependency diagram*: before the selected f-interaction it is a neutral variable ray X. The thesis's §49.52 then iterates **abstract execution on evolved constellations**, reinserting matchable source stars as stipulated. §51.18 identifies a different missing operation in the proposed *interactive* machine: two already-generated interaction-space stars cannot be fused by its §51.9 rule.

The previous [DynamicPortExposure.lean](../TranscendentalSyntax/DynamicPortExposure.lean) gives a **proposed coloured first f-stage** and proves the two displayed first-stage output terms, their stable source-template and ray-position labels, and the creation of a new alpha-matchability opportunity. However, its chosen equation is **not** Eng's recursively erased §49.27 equation, and source-canonical first-stage execution has not been established.

**New mathematical move:** Instead of adding an impossible edge to the original dependency graph \(D[\Phi]\), take the reported intermediate \(\Psi_1\) as a **new** constellation and construct a legal source-inspired diagram over \(D[\Psi_1]\).

## 2. Actual derived-diagram object, not just a free-standing unification pair

The new [DerivedStageDiagram.lean](../TranscendentalSyntax/DerivedStageDiagram.lean) constructs a *real* \`DiagramOver\` over a derived two-star raw constellation:

\[
\Psi_{\rm raw}(0)=[+g(X_0)],\qquad
\Psi_{\rm raw}(1)=[-g(+g(X_1)),a].
\]

The distinct diagram vertex scopes \(X_0,X_1\) are **freshly re-established** at this stage. This is not the same as identifying variables and source occurrences from the two preceding separate first-stage branches; a full history transport remains open.

The diagram has:
- two **different indexed vertices** for the derived star occurrences;
- exactly **one** selected edge, from the positive g-ray at vertex 0/position 0 to the negative g-ray at vertex 1/position 0;
- full selected-colour eligibility (both positive and negative internal colours are included);
- an actual source-inspired **existential duality witness** for its selected rays;
- a connected graph with **distinct full endpoint identities** \((0,0)\neq(1,0)\);
- simple links, **ray-injective** edge usage, and the stronger injectivity of the indexed endpoint-incidence map;
- exactly the unconsumed **right-hand constant a** at port \((1,1)\). The new theorems `onlyFreePort` and `uniqueFreePortIndex` prove *every* free port has this identity, not only that the exhibited free port exists.

The Lean proofs include \`gEndpointsDistinct\`, \`rayInjective\`, \`endpointIncidenceInjective\`, and \`aPortFree\`.

### Source-fidelity qualification about ray positions

The literal §49.16 wording concerning different numerical ray positions at the ends of a link is independently under audit. Here the selected endpoints have **equal local position numbers 0**, but belong to **different derived vertices**. They are distinct **full indexed port identities**, and the typed repository's incidence/diagram predicate admits this. We **do not claim** this resolves the thesis's unusual printed numerical-index restriction. Arbitrarily swapping the right star's two ray positions just to force \(0\ne1\) would silently alter its source-indexed presentation; no such swap is used here.

## 3. The genuine derived-stage principal actualisation

At this new graph stage, the thesis's printed §49.27 full colour erasure of the selected pair gives

\[
g(X_0)\stackrel?=g(g(X_1)).
\]

The ordinary principal solution is

\[
\mu_0(X_0)=g(X_1),\qquad \mu_0(X_1)=X_1.
\]

The new development constructs this substitution as \`principal : δ.PrincipalProblemSolution\`, proves it is a solution to the **entire indexed equation family** (one edge here), and proves every other solution factors through it.

It separately verifies **2022 diagram correctness**, **the earlier 2020 correctness with a free ray**, and the witnessed *source-style* actualisation

\[
\boxed{\Downarrow\delta=[a]}.
\]

This is stronger than the previous [SpaceToSpaceCandidate.lean](../TranscendentalSyntax/SpaceToSpaceCandidate.lean), which only gave a separate proposed local equation and residual term; the new object is an actual source-inspired connected diagram with formally checked free-ray incidence and principal actualisation.

**But note carefully:** The previous candidate *coloured argument equation* yielded \(X_0=+g(X_1)\). The 2022 opposite-normalised equation would yield \(X_0=-g(X_1)\), while the **actual source-derived diagram's underlying problem** yields \(X_0=g(X_1)\). The **local residual [a] is ground**, so it cannot distinguish any of these choices. Thus the source-level §49.27/§49.50 semantic inconsistency remains open, exactly as before.

## 4. What is not inferred from this new theorem

1. **No map from first-stage histories to the new diagram has been proved.** \(\Psi_1\) is taken as the reported output constellation; we have verified one downstream diagram *conditional on that input*. The earlier labelled-port theorem computes the displayed rays only using an explicitly proposed coloured equation.
2. **No proof of saturation or exhaustive derived diagrams.** The theorem gives **one correct connected diagram**, not the entire \(\operatorname{CSatDiags}(\Psi_1)\).
3. **No proof of quantitative [a]+[a].** The thesis §49.51 and §49.53 obtain two \([a]\) occurrences along distinct permitted interactions/diagrams, some using reinserted initial reference stars. Our derived-stage one-edge diagram witnesses **one** \([a]\) value, not both histories or their multiplicity. Set-based deduplication would be unjustified by §52.3.
4. **No general stage-indexed graph transition.** The new graph is instantiated at the second stage, not transported there by a proved graph rewrite from the original \(\Phi\). It does not establish preservation of incident-port injectivity **across** a history merge.
5. **No source-wide correction or new logical foundation is claimed.** This is a successful explicit instance of an evolved-diagram construction, not a generalized fusion–actualisation theorem for subjective syntax.

## 5. Sharpened next obligation

We now have both ends of a potential staged correspondence, but not the connecting theorem:

- **Stage 0:** verified source-inspired original dependency diagram(s), and an explicit *candidate* coloured first interaction that exposes g (with port labels).
- **Stage 1:** this new **correct source-inspired derived diagram over \(\Psi_1\)**, with incidence invariants and a principal actualisation \([a]\).

The missing mathematical object is a **provenance-aware history-transition relation** connecting a selected correct first-stage diagram's actualised output star to an indexed derived star occurrence, respecting its source-variable scope, original-ray origin and multiplicity. Only then would a staged theorem linking **iterated** abstract execution to a new dynamic interactive strategy make sense without relying circularly on the still-disputed §49.37/49.38 full correspondence.

**CI:** All diagram, principal-solution, actualisation, and unique-free-port theorems are Lean-checked on the latest source commit **after both build workflows pass**. The public [GitHub Actions branch runs](https://github.com/synthetic-research/transcendental-syntax/actions?query=branch%3Aresearch%2Fthesis-fusion-path-source-audit) record that status; no full hyperexecution claim is made.
