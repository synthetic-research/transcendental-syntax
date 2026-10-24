# Study — Plain principal unifiers and prefix-only residual source diagrams

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.

> **Retired (20 October 2026, #104).** `PrefixResidualRealisation`, `PrefixResidualCertificate`, `toResidualEdgeRealisation`, `PrincipalPrefixResidualCarrier` and `toCertificate`, named below, no longer exist. Since #104, `contractEdge` ([`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean)) builds the step directly over Φ+φ, without the occurrence-expanded residual diagram. See the [ownership blueprint](module-ownership-blueprint.md), §6.

19 October 2026. Scope: Eng–Seiller 2022 source definitions compared with an explicit, checked occurrence-scoped Lean reconstruction.

**Subsequent issue #30 study:** PR #37 strengthens the earlier nested-colour counterexample to a two-sided obstruction with a **common initial coloured unifier**. This does not weaken any theorem below: it lies outside the 2022 paper's explicitly prefix-only working fragment. See [counterexample audit](principal-duality-counterexample.md).

## Source statement and the exact question

Eng–Seiller, *Multiplicative Linear Logic from a Resolution-Based Tile System* (2022), [arXiv:2207.08465v1](https://arxiv.org/pdf/2207.08465):

- §2.2 (PDF p. 9) defines a general language allowing internal signed colours, **but explicitly states that the worked paper uses only rays with outer coloured prefixes and uncoloured arguments**.
- Definition 2.11 requires the FULL coloured ray to unify with the polarity reversal of the other ray, under independent variable refreshing. The dependency graph thereby carries coloured `Dual` proofs.
- Definition 2.21 (PDF p. 14) forms the selected diagram link's underlying equation after **erasing ALL colours** and independently scoping variables per graph vertex.
- Definition 2.22 (PDF pp. 14–15) selects a principal unifier of that *uncoloured* equation and applies it to surviving rays, and Theorem 2.25 asserts equivalence between fusion and global actualisation.

There are two logically separate questions:

1. Does the selected-edge principal unifier respect the **plain** target language, rather than injecting unexpected internal colours into a previously plain argument?
2. If it does, do the two surviving fully coloured prefix rays remain **source `Dual`** when their resulting erased equation is solved?

Previous `PrefixOnlyDuality.lean` (now `ObjectiveFragment.lean`) addressed (2) **conditional on** a plain-valued substitution. The present study settles that condition directly from principality, under the source's equation semantics, and gives a conditional source residual-graph reconstruction without a new coloured-unifier convention.

## 1. A plainness theorem for arbitrary principal solutions

New [`ObjectiveFragment.lean`](../TranscendentalSyntax/ObjectiveFragment.lean) (then `PlainPrincipalUnifiers.lean`) defines `PlainScopedTerm` for terms with only plain function heads (any occurrence-scoped variables allowed); colour erasure is `ScopedTerm.underlying` ([`ScopedReification.lean`](../TranscendentalSyntax/ScopedReification.lean)).

Lean checks:

- `underlying_plain`: erasing an arbitrary term produces a plain term;
- `PlainScopedTerm.of_subst`: if substituting into a term yields a plain result, **the original term must have been plain**; no variable substitution can remove an existing coloured function symbol;
- `underlying_subst`: erasure commutes with substitution when variable images are erased too;
- `ScopedEquation.erase_solution_plain`: **any** solution of an entirely plain indexed equation family can be converted to a plain solution by erasing its images.

The main theorem `ScopedEquation.PrincipalFamilySolution.plain_substitution` states for a plain equation family `P` and ANY principal family solution `u`:

```
forall scope variable, PlainScopedTerm (u.substitution scope variable)
```

**Reason:** erase the colours of `u` itself, producing a plain solution `eta`. Universality of `u` says `eta = mu ◦ u` for some substitution `mu`. Since `eta(x)` is plain and a substitution cannot remove fixed signed heads from `u(x)`, `u(x)` must be plain. This is an argument from the **universal factorization property**, with no executable unification algorithm and no assertion of existence.

Critically, this is **stronger than "some plain MGU can be chosen"**. Even if a particular MGU algorithm uses unusual variable names, its solution cannot introduce internal signed constructors.

## 2. Apply plainness to actual source diagram equations

`PlainTerm.underlying_is_plain` and `PlainScopedTerm.fromTerm` establish that the source equation
`ScopedTerm.fromTerm(source vertex, underlying(source ray)) = ScopedTerm.fromTerm(target vertex, underlying(target ray))`
has plain terms on BOTH sides, whether or not the original rays have internal colours.

The following source-specialized results are checked:

- `DiagramOver.underlyingEquation_is_plain`: **every** generated selected link equation is plain.
- `DiagramOver.selectedEdgePrincipal_plain`: **every** principal unifier of any selected edge equation is plain-valued.
- `DiagramOver.PrincipalProblemSolution.plain_substitution`: **every** principal solution of the entire diagram's equation family is plain-valued.

This settles the *principal unifier plainness* problem. It does **not** supply an algorithm to construct MGUs or prove they exist for every solvable finite equation family in the repository's `ScopedTerm` formalism. That is an independent completeness/existence obligation and the original paper refers to Martelli–Montanari.

**Lean CI:** [run 39168770538](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39168770538), **75 jobs**, all lint passed, axiom audit of **2,643 declarations** within `propext`, `Classical.choice`, `Quot.sound`.

## 3. Scope-preserving source reification and residual prefix `Dual`

New [`ScopedPrefixFusionDual.lean`](../TranscendentalSyntax/ObjectiveFragment.lean) bridges the occurrence-scoped calculus back into Nat-variable source rays using the existing injective `ScopeCode`, avoiding accidental identification of two distinct diagram occurrences.

- `PlainScopedTerm.toSource`: scope reification cannot introduce internal colours;
- `PlainScopedTerm.subst_closed`: plain-valued substitutions preserve plain arguments;
- `ScopedTerm.prefix_dual_after_plain_equation`: for any pair of **opposite selected prefixes of the same symbol**, both with plain arguments, and any plain scoped solution to their ERASED equation, the **reified fully coloured output rays** are `Dual` in the original source-inspired sense.

Thus `plain_substitution` from §2 supplies exactly the previously missing local assumption for §3, whenever the concrete edge's original prefix and current erased equation can be traced through the contraction map.

**Lean CI:** [run 39168896200](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39168896200), **76 jobs**, lint passed, **2,646 declarations** audited.

## 4. Actual residual source diagram under a weaker, prefix-only certificate

Previous `ColouredResidualCertificate` required a **single extra common coloured substitution** for ALL surviving edges, over and above ordinary source erased unification. That was useful as a sufficient condition but not part of the 2022 source's working description.

New `PrefixResidualRealisation.lean` instead asks for a proof-relevant `PrefixResidualCertificate` containing:

1. A genuine candidate raw residual constellation and vertex labels, with each occurrence actually present.
2. A concrete `IndexedRay` in that constellation at BOTH ends of every surviving link.
3. Proof that each pair has opposite selected coloured prefixes **and plain argument terms**.
4. **Unifiability of the already-substituted underlying terms**, witnessed by an ordinary source-term substitution for each residual edge. They need not yet be equal after the *first* contraction's principal substitution.
5. A map reflecting new edge-end port coincidences back to the old occurrence-indexed ports, so original ray-injectivity yields genuine new simple links.

The theorem `PrefixResidualCertificate.toResidualEdgeRealisation` **constructs** the source `Dual` witnesses by the checked prefix-erasure lemma. `toPresentedDiagram` constructs a connected source graph homomorphism with simple ray links; `toDiagramOver` registers it in the source alpha-quotient, subject to the original diagram being ray-injective.

**Lean CI:** [run 39169046422](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39169046422), **77 jobs**, lint passed, **2,671 declarations** audited.

**Updated after PR #38:** The older implementation used erased **equality** (and hence the identity as the residual unifier), which was an unnecessarily strong certificate for small-step fusion. The checked `prefix_joint_of_erased_unifier` proves the more faithful result: opposite prefix + plain arguments + **existence of an erased unifier** supplies a full coloured opposite unifier. `PrefixResidualCertificate` now requests that weaker unifiability condition, not equality. The original identity-unifier lemma remains useful as the special case.


## Next step after PR #38: distinguish two unification levels

The first edge's principal substitution `u` solves that selected edge, **but need not make all other erased equations literally equal**. The next substitution `μ` witnesses that the remaining system is solvable.

`DiagramOver.principalContraction_erasedRemainder_iff` is the source-graph indexed form of that fact: using the actual edge-index bijection of `ContractionFinIndex`, it proves that the whole diagram is 2022-correct if and only if the equations of the **contracted edge family** are jointly solvable after applying `u`. It handles repeated equations, graph self-loops and parallel edges without collapsing their identities.

**Further proved in PR #38:** `ScopedUnifierReification.lean` now constructs `ScopedTerm.sourceSubstitution`, an actual `Nat → Term` continuation substitution on the source variables, and proves `toSource_subst`. This does **not** presume the arbitrary injective `ScopeCode` is surjective: names outside its image are left unchanged. `DiagramOver.principalContraction_reifiedRemainder_solvable` applies that map to produce **one common source Nat substitution** unifying every reified residual erased equation.

`PrincipalPrefixResidualCarrier.lean` makes the remaining gap explicit: it assumes **actual source IndexedRay membership**, opposite prefix/plain syntax, **erased-value provenance relating every new source ray to its corresponding reified substituted old endpoint**, and reflection of new port coincidences to old occurrence ports. Its `toCertificate` derives residual `erasedSolvable` from source correctness; `toPresentedDiagram` and `toDiagramOver` then construct the genuine connected source diagram, conditional on old ray injectivity.

**Still open:** construct those concrete source-ray/value-provenance and port-reflection fields for the canonical fused constellation, uniformly for loops, nonloops, repeated templates and parallel surviving edges. The present theorem does not provide those data by itself, so it is not a full source contraction theorem.

## 5. What is not proved, and why

- **Existence/completeness of a finite first-order MGU:** the theorem is conditional on a principal solution supplied as mathematical data. The source cites Martelli–Montanari; no sound, terminating, complete executable solver has been installed or proved in this isolated scoped calculus.
- **Unconditional source-level graph fusion:** `PrefixResidualCertificate` contains the actual `IndexedRay` membership and port-reflection data. These have not been derived automatically for ALL canonical contractions and surviving edge endpoints, including repeated source templates and self-loops. The prior exact fused/free-position and value theorems are prerequisites, not a substitute for the remaining ALL-linked-port map.
- **Scope restriction:** the new `Dual` preservation theorem works for prefixes with plain arguments. The separately checked `PrincipalDualityCounterexample` contains an internal signed symbol, so despite its own **plain** selected principal unifier it is not ruled out by these new results.
- **Paper theorem quantifier:** while the text expressly uses a prefix-only worked fragment, Theorem 2.25 is worded about all diagrams over the general syntax. The literal universal scope remains a source-level adequacy question, NOT proved resolved here.
- **No output quotient/execution multiplicity theorem:** independence of output star class under arbitrary MGU choices, full multi-step fusion under repeated occurrence identities, thesis subjective polarity, and §49.52–§49.53 hyperexecution remain separately open.

## Research conclusion

Within the explicitly chosen **paper-used prefix-only fragment**, we now have a rigorous chain:

```
source underlying equation(s) are plain
  + principal solution exists
     => EVERY principal substitution is plain
  + surviving opposite-prefix rays with plain arguments
  + their substituted underlying equation is equal
     => reified FULL coloured rays are source Dual
  + actual residual IndexedRay witnesses and port-reflection map
     => genuine connected simple-link residual source diagram.
```

This is a stronger source-faithful explanation than assuming an additional common colour-sensitive unifier. The remaining bottleneck is the actual contracted **dependency-edge/port realisation** and an explicit MGU existence result, not the plainness of arbitrary principal substitutions.
