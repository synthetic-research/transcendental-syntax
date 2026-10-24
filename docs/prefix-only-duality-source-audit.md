# Prefix-only stellar duality versus internally coloured fusion

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.

> **Retired (20 October 2026, #104).** `toCertificate` and `PrefixResidualCertificate`, named below, no longer exist. Since #104, `contractEdge` ([`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean)) builds the step directly over Φ+φ, without the occurrence-expanded residual diagram. See the [ownership blueprint](module-ownership-blueprint.md), §6.

19 October 2026 — source-critical follow-up to the source-Dual preservation obstruction in `PrincipalDualityCounterexample.lean`.

## Primary-source findings

Eng and Seiller, *Multiplicative Linear Logic from a Resolution-Based Tile System* (2022), [arXiv:2207.08465v1](https://arxiv.org/pdf/2207.08465):

1. **§2.2, Definition 2.2 (PDF pp. 8–9)** admits arbitrarily nested coloured symbols. The authors then explicitly say on PDF p. 9 that **only rays with colours as a prefix are used in this paper**, with their arguments uncoloured; internal colours are included in the general signature in anticipation of subsequent extensions. This is a modelling *scope restriction*, not an alteration of the definition of a ray.
2. **§2.3, Definition 2.11 (PDF p. 11)** defines `r ⋈_A s` by requiring both rays to contain a selected colour and the **fully coloured opposite-polarity** unification problem `{r ?= op(s)}` to have a solution. Its `op` flips *all* internal colours, not just the outermost prefix.
3. **Definition 2.21 (PDF p. 14)** associates each selected edge with an equation of the **underlying colour-erased terms**, using diagram-vertex-scoped variables.
4. **Definition 2.22 (PDF pp. 14–15)** solves one such underlying edge equation by a principal substitution, deletes the linked rays, and applies that substitution to surviving rays when constructing the fused star. **Definition 2.23 (PDF p. 15)** evaluates a correct diagram from the complete underlying equation family. **Lemma 2.24 and Theorem 2.25 (PDF pp. 15–16)** claim equivalence between this global actualisation and step-by-step fusion.

These are distinct uses of polarity: a *pre-execution* dependency edge is admitted by coloured opposite-unifiability, but the selected fusion substitution solves the **erased** equation. Conflating these two tests is unsound in the unrestricted internally coloured syntax.

## What the earlier counterexample actually proves

**Chronology:** The one-sided terms below describe the original PR #23 example. PR #37 replaces its right selected ray with `-c(-g)`, adds a reverse-order principal proof and a *shared* coloured unifier; see [the current two-sided audit](principal-duality-counterexample.md). Both examples violate the 2022 paper's prefix-only working restriction.

`PrincipalDualityCounterexample.lean` uses a selected link `+c(X) / -c(g)` and a retained link with terms of the form `+d(X) / -d(-g)`. The selected equation's principal erased unifier binds `X := g` (plain), while the retained link was independently dual by the **coloured** instantiation `X := +g`. After the principal substitution, the retained `+d(g)` is not dual to `-d(-g)`: an inner plain `g` cannot unify with a coloured `+g`.

This is a genuine Lean-verified counterexample **in our declared general source-inspired interpretation**, with connected graph and ray injectivity. But the retained `-d(-g)` has an INTERNAL colour, which violates the specific *prefix-only working fragment* explicitly used for the 2022 paper's worked model.

**Therefore do not cite that counterexample as a refutation of Theorem 2.25 in the 2022 paper's restricted working fragment.** **Quantifier caveat:** Theorem 2.25 itself is phrased as a statement about *all diagrams*, while the earlier syntax admits internal colours. If that universal quantifier is read literally over the unrestricted syntactic universe rather than the paper's declared working fragment, our counterexample poses a potential source-level proof-adequacy problem. We have not verified a complete source-faithful contraction of that exact example, so this is a flagged ambiguity rather than a proved refutation of the published theorem. Conversely, the source's general definition of rays really does permit nested colours, so the unrestricted question remains mathematically relevant to the larger Girard/Eng programme and the thesis. Nothing below settles the later subjective-colour fusion rules.

## New checked theorem: prefix-only stability

New module [`TranscendentalSyntax/ObjectiveFragment.lean`](../TranscendentalSyntax/ObjectiveFragment.lean) (then named `PrefixOnlyDuality.lean`) defines `PlainTerm t` inductively: variables and plain function applications whose arguments are all plain; no signed colour occurs anywhere.

It proves:
- `PlainTerm.underlying_eq`: erasure fixes plain terms;
- `PlainTerm.opposite_eq`: polarity reversal fixes plain terms;
- `PlainTerm.subst_closed`: if `PlainTerm t` and `PlainTerm (theta x)` for every `x`, then `PlainTerm (subst theta t)`.

For any `pol : Bool`, selectable head symbol `f`, and fully plain argument families `u,v`, the theorem `prefix_joint_of_erased_equality` proves:

```
underlying(+/-f(u)) = underlying(-/+f(v))
  =>
JointColouredInstance A (+/-f(u)) (-/+f(v)).
```

Since the argument terms are plain, erased equality implies **literal equality of full opposite-coloured rays**. Therefore even the SAME identity substitution witnesses the stronger joint coloured instance, and the source `Dual` follows without any special matching machinery.

Crucially, the theorem `dual_after_plain_subst_prefix` also covers the **actual substituted result**: if `theta` maps all variables to plain terms, and the **underlying substituted** prefix-opposite rays are equal, then the two **FULLY COLOURED** substituted rays are source `Dual`. This is exactly the logical *local edge preservation* obligation whose failure was found for the internal-colour example.

**Lean verification:** [GitHub Actions run 39168201066](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39168201066), source code commit [`1ef14d43`](https://github.com/synthetic-research/transcendental-syntax/commit/1ef14d4376ebdd6b70bc1883149a09250d277a06), **74 build jobs passed, lint passed, axiom audit passed for 2,615 declarations using only `propext`, `Classical.choice`, `Quot.sound`**.

## New small-step result (PR #38)

The previous residual construction assumed **equality** of the erased rays immediately after the first selected equation's MGU. That property does not follow from correct 2022 fusion: the remaining equations only have to remain **jointly unifiable**, and are generally solved in later steps.

`prefix_joint_of_erased_unifier` now proves directly that two opposite-prefix, plain-argument source rays are jointly colour-unifiable whenever their **erased** source rays have a unifier. This works without requiring the continuation unifier to be plain, since the source `opposite` is applied to the original plain arguments **before** substitution. `dual_prefix_of_erased_unifiable` turns this into actual source `Dual`.

Accordingly, `PrefixResidualCertificate.erasedSolvable` replaces the previously over-strong `erasedEqual`. The source-graph bridge `DiagramOver.principalContraction_erasedRemainder_iff` proves the existence of a **common scoped continuation solution** for the entire finite residual edge family after selected principality, equivalently to 2022 correctness.

**Updated after the source-reification bridge:** `ScopedUnifierReification.lean` constructs a collision-free source `Nat → Term` continuation from the scoped one; `DiagramOver.principalContraction_reifiedRemainder_solvable` proves that *one common reified substitution* solves all reified residual erased equations. `PrincipalPrefixResidualCarrier.toCertificate` then obtains `erasedSolvable` from original correctness and selected principality, **conditional on** actual source `IndexedRay` membership, correct erased-value provenance, prefix syntax and old-port reflection. These structural/source-level certificates are still missing as a uniform construction for canonical fusion, so the checked results are **not** the full source Theorem 2.25.

## How this changes the residual-source-graph research

The previous `ColouredResidualCertificate` assumes one joint coloured substitution for all surviving edges. In the *prefix-only* fragment the new theorem suggests a less artificial route:

1. Show that the initial diagram's selected linked ray arguments are plain and their prefixes have opposite polarity.
2. **Now proved in** `PlainPrincipalUnifiers.lean` (PR #34): every mathematically principal solution of the plain scoped source equation family is necessarily **plain-valued**, by its universal factorisation property. This does not yet construct a principal unifier from every solvable equation family.
3. Then each surviving linked pair's **actual substituted** erased equation is still solved by the same composed substitution (the repository's equation-fusion algebra already handles this at the equation level).
4. Apply `dual_after_plain_subst_prefix` to recover the full source `Dual` witness from the *erased* equation; the ambient residual graph still needs concrete source-index, edge-port and ray-incidence maps (existing conditional `ResidualEdgeRealisation`).
5. Iterate the argument only while the construction remains in this prefix-only/plain-substitution fragment.

This would justify the local admissibility of surviving links *without inventing a separate all-colours unification rule*. It explains why the original 2022 approach can work for standard first-order resolution despite the general syntax's stronger expressivity.

## Exact limits

- The checked prefix-only preservation theorem assumes `theta` is **plain-valued**. The subsequent [plain-principal study](plain-principal-prefix-fusion.md) proves that **every mathematically principal solution** of the source's erased equations has this property. Existence and completeness of an executable MGU solver, plus the full residual graph construction, remain open.
- It presupposes two surviving endpoints with **opposite outer prefixes** of the same selected symbol. This property should be transported through the contraction maps in a source-level fusion theorem.
- It does **not** establish an unrestricted fusion theorem for nested internal colours, which the paper includes in its *syntax* but explicitly defers as a worked semantic feature.
- It does **not** resolve Eng's thesis §49.27/§49.50 internal-colour/substitution divergence, §49.21 free-ray indexing, §49.52 recursion, arbitrary principal-output-star quotient independence, or exact `AEx²` multiplicities. Those need separate source-specific verification.

**Next proof obligation (updated after PR #34):** prove existence/completeness of MGUs for arbitrary solvable finite erased equation families and derive each actual residual link relabelling and membership after contraction. Principality already forces their plainness; `PrefixResidualCertificate` remains conditional on correct source-port, provenance and equality certificates. Do not extend the conclusion to internally coloured rays without changing or strengthening the source calculus.
