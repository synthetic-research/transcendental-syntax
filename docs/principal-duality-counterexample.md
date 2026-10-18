# Principal fusion and residual duality: a fully checked counterexample

19 October 2026 · Draft PR #23 · **Lean source-only mathematical model**.

## Result

The file `TranscendentalSyntax/PrincipalDualityCounterexample.lean` establishes, *within the repository's explicit Eng–Seiller 2022-style source grammar and `Dual` relation*, a source diagram `δ` and selected edge `e₀` such that:

1. `δ` is a genuine `DiagramOver` with a connected finite multigraph, exactly two vertices, two **parallel** indexed dependency edges, and three ray occurrences on the left and two on the right.
2. Both original edges have **independently proved** source `Dual` witnesses (not assumptions).
3. `δ.diagram.rayLinksSimple` and `diagram_rayInjective` both hold. In particular, all four linked edge ends use distinct occurrence/position ports and no shared-ray fan is involved.
4. `diagram_correct2022` proves the **entire indexed** uncoloured underlying equation family is solvable by one substitution; `diagram_freePort` proves a third, unused left ray really is free; `diagram_correct2020` proves the additional **nonempty free-ray** conjunct.
5. `diagramSelectedPrincipal` is a mathematically **principal** unifier of the selected edge equation `δ.underlyingEquation 0` in the diagram's actual `Fin 2` vertex scopes. It proves the **universal factorisation condition**, not only that the selected equation is satisfiable.
6. The canonical source RawStar really produced by `δ.nonloopCanonicalRawStar 0 diagramMgu` retains the indexed positions of the second edge. `fusedLeftTerm_eq` and `fusedRightTerm_eq` identify those precise source terms with the corresponding scoped principal-substitution images. **`fusedCanonicalResidual_not_dual` proves the resulting pair is not source-dual.**

This rejects the proposed general implication **in our current model**:

> ray-injective + correct underlying equation family + selected principal equation unifier + originally dual links ⟹ every retained linked pair remains dual after canonical local fusion.

The failure occurs *even with* a genuine indexed correct diagram; the previous arbitrary-θ-only counterexample was weaker.

**Do not call this a proved refutation of Eng's §49.33/§49.37 or §49.38.** Those claims concern Eng's exact thesis calculus, not automatically our mixed 2022-syntax / occurrence-scoped / candidate reindexing formalization. The precise thesis colour/duality and diagram conventions, selected unifier's permitted renaming and further correctness assumptions must be checked before identifying theorem domains.

## Concrete mathematical mechanism

Take a nullary function symbol `g`, two unary coloured symbols `f` and `h`, and allow `g` itself to be coloured. Let `+f(t)` and `−f(t)` indicate opposite signed copies of `f`, likewise `h`, and let `−g` denote the coloured nullary term. The source diagram links are:

| Source occurrence | Selected edge `e₀` | Retained edge `e₁` | Additional free ray |
| --- | --- | --- | --- |
| Left vertex `v₀` | `+f(X)` | `+h(X)` | plain `g` |
| Right vertex `v₁` | `−f(g)` | `−h(−g)` | — |

Every row is an **indexed star**, and each column link uses different ray positions. Note that the two displayed `g`s are *plain* symbols, while the inner `−g` is a **coloured** term.

Original duality:
- `+f(X)` and `−f(g)` are dual (choose a separate source-duality unifier `X := g`).
- `+h(X)` and `−h(−g)` are dual (choose `X := +g` for this edge's **independent** duality test).

The underlying (uncoloured, diagram-occurrence-scoped) problem is just `f(X) = f(g)` and `h(X) = h(g)`. Its principal solution sets `X := g`, which satisfies **both** equations. All other variables are left unchanged, so every other solution factors through the selected MGU.

After canonical local fusion on the first edge, the surviving second edge has coloured source terms:

- `+h(g)` at the former left port;
- `−h(−g)` at the former right port.

The opposite of the second ray is `+h(+g)`, and the inner **plain** `g` and **coloured** `+g` cannot unify. Thus source `Dual` fails.

The previous graph-contraction theorem makes the second parallel graph edge a **graph self-loop** at the merged vertex. Its two indexed ray ports are still distinct, so the problem is *not* an incidence-injectivity or simple-ray-link failure. It is failure of source duality after the principal equation substitution.

## Why this matters

In this model `Dual A r s` is an **existential, per-edge** unification condition on **fully coloured** rays, after independent name refreshing and polarity reversal. The underlying equation family instead unifies **erased-colour** ray terms in shared **diagram-occurrence** scopes.

Existence of a separate coloured duality witness at each old edge plus a principal solution of the whole *uncoloured* family does **not** ensure the coloured witnesses agree with that family solution. Thus an unconditional post-fusion `DependencyEdge` cannot be built by simply reusing `oldEdge.dual`.

This is a semantically informative obstruction, not a failure of Lean proof tactics or graph indexing.

## Source-fidelity gates before interpreting the published theorem

1. **Duality of rays:** Verify whether the 2026 thesis §49.10–§49.16 defines the same independent per-edge `Dual` as the 2022 formulation and whether it permits colours nested at `g` in this way. Our current `Dual` follows the repository's explicit reading of 2022 Definition 2.11, with selected signed colours and opposite polarity flipped at all nested colours. The *original 2020 grammar* may be narrower than our 2022 nested-colour carrier; `correct2020` here refers to its **additional correctness predicate only**, not proved membership in the full 2020 syntax.
2. **Principal unifier:** Verify that §49.30/§49.33 genuinely uses an MGU of the **uncoloured** underlying problem as formalized, and not a stronger coherence or colour-compatible unifier.
3. **Correctness and diagram admissibility:** The model satisfies its explicit 2022 and 2020 correctness predicates and stronger incidence ray-injectivity, but does not prove equivalence to *all* thesis §49.16 constraints (especially the printed neighbour-edge versus loop-end mapping). The initial diagram has no loop; its residual graph does.
4. **Contraction support and quotient:** The current canonical fused source star is a candidate implementation of the local star part of the thesis. Template indexing, variables under α-quotient, and the §49.21 global-degree definition of free rays still need independent source verification. The added free ray is an uncoloured ground `g` with no selected colour, and appears globally non-dual in this simple source constellation, but no `§49.21` equivalence has been proved.

**Research consequence:** Stop treating the post-contraction duality condition as a routine missing proof. It may be genuinely *false* for the current 2022-style model under principality and ordinary correctness. Either a source-derived restriction must resolve it, or the target theorem must be weakened/refined. This is a **model adequacy / theorem-domain** question before a product architecture assumption.

See [thesis PDF audit](thesis-2023-fusion-audit.md), [previous residual edge ledger](residual-dependency-edge-gate.md), and [contraction proof status](contraction-proof-status.md).

**Status:** Research branch only; leave PR #23 draft/unmerged. Do not present this model result as an unconditional theorem about Girard/Eng or a ready-to-use Synthetic kernel rule.
