# Principal fusion and residual duality: a fully checked counterexample

19 October 2026 · PR #23, strengthened in draft PR #37 · **Lean source-only mathematical model**. The strengthened §49.10 all-colours and §49.16 numeric endpoint-distinctness witnesses were rechecked with both push and PR Lean CI at code commit `c50237a5`.

## Result

The file `Calibration/PrincipalDualityCounterexample.lean` establishes, *within the repository's explicit Eng–Seiller 2022-style source grammar and `Dual` relation*, a source diagram `δ` with two interchangeable choices of first edge `e₀`, `e₁` such that:

1. `δ` is a genuine `DiagramOver` with a connected finite multigraph, exactly two vertices, two **parallel** indexed dependency edges, and three ray occurrences on the left and two on the right.
2. Both original edges have **independently proved** source `Dual` witnesses (not assumptions).
3. `δ.diagram.rayLinksSimple` and `diagram_rayInjective` both hold. All four linked edge ends use distinct occurrence/position ports; the right ray indices are permuted, so e₀ links numeric positions **0–1** and e₁ links **1–0**. `endpoint_positions_distinct` proves even the literal numeric-endpoint distinctness condition of thesis §49.16; no shared-ray fan is involved.
4. `diagram_correct2022` proves the **entire indexed** uncoloured underlying equation family is solvable by one substitution; `diagram_freePort` proves a third, unused left ray really is free; `diagram_correct2020` proves the additional **nonempty free-ray** conjunct.
5. `diagramSelectedPrincipal` **and `diagramRetainedPrincipal`** are mathematically **principal** unifiers of both edge equations (`δ.underlyingEquation 0` and `1`) in the diagram's actual `Fin 2` vertex scopes. It proves the **universal factorisation condition**, not only that the selected equation is satisfiable.
6. Both canonical source fused RawStars are built: `δ.nonloopCanonicalRawStar 0 diagramMgu` and `δ.nonloopCanonicalRawStar 1 diagramMgu`. The forward and reverse survivor lemmas identify their actual retained rays. **`bothCanonicalFirstFusions_break_residual_dual` proves neither choice yields a Dual surviving link.**
7. `common_coloured_link_solution` proves the old two edges additionally possess **one shared fully coloured unifier**, although the plain principal solutions of the underlying problem lose the internal colour.

This rejects the proposed general implication **in our current model**:

> ray-injective + correct underlying equation family + selected principal equation unifier + originally dual links ⟹ every retained linked pair remains dual after canonical local fusion.

The failure occurs *even with* a genuine indexed correct diagram; the previous arbitrary-θ-only counterexample was weaker.

**Do not call this a proved refutation of Eng's §49.33/§49.37 or §49.38.** Those claims concern Eng's exact thesis calculus, not automatically our mixed 2022-syntax / occurrence-scoped / candidate reindexing formalization. The precise thesis colour/duality and diagram conventions, selected unifier's permitted renaming and further correctness assumptions must be checked before identifying theorem domains.

## Concrete mathematical mechanism

Take a nullary function symbol `g`, two unary coloured symbols `f` and `h`, and allow `g` itself to be coloured. Let `+f(t)` and `−f(t)` indicate opposite signed copies of `f`, likewise `h`, and let `−g` denote the coloured nullary term. The source diagram links are:

| Source occurrence | Selected edge `e₀` | Retained edge `e₁` | Additional free ray |
| --- | --- | --- | --- |
| Left vertex `v₀` | `+f(X)` | `+h(X)` | plain `g` |
| Right vertex `v₁` | `−f(−g)` | `−h(−g)` | — |

Every row is an **indexed star**, and each column link uses different ray positions. The left star's indices are `[0:+f(X), 1:+h(X), 2:g]`; the right star's are `[0:−h(−g), 1:−f(−g)]`, hence e₀ uses (left 0, right 1) and e₁ uses (left 1, right 0). Note that the two displayed `g`s are *plain* symbols, while the inner `−g` is a **coloured** term.

Original duality:
- `+f(X)` and `−f(−g)` are dual with `X := +g`.
- `+h(X)` and `−h(−g)` are dual with the **same** `X := +g`.

Thus the new obstruction is **not** caused by incompatible per-edge coloured witnesses. A common coloured solution exists; ordinary full erasure still selects the plain unifier `X := g`.

The underlying (uncoloured, diagram-occurrence-scoped) problem is just `f(X) = f(g)` and `h(X) = h(g)`. Its principal solution sets `X := g`, which satisfies **both** equations. All other variables are left unchanged, so every other solution factors through the selected MGU.

After canonical local fusion on the `f` edge, the surviving `h` edge has coloured source terms:

- `+h(g)` at the former left port;
- `−h(−g)` at the former right port.

The opposite of the second ray is `+h(+g)`, and the inner **plain** `g` and **coloured** `+g` cannot unify. Thus source `Dual` fails. Conversely, if the `h` edge contracts first, the retained `f` pair becomes `+f(g)` and `−f(−g)`, which fails by precisely the same argument.

The previous graph-contraction theorem makes the second parallel graph edge a **graph self-loop** at the merged vertex. Its two indexed ray ports are still distinct, so the problem is *not* an incidence-injectivity or simple-ray-link failure. It is failure of source duality after the principal equation substitution.

## Why this matters

In this model `Dual A r s` is an **existential, per-edge** unification condition on **fully coloured** rays, after independent name refreshing and polarity reversal. The underlying equation family instead unifies **erased-colour** ray terms in shared **diagram-occurrence** scopes.

**Even existence of one common coloured unifier for all old edges** plus a principal solution of the whole *uncoloured* family does **not** ensure coloured duality survives the latter's substitution. Thus an unconditional post-fusion `DependencyEdge` cannot be built by simply reusing `oldEdge.dual`.

This is a semantically informative obstruction, not a failure of Lean proof tactics or graph indexing.

## Direct comparison with the actual 2026 thesis (primary PDF, §§48–49)

These checks were made against the uploaded typeset **HAL tel-04179276v2** thesis, not inferred from our 2022 definitions. Some remove previous source-admissibility concerns; they do **not** establish a total correspondence between the Lean model and the published reduction relation.

| Thesis statement | Direct primary-source finding | Consequence for the candidate |
| --- | --- | --- |
| §48.2, polarised signature | Two symbols are compatible only if they have one underlying symbol and **opposite signed polarities** or are **both neutral**. In particular neutral `g` is *not* compatible with coloured `+g`. | The nondual residual `+h(g)` / `−h(−g)` is not an artefact of the Lean encoding: its internal neutral/coloured head mismatch survives the published compatibility relation |
| §48.3 and §48.6–48.8 | Opposite flips colours recursively, and rays with **internal colours** are expressly permitted; `colours(r)` includes nested coloured occurrences | The inner `−g` is admissible in the thesis's general ray grammar (as opposed to the narrower historical 2020 fragment) |
| §49.7 | Source duality is **α-unifiability under the compatibility relation**, rather than the arbitrary `HasSelectedColour` test alone | Our `Dual A` is still a *model-specific* implementation of that intended relation; its equivalence for the complete source signature is not proved. On these fixed terms, the ground-symbol incompatibility is explicit |
| §49.10 | The dependency graph additionally demands **every** colour in both linked rays belongs to chosen C | The fixture now chooses C to contain **all three signed symbol pairs** `f,g,h`. The strengthened Lean witness `all_link_colours_selected` checks the full recursive side condition, not just existence of one selected colour |
| §49.16 | Each incident edge uses its own ray position at a diagram occurrence, and opposite-end selections must be distinct | The original two-edge graph has no self-loop, locally injective edge/position assignment and positions **0–1** and **1–0**; theorem `endpoint_positions_distinct` addresses even literal numeric inequality. The *new* loop after contraction remains sensitive to the printed edge-vs-endpoint incidence ambiguity |
| §49.27 | Underlying edge equations first give each **diagram vertex** its own variables and then **erase polarities** | Exactly the distinction causing the problem: independent coloured duality witnesses do not constrain the global colour-erased equation unifier |
| §49.30 and §49.33 | Fusion of selected rays uses a principal solution of the selected equation, deletes the rays, and reconnects the residual graph | Our certified canonical local fused star and selected principal unifier reflect this local mechanism, but the *whole constellation/homomorphism update* is still a candidate construction |
| §49.34–49.37 | A diagram is correct when the uncoloured problem is solvable; the subsequent lemmas assert termination and one-step actualisation invariance | The formal fixture meets this source-style correctness test; proving that the thesis's precise reduction exists for it remains the unresolved theorem-domain step |

**New interpretation:** the primary thesis explicitly permits the nested-colour construction and its neutral-vs-coloured incompatibility, and its uncoloured-equation correctness condition does not obviously preclude the fixture. Thus the counterexample is a **serious potential source-level obstruction**, not merely the earlier arbitrary-substitution issue. But it is still not a formal refutation of the full thesis theorem until we reconcile every source-level diagram/admissibility convention, the updated constellation support, and the definition of a successful contraction. In particular, do not silently identify our `Dual` implementation with the thesis's full α-unification relation without an adequacy proof.

## Strengthened diagnostic: joint coloured witnesses versus plain principal unifiers (19 October)

The **current** fixture upgrades the initial PR #23 one-sided example: both right endpoints now have nested negative g, so the initial two links have **a single shared coloured solution** \(X := +g\). Yet each source-colour-erased edge equation forces \(X := g\), and that plain solution is principal for **both** edge equations. Both possible first contraction orders leave a non-dual ray pair in the actual canonical fused source RawStar.

Lean declarations: `common_coloured_link_solution`, `diagramRetainedPrincipal`, `neither_first_edge_preserves_dual`, `reverseFusedCanonicalResidual_not_dual`, and `bothCanonicalFirstFusions_break_residual_dual`.

This rules out a tempting but inadequate repair: requiring **the existence of a common coloured witness at the original diagram** does not force a subsequently selected **plain source principal unifier** to preserve that witness. A stronger simulation condition between coloured and erased unification, or the working **prefix-only fragment**, is required. This is a model result, not yet an adequacy/refutation theorem for Eng's exact thesis calculus.

## Source-fidelity gates before interpreting the published theorem

1. **Duality of rays:** **Primary PDF now confirms that nested colours are permitted (§48.6) and §49.7 duality uses α-unification with a neutral/signed compatibility relation (§48.2).** Formally prove that the repository's independent per-edge `Dual` matches the thesis relation on the intended model domain; it is currently only a candidate interpretation. Our current `Dual` follows the repository's explicit reading of 2022 Definition 2.11, with selected signed colours and opposite polarity flipped at all nested colours. The *original 2020 grammar* may be narrower than our 2022 nested-colour carrier; `correct2020` here refers to its **additional correctness predicate only**, not proved membership in the full 2020 syntax.
2. **Principal unifier:** **§§49.27 and 49.30 directly confirm the uncoloured underlying equation / selected fusion solution distinction.** Check whether any *other* stated source premises supply the missing global colour coherence. Do not invent such a restriction.
3. **Correctness and diagram admissibility:** The model satisfies its explicit 2022 and 2020 correctness predicates and stronger incidence ray-injectivity; the example also meets the thesis's literal source-colour subset and endpoint-index distinctness tests. Full equivalence to *all* §49.16 constraints (especially the printed neighbour-edge versus loop-end mapping) is still not proved. The initial diagram has no loop; its residual graph does.
4. **Contraction support and quotient:** The current canonical fused source star is a candidate implementation of the local star part of the thesis. Template indexing, variables under α-quotient, and the §49.21 global-degree definition of free rays still need independent source verification. The added free ray is an uncoloured ground `g` with no selected colour, and appears globally non-dual in this simple source constellation, but no `§49.21` equivalence has been proved.

**Research consequence:** Stop treating the post-contraction duality condition as a routine missing proof. It may be genuinely *false* for the current 2022-style model under principality and ordinary correctness. Either a source-derived restriction must resolve it, or the target theorem must be weakened/refined. This is a **model adequacy / theorem-domain** question before a product architecture assumption.

See [thesis PDF audit](thesis-2023-fusion-audit.md), [previous residual edge ledger](residual-dependency-edge-gate.md), and the [ownership blueprint](module-ownership-blueprint.md), §2, for the current status of contraction.

**Status:** Original one-sided result merged into `main` with PR #23; strengthened two-sided example is proposed in PR #37 (verify its Lean CI before calling the strengthening established). Do not present this model result as an unconditional theorem about Girard/Eng or a ready-to-use Synthetic kernel rule.
