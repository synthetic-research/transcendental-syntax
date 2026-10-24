# Study continuation: repeated star occurrences and descent of free-ray identity

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.

19 October 2026 — source-first research for PR #26.

## 1. Exact source anchors and what they do **not** determine

In Eng–Seiller (2022), *Multiplicative Linear Logic from a Resolution-Based Tile System*, [arXiv:2207.08465v1](https://arxiv.org/pdf/2207.08465):

- **Definition 2.16 (PDF pp. 12–13)** makes a diagram a graph homomorphism `delta : G_delta -> D[Phi;A]` from a finite nonempty connected multigraph. The examples immediately before it deliberately use repeated copies of a source template for recursive calls.
- **The displayed `IdRays(delta)` immediately after Definition 2.16 (PDF p. 13)** is `{ (delta(x), j) | x in V_Gdelta, j in I_delta(x) }`. The displayed first coordinate is **the image/source-star label**, not the graph-vertex occurrence `x`.
- **The ray-linking graph and Notation 2.18 (PDF p. 13)** define `free(delta)` by isolation in a graph whose vertices are these indexed rays.
- **Definition 2.21 (PDF p. 14)** introduces per-**diagram-vertex** variable renamings `alpha_v`. Thus `X` in two distinct occurrences of the same source star is scoped independently in the underlying equation problem.
- **Definition 2.23 (PDF p. 15)** indexes actualisation by `free(delta)` and evaluates source ray `Phi[i][j]` under a solution of the vertex-scoped unification problem.

There is a potential **information-loss tension** between source-labelled ray indexing and vertex-labelled variable scoping. These displayed clauses do **not** alone specify how to recover which graph occurrence is meant by a free ray index `(source-template,position)` when that source template is repeated.

The earlier chapter 7 thesis §49.21 **ambient dependency degree** question remains **separate**. This study is instead internal to the 2022 paper's diagram-relative free-ray notation.

## 2. New real connected fixture

Lean file: [`RepeatedOccurrenceFreeRays.lean`](../Calibration/RepeatedOccurrenceFreeRays.lean).

The source constellation contains two star templates:

```
T = [+g(X), X]
H = [-g(Y), -g(Z)]
```

The selected diagram is the three-vertex path:

```
T at occurrence u   -- g-link 0 -->   H at occurrence h
T at occurrence v   -- g-link 1 -->   H at occurrence h
```

Here `u != v` but `delta(u) = delta(v) = template T`. The two positive `g` link endpoints use the single source ray position `(T,0)` at **different occurrences**, and connect to distinct negative-`g` ports of `H`. No occurrence reuses its own ray port.

The file proves a genuine finite connected diagram and validates it against **both** the existing occurrence-level `SimpleRayLinks` and the stricter literal template-pair `TemplateSimpleRayLinks` of [`RayLinkInterpretations.lean`](../TranscendentalSyntax/DiagramAdmissibility.lean). It additionally proves `incidence_injective` and `rayInjective` for the stronger per-occurrence edge-end ray injection discipline, [Lean CI 39162836019](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39162836019) at commit `74633170`. Thus the fixture does not depend on weakening either 2022-style simple-link interpretation or the thesis-style incidence discipline.

Its two remaining unconnected occurrence ports are:

```
p_u = (u, 1)   representing X_u
p_v = (v, 1)   representing X_v.
```

They are distinct and individually `FreePort`, but projecting to the printed source-template ray index gives

```
pi_delta(p_u) = (T,1) = pi_delta(p_v).
```

Lean declarations `left_free`, `right_free`, `distinct_free_occurrences`, `two_free_rays_collide_under_source_index` and `source_ray_projection_not_injective` prove this **on an actual connected diagram**, not merely on an abstract set of pairs.

The same file proves `distinct_free_variable_scopes`, namely `X_u != X_v` as structurally indexed scoped terms, despite equal source-local variable names.

## 3. Principal-unifier and actualisation test

The selected dependency edges produce two underlying equations, both with independent vertex scopes:

```
g(X_u) = g(Y_h)
g(X_v) = g(Z_h).
```

Their natural MGU is

```
X_u -> Y_h
X_v -> Z_h
```

with `Y_h` and `Z_h` left distinct/free.

**Lean verified, [workflow 39162401641](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39162401641):** the declared `principal` is a principal whole-diagram unifier, `correct2022` proves this example is a correct diagram, and `actualise_left`, `actualise_right`, `same_source_ray_distinct_actualised_values` establish:

```
actualiseAt(p_u) = Y_h
actualiseAt(p_v) = Z_h
Y_h != Z_h.
```

This is an exact **checked** witness that the source-ray projection is not only non-injective as an **index** map: its two free rays have **different values after the same principal unifier**.

For a global operation `F: SourceTemplateRay -> ScopedActualisedTerm` to reproduce an occurrence-level actualisation `A: FreeOccurrence -> ScopedActualisedTerm` via `pi`, it is necessary that `A(p) = A(q)` whenever `pi(p) = pi(q)`. The fixture proves failure of this fiber-constancy condition, then strengthens it to literal **non-descent** through the displayed `IdRays(delta)` index using the *actual witnessed* source-inspired actualisation family: `no_template_indexed_actualisation` and `no_descended_actualisation_on_free_occurrences`, [Lean workflow 39162595542](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39162595542). These are real propositions about functions, not merely port-count arguments. It also proves `every_principal_keeps_free_values_distinct` and `no_template_indexed_actualisation_for_any_principal`, [Lean workflow 39162620568](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39162620568): the obstruction holds for **every** principal solution, not just one presentation of the MGU.

## 4. Candidate semantic repairs — NOT original source definitions

Three candidate representations must be kept distinct rather than silently identified:

1. **Occurrence-indexed free-ray family (candidate):**
   `{ (v,j) | v a diagram vertex, j an available unused ray position }`.
   This exactly matches the existing `FreePort` and `FreeRayWitness` carrier. The key `v` is kept through unification and only quotient-identified under explicit *graph isomorphisms*.
2. **Template-indexed multiset with explicit fibers (candidate):**
   retain the projection `pi(v,j)=(delta(v),j)` together with an occurrence/fiber witness for every element. A bare set or count alone is insufficient when actualised values in the same fiber differ.
3. **Source-template set with a fiber-constancy hypothesis (restricted candidate):**
   index only by `(delta(v),j)` but require that every free-port fiber evaluates to the *same* term under a common principal solution. This excludes the new example and is therefore a genuine restriction on permitted diagrams, not an innocuous quotient.

A usable theorem about fusion and actualisation needs **both** occurrence-preserving old/new port maps and compatible variable-scope transport along contracted graph vertices. The repository's contraction modules establish portions of these maps but do not prove general source-adequacy to the literal 2022/2026 definitions.

## 5. Research disposition

The source-template identity and diagram-occurrence identity must stay distinct. Template identity tells us **which source star to read**; occurrence identity tells us **which local variables, consumed ports, and output positions are involved**. Their projection can be many-to-one, and it need not preserve the actualisation values of its fibers.

This matters for the core Synthetic research hypothesis, but the formal mathematical result comes first. No general product architecture is inferred from the example without proving the required quotient, substitution, and fusion invariants.

**Completed proof gates:** MGU/principality, distinct actualised values, source-template projection non-injectivity, actualisation **non-factorization** and all-principal-solution robustness have all passed Lean CI. The stricter literal template-level graph-simplicity test also passed at [workflow 39162283758](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39162283758). The stronger thesis-style incidence injection is also **checked**, with all four edge-end ports shown distinct (left0=(0,0), right0=(1,0), left1=(2,0), right1=(1,1)).

**Next proof gates:** establish the general occurrence-indexed actualisation's equivalence under diagram isomorphisms and independent α-renaming; then formulate and prove an occurrence-preserving fusion compatibility square. Distinguish an output star up to consistent residual-variable α-equivalence from literal presentation equality. Do not silently repair Eng's published notation or declare an error in his intended model. Do not silently repair Eng's published notation or declare an error in his intended model.
