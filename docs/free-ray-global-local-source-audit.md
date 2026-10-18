# Study: globally isolated source rays versus diagram-local free occurrences

19 October 2026 | Source-critical follow-up to Part 8 / PR #26

## Scope and provenance

This note does **not** silently correct any published definition. Three different evidence levels are kept separate.

1. **Primary 2022 Eng–Seiller paper** [*Multiplicative Linear Logic from a Resolution-Based Tile System*](https://arxiv.org/pdf/2207.08465), Notation 2.18 (PDF p. 13), read directly: the free rays of a diagram are its **isolated vertices of the diagram's ray-linking graph**. Definition 2.23 (PDF p. 15) constructs the actualised star using `free(delta)` as its index inventory. **Important 2022 caveat:** immediately above Notation 2.18, the paper writes `IdRays(delta) = {(delta(x), j) | x in V_Gdelta, j in I_delta(x)}`. On its literal set reading, two distinct graph vertices with the same template label `delta(x)` can collapse to one indexed ray vertex. Thus the 2022 definition is demonstrably **diagram-relative**, but it is NOT proven to coincide with our occurrence-vertex-indexed `FreePort` for diagrams repeating the same template. This separate multiplicity ambiguity must remain open. The present Gamma2 fixture uses distinct template labels 0 and 2, so it does not exercise that ambiguity.
2. **Thesis source** Boris Eng, *An Exegesis of Transcendental Syntax*, §§49.13, 49.16, 49.21 and 49.34. The preceding PR #23 primary-PDF audit directly inspected the revised March 2026 v2 typeset pages, and records §49.21 as **`free(delta) := multiset { r in IdRays(Phi) | deg_C^Phi(r) = 0 }`**. This same expression appears in the searchable 2023 transcription of the thesis ([document](https://www.scribd.com/document/766793480/Main)). The 2026 thesis edition states its technical definitions are unchanged. Direct access to the official HAL PDF in this particular continuation is presently blocked; the existing checked audit is the source for v2 page fidelity.
3. **Our repository** explicitly uses a source-inspired but not source-identified `Dual` relation for the dependency graph, `FreePort` for an unused diagram occurrence port, and `RayInjectiveSaturated` for maximality among ray-injective diagrams. It proves the concrete Gamma2 diagram correct and saturated in that **stated** model, not necessarily under every detail of the thesis.

## Distinct mathematical predicates

For an indexed constellation Phi, a chosen colour set C, and a diagram delta over Phi, distinguish:

**A. Ambient dependency-isolated source rays**

```
GlobalFree(Phi,C) :=
  multiset { (source-template-index, ray-position) |
             source ray has degree zero in D[Phi;C] }.
```

As printed, this is independent of the diagram delta (apart from the ambient Phi,C supplied). The same source-template ray may be globally unmatchable even when *no occurrence of its star is used* in delta.

**B. Diagram-occurrence-free rays**

```
LocalFree(delta) :=
  multiset { (diagram-vertex-occurrence, ray-position) |
             source ray exists at vertex, no edge end of delta uses it }.
```

This is explicitly diagram-relative and counts repeated occurrences. It agrees with the 2022 paper's isolated ray-linking graph definition **when source-template labels are distinct on the selected diagram**, or under an explicitly occurrence-indexed interpretation. Do not assert general equivalence for repeated templates without a separate proof.

**C. Source-template rays belonging to the diagram but unused**

One can also restrict the global inventory to the templates used in delta before deciding whether a ray is consumed. This still differs from B if a template occurs repeatedly: it does not retain the multiplicity of occurrences.

Do **not** identify A, B, C by default.

## Concrete separating witness: Gamma2

Conditionally accept the thesis's **reported** first-stage constellation and read §49.52's missing n=1 recurrence case as n>=1. This yields

```
Gamma2 = [+g(X)] + [-g(+g(Y)), a] + [-g(Z), +f(Z), a]
```

with template indices 0,1,2.

The Lean-checked diagram `StageTwoResidual.delta` uses two vertices carrying **templates 0 and 2** and one g-edge consuming their g rays. Its two and only two unused occurrence ports are the template-2 `+f` and `a`. Hence its occurrence-local principal actualisation is the two-ray star `[+f(Z),a]`.

Crucially, template 1 (the middle source star) is **not represented by any diagram vertex**. Its neutral `a` ray at position 1 has no selected colour, so it cannot be dual to any ray in the ambient constellation and has **ambient dependency degree zero**.

The third template's remaining `+f` and `a` rays also have ambient dependency degree zero under the chosen `Dual` predicate (no negative f head appears anywhere in Gamma2; the neutral constant cannot match anything). Thus there are **at least three distinct globally isolated template-ray positions**, but exactly two locally free occurrence ports of the selected diagram.

**Lean verified:** the new diagnostic theorems passed CI at commit `212b9ae8` ([run 39160910419](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39160910419)). New declarations in `StageTwoResidual.lean`:
- `AmbientRayIsolated`: bidirectional dependency-edge nonexistence at one indexed source ray.
- `absent_middle_a_is_globally_isolated`, `retained_f_is_globally_isolated`, `retained_a_is_globally_isolated`.
- `middle_source_template_absent_from_diagram`, `three_ambient_isolated_positions`, `ambient_local_free_ray_discrepancy`.

**This is a compiler-checked witness separating the two inventory rules, not a claim that Eng's intended operation is wrong.** The proof supplies three distinct globally isolated source-template positions and an extra one not carried by any vertex. It does **not** yet prove that these exhaust every globally isolated source position.

## Implications of a literal global reading

1. **Independence from diagram identity**: for fixed Phi,C, the printed global inventory has the same source-indexed domain for any two diagrams. By contrast, Definition 2.18 in the 2022 paper changes when the diagram's ray-linking graph changes.
2. **Unused templates contribute to the output**: the middle template's `a` is globally isolated although absent from the selected graph, potentially increasing output arity or multiplicity.
3. **Repeated occurrences collapse**: a template-relative formula cannot count two occurrences of the same star separately without an additional occurrence-index structure. This conflicts with the thesis allowing repeated star occurrences in §49.18.
4. **Variable scope**: §49.34 forms its solution using variables scoped by diagram vertices. Evaluating rays from an entirely unused template under that substitution needs an explicit policy not specified by the two formulas alone.

The 2022 paper provides strong evidence that **diagram-relative** free rays may be the intended invariant. It does **not** unambiguously settle occurrence multiplicity for repeated source-template labels because of its `IdRays(delta)` set notation. But that is an **interpretive hypothesis about the thesis**, not a textually authorized replacement of §49.21.

## Next mathematics (after CI verification)

- Prove the complete **ambient** degree-zero inventory for Gamma2, not just a three-element lower bound, if needed for quantitative analysis. Count indices, not raw term equality.
- Formalize the source's actualisation with a *parameterized* free-ray selection policy; demonstrate how changing from local to global changes the output, and whether variable scopes are well-defined under each.
- Independently check §49.21 in the full 2026 PDF plus examples/§49.34 against the 2022 diagram-local account; if source remains contradictory, record this as an unresolved source erratum candidate.
- Keep the iteration indexing and internal-colour exposure problems separate; neither is repaired by changing `free(delta)`.

## Source links

- Eng–Seiller 2022 PDF, [Notation 2.18](https://arxiv.org/pdf/2207.08465#page=13) and [Definition 2.23](https://arxiv.org/pdf/2207.08465#page=15).
- Thesis: [HAL revised 2026 entry](https://hal.science/tel-04179276v2); [earlier primary PDF audit](thesis-2023-fusion-audit.md).
- Existing [structural saturation study](stage-two-structural-saturation-proof.md).
