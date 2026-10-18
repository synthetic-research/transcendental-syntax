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

## Stronger checked result: exact ambient inventory and conditional global evaluation

**Lean CI passed** at [`181386b8`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39161429912) for the exact inventory theorem and at [`6eaa5424`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39161499323) for the conditional evaluation.

The theorem `ambient_isolated_position_exact` exhaustively classifies **every** source ray that has zero dependency degree in the fixed raw Gamma2 constellation:

```
GlobalIsolated(Gamma2,C) = {
  (source_template=1, ray_position=1), // a from unused middle
  (source_template=2, ray_position=1), // +f from third
  (source_template=2, ray_position=2)  // a from third
}
```

This is exact, not the earlier three-element lower bound. The three excluded positions each have an explicit `Dual` witness in the ambient constellation:
- Source template 0, positive g: dual to template 2, negative g.
- Source template 1, negative g applied to positive g: dual to template 0, positive g, using a fresh-variable unifier; nested internal colours are actually handled.
- Source template 2, negative g: dual to template 0, positive g.

The candidate stage-two diagram uses only templates 0 and 2 with one g edge and its *occurrence-local* free-ray inventory is exactly the two rays `(+f,a)` from the third template.

### What happens if one evaluates the literal-global inventory?

For these three specific positions, the additional middle-template `a` is **ground**: it has no variables at all. Thus it can be injected into the diagram's two-vertex scoped-term domain at either old vertex with the same mathematical value. The theorem `ground_a_scope_independent` formally establishes this.

Using the checked principal substitution `mu` for the one g edge on the two rays actually occurring in the selected graph, the theorem `literal_global_candidate_values` verifies the **conditional** triple:

```
(source 1 a, source 2 +f(Z), source 2 a)  ->  [a, +f(Z), a]
```

By contrast, the prior occurrence-local theorem gives `[+f(Z),a]`. These differ in **indexed ray inventory and output arity (three versus two)**. The two `a` entries remain distinct indexed positions even though they have equal term values.

**This is not a proof of Eng's literal §49.34 actualisation theorem.** The `Fin 3` candidate is separately labelled as a bookkeeping hypothesis, and only the ground extra ray's evaluation is unambiguous without a new variable-scope policy. In the full calculus, §49.27 (and the 2022 Definition 2.21) scope variables using *diagram vertices*; a global ray from an absent template with variables does not have such a vertex. Whether unscoped variables should be kept fresh, receive an identity extension, or be interpreted under a global namespace is not settled by the existing model or this example.

The 2022 [Definition 2.23](https://arxiv.org/pdf/2207.08465#page=15) explicitly indexes actualisation by the **diagram's** free-ray set and evaluates terms using solutions of its vertex-scoped unification problem. This provides source grounding for diagram relativity but must not silently overwrite the later thesis's printed formula.

### What has and has not been resolved

**Established in Lean:** exact ambient degree-zero ray classification, absence of the middle star from the selected diagram, the distinct two-ray occurrence-local free-port classification, scope-independence of the extra ground `a`, and the conditional three-ray evaluated candidate.

**Not established:** that Eng's thesis intended the ambient-global inventory, that the thesis's §49.34 actualisation is well-defined for unused *variable-containing* templates without additional conventions, equivalence with its exact `CSatDiags` and multiplicities, and an unconditional hyperexecution output. The recurrence indexing and subjective-colour discrepancy are unchanged.

## A new structural test: the constant-arity implication of literal §49.21

The printed source formula has a consequence **independent of our particular `Dual` implementation**. If

```
free(delta) := multiset { r in IdRays(Phi) | deg_C^Phi(r) = 0 }
```

is interpreted literally with fixed source constellation `Phi` and selected colours `C`, then for any two diagrams `delta` and `epsilon` over the same `(Phi,C)`,

```
free(delta) = free(epsilon).
```

This is an immediate definitional identity: the right-hand side has NO occurrence of either diagram. If §49.34 sets the **index inventory** of the actualised star to `free(delta)` without a further ray-deleting step, then EVERY actualised star over fixed `(Phi,C)` has the same arity, regardless of how many diagram vertices or linking edges it uses. The substitution may change term values but cannot change the index cardinality.

**Stronger source-internal arity test, with the intermediate definition now checked.** The searchable [2023 thesis transcription](https://www.scribd.com/document/766793480/Main) explicitly prints §49.42 as

```
AEx_C(Phi) := { actualise(delta) | delta in CSatDiags_C(Phi) }.
```

No post-actualisation ray-deleting step appears in that defining equation. The same source's §49.53 reports as the **first** abstract execution

```
AEx_C(Phi) = [+g(X)] + [-g(+g(X)),a]
```

(two stars of **different arities, 1 and 2**).

Combining the literal **ambient** §49.21 free-ray formula, §49.34's actualisation index inventory, §49.42's unfiltered image definition, and §49.53's unequal-arity result yields an **internal contradiction between these displayed clauses if each is read literally**. Under the global degree-zero formula, every diagram over fixed `(Phi,C)` has the *same* free-ray inventory, so every star actualised by §49.42 must have the same cardinality. §49.53 reports otherwise. This deduction uses **no assumption about our Lean Dual or source-inspired saturation**.

**Important boundary:** The conclusion is that **the displayed specifications cannot all hold simultaneously on their literal ambient-index reading**. It does *not* prove that Eng's intended computation, the whole transcendental syntax programme, or the intended normal form is wrong. The likely culprit is an omitted diagram-occurrence restriction in the §49.21 formula, but that is a hypothesis, not an authorized emendation.

**Document-verification status:** The repository's prior March 2026 primary-PDF audit inspected §49.21 and §49.34 directly; §49.42 and §49.53 have now also been checked in the web-indexed *2023 transcription*. The current official HAL PDF is access-protected, so this turn did not independently screenshot those four formulas together from the v2 typeset PDF. The revised 2026 edition says scientific definitions were unchanged. Source-level inconsistency is therefore established **conditional on the recorded text accurately reproducing those formulas**, not on an unexamined hidden convention rebinding `Phi` or `deg` to the selected diagram.

## Implications of a literal global reading

1. **Independence from diagram identity**: for fixed Phi,C, the printed global inventory has the same source-indexed domain for any two diagrams. By contrast, Definition 2.18 in the 2022 paper changes when the diagram's ray-linking graph changes.
2. **Unused templates contribute to the output**: the middle template's `a` is globally isolated although absent from the selected graph, potentially increasing output arity or multiplicity.
3. **Repeated occurrences collapse**: a template-relative formula cannot count two occurrences of the same star separately without an additional occurrence-index structure. This conflicts with the thesis allowing repeated star occurrences in §49.18.
4. **Variable scope**: §49.34 forms its solution using variables scoped by diagram vertices. Evaluating rays from an entirely unused template under that substitution needs an explicit policy not specified by the two formulas alone.

The 2022 paper provides strong evidence that **diagram-relative** free rays may be the intended invariant. It does **not** unambiguously settle occurrence multiplicity for repeated source-template labels because of its `IdRays(delta)` set notation. But that is an **interpretive hypothesis about the thesis**, not a textually authorized replacement of §49.21.

## Next mathematics (after CI verification)

- **Completed:** the exact three-position ambient inventory is now Lean proved. Count indices, not raw term equality.
- **Partially completed:** conditional global and local actualisation values are proved for this concrete witness. Next define a genuinely source-faithful **parameterized** free-ray selection and scoped evaluation operation, rather than only a fixture-specific bookkeeping definition. Test variable-containing source rays of unused templates.
- Independently check §49.21 in the full 2026 PDF plus examples/§49.34 against the 2022 diagram-local account; if source remains contradictory, record this as an unresolved source erratum candidate.
- Keep the iteration indexing and internal-colour exposure problems separate; neither is repaired by changing `free(delta)`.

## Source links

- Eng–Seiller 2022 PDF, [Notation 2.18](https://arxiv.org/pdf/2207.08465#page=13) and [Definition 2.23](https://arxiv.org/pdf/2207.08465#page=15).
- Thesis: [HAL revised 2026 entry](https://hal.science/tel-04179276v2); [earlier primary PDF audit](thesis-2023-fusion-audit.md).
- Existing [structural saturation study](stage-two-structural-saturation-proof.md).
