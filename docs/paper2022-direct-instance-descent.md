# Study 48 — Direct objective residual over the nondeleting 2022 Φ+φ

> **Retired (20 October 2026, #104).** `DiagramOver.paper2022_endpoint_instance_exists` and `DiagramOver.objectivePaper2022InstanceRelabelling`, named below, no longer exist. Since #104, `contractEdge` ([`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean)) builds the step directly over Φ+φ, without the occurrence-expanded residual diagram. See the [ownership blueprint](module-ownership-blueprint.md), §6.

19 October 2026. The primary source for the fusion inventory is Eng–Seiller (2022), Definition 2.22. The thesis §49.33 *global deletion* policy is different, and remains separately unresolved. This document is not a source-wide adequacy proof.

## Mathematical question

Merged #42 constructed a genuine canonical contracted dependency diagram over an **occurrence-expanded** source family. Merged #45 descends it to the 2022 Φ+φ source if every untouched occurrence's fully substituted/reified raw star equals the original template. Merged #46 relaxes this to one coherent variable permutation per template, but retains a stability premise.

Merged #47 changes the transport principle: the source dependency link is `Dual` under existential *unification*, so a residual ray's term may be a substitution **instance** of a retained original source ray without literal term equality. It also proves principal unifiers rename variables outside the selected equation injectively, but this latter fact is not required by the diagram-existence theorem here.

The question is whether the actual canonical residual from #42 descends to the **literal nondeleting** 2022 `Φ+φ` without either stability condition. We answer **yes for the original ray-injective objective/prefix-only fragment**, assuming a mathematical principal unifier for the selected equation.

## Lean-verified construction

`Paper2022InstanceEndpoints.lean` proves `DiagramOver.paper2022_endpoint_instance_exists`. For every **surviving indexed edge identity and side** of the real Fin-indexed contracted graph:

1. It identifies the original occurrence-ray port and its exact canonical new source ray.
2. If the new contracted vertex is the **fused vertex**, it transports the existing canonical fused ray to the paper's new fused source index 0, with the same full coloured value and finite position; the instance substitution is identity.
3. If the new vertex is **untouched**, it uses the actual `paper2022OldEdgeSideRay` of its *original template* at source index `oldLabel+1`, not an independently substituted source star. The canonical old-port decoder proves its exact old occurrence and finite position, without depending on term uniqueness.
4. In both cases it produces a term substitution witnessing that the #42 canonical ray is a substitution instance of this **actual paper source ray**, and separately proves the chosen ray carries a selected colour.

These cases cover a selected self-loop, a non-loop, remaining old parallel edges becoming new loops, and repeated source templates. No untouched-star equality or shared template-level α-renaming hypothesis is used.

`ContractionResidual.lean` assembles these witnesses into `DiagramOver.objectivePaper2022InstanceRelabelling`. Merged #47's `PresentedDiagram.InstanceRelabelling.toPresentedDiagram` derives all residual `Dual` edges and the connected, simple-ray-link source graph; `toDiagramOver` registers the genuine diagram over the **literal 2022 Φ+φ alpha quotient**.

The two public output definitions are:

- `contractEdgePresentedDiagram` — a `PresentedDiagram` over `δ.withFusedStar (δ.canonicalResidualRawStar e₀ u.substitution)`.
- `contractEdge` — the corresponding actual `DiagramOver (quotientOfRaw ...)`.

### Exact input assumptions

- A source `DiagramOver Ψ A`.
- Original `DiagramRayInjective δ`: the **2020/thesis-style ray-injective subdomain**, not every permissive 2022 simple-ray-link diagram.
- `δ.ObjectivePrefixOnly`: all original **linked** rays have opposite prefix colours of the same head and plain arguments.
- Original `δ.correct2022`: existence of a **single joint** scoped equation solution.
- A selected source edge `e₀` and a mathematical `ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)`. This is an **assumed witness**, not a solver existence theorem.

## What this does not prove

1. **Residual `correct2022`** of the newly constructed *paper-source* diagram: it needs a common solution of all its newly formed scoped equations. Existence of per-edge `Dual` is weaker.
2. **Residual `DiagramRayInjective`** as a separately exposed proposition. The constructed graph preserves the exact old port trace, so this is a natural next theorem, but the current construction type only certifies `SimpleRayLinks`.
3. **Residual `ObjectivePrefixOnly`** for the same new paper-source diagram: it is plausible from the source's original prefix restriction and the canonical fused star, but not yet checked as an explicit theorem.
4. **Actualisation preservation, Lemma 2.24**, including full free-ray indices and principal substitutions on new vertex scopes. Old untouched templates in Φ+φ contain original variables, not their substituted counterparts; they can be only *reconcilable by a shared solution*, not necessarily literally equal on the nose.
5. **Exact step count in Theorem 2.25**. The paper writes `|P(δ)|` using set-like equation notation even though different edges can have duplicate underlying equations. Existing source formalisation counts *edge identities*. No convention is silently replaced.
6. **Unrestricted 2022 permissive fusion**: a correct diagram satisfying `SimpleRayLinks` but reusing a consumed ray can fail literal port retention; this theorem requires `DiagramRayInjective`.
7. **Eng's thesis §49.33**: its printed globally deleting source policy differs from the 2022 nondeleting source.

8. **Diagram ray-link identity in Definition 2.16**. The Lean carrier `PresentedDiagram` checks occurrence-indexed `SimpleRayLinks`. The 2022 paper prints ray-link vertices as `(δ(x),j)`, allowing a distinct **template-indexed** `TemplateSimpleRayLinks` reading, formalised in `RayLinkInterpretations.lean`. The new output is proven a `PresentedDiagram` in the current occurrence-based carrier, **not** yet shown `TemplateSimpleRayLinks` under the literal reading. In particular, the proof's source INVENTORY `Φ+φ` is exact, while fidelity of the paper's full DIAGRAM ADMISSIBILITY judgment remains a separate source gate.

The strongest justified conclusion is therefore **direct source-diagram existence over the paper's nondeleting source inventory in the repository's explicit occurrence-indexed diagram model**, under the stated restrictions. This is not yet proof of every admissibility detail in the literal published Definition 2.16, all of Theorem 2.25, or the thesis's iterated normalization theorem.

## Next proof gate

Prove, on this exact constructed `contractEdge`, (1) residual ray injectivity, (2) residual prefix-only syntax, (3) residual `correct2022` with a common solution (as opposed to independent `Dual` witnesses), and (4) actualisation/free-ray correspondence. Avoid reintroducing the discarded raw-star stability assumptions. Continue tracking the source-version and equation-multiplicity distinctions in issue #30.
