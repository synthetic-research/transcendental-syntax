# Study 50 — Objective/prefix-only preservation and iterability

> **Retired (20 October 2026, #104).** `objectiveCanonicalResidual_prefixOnly`, named below, no longer exists. Since #104, `contractEdge` ([`ContractionResidual`](../TranscendentalSyntax/ContractionResidual.lean)) builds the step directly over Φ+φ, without the occurrence-expanded residual diagram. `PresentedDiagram.InstanceRelabelling.objectivePrefixOnly`, also named below, was retired in #134. See the [ownership blueprint](module-ownership-blueprint.md), §6.

19 October 2026 · follows merged #47, #48 and #49 · Eng–Seiller 2022 nondeleting Definition 2.22 · issue #30.

## Research question

#49 established a common residual equation solution and full occurrence-ray incidence injectivity for the specific #48 source diagram over the literal 2022 nondeleting `Φ+φ`. To invoke the same objective construction **again**, its next input also needs `ObjectivePrefixOnly`: linked rays must have opposite coloured outer heads with the same function symbol and arguments that are entirely plain.

The source inventory matters. At the fused vertex the 2022 source has a genuinely substituted fused star; at untouched vertices its original template stars are retained **without substitution**. Thus the earlier proof that all *occurrence-expanded* residual rays have plain arguments is not by itself a proof for the 2022 source.

## Lean results

### A. Reflection, not raw-star stability

`PlainTerm.of_subst`: if the term after any source substitution contains no signed constructor, then the original term contained none. This is the converse direction to `PlainTerm.subst_closed`, and needs **no** assumption that the substitution maps variables to plain terms.

`Term.selectedPrefix_of_subst`: if an actual old source ray `t` itself has a selected colour, and an instance of `t` has a given outer signed head `(.colour pol f hf)` and fully plain arguments, then `t` has the **same** outer signed head and entirely plain arguments. The selected-colour premise is essential: without it `t` could be a variable that the substitution maps to a new signed-head ray. Nested colours in `t` also cannot disappear under substitution.

`PresentedDiagram.InstanceRelabelling.objectivePrefixOnly`: applying these inversion theorems to the **actual source-ray witnesses** in the #47 instance transport proves `ObjectivePrefixOnly` for a relabelled source diagram whenever its canonical source diagram had the property. This works for any nested-colour signature and does NOT assume one same substitution at all incidences; it only uses instance relations plus actual selected-colour witnesses. Full solution coherence from #49 is not needed for syntax reflection.

### B. The exact residual

`objectiveCanonicalResidual_prefixOnly` closes the property on the occurrence-expanded canonical diagram from the existing verified `PrincipalPrefixResidualCarrier.prefixRays`.

`contractEdge_prefixOnly` then derives it on the genuine new source `quotientOfRaw (Φ+φ)` from #48, with no separate post-contraction syntax premise and no #45/#46 stability assumption.

### C. Objective-fragment closure (conditional iteration)

`DiagramOver.ContractionReady` bundles three obligations for another step: `correct2022` (a common solution), `DiagramRayInjective` (edge-side incidence uniqueness) and `ObjectivePrefixOnly` (opposite signed prefix and plain arguments).

`ContractionReady.contractEdge` takes these properties plus **a chosen edge and an already supplied mathematical principal unifier for that edge** and proves the exact new 2022 source `DiagramOver` satisfies the *same* three obligations. It combines #49's two outputs with this study's prefix theorem.

`contractEdge_edgeCount` and `contractEdge_edgeCount_lt` certify that a selected edge is removed and the count of **indexed graph edge identities** decreases exactly by one, even for repeated equation values.

## Interpretation and boundaries

This is a closure theorem for the restricted *occurrence-ray-injective objective fragment* under **chosen mathematically principal steps**, not yet a general normalization algorithm. An arbitrary next edge may need a proof that its selected equation admits a principal unifier. The paper's literal `|P(δ)|` is written in a set-like convention which can differ from the number of indexed graph edges; the `edgeCount` measure is a different, explicitly formalised measure. The 2022 broader simple-link domain where ports may be reused, the alternative literal `TemplateSimpleRayLinks` source reading, and the thesis §49.33 global-deletion source are separate fidelity questions.

Most importantly, preservation of `ContractionReady` does NOT prove Lemma 2.24 actualisation, that principal solutions/free rays commute under reduction, terminal outputs, or Theorem 2.25 as published. Actualisation is the next genuinely substantive proof gate. No inference from a strictly decreasing edge count alone to those output identities is justified.

**Verification policy:** each claimed theorem must pass the complete imported Lean build, lint and axiom checks. An older green build of the prefix-only module does not verify later added closure lemmas.
