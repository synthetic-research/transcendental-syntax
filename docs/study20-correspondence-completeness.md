# Study 20 — Correspondence-certified finite generative completeness

## Scope and provenance

This completes the explicitly formalised **finite connected diagram
generation** argument developed from *Transcendental Syntax Research*,
Study 20 (including its use of Eng's later occurrence-wise ray
injectivity convention). It is a Lean theorem in the repository's
specified operational occurrence-diagram grammar, **not** a theorem
asserting equivalence with every presentation or variant of
Eng–Seiller stellar execution.

The result was checked under Lean 4.24.0 with `lake build`.
No admitted theorem or `sorry` is used in these new proof modules.

## The independent hypotheses

For a finite `source : OccurrenceDiagram` and a catalogue of reusable
star templates `Φ`:

1. `OccurrenceGraph.Connected source`, defined by independent
   undirected graph walks and a nonempty inventory;
2. `OccurrenceBounds.ValidIndices source`, requiring every link
   endpoint to name an existing occurrence;
3. `SpanningExtraction.LocallyCompatible Φ source`, giving a matching
   substitution **separately for each original link**, not a global
   jointly satisfying substitution;
4. `OccurrenceLinearity.RayInjective source`, i.e. one incident link
   per ray position, with the two endpoints of any individual link
   distinct; and
5. Every original link joins **different occurrences**, because the
   current `StructuralStep.internal` constructor expressly excludes
   links between different rays of one existing occurrence.

## Full finite generative converse

`Study20Completeness.finite_connected_diagram_generates` proves
existence of an actual `TreeGeneration.SpanningCertificate` and a
duplicate-free complete discovery order `order` such that:

- its catalogue is the original `Φ`;
- every original occurrence index is represented;
- the diagram constructed by the certificate is operationally
  `Reachable` from the one-star seed; and
- the generated diagram is `UndirectedSemantics.Equivalent` to
  `FullSourceReindexing.diagram source order`, the **entire original
  source diagram** with its occurrence-template inventory and **all**
  its links readdressed to discovery indices.

`UndirectedSemantics.Equivalent` requires identical reindexed
occurrence inventories and equivalent unordered, unoriented link
incidence. Thus arbitrary edge-list ordering and independent left/right
reversals are immaterial. It does not collapse occurrence identities
or treat the graph as unlabeled beyond the explicitly proved index
relabeling.

### Why the proof is not circular

`FullSourceReindexing.diagram` is defined directly by reordering
the original occurrence inventory and mapping **every source link**.
It does **not** call `SpanningCertificate` or the operational
generation function.

`FullSourceReindexing.assembled` is instead defined by the selected
tree edges plus the certified remaining source chords.

`GeneratedIncidence.original_to_assembled` and
`GeneratedIncidence.assembled_to_original` separately prove that
every reindexed source link is represented in the generated graph,
and every generated link is induced by an original link.

`GeneratedIncidence.assembled_equivalent` combines those facts with
an exact equality of the positional source-template inventories.

The main theorem combines this independent equivalence with
`Study20Converse.connected_source_has_spanning_certificate`,
which had already built the actual tree and chord certificate.

## Joint correctness also transports

`CorrectnessReindexing.correct_iff_reindexed` proves:

```
JointlyCorrect Φ source ↔
  JointlyCorrect Φ (FullSourceReindexing.diagram source order)
```

for any complete discovery order and source with valid occurrence
indices. Its two directions explicitly transport the **family of
occurrence-local substitutions** through the index correspondence,
retaining the requirement of a single shared substitution across
all links incident to the same occurrence.

`CorrectnessReindexing.finite_source_generated_correct_iff`
combines this with the already verified
`UndirectedSemantics.correct_iff`, showing there exists an
operationally generated `cert.diagram` for which:

```
JointlyCorrect Φ source ↔ JointlyCorrect Φ cert.diagram
```

Importantly, **neither side is required to be true** for structural
generation. The theorem preserves global correctness or inconsistency;
it does not conflate that distinction with local structural
compatibility or saturation.

## Open research obligations

- **Same-occurrence internal links:** the present grammar excludes
  them, so this converse cannot yet be stated for a source with
  such links. Ray injectivity alone does not rule them out.
- **The abstract calculus comparison:** prove that the chosen
  operational fragment represents the intended scope of every
  external stellar diagram convention, including its precise
  admissibility and unification rules.
- **Global first-order unification algorithms and actualization:**
  existence-of-substitution correctness is formalised, but no
  verified canonical MGU engine or actualization semantics follows
  from this result.
- **Indexed execution witnesses:** the incidence equivalence is
  extensional. It is not an equivalence of indexed execution-witness
  multisets or their quantitative multiplicities.
- **Typed/exponential cut adequacy and contextual equivalence:**
  no such theorem is obtained merely from finite structural
  generation and joint correctness preservation.

In short, the **finite distinct-occurrence structural
generative-completeness converse and its joint-correctness invariance**
are proved for the precise Lean grammar and hypotheses above. This
does not complete the broader transcendental syntax research program.
