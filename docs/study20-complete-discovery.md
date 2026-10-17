# Study 20 — Complete finite occurrence discovery

## Source and mathematical status

The original *Transcendental Syntax Research*, Study 20, invokes the
finite connected graph's spanning tree to explain why fresh star occurrences
can be introduced successively and leftover links added later. The
intermediate task is a complete root-first discovery order.

This milestone formalizes that **graph-theoretic** order without assuming
the existence of a spanning-tree or stellar-generation certificate.

## Verified theorem: existence of complete discovery

In `DiscoveryOrder.lean`, `Growth d xs ys` is an inductive
history over an independently supplied occurrence diagram `d`:

- It starts from an existing list `xs`.
- One step selects an edge between an already discovered parent and a
  previously absent child occurrence, checks that the child index is
  bounded, and appends it to the list.
- The relation does not rely on `StructuralStep` or
  `SpanningCertificate`.

The theorem `exists_complete_order` states that for any diagram
with `OccurrenceBounds.ValidIndices d` and independent walk-based
`OccurrenceGraph.Connected d`, there is an `order` such that:

`Growth d [0] order` and
`∀ v, v < d.instances.length → v ∈ order`.

**Proof:** every existing vertex admits a walk from root 0;
`cover_walk` follows that walk, skipping already discovered
occurrences. `cover_targets` composes these finite histories
for every index in `List.range d.instances.length`.
This is an existential mathematical proof, not a verified executable
graph-search algorithm with a cost bound.

## Verified uniqueness and index validity

`DiscoveryInvariants.lean` proves:

- `nodup_growth`: adding only previously absent child indices
  preserves `List.Nodup`;
- `bounded_growth`: every discovered index remains within the
  original occurrence inventory, provided the initial ones are;
- `exists_complete_nodup_order`: the produced order is both
  duplicate-free and complete, and all entries are valid indices;
- `growth_preserves_prefix` and `growth_starts_at_root`:
  exploration preserves the initial sequence and begins at root 0.

Thus a verified history contains **each existing occurrence exactly once**
and records a graph edge to an already explored parent at each
non-initial step.

No axiom and no `sorry` is required in the new proofs.

## What is *not* yet proved

This is not the complete converse of Study 20's stellar generation claim.

1. The discovery order stores only **occurrence vertex indices**, not
   ray positions or the actual source-template matching witnesses
   corresponding to its selected tree edges.
2. The list is not yet constructed as a finite permutation of the
   ordered source-template inventory, with a proved inverse index map.
3. No theorem yet compiles this list and its edges to a
   `CertifiedTree` under the consecutive-index grammar.
4. The remaining original links must be classified as chords,
   installed with ray-injectivity, and reconstructed modulo
   the correct unoriented/ unordered diagram equivalence.
5. A general extraction theorem must impose the full
   source-template and ray-position well-formedness assumptions,
   the one-link-per-ray condition, and a policy on links between
   different ports of one occurrence.
6. The theorem does not require local source-term compatibility
   because it constructs only **graph indices**. The previously
   proved `locallyCompatible_crossing` lemma provides a bridge
   for choosing source-compatible ray pairs, but this has not
   yet been integrated into the complete history.
7. The proof establishes *existence*, not an executable
   decision procedure with a proved complexity bound.

## Next precise milestone

Upgrade the discovery history into a **ray-level spanning history**:
at each append step retain a concrete original link (with parent/child
ray positions and a local source-template compatibility witness).
Then prove that all selected links are distinct under
`OccurrenceLinearity.RayInjective`.

Subsequently construct an explicit finite occurrence reindexing from
discovery order to `0, ..., n-1`, transfer the source-template
inventory, and prove that the resulting tree and chord certificates
reproduce the independent diagram modulo semantic equivalence.

Only then should the unrestricted generative-completeness converse
be called proved.
