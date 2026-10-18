# Study 20: finite occurrence reindexing

The original Study 20's spanning-tree construction requires translating the
source diagram's original occurrence indices into consecutive fresh indices.
This milestone formalises that translation, not the full generation converse.

## Lean-checked components

- `FiniteReindexing.lean`: explicit finite position lookup, lookup
  soundness/completeness, source-template inventory reordering and port
  readdressing.
- `ReindexedRays.lean`: two-sided round trips over duplicate-free
  discovery orders, and preservation of source-ray lookup.
- `ReindexedLinks.lean`: each originally linked and locally compatible
  ray pair can be readdressed with unchanged source rays and source-template
  compatibility, before wiring is installed.
- `PositionProperties.lean`: earlier parent indices remain stable;
  a newly appended child gets the next index; the parent index is smaller.

A fallback template index appears in the executable reorder function only
for malformed inputs. Preservation theorems explicitly require successful
original source-template lookups.

## Mathematical boundary

The theorem does not yet construct the ordered `CertifiedTree` or remaining
`CertifiedChords`. That requires induction over the ray trace, proof that
selected ports remain unused under original ray injectivity, complete chord
enumeration, and graph/semantic equivalence under the reindexing.

Global joint correctness is not assumed: the source trace requires local
compatibility only. Canonical unification and exponential-cut adequacy are
still separate open problems.
