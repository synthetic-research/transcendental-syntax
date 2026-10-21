# Axiom dependency census (issue #170)

This note documents the **measurement tool**, not a claim that the source calculus
can yet be reformulated without axioms. The investigation's research ordering and
exit gates remain in [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58).
The current project's axiom *allowlist* is still enforced by CI through
`lean-action` and [`CheckAxioms.lean`](../.github/scripts/CheckAxioms.lean).

## Reproduce

On the exact Lean version recorded in `lean-toolchain`, from the repo root:

```sh
lake build
lake build TranscendentalSyntax.BinaryUnifierCorrespondence
lake env lean --run .github/scripts/ReportAxioms.lean > axiom-dependencies.tsv
```

CI generates the same report after the source-first library and certified
bridge builds, validates that all three research libraries and the bridge are
represented, and uploads it as an `axiom-dependencies` workflow artifact.

The output is tab-delimited UTF-8 with a header:

```text
module<TAB>declaration<TAB>axioms
```

Each distinct declaration name has **one row**. Repeated generated helper names
listed by multiple imported module tables are deduplicated. The third column
contains a comma-separated
list of all its transitive axioms as reported by Lean's `collectAxioms`, or
an empty string if none. The first column identifies the **first imported module
table listing the declaration**, usually its defining module; a generated helper
listed by several modules does not necessarily have an unambiguous owner.
Primary/supporting `TranscendentalSyntax` declarations, Calibration,
Experiments, `BinaryUnifier*`, and the retained `FiniteModel` dependency
modules are included. Standard Lean declarations are traversed as needed but
do not have their own rows.

## Interpret correctly

- An empty third column means no additional axioms recorded by
  `collectAxioms` for that declaration under this kernel/environment.
  It does **not** mean the theorem is foundation-free, executable, or
  semantically adequate for transcendental syntax.
- Counts cover distinct Lean declaration **names**, including automatically
  generated auxiliaries; they are not counts of public mathematical theorems.
- An axiom in a row may enter through *transitive* dependencies; searching
  the declaration's source for `classical`, `Quotient`, `funext`, or
  `noncomputable` is neither a complete nor reliable substitute.
- The three allowed axioms are distinct:
  `propext`, `Classical.choice`, and `Quot.sound`.
  The report also records unexpected axioms; CI separately rejects them.
- The report does not yet construct shortest dependency **paths** from each
  theorem to the introducing declaration. That is a follow-up measurement,
  separate from the exact transitive **set** of axioms.
- The existing quotient-based representation and mathematical claims are
  untouched. Comparing a proposed witness-carrying/setoid version with
  current semantics requires **separate correspondence theorems**.

## Quick summary

A local summary of the exact dependency sets (no third-party dependencies):

```sh
python3 - <<'PY'
import collections
import csv
with open("axiom-dependencies.tsv", newline="") as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
counts = collections.Counter(
    tuple(sorted(filter(None, row["axioms"].split(",")))) for row in rows
)
print(f"{len(rows)} declarations:")
for axioms, count in sorted(counts.items(), key=lambda entry: (len(entry[0]), entry[0])):
    print(f"  {count:5d}  {', '.join(axioms) or '(none)'}")
PY
```

This groups by **actual transitive dependency set**, not by how many axioms
the whitelist permits. Preserve the generated TSV alongside its Git commit
and toolchain version when comparing future revisions.

## Next experiment

After measuring the baseline, select an explicitly bounded finite objective
ray-injective fragment in which witnesses of renaming and diagram isomorphism
remain data. Attempt a nontrivial axiom-free theorem and then prove its
relationship to the current quotient formulation. In particular do not
collapse separate execution witnesses merely because they have equal
residual values ([#62](https://github.com/synthetic-research/transcendental-syntax/issues/62)),
and do not identify independently observable port values with full joint
contextual behaviour ([#64](https://github.com/synthetic-research/transcendental-syntax/issues/64)).
