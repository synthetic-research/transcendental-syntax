# Study 21 — Certified witness identity under independent chord scheduling

## Problem

The first finite witness census in
[Study 21 — Indexed execution witnesses](study21-indexed-execution-witnesses.md)
keeps an index for every supplied certified structural candidate. That
preserves provenance and correctly avoids collapsing two candidates
merely because they return the same residual alpha-class. But **the
position of a certificate in an input list is not yet a mathematical
identity of an execution**: two entries may be different serialisations
of the same structural construction.

The present development isolates and quotients **one demonstrably
inessential ordering choice**: the order of installing internal chords
after a fixed spanning tree has already been constructed. This is a
first step towards a defensible execution-witness identity, not a
complete account of unrestricted stellar execution multiplicity.

## 1. Complete link-multiset preservation

`ChordOrderInvariance.installChords_instances` proves that internal
chords never modify occurrence identities.
`installChords_wiring` computes the complete resulting wiring list:

```
(installChords start cs).wiring
  = start.wiring ++ cs.map (fun c => ⟨c.first,c.second⟩)
```

Therefore, if `cs.Perm ds`, then the finished diagrams have the
same **multiset of links**, not merely the same edge-membership
predicate. Duplicate links, were they present in malformed raw
diagrams, are not silently discarded by this theorem.

`permuted_chords_same_links` connects that stronger result to the
existing extensional `DiagramEquivalence.SameLinks` predicate.
`permuted_chords_correct_iff` establishes equivalence of joint
correctness across the two scheduling orders.

This theorem concerns the final results of chord insertion. It does
not claim that *arbitrary* permutations of a valid installation
history are themselves certified; both histories must satisfy the
independent admissibility conditions when used as witnesses.

## 2. Certified-history equivalence

`WitnessSchedule.Equivalent` is defined on
`IndexedExecutionWitnesses.Candidate`, whose spanning-tree/chord
certificate and well-formed links are already supplied.

Two such candidates are equivalent when they have:

- the same source root;
- literally the same ordered tree-branch list;
- chord lists related by `List.Perm`.

Reflexivity, symmetry, and transitivity are proved; a `Setoid` is
constructed. Equivalent certified candidates have the same
completed link incidence and the same joint-correctness outcome.

This relation is **conservative**: it does not identify distinct root
choices, distinct spanning-tree choices, occurrence permutations, or
graph-isomorphic but differently presented trees. Those may or may
not be the same execution under a future semantic specification.

## 3. Invariance of the executable mathematical result

The theorem `PermutedUnification.constraints_perm` shows that
reordering links while retaining the occurrence inventory only
permutes the compiled occurrence-scoped equations.

`PermutedUnification.solves_perm` and `principal_perm` prove that
the solution space and most-generality are independent of equation
order. This remains true if the executable algorithm chooses
different intermediate reductions and different syntactic MGUs.

Separately, `LinkOrderResidual.portUsed_eq` and
`residualWith_sameLinks` prove that equivalent final diagrams
yield **literally the same complete ordered residual list under a
fixed occurrence-local substitution**. This result does not require
a well-formedness or unifiability hypothesis.

Combining these facts,
`AlphaOutputPermutation.actualiseAlpha_eq_of_perm` proves equality
of the actual fuel-free alpha-quotiented outputs, including the
unsatisfiable result, whenever the occurrence inventory is unchanged
and the complete link wiring lists are permutations.

## 4. Actualisation on a structural witness quotient

`WitnessScheduleOutput.ScheduleClass` is the quotient of certified
candidate presentations by the conservative chord-schedule setoid.
`WitnessScheduleOutput.scheduleOutput` is well-defined on that
quotient: equivalent representatives provably return the **same**
`Option ResidualAlphaClass`. A witness class remains semantically
successful exactly when its certified representative is jointly
correct.

`schedule_class_eq_iff` characterises precisely what has been
identified. `different_roots_distinct_classes` proves that two
different source roots cannot be merged by this quotient.

The existing two-root regression is extended to show that candidates
with **identical alpha-residual outputs** still have **different
structural schedule classes**. Conversely, arbitrary serialisations
of the same certified chord multiset, with the root and tree fixed,
describe just one such class.

## Boundary and next question

These results distinguish three increasingly discriminating levels:

1. The **residual alpha-class**, representing mathematical output
   modulo supported variable renaming.
2. The **certified schedule class**, representing a particular root
   and tree construction with chord order quotiented out.
3. The **raw input-list position**, retaining every occurrence of a
   supplied presentation, including duplicate presentations.

The finite census currently counts level (3); it does **not** yet
compute the number of distinct level-(2) witness classes. Nor is the
level-(2) quotient necessarily the intended complete execution
identity. Different valid spanning trees and different admissible
orders for independent tree extensions may generate structurally
equivalent connected diagrams but are not identified here.

The next mathematical obligations are to prove invariance under
allowed reindexing and commuting independent *tree* extensions, to
decide which choices should count as different interactions, and to
construct and certify an exhaustive generator (or a justified
infinite semantics) before treating witness-class cardinalities
as unrestricted stellar execution multiplicities.
