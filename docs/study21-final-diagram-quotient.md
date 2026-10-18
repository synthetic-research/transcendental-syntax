# Study 21 — Actualisation on completed labelled-diagram classes

## Motivation and verified boundary

The certified chord-schedule quotient in
[the preceding study](study21-witness-schedule-equivalence.md)
identifies presentations that share the same root and ordered
spanning-tree construction but differ only by a permutation of
certified internal chords. That is a sound but deliberately
conservative equivalence of histories.

This study formalises a **different** notion: observational identity
of the *completed labelled diagram*, independently of how it was
constructed. It must not be silently interpreted as the intended
identity or multiplicity of stellar executions.

## 1. The new relation

For structurally certified candidates `a` and `b`, let
`D(a)` and `D(b)` be their completed diagrams. Define

```text
a ≈final b  iff
  D(a).instances = D(b).instances
  and
  D(a).wiring.Perm D(b).wiring
```

Here `List.Perm` compares the *entire multiset* of oriented links,
not just the predicate stating whether an edge occurs. This does not
identify reversed endpoints or differently numbered occurrences.

`FinalDiagramClass` proves reflexivity, symmetry and transitivity
and constructs the corresponding quotient of certified candidates.

## 2. A factored, executable result

`equivalent_output` applies the previously established
`AlphaOutputPermutation.actualiseAlpha_eq_of_perm` to show that
the fuel-free alpha-actualisation is invariant under this relation.
The quotient-level function `actualise` is therefore well-defined.

`actualise_some_iff_correct` proves that a representative produces
a result exactly when its well-formed compiled link constraints are
jointly correct.

Every certified chord-schedule equivalence implies final-diagram
equivalence, established by `schedule_equivalent`. Hence there is
a canonical map

```text
ScheduleClass -> DiagramClass
```

and the theorem `actualise_fromSchedule` shows that actualisation
commutes with that map.

The result is a **factorisation of an already machine-checked
observation**, rather than a new claim about the whole Eng–Seiller
execution relation.

## 3. Why this does not solve execution-witness multiplicity

The three identity levels must stay distinct:

1. **Mathematical output** — residual alpha-equivalence class.
2. **Final labelled diagram** — fixed occurrence inventory and link multiset.
3. **Certified schedule** — root and ordered spanning-tree history,
   with internal chord ordering ignored.

There is a canonical forgetful map from (3) to (2) and from (2) to
(1), but nothing proved here establishes that these maps preserve
multiplicities, are injective, or define a faithful account of the
original execution witnesses.

In particular, a legitimate semantic theory might distinguish two
histories with the same final labelled diagram, or might identify
diagrams that differ only by fresh-occurrence renaming. The current
finite quotient does neither of those things automatically.

## 4. Next falsifiable obligations

- **Occurrence equivariance.** Prove soundness of renaming the
  *indices of the occurrences* in both the template inventory and
  every port of every link. This requires transport of occurrence-
  local first-order substitutions, not merely syntactic edge renaming.
- **Tree-history permutations.** Compare two certified independent
  external extensions. Their output occurrence indices change when
  their discovery order is swapped; the desired theorem therefore
  combines schedule commutation with occurrence equivariance.
- **A cycle regression.** Supply one connected graph with two
  distinct valid spanning trees and prove that their completed diagrams
  coincide after the required reindexing. Check actualisation, then
  keep the question of their witness multiplicity separate.
- **Saturation and completeness.** Neither this quotient nor the
  supplied finite witness census proves exhaustive enumeration of
  *all* structural extensions, connected saturated diagrams or
  unrestricted stellar execution histories.

These are prerequisites to attaching a theorem about unrestricted
stellar witness counts to any finite quotient census.
