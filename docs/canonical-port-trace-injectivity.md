# Canonical port trace injectivity after PR #41

The remaining source-fidelity obstruction in issue #30 concerns **ports**, not
unification or coloured term values. A ray may be repeated literally at
distinct positions in a star. Hence a proof that a chosen canonical residual
ray has the right term says nothing by itself about where its edge is
attached.

`CanonicalPortTraceInjectivity.lean` separates two genuine source
inventories (without looking at any terms):

- For a selected **non-loop**, `NonloopCanonicalSourcePort` is the disjoint
  union of all ports on untouched graph occurrences and the canonical
  `FusedStarPositions` of the two selected stars. Its
  `nonloopSourcePortOriginal` map is proved **injective**. The
  fused/fused case invokes `fusedStarOriginalPort_injective` and requires
  the selected endpoints to be distinct; the untouched/fused cross
  cases contradict the original graph-vertex inequalities.
- For a selected **self-loop**, `LoopCanonicalSourcePort` uses ports on
  untouched occurrences and `LoopFusedPositions` of the one original
  source star after its two different consumed positions were removed.
  Its `loopSourcePortOriginal` map is likewise **injective**, by
  `loopFusedOriginalPort_injective` and untouched-vertex disjointness.

The result prevents conflating occurrences when source templates repeat,
parallel old edges become loops, or distinct ray positions contain
identical terms.

## Remaining proof gate

This proves the combinatorial **candidate new-port inventory** is
faithfully traced to old occurrences. It is *not yet* the theorem that
the numerical port of `canonicalValueCertifiedRetainedRay` lies at
that candidate inventory's prescribed index. In PR #41 that ray is
selected via `Classical.choose` from an existential certifying its
**value**, without certifying its **finite position**. To construct
`CanonicalObjectivePortReflection` rather than assuming it, we must
(1) make the candidate indexed source ray a first-class witness with
the precise finite port trace; (2) prove the numerical contraction
vertex and star-position map agrees with that witness; and
(3) combine injectivity across all edge-end incidences. Equality of
source ray *values* cannot replace any of these steps.

Only then can we remove the final conditional field from the 2022
objective/prefix-only `PresentedDiagram` reconstruction. Also the
candidate occurrence-expanded source index policy has not been proved
to be the source's literal thesis §49.33 update.
