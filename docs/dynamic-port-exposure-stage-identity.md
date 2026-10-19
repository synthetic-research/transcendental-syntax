# A stage transition that creates a new polarised dependency at an existing port

**19 October 2026. Source-first research note; a verified candidate mathematical transition, NOT a new canonical stellar executor.**

## Primary-source boundary

Primary text: Eng, *An exegesis of transcendental syntax*, 2026 revised thesis, §§49.50–49.53 (PDF pp. 246–247); §§51.3–51.9 (pp. 253–255); §§51.17–51.20 (pp. 259–260); §52.3 (p. 260), https://hal.science/tel-04179276v2 .

Section 49.50 describes the selected interaction

\[
[-f(+g(X))]+[Y,+f(Y)]\longrightarrow[+g(X)]
\]

and calls the precedence of the f-interaction over subsequent g-communication **synchronisation**. Sections 49.51–49.53 explain why the original *fixed* dependency graph does not contain the subsequently exposed g-link, and report the first execution stage of

\[
\Phi=[-f(+g(X))]+[Y,+f(Y)]+[-g(Z),+f(Z),a]
\]

as \([+g(X)]+[-g(+g(X)),a]\), with a later hyperexecution outcome \([a]+[a]\). Section 51.18 describes a related interactive trace; §51.9 does not permit the two newly produced interaction-space stars to interact directly. Sections 51.19–51.20 and 52.3 warn that diagram history, trace duplication and indexed multiplicity matter.

**The non-reconciliation remains:** thesis §49.27's published fully recursively erased equation for this selected f-link has an ordinary solution yielding *neutral* g, not positive +g. The local rule in this study deliberately uses the **explicit candidate coloured argument equation** \(Y_R=+g(X_L)\) to reproduce the author's example. It is not silently attributed to §49.27, §49.30, or §49.34. See [prior one-edge source audit](subjective-fusion-rule-disambiguation.md).

## Lean result 1: a principal candidate local f-step

[DynamicPortExposure.lean](../TranscendentalSyntax/DynamicPortExposure.lean) uses the pre-existing SourceStellar signature, term, occurrence-scoped substitution, principal-unifier, and ray-duality interfaces. It proves:

- The original selected f-rays are existentially dual: theorem 'initial_f_rays_matchable'.
- The **candidate** scoped ordinary equation \(Y_R=+g(X_L)\) has a **principal** unifier \(\mu_f\) with \(\mu_f(Y_R)=+g(X_L)\); all its other unifiers factor through this one: declaration 'firstPrincipal'.
- Applying \(\mu_f\) to the original free ray \(Y_R\) changes its value to positive \(+g(X_L)\), while the ray's source-template and original-position labels remain unchanged: 'before_is_neutral', 'after_is_positive_g', 'original_port_stable', 'polarity_is_new'.
- The original neutral ray has no source-dual g-dependency for **any** selected colour set C, but the exposed positive g-ray is α-dual to the relevant negative g-ray: 'before_no_g_dependency', 'after_g_dependency'.

The first-stage choice is **not a theorem that this is the unique source-authorised coloured unifier**. The earlier source comparison proves the distinction among coloured argument matching, opposite-normalised matching and full recursive underlying matching.

## Lean result 2: a numbered state that consumes ports

The same module also defines a deliberately minimal finite **port state**, not a source diagram. A state contains a stage number, a stable family of source-template indices, original ray positions and a partial map from port IDs to occurrence-scoped terms.

The proposed 'PortStage.advance' transition takes (i) a set of ports to consume and (ii) a mathematical substitution; it increments the stage number, removes exactly the selected ports, substitutes into every remaining port value and **does not alter the port IDs or their source labels**.

General theorems 'advance_template', 'advance_position', 'advance_consumed', and 'advance_survivor' prove those invariants for any finite or infinite port-index type.

An exact three-port instance models the first f-step:

| Stable port ID | Original source template / ray position | Before | After |
| --- | --- | --- | --- |
| 0 | (0,0) | -f(+g(X_L)) | consumed |
| 1 | (1,0) | Y_R | +g(X_L) |
| 2 | (1,1) | +f(Y_R) | consumed |

Its numbered-state and residual proofs are 'afterF_stage_is_one', 'afterF_consumed_left', 'afterF_consumed_right', 'afterF_exposed_survivor', and 'afterF_survivor_identity'. **A new matchable ray VALUE does not require inventing a new port ID**: its polarity can emerge through substitution at a still-live, pre-existing free port.

This operation is still a **port-level mathematical transition**, not a typed graph/diagram rewrite. Stable source-template labels are not unique copy/diagram-history identifiers.

## Lean result 3: both branches of the thesis's first interaction stage

The development constructs the indexed **three-source-star reference constellation**, together with **two independently represented alternative first f-interactions**:

1. Using reference star (1) with the original negative-f source yields the one-ray result \([+g(X)]\). The residual positive g descends from its originally neutral source port (1,0).
2. Using reference star (2) with the original negative-f source yields \([-g(+g(X)),a]\). The source ray \(-g(Z)\) has acquired a nested positive g, while ground a is unchanged at source port (2,2).

The distinct indexed families are 'firstBranch : Fin 1 → OriginPort' and 'secondBranch : Fin 2 → OriginPort'; their values and source-template labels are proved. 'third_g_becomes_nested' verifies the second branch's subjective term; 'third_ground_value_stable' verifies the neutral survivor; 'firstStage_rays_matchable' verifies the new rays are α-dual **after** the two f-interaction branches.

**Crucial scope:** These are **two branches**, not one merged original dependency diagram. The same reference template \([-f(+g(X))]\) occurs in the two alternative computations; any attempt to compose their histories must explicitly say which fresh occurrences were used. Neither branch index nor source-template label identifies a complete partial diagram. The code has not proved these are *all* saturated first-stage diagrams, nor has it proved the later \([a]+[a]\) output multiplicity.

## The strengthened mathematical interpretation

The earlier [SpaceToSpaceCandidate.lean](../TranscendentalSyntax/SpaceToSpaceCandidate.lean) proved that a link from originally neutral X to a negative g-ray is impossible in **the unchanged original source dependency graph**, even with extra copies of original reference templates. The new theorem now identifies an explicit principal **candidate stage transition** which changes that very port's value into an eligible positive g-ray. It thus bridges the *absence of an original edge* and the *emergence of a possible next-stage edge*.

The source distinction should not be collapsed:

- **source/template and original port index**: stable labels;
- **occurrence-scoped variables**: fresh per branch and local unification attempt;
- **live port/value**: can be consumed or undergo substitution, exposing new colours;
- **complete diagram history/incidence and trace multiplicity**: NOT reconstructed merely by these labels.

The primary source §49.52 uses **iterated abstract execution**, not our new port-state representation. The theorem is a candidate *mathematical explanation* of its local unlocking phenomenon, not an equality of the two constructions.

## Next diagram-level proof obligation

Construct a genuine stage-indexed **occurrence graph**
\[
G_n=(V_n,E_n,\operatorname{port}_n,
 \operatorname{occurrence}_n,\operatorname{eq}_n,\operatorname{free}_n)
\]
with a typed transition \(G_n\to G_{n+1}\) that admits a newly exposed g-edge only when its *current-stage* endpoints are dual, tracks fresh source occurrences and proves local port-incidence injectivity. Its solution transport and actualisation must be defined independently of Eng's still-audited §49.37/§49.38 correspondence, and it must preserve distinct diagram-output occurrences.

**Not established:** a source-canonical coloured solver; a complete graph rewrite; a noncircular hyperexecution adequacy theorem; termination, confluence, or a new product architecture.

**Verification:** Lean theorems about the candidate stages, source labels, and two branches are compiler checked on the successful PR code head. No use of the closed FiniteModel experiment.
