# Two intermediate stars: a candidate interaction and the missing diagram invariant

**19 October 2026 — source-driven mathematical continuation, not a reconstruction of a general executor**

## Primary source and claim boundary

Boris Eng, *An exegesis of transcendental syntax*, revised HAL v2, **§51.9** (PDF p. 254), **§51.18–§51.20** (PDF pp. 259–260) and **§49.16, §49.27, §49.34–49.38** (earlier source audit). The earlier [matchability/context/execution distinction](source-matchability-vs-execution.md) and the independently compiled [SpaceToSpacePair.lean](../TranscendentalSyntax/SpaceToSpacePair.lean) are prerequisites. Author's thesis: https://hal.science/tel-04179276v2 ; see also https://engboris.refl.fr/work/phd-thesis/.

**Exact published §51.9 rule:** starting from a selected ray of an interaction-space star Ψ[i], produce outcomes by (1) fusing it with a **fresh occurrence from reference Φ**; (2) self-interacting two rays *within Ψ[i]*. This rule does **not** permit Ψ[i] to fuse with **a different already-produced Ψ[k]**. The present note considers an **explicit proposed extension**, not an overlooked existing rule.

**Source §51.18:** the intermediate interaction space after the first step includes separate stars

\[
P=[+g(X)] ,\quad Q=[-g(+g(X)),a].
\]

The thesis itself says these cannot interact under the given §51.9 transition and proposes allowing two interaction-space stars to meet as a simple possible fix for this example. It neither gives nor proves a globally correct extended transition. Source §51.19 reports difficulties using origin/occurrence tags to identify equivalent diagram histories.

## 1. Minimal proposed Ψ-to-Ψ interaction

The *proposal*, not a quote from Eng, operates on two **distinct indexed interaction-space occurrences** and one ray port in each. It requires:

1. an ordered pair of distinct occurrence identities \(p\ne q\), rather than mere structural star equality;
2. specified ray indices \(i\in I_{P}\), \(j\in I_Q\), each consumed **at most once in the resulting diagram**;
3. a compatible-polarity pair of **outer** signed constructors, with a chosen explicit, source-independent argument equation;
4. a principal solution of the one-edge argument equation in **independently scoped** variable supplies \((p,x)\) and \((q,y)\);
5. a residual star consisting of exactly the **nonconsumed** ray occurrences, with the solution applied and a declared occurrence/provenance interpretation.

This does NOT yet define a general inference rule: the key unresolved question is whether the candidate equation in (3) implements the source's intended coloured \`solution\`. The rule is an **explicitly constrained mathematical test**, not asserted to be well-defined on arbitrary subjective constellations or on α-quotients.

### Instance on §51.18

Take \(P=[+g(X_P)]\) and \(Q=[-g(+g(X_Q)),a]\), where \(X_P,X_Q\) are **different occurrence-scoped variables**. One candidate way to match the selected outer \(+g\) / \(-g\) heads is to use Appendix B's compatible-head \`Open\` idea, asking for ordinary syntactic equality of the remaining arguments:

\[
X_P\stackrel?=+g(X_Q).
\]

This problem is ordinary first-order unifiable with **principal** solution

\[
\mu(X_P)=+g(X_Q),\quad \mu(X_Q)=X_Q
\]

(and every other source variable left untouched). It contains no occurs cycle because the two occurrence scopes are distinct.

Removing the selected ray of the one-ray \(P\) and the first ray of two-ray \(Q\) leaves the **sole free neutral constant** \(a\), hence candidate output

\[
\boxed{[a]}.
\]

Since \(a\) is a ground term, **every** substitution \(\eta\) (including a different source-normalised orientation) satisfies \(\eta(a)=a\). The local *output* is therefore insensitive to the polarity-orientation ambiguity that obstructed the earlier [+g(X)] versus [g(X)] example. This does **not** make the chosen coloured witness source-canonical.

The companion Lean file [\`SpaceToSpaceCandidate.lean\`](../TranscendentalSyntax/SpaceToSpaceCandidate.lean) encodes:
- two distinct indexed intermediate star **occurrences** with different ray positions;
- the candidate **scoped** argument equation \(X_P=+g(X_Q)\);
- a **principal unifier** in the existing \`ScopedEquation.PrincipalUnifier\` interface and its universal factorisation;
- substitution invariance of the free ground ray and the indexed one-ray output \([a]\).

**CI status:** the file is claimed Lean-checked only after the current PR's corresponding build succeeds. This is *not* a mechanised §51.9 executor, graph contraction, or theorem that the proposed transition preserves actualisation.

## 2. More fundamental than this one-edge unifier: origin-occurrence provenance

The source §51.18's \(P\) and \(Q\) arise from **two different first-step matching branches** of the SAME *reference star template* \([-f(+g(X))]\):

- \(P\) follows fusion with reference \([X,+f(X)]\).
- \(Q\) follows fusion with reference \([-g(X),+f(X),a]\).

There are two very different ways one might interpret an unguarded merge of their result terms:

**A. Identify their *source occurrences*.** Then both partial computations use the **same selected original \(f\)-ray** of one original star occurrence. Unioning their two pre-existing selected links would use that port **twice**, violating the source's local ray-incidence injectivity constraint (the earlier [source diagram formalisation](../TranscendentalSyntax/DiagramIncidence.lean) represents this). This *identified-occurrence union* is **not** a valid derivation of a ray-injective source diagram.

**B. Retain two *fresh occurrences* of the same source star template.** The selected original \(f\)-rays then belong to **different occurrence identities** and need not violate incidence injectivity. However, the resulting combined history contains two copies of the same template and is a DIFFERENT diagram from interpretation A. Its correctness, remaining ray ports, actualisation and multiplicity have to be checked as a full sourced diagram—not inferred merely from the output [a].

**Crucial qualification:** the printed §51.18 configuration displays **bare stars**, not uniquely identified source occurrence histories. The fact that both branches started from one displayed reference star does **NOT** prove the source intended to identify their two *diagram occurrences*. In the indexed-constellation/diagram semantics, templates may be copied. The question is precisely which occurrence/provenance interpretation an extended Ψ-to-Ψ step would use.

Thus an unrestricted pairwise Ψ-star fusion rule is **at most a term-level exploration heuristic** until it specifies history and admissible diagram gluing. The local MGU exists, but cannot by itself prove a global, source-sound execution extension.

### Observable/multiplicity consequence

Two derivation traces may yield the same visible \([a]\) yet correspond to distinct **diagrams** and count separately in an indexed constellation. §52.3 explicitly preserves the number of output occurrences from distinct diagrams; §51.19 and §51.20 discuss duplicated traces and directional choice. A rewriting system which collapses equal \([a]\) stars into a set would risk changing the source's quantitative semantics even on this tiny fixture.

The ground-ray equality \(\eta(a)=a\) proves only the *value of a local residual*, never the **number of residual occurrences** in full execution.

## 3. A surprising observational coincidence conceals three different solvers

For the same selected pair \(P=[+g(X_P)]\), \(Q=[-g(+g(X_Q)),a]\), compare the three **different** prior source interpretations. These are **not equivalent general unification procedures**:

| Chosen interpretation | Selected equation at argument position | Witness |
| --- | --- | --- |
| **Compatible-head Open** (our selected local test) | \(X_P=+g(X_Q)\) | \(\mu_+(X_P)=+g(X_Q)\) |
| **2022 oriented opposite equation** \(r=\mathrm{op}(s)\) | \(X_P=-g(X_Q)\) | \(\mu_-(X_P)=-g(X_Q)\) |
| **Thesis's recursively erased underlying equation** | \(X_P=g(X_Q)\) | \(\mu_0(X_P)=g(X_Q)\) |

The solver outputs **different substitutions** with three **different outer constructor variants**. Yet they all leave the only free ray \(a\) unchanged, so each *locally* produces \([a]\). This is an important methodological counterexample to inferring equality of operation semantics from a single *visible outcome*. The previous §49.50 example with a surviving variable ray exposed precisely this hidden difference.

This is why the new candidate theorem *"this selected intermediate pair produces [a]"* is **considerably weaker** than *"the enlarged interaction strategy preserves full abstract actualisation"*. Global correspondence must quantify over inputs whose surviving rays contain the substituted variables; a single constant-survivor example cannot separate the three solvers.

No equivalence of the three general predicates is asserted here; the earlier [four-rule audit](polarised-unification-four-rule-audit.md) proves the contrary for simple semantic candidates.

## 4. Exact proof obligations for the next study

1. **Freshness/gluing gate:** Construct the two partial source diagrams represented by \(P\) and \(Q\) with distinct occurrence IDs and an explicit candidate new selected edge; test local incidence injectivity, connectivity and global equations. In parallel, show that identifying the two original f-port occurrences fails incidence injectivity. A raw \([a]\) result does **not** certify either.
2. **Semantic matching gate:** Compare the stage candidate \(X_P=+g(X_Q)\) with the source's §49.30 generalized-coloured \`solution\`, the opposite-normalised unifier \(X_P=-g(X_Q)\) in the 2022 definition, and the erased equation \(X_P=g(X_Q)\) of §49.27. Although all three leave \(a\) unchanged, they are *different substitutions* and may affect any other surviving ray.
3. **Trace adequacy gate:** Define when two extension traces describe one diagram up to source-equivalence, preserving **occurrence multiplicities** and avoiding repeated consumption of a port. The published §51.15 proof relies on §§49.36 and 49.38, whose source fidelity is already open; do not use it circularly as an independent justification.
4. **Execution control gate:** Do not assume the enlarged rule terminates or is confluent. Source §§51.19–51.20 and Girard II caution against that leap; assess only stated finite traces first.

**Research status:** One exact proposed local equation and its principal-solution proof are provided; the substantive unresolved question is **diagram-level provenance-safe gluing and equality of observations**, not whether [a] is syntactically obtainable.
