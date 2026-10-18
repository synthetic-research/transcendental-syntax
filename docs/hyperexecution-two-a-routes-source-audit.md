# Eng §49.51's two [a] routes: two correct diagrams, one unresolved counting theorem

**19 October 2026 · PR #26 source-fidelity gate · distinction between proved diagrams and hyperexecution**

## 1. Source statement: the two [a] occurrences are two derivation routes

Directly checked the uploaded revised thesis, Boris Eng, *An exegesis of transcendental syntax* (2026), **§§49.40–49.53** (PDF pp. 245–247), with the interactive comparison in **§§51.17–51.19** (pp. 259–260).

For

\[
\Phi=[-f(+g(X))]+[X,+f(X)]+[-g(X),+f(X),a],
\]

Eng §49.51 says the first execution has

\[
\Psi_1=[+g(X)]+[-g(+g(X)),a]
\]

and describes two separate ways to obtain the same ground star \([a]\):

- **Route A (direct):** the two intermediate stars \([+g(X)]\) and \([-g(+g(X)),a]\) interact, yielding \([a]\).
- **Route B (reinsertion):** \([+g(X)]\) interacts with an initially lost reference star \([-g(Y),+f(Y),a]\), yielding \([+f(Y),a]\); the latter can interact with another reinserted reference star \([-f(+g(Z))]\), yielding \([a]\).

Eng **§49.52** defines iterated abstract execution using a *matchability-selected* set of previously lost source stars \(\Phi'\), and §49.53 reports \(\mathrm{AEx}_C^\infty(\Phi)=\mathrm{AEx}_{\Phi,C}^2(\Phi)=[a]+[a]\). The intermediate star selections may depend on the **current stage**. Merely placing both reference stars in one larger ambient constellation is NOT yet a proof that the paper's stage-dependent \(\Phi'\) selects both simultaneously.

The interactive rule **§51.9** does not allow direct interaction of two distinct already-created Ψ-stars, which causes the discrepancy pointed out in **§51.18**. In **§51.19**, Eng reports the difficulty of deciding which derivation histories represent equivalent diagrams, and **§52.3** retains output occurrence multiplicities.

## 2. Previously verified Route A: a two-vertex g diagram

[**`DerivedStageDiagram.lean`**](../TranscendentalSyntax/DerivedStageDiagram.lean) constructs a correct connected source-style diagram over the **derived** \(\Psi_1\), *not* original \(\Phi\):

\[
\begin{array}{ccc}
[+g(X_0)]&\stackrel{g}{\longleftrightarrow}&[-g(+g(X_1)),a].
\end{array}
\]

Properties **Lean verified**:
- 2 indexed diagram vertices, 1 edge; signed source `Dual` eligibility;
- connectivity, simple ray linking, no repeated endpoint-incidence;
- 2020 and 2022 correctness;
- source-published fully erased equation \(g(X_0)=g(g(X_1))\) with principal solution \(X_0=g(X_1)\);
- **the only free port** has value \(a\), with principal actualisation \([a]\).

CI already passed twice on commit `ecda6cee` and on the last research head before this study.

## 3. Newly verified Route B: a three-vertex g-then-f chain

[**`ReinsertedChainDiagram.lean`**](../TranscendentalSyntax/ReinsertedChainDiagram.lean) constructs a source-inspired diagram in an **explicit candidate extended ambient**:

\[
\Pi=
[+g(X)]+[-g(+g(X)),a]
+[-g(Y),+f(Y),a]+[-f(+g(Z))].
\]

This ambient includes the two reported intermediate stars plus two reinsertable source templates. **This is our comparison ambient, not an asserted formula for Eng's actual selected \(\Phi'\) at every iteration.**

The chain uses only three of the four available indexed star occurrences:

\[
[+g(X_0)]\ \stackrel{g}{\longleftrightarrow}\
[-g(Y_1),+f(Y_1),a]\
\stackrel{f}{\longleftrightarrow}\
[-f(+g(Z_2))].
\]

The unused intermediate star \([-g(+g(X)),a]\) remains available to **other diagrams**, notably Route A; it is *not a vertex in this connected Route B diagram*. The graph has **three vertices, two edges** and two separately indexed selected ports on the central three-ray star, positions \(0\) and \(1\). Hence there is no port reused by the \(g\)-edge and \(f\)-edge.

The selected diagram has the **source-published fully erased** ordinary equation problem

\[
g(X_0)=g(Y_1),
\qquad
f(Y_1)=f(g(Z_2)).
\]

A simultaneous **principal** unifier is

\[
\boxed{\mu(X_0)=g(Z_2),\quad\mu(Y_1)=g(Z_2),\quad\mu(Z_2)=Z_2}.
\]

The new Lean module verifies (subject to final CI for any later edits):
- the original signed rays are existentially `Dual` after independent α-scoping;
- the graph is connected and the g/f endpoint ports have no repeated incidence;
- `chainIncidenceInjective`, both 2020/2022 correctness conditions and the complete *two-edge principal solution*;
- `aFree` and `onlyFreePort`: the **only free port** is the third-reference star's \(a\) at index \((1,2)\);
- exact witnessed principal actualisation \([a]\).

This is stronger than the earlier term-level two-edge calculation. It is a proper correct `DiagramOver` with explicit star/edge identities and exactly one ground output, though constructed over the comparison constellation \(\Pi\), not certified as a specific output of Eng §49.52.

## 4. What 'two routes' does and does not count

The two constructed graph *shapes* are different **over the same explicitly specified comparison constellation \(\Pi\)**. Route A has **2 vertices, 1 edge**; Route B has **3 vertices, 2 edges**. The additional Lean theorems `distinctGraphShapes`, `noDiagramIso`, and **`distinctSourceDiagramClasses`** establish **both** the differing vertex/edge counts **and inequality in the actual source-diagram quotient** of the common comparison constellation. Hence these are two inequivalent correct diagram classes, not only visually distinct graph drawings. What remains separate is their membership and exact counting under the source's §49.52 **stage-dependent** execution.

**Lean-proven lower bound over the comparison constellation:** the two explicit 2020/2022-correct diagrams are inequivalent in the repository's full `SourceDiagram` quotient, each has **exactly one free a-port**, and each has a source-style principal actualisation of `[a]`. Therefore this comparison ambient contains **at least two distinct correct quotient-diagram witnesses for the visible ground result a**. This lower bound is not yet a theorem about the actual source iteration's selected/saturated diagram family.

The formal proof of **exactly two output occurrences in Eng's hyperexecution** requires MORE:
1. **The common-ambient comparison is now constructed, but its source-stage selection is not.** The updated [`ReinsertedChainDiagram.lean`](../TranscendentalSyntax/ReinsertedChainDiagram.lean) includes \(\delta_{\mathrm{direct}}\) and \(\delta_{\mathrm{chain}}\) BOTH over the same proposed comparison constellation \(\Pi\). It proves each source-inspired diagram is 2020/2022 correct and has a principal actualisation of \([a]\), and proves their graph *vertex and edge counts differ*. However, membership in one *actual* \(\mathrm{CSatDiags}_C(\Gamma)\) still requires showing that §49.52's stage-dependent \(\Phi'\)-selection produces the specified \(\Gamma=\Pi\) in an allowed order; our \(\Pi\) intentionally includes both reinsertable templates simultaneously to compare histories, not to assert the paper selects them at once.
2. **Stage history and provenance:** reinserted source-template occurrences need uniquely tracked *copy identities*, not just template labels; original and generated ports must be tied to their particular parent derivation. In particular our earlier f-stage output \(+g\) was obtained using a **candidate coloured argument equation**, not proved by the thesis's recursively erased one.
3. **Saturation and exhaustive enumeration:** both diagrams have only the neutral ground \(a\) free (now **uniqueness-proved in Lean**), which supports an *edge-addition maximality* argument, but the precise source `SatDiags_C` index family and all possible correct diagrams of \(\Pi\) are not mechanically enumerated. In particular, two **inequivalent** correct quotient classes are proved as an explicit lower bound, not that exactly two classes exist in §49.52's chosen hyperexecution.
4. **Quantitative projection:** \([a]+[a]\) means *two indexed occurrences*, NOT one set element \(a\). Need a multiplicity-preserving theorem mapping inequivalent diagrams/histories into distinct execution output indices and quotienting only legitimate equivalences.

**Mathematical progress is real but local:** both routes now admit verified correct diagram witnesses OVER ONE SHARED COMPARISON SOURCE, have principal actualisation of \([a]\), and differ by graph vertex and edge counts. The new chain uses proper graph/port machinery rather than an asserted star-to-star matcher. **The remaining theorem is a diagram/history enumeration and stage-transport theorem.**

## 5. Source-dependent caveats that remain unchanged

- Eng §49.27's *full recursive erasure* and §49.50's subjective positive-colour exposure remain unreconciled. This study's downstream diagrams use the printed erased equations and do not assert the first-stage machine reproduces \(\Psi_1\).
- The source §49.16 unusual numerical-index condition is not declared resolved: the existing typed repository correctly distinguishes full occurrence ports even if local numerical positions coincide across **different vertices**; this must not be silently equated with literal source wording.
- Source §§49.36–49.38 contraction versus actualisation correspondences are still under audit; neither diagram theorem appeals to them.
- No termination or confluence theorem for general hyperexecution follows, and §49.60–49.61 explicitly reports that hyperexecution need not stabilize.

**Next mathematically discriminating test:** The common-ambient comparison has been constructed and **source-diagram quotient inequality is proved**. Next formally examine **the iterated stage selection**: represent §49.52's matchability-selected \(\Phi'\) and show whether the two diagrams arise at allowed stages, preserving full history/provenance and **exactly two** source output indices. We cannot conclude that merely from two witnesses over an invented superset.


**Verification update:** The final quotient-level inequality theorem and unique-free-port checks were successfully compiled in both [Lean CI runs on `33cbacaf`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39157851965). No general iteration adequacy or source-exhaustiveness theorem is attributed to this result.
