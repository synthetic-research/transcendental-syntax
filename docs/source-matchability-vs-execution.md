# Matchability versus contextual fusion versus interaction topology

19 October 2026 — primary-source research continuation of PR #26. This note is not a reconstruction of a new stellar calculus.

## Sources and precise scope

- Boris Eng, *An exegesis of transcendental syntax*, revised HAL v2 (2026), original uploaded thesis PDF, §§49.7–49.10 (PDF pp. 234–235), 50.4–50.8 (pp. 249–252), 51.1–51.20 (pp. 252–260), 52.1–52.6 (pp. 260–261).
- Jean-Yves Girard, [Transcendental Syntax III: Equality](https://girard.perso.math.cnrs.fr/trsy3.pdf), §§2.3–2.4, PDF pp. 5–6.
- Jean-Yves Girard, [Transcendental Syntax IV: Logic without systems](https://girard.perso.math.cnrs.fr/trsy4.pdf), author's PDF dated 2022 of work published in 2020, §§1.4–1.5 and 3.6, PDF pp. 3–4, 13.
- The earlier [Girard I–II staged-colour analysis](girard-staged-colour-erasure-source-trace.md) and the [proposed active-family solver](stage-selected-unification-semantics.md).

Source statements and their hypotheses are distinguished below from OUR algebraic deductions. In particular the labels "admissibility", "executable" and "topological control" are analytic descriptions rather than a formally named three-judgment calculus in Eng.

## 1. Three source-defined operations, NOT one

### Existential α-matchability — thesis §§49.7, 51.6

SOURCE §49.7: two polarised rays are dual/matchable when α-unifiable with the compatible-symbol relation. SOURCE §51.6: a ray identifier belongs to the matchability set only if the duality test succeeds and the union of colours at ALL depths of both rays belongs to selected set C.

This is an existential relation on rays after independent α-renaming. It does NOT select an operation-specific substitution for other rays in the same star, nor does C denote the candidate active-erasure set A invented in our earlier note.

### Contextual fusion/unification — §§51.7–51.9

SOURCE §51.7: self-interaction attempts to fuse two ray positions of ONE star, applying the solution of their equation to its surviving rays. Both selected rays here share the star's original variables. SOURCE §51.9: interacting a selected space ray either with a fresh reference-star occurrence or with another FREE ray of the SAME interaction-space star; *failed unification outcomes disappear from the interaction space*.

Therefore matchability is not itself a guarantee of a defined contextual operation. The source's actual handling of unification failure is *discard*, not a new suspended/deferred constraint type.

### Allowed transition topology — §§51.9, 51.18

The two summands in §51.9 allow (i) an interaction-space star with a new reference-constellation star and (ii) self-interaction within ONE interaction-space star. They do NOT allow a direct fusion of two DIFFERENT already-produced interaction-space stars. This is a separate restriction from whether those stars contain dual rays or whether their equation has a solution. In §51.18 Eng explicitly says that allowing space-star with space-star interaction would address his displayed example; he does not give a general adequacy theorem for that amendment.

## 2. Strongest source witness: §51.8 matchable, same-star self-interaction undefined

SOURCE: the star

\[
\varphi=[+f(X),-f(g(X))]
\]

has an UNDEFINED self-interaction between its two ray positions (§51.8).

OUR algebraic analysis of source §§49.7 and 51.7:

1. Independent α-renaming of the two rays gives \(+f(X_L)\) versus \(-f(g(X_R))\).
2. Their opposite-normalised equation \(f(X_L)=f(g(X_R))\) is solvable, e.g. \(X_L:=g(Z)\), \(X_R:=Z\); hence they are dual/matchable in the 2022-inspired existential, independently refreshed sense.
3. In the actual SAME-star fusion, the original X is shared and the argument equation is \(X=g(X)\), which has NO finite first-order term solution by the occurs check.
4. Hence *link admission* does NOT imply that *this contextual operation* is defined. Crucially, this counterexample has prefix-only coloured rays: the distinction does not depend upon internal colours or our proposed stage erasure A.

New [MatchableVsExecutable.lean](../TranscendentalSyntax/MatchableVsExecutable.lean) formalises step 2 in the existing SourceStellar predicate (independent even/odd α variable namespaces), and CI passed for the imported fixture at [commit f503b937](https://github.com/synthetic-research/transcendental-syntax/commit/f503b9377a8610d7a2b2cfa70e8eb683527113a7). The negative occurs-check is now ALSO Lean-proved in the unary (f, g) source signature: the finite structural depth argument rules out θ(X)=g(θ(X)) for every substitution, and same_star_not_unifiable translates that obstruction back to the original two-ray equation. The compiled proof is a theorem about this first-order term algebra, NOT an implementation of the complete §51.7 self-interaction datatype.

## 3. A second independent failure: §51.18 forbids a needed space-to-space interaction

SOURCE §51.18 constellation:
\[
[-f(+g(X))]+[X,+f(X)]+[-g(X),+f(X),a].
\]

After the first stage of the author's printed interactive trace, the interaction space contains BOTH

\[
[+g(X)]\qquad\text{and}\qquad[-g(+g(X)),a].
\]

The +g(X) ray may interact with a fresh star from the REFERENCE constellation; but the two *already-produced, distinct interaction-space stars* above cannot interact under the two-summand §51.9 rule.

Eng explicitly identifies the missing interaction and reports the surviving star [-g(+g(X)),a] as an incorrect leftover relative to his envisaged hyperexecution. His §51.18 suggests adding space-to-space interaction but proves no global equivalence of the amended machine.

Thus §51.18 is NOT the occurs-check failure of §51.8 and NOT repaired merely by renaming A or C. It is about permitted transition topology, traces, output multiplicity, and the survival of partial results.

§51.19 further reports that he tried recording provenance/occurrence identifiers to quotient equivalent histories, but kept full diagram structures as the workable method. Treat this as an author's reported search outcome, NOT a universal theorem that finite provenance is impossible.

## 4. Conditional correspondence theorems must not be overread

- §50.7: concrete equals abstract execution only WHEN concrete execution is defined; §50.8 notes termination/finiteness restrictions.
- §51.15: diagram-extension/interaction correspondence explicitly invokes §49.38's contraction-vs-actualisation theorem and §49.36 confluence. Since those are PRECISELY the source-fidelity gates identified in the [one-edge thesis audit](subjective-fusion-rule-disambiguation.md), §51.15 is not an independent resolution of them.
- §51.16: interactive/concrete relation is conditional on concrete execution being defined and includes redundant occurrences. §§51.17–51.18 specifically acknowledge a mismatch for the proposed interactive strategy on subjective hyperexecution.

We must not promote those conditional statements into blanket full-subjective execution correctness or Church–Rosser.

## 5. Girard III/IV: broader foundation, not a missing operational rule

Girard III §§2.3–2.4 treats terms as multiplicative propositions and equality as linear equivalence, with a discussion of functional injectivity. Those sections do not introduce our stage active-erasure A, distinguish Eng's two §51.9 summands, or give a solution to §51.18.

Girard IV §§1.4–1.5 calls constellations "designs", describes possible mergers/normalisation and testing via orthogonality. §3.6 builds testing graphs through matching/unification and distinguishes objective/subjective rays for numerical visibility. This supplies a broader *observation and testing framework*, but the inspected sections give no local generalised coloured-solution rule that would reconcile Eng §49.27, §49.50, and §51.18. Do not infer that those papers prove the proposed A-solver's adequacy.

## 6. Consequences for the current research programme

The source supplies three INDEPENDENT obstructions that should not be collapsed into one "stage-unsolvable" status:

| Distinction | Source fixture | What is established |
| --- | --- | --- |
| Existentially α-dual, contextually unsolvable | §51.8: [+f(X),-f(g(X))] | Same-star unifier requires X=g(X); undefined |
| Newly exposed internal colours | §§49.50–49.53, 51.17 | Later interaction availability changes after earlier evaluation |
| Existing space stars unable to meet | §51.18 | Original transition topology lacks Ψ-to-Ψ; its extension is not proven adequate |

Our previous candidate stage-selected equation E_A remains a SEPARATE proposal; on subjective rays we have already Lean-verified that E_A-unifiability and published opposite-ray duality imply neither one another.

**Next proof task:** Formalise the NEGATIVE finite-term occurs-check for the exact §51.8 same-star equation against SourceStellar's full-term grammar, then define a minimal and explicit *space-to-space* interaction relation and compare its observable trace to §51.18. Neither step should be called the published §51.9 relation if it extends or alters that rule. Before any execution equivalence theorem, revisit residual star identity, diagram quotient, free ports, and the §49.33 contraction issue.

**Status:** both halves of §51.8 are Lean-checked term-algebra theorems; §51.18's intermediate ray pair is separately Lean-checked in [SpaceToSpacePair.lean](../TranscendentalSyntax/SpaceToSpacePair.lean), with [both final-branch CI runs successful](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39154369219). The missing interaction-space transition is **source-stated**, not model-checked. No general subjective execution algorithm or quotient theorem is claimed.
