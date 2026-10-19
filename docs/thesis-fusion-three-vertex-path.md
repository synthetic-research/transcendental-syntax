# Source-fidelity test: a three-vertex path obstructs coloured residual links

> **LATEST RESEARCH CORRECTION (19 October 2026; supersedes earlier E/P/H classification):** See [the corrected unification/orientation audit](subjective-fusion-rule-disambiguation.md). Eng's Appendix B.2.1 *Open* rule for compatible heads computes the thesis's §49.50 output `+g(X)`; no third independent head-only calculus is needed. The two **orientations** `r=op(s)` and `s=op(r)` give distinct substitutions on the selected one-edge fixture, because `op(θ(t)) ≠ θ(op(t))` for coloured variable images. The one-edge pointwise-compatible **post-substitution** witness instead gives `-g(X)`. Source duality's existential symmetry does not make those chosen MGUs interchangeable. Any counterexample here is **operation-relative** and does not by itself refute Eng's intended thesis contraction. 


> **IMPORTANT LATER SOURCE CORRECTION (19 October 2026):** Before treating the path as a claim against Eng's **thesis**, read [the one-edge subjective fusion disambiguation](subjective-fusion-rule-disambiguation.md). Thesis §49.50 explicitly exposes `+g(X)` when fusing `[-f(+g(X))]` with `[Y,+f(Y)]`, whereas **2022 erased unification produces `g(X)` and pointwise opposite-ray unification produces `-g(X)`**. Those three operations diverge for subjective rays. Consequently the path here demonstrates a **conditional erased-MGU fusion obstruction**, **not a verified counterexample to the thesis's intended coloured fusion rule**. In particular the strong path's surviving link is dual under the pointwise opposite-witness substitution `X↦+g`, although it is nondual under erased substitution `X↦g`. Source §§49.30/49.34/49.50 still need reconciliation.


**19 October 2026 · primary-source mathematical audit; no new Lean theorem claimed.**

## Evidential status

Directly inspected: Eng, *An exegesis of transcendental syntax*, **2026 HAL v2**, uploaded 443-page typeset PDF, especially PDF pp. 229–231, 234, 236–243, 396–400; and Eng–Seiller, *Multiplicative linear logic from a resolution-based tile system* (2022), pp. 8, 11–16 (Definitions 2.2, 2.11, 2.16, 2.21–2.23). The 2022 paper is public: https://arxiv.org/pdf/2207.08465 . The thesis: https://hal.science/tel-04179276v2 .

This note is an **independent pencil-and-paper source comparison**, strengthening the earlier *source-inspired Lean-model* counterexample in [#23](principal-duality-counterexample.md). It is **not** a claim of a Lean-verified new fixture or of formal refutation of the published thesis: a crucial generalized-α-unification interpretation remains unsettled (§5 below).

## 1. A path avoiding the original example's two biggest ambiguities

Let `g` be a neutral nullary function symbol, with distinct **polarised** symbols `+g` and `−g` having the same underlying base. Let `f,h` be distinct neutral unary bases, each with both polarities. These are admitted by the thesis's §48.2 polarised signature and §48.6–§48.9 general subjective-ray grammar (PDF pp. 229–231), and by the 2022 Definition 2.2 ray language.

Use **three distinct source-star template indices**, with independent diagram-vertex scopes:

- source star `A`, index `i_A`: positions `0:+f(X)`, `1:+h(X)`, `2:g`;
- source star `B`, index `i_B`: positions `0:g`, `1:−f(g)`;
- source star `C`, index `i_C`: position `0:−h(−g)`.

The source diagram has three vertices `a,b,c` and **two edges forming a path** `b—[e_f]—a—[e_h]—c`. Its fixed source labels are:

- `e_f` pairs `(a,0)` with `(b,1)` (selected first);
- `e_h` pairs `(a,1)` with `(c,0)` (retained).

All polarised symbols appearing in the edges are selected: `C_sel=F+∪F−`. Every vertex uses a distinct ray position for each incident edge; the two positions on opposite ends of **each** edge are numerically distinct (`0 ≠ 1`, `1 ≠ 0`). There are no initial self-loops, no parallel edges, no ray reuse, and no repeated source-star template labels. Thus the evident graph/incidence conditions in thesis §49.16 (PDF pp. 236–237) and 2022 Definition 2.16's simple ray-link condition are satisfied **provided the original pairs count as dual**.

The two standalone neutral `g` rays are globally incapable of connecting via selected polarised compatibility; thus there are free rays even according to the thesis §49.21 global dependency-degree expression. In particular this test does **not** rely on the disputed equality of global and diagram-local free-port definitions.

## 2. Individual link formation versus joint underlying correctness

**Under the opposite-term definition directly printed in the 2022 paper (Definition 2.11):**

- `+f(X)` versus `−f(g)` is dual: `op(−f(g))=+f(g)`; take `X↦g`.
- `+h(X)` versus `−h(−g)` is individually dual: `op(−h(−g))=+h(+g)`; take `X↦+g`.

The witnesses are separate per link, as dependency-graph membership is tested edge by edge. Neither source definition of a **diagram** explicitly demands **one common coloured substitution** witnessing all its edges.

By thesis §49.27 (PDF p. 239) and 2022 Definition 2.21 (paper p. 14), **underlying equations erase all polarities** and apply occurrence-scoped variable renaming. Here they are

`eq(e_f): f(X_a)=f(g)`, and `eq(e_h): h(X_a)=h(g)`.

Both are solved simultaneously by `θ(X_a)=g`. Therefore the diagram is **correct** under thesis §49.34 and 2022 Definition 2.23; the selected equation has the ordinary **principal** unifier `θ_f={X_a↦g}`.

## 3. The first contraction would have to retain a nondual edge

Apply the local star-merging rule of thesis §49.30 / 2022 Definition 2.22 to `e_f`, consuming `+f(X_a)` and `−f(g)`. Applying `θ_f` to all the surviving coloured rays gives a fused star at a fresh vertex `w` whose ray inventory is, up to positions/permutation:

`[+h(g), g, g]`.

The separate source star `C` stays `[−h(−g)]`. Thesis §49.33's **distinct-vertex contraction branch** redirects the retained edge `e_h` from `a—c` to **`w—c`**. This is again a two-vertex path fragment, **not a self-loop**.

But `+h(g)` and `−h(−g)` **are not dual** under 2022 Definition 2.11: after opposite on the second ray, this would require syntactically unifying neutral ground `g` with positive ground `+g`, which is impossible. Equivalently, under the thesis's intended *pointwise symbol-compatibility* relation (§48.2), neutral `g` is incompatible with negative `−g`.

Thus, if the first fusion's local substitution/ray deletion is as stated and the surviving graph edge is retained as §49.33 specifies, **there is no source dependency-graph edge to which `e_h` can map.** Merely renumbering ray positions or adding a fresh source-template index cannot change that incompatibility.

The point is not simply that the two different coloured initial witnesses cannot be combined. The source's **globally solvable colour-erased problem** allows a principal substitution which invalidates one previously permitted **coloured** edge. No choice of `θ_f` avoids this: its restriction to `X_a` is forced to the ground `g`.

### Why this test is stronger than #23's two-vertex fixture

The original #23 test contracts one edge of a **two-vertex, two-parallel-edge** diagram, making the retained edge into a **self-loop**. Its fidelity may therefore be blocked by §49.16's ambiguous self-loop incidence rule. Here the retained edge remains **between two distinct vertices**. Moreover, all three original source-template indices are distinct and the contracted templates have no other unaffected diagram occurrences, so the repeated-template stranding problem does not arise in this test. A fresh fused-template index still needs to be **adjoined** to the constellation domain; the text of §49.33 omits that insertion (see separate [thesis audit](thesis-2023-fusion-audit.md)), but adjoining it does not create a missing duality edge.

## 4. Source statements supported, and the precise potential consequence

| Source clause | What this test uses | Proof status |
| --- | --- | --- |
| 2022 Def. 2.2; thesis §§48.2, 48.6–48.9 | Nested polarities, neutral and polarised `g` as distinct constructors | Directly source-supported |
| 2022 Def. 2.11 | Opposite-ray unification for the *original* two links and failure after fusion | Direct algebraic calculation from the printed definition |
| 2022 Def. 2.16; thesis §49.16 | Connected path, injective occurrence-ray use, distinct selected endpoint positions | Direct finite combinatorial check, **conditional on original link duality in the thesis's own sense** |
| 2022 Def. 2.21 / thesis §49.27 | Jointly solved **colour-erased** equation problem | Direct algebraic calculation |
| 2022 Defs. 2.22–2.23 / thesis §§49.30,49.33–49.34 | Selected MGU, fused star, retained edge, source correctness | Conditional source-rule calculation; complete construction of a source-valid contracted diagram is **precisely what fails** |
| Thesis §§49.35–49.38 | Correct diagrams claimed to contract and agree with actualisation | **Not declared refuted**: generalized α-unifiability and source convention bridge below must first be formalized |

As written, the graph part of §49.33 has no evident opportunity to replace `e_h` by a different edge or inject an additional coloured coherence premise. Such a change could make a coherent alternative calculus, but it would have to be stated and justified independently.

## 5. Additional prerequisite discovered: the thesis's use of generalized α-unification

The thesis source provides **three distinct presentations** that should not be silently identified:

1. **§48.2:** `c ¨ d` holds when the *underlying function symbols* agree and their polarities are **both neutral or opposite signed**. In particular, `+f ¨ −f` but `g ¨ −g` is false.
2. **§49.7:** duality means `α`-unifiability of rays *using this compatibility relation*. §49.9 declares `+c(X)` dual to `−c(0)`.
3. **Appendix B.1:** §B.1.9 defines a solution of an equation by ordinary syntactic **`θt=θu`**. §B.1.12 defines α-unification using that notion. However, **§B.1.3 expressly assumes `f ¨ g ⇔ f=g` 'in this appendix'**; this is a scope restriction, so a claim that the Appendix's correctness theorem is itself inconsistent would be **incorrect**. In §B.2.1 the `Open` step is written for `f ¨ g`, potentially more general than the appendix's proof context.

This yields an **unproved semantic bridge**: how exactly do §B.1.12's syntactic substitutions/term equality and the source's **non-equality polarised compatibility** combine to validate §49.7's declared examples and define the selected fusion unifier? An intended interpretation is *unify against the pointwise opposite of one ray*, as made explicit in the 2022 Definition 2.11. Under that interpretation the fixed path is admissible and exhibits the residual obstruction. But this proposed equivalence has not been proved for the full subjective-ray language, and the §49.30 formula writes a selected coloured-ray equation without the explicit `⌊·⌋` present in §49.27.

**Status conclusion:** The source **directly** supports the counterexample to **2022-style opposite-ray residual duality**, and the thesis's first-step local substituted rays independently exhibit the same symbol incompatibility. The strongest statement about *Eng's §49.35–49.38* remains **conditional on resolving the §B.1.12/§49.7 compatibility-unification interpretation**, rather than an established false theorem. This is the first next mathematical definition to settle, even before implementing graph contraction.

## 6. Contemporary implementation is corroboration, not a substitute for the paper

Boris Eng's public [Stellogen kernel specification](https://github.com/engboris/stellogen/blob/master/KERNEL.md), Part I §§1.2 and 1.6 (retrieved 19 October 2026), explicitly describes duality **pointwise at every depth**, including an example in which `(+f (+g a))` matches `(-f (-g a))` but does not match `(-f (+g a))`. It also describes **dynamic** fusion of currently dual eligible rays, unlike precommitting to a diagram of individually dual edges and then asking every link to remain valid after one erased-equation step.

This supports the *relevance* of the polarity-sensitive distinction, but it is a **different, evolving implementation language**, not a historical definition of the thesis's diagram semantics and not evidence that the published proof goes through.

## 7. Next research step — precise and falsifiable

1. **Extract a formal definition of α-unification on compatible heads** faithful to *both* the thesis's §49.7 and Appendix B, distinguishing syntactic term equality, pointwise compatibility, and the 2022 opposite-ray equation. Prove or disprove their equivalence **on the fixed rays first**; do not propose general equivalence prematurely.
2. Once original-edge membership is settled, write out the entire path's §49.16 graph homomorphism and the proposed §49.33 target in mathematics, including its fresh source-template insertion. The retained edge either has a valid dependency edge or it does not.
3. If it does not, inspect whether §49.35's proof incorrectly infers **preserved diagram formation** from **uncoloured solvability**, or whether a specific implicit premise was omitted from our construction. Record a small source-specific negative or corrected theorem, **without inserting new admission criteria ad hoc**.
4. Keep the distinct open questions of [post-#23 research ledger (PR #25)](https://github.com/synthetic-research/transcendental-syntax/pull/25) on the research agenda: template/global free rays, α-quotient, execution/observation and logical adequacy. The three-vertex fixture isolates Gate H; it does not settle the rest.

**No finite-model revival. No direct modification to the source Lean calculus in this note.**


## 8. A sharpened answer to the α-unification gate (direct primary-text cross-check)

**Thesis §B.1.7, PDF p. 397:** a renaming is explicitly a **bijective** variable-to-variable substitution. Thus the thesis itself resolves the *renaming* ambiguity of the less careful 2022 Notation 2.4 / Appendix A. This closes **only the thesis-version part of Gate B**; it does not show the 2022 paper's unrestricted 'renaming' denotes the same quotient.

**Thesis §§B.1.9, B.1.12 versus §§48.2, 49.7–49.9, PDF pp. 229, 234, 397–398:** literal syntactic `θt=θu` is not generalized compatible-symbol unification. A purely syntactic equation `+f(X)=−f(g)` has **no** solution because substitutions cannot alter its outer function symbol, yet §49.9 explicitly accepts `+c(X)` against `−c(0)` as dual, and §48.2 declares opposite-signed equal-base symbols compatible. §B.1.3 declares equality-only compatibility **within the appendix**, so this is a missing generalization/notation bridge, **not proof that the appendix's original first-order algorithm is wrong**.

Two potential mathematically coherent completions are:

1. **Compatible-head unification (a proposed extension of the thesis).** Rename two rays apart and seek a substitution such that their substituted term trees have the same arities and *compatible* heads recursively, using §48.2's opposite-or-both-neutral condition. This is a proposed definition; the thesis does not explicitly write a replacement for §B.1.9's equality-of-terms clause.
2. **Opposite-normalized unification (printed 2022 Definition 2.11).** Rename apart and solve the syntactic equation `r=op(r′)`. The 2022 source is unequivocal about this mathematical judgment.

**Complete verdict on the fixed three edge-pairs, under both readings:**

| Pair | Compatible-head completion | Opposite-normalized 2022 definition |
| --- | --- | --- |
| `+f(X)` and `−f(g)` | Yes: `X↦g` | Yes: `X↦g` |
| `+h(X)` and `−h(−g)` | Yes: `X↦+g` | Yes: `X↦+g` |
| `+h(g)` and `−h(−g)` | **No**: inner neutral `g` is incompatible with `−g` | **No**: `g` is not syntactically equal to `+g` |

Since the failed residual pair is **ground**, no issues of variable renaming, substitution order, or α-scoping can change its outcome. This establishes agreement of these two readings *on this particular test*, **not general equivalence across subjective rays**.

**Decision for #23's Gate H:** the source-algebraic compatibility question on the fixed original and residual pairs is answered under two independently motivated semantics. The residual is nondual under either. What remains unproved about the **thesis as published** is that its undefined generalized substitution/unification equality agrees with the proposed compatible-head completion for all of §49.33. The unconditional **2022** obstruction, however, uses the paper's *explicit* definition and is stronger than a mere model-specific warning.

## 9. Positive boundary: why objective rays are different

The 2022 paper, PDF p. 9 (immediately after Definition 2.2), specifically says that **only rays with colours as a prefix will be used in that paper** while keeping internally coloured rays in the general grammar for future work. Eng's thesis §48.7 calls a head-coloured ray with only uncoloured subterms **objective**; §48.10 separately classifies stars. Our path is **outside that objective-only fragment** because `−h(−g)` has an internal colour.

**Proposed restricted stability lemma (mathematical argument; not yet Lean formalized or a cited theorem).** Consider a finite correct diagram in which every selected-link ray is an objective, head-polarized ray, with no colours below the head. Assume:

- two original linked heads are complementary signed forms of the **same** neutral base, and **all** linked ray arguments are uncoloured terms;
- the selected erased equation has a principal unifier `θ` **over the uncoloured term language**, and a full solution `σ` of the erased diagram problem factors through `θ`;
- the distinct surviving edge ends/ports have been transported without collision; this is **a separate structural hypothesis**, not a consequence of the algebra alone.

For any surviving edge, objective duality means its two opposite-colored heads match and its uncoloured argument tuples are unifiable. The original global erased solution `σ` witnesses simultaneous equality of its argument tuples. Principal factorization `σ=ρ∘θ` therefore yields an unifier `ρ` of the *residual uncoloured argument equations*. Because `θ` uses only neutral symbols and variables, substituted surviving rays stay objective and have the same complementary outer colours. By first-order unification of the uncoloured arguments, they remain dual. No coloured-versus-neutral nested conflict can arise.

This proves an **algebraic conditional implication on the objective fragment**; it does **not** prove that the source's complete graph contraction, source-template update, free-ray identity or quotient semantics is well defined. In particular it is not an adequacy proof for thesis §§49.35–49.38.

**Interpretation:** the objective/subjective distinction is not incidental. The 2022 paper's actual worked MLL development stays in a fragment where underlying unification can preserve residual ray duality, whereas its **unrestricted grammar and unqualified diagram-level wording** admit the subjective-ray obstruction above. Whether the broad §49.38 thesis claim can be repaired by restricting to objective diagrams is **a new hypothesis to test**, not a sourced erratum or authorial intention.

## 10. Updated logical diagnosis

This case is best understood as a **failure of closure under the declared reduction relation**, not merely 'unification failed' or an α-equivalence technicality. The two originally valid dependency edges each carry an *existential* coloured-compatibility witness. Correctness asks for *one* joint unifier only of their **erased** equations. There is no principle that turns those witnesses into a shared coloured invariant, and principal unification of the erased constraint may expose incompatible internal colours on an unconsumed edge.

The 2022 Def. 2.22 description claims its constructed result is another diagram; for this *correct, objective/subjective mixed path* it cannot be a valid diagram under the same Definition 2.11 dependency relation if all surviving edges are retained and the stated coloured rays are produced. This is a **direct definition-level conditional non-totality result** against the full 2022 grammar, **not** a checked formal counterexample to every result of the 2026 thesis.

For the thesis, the next primary-source decision is whether its §49.30 uses *underlying* unification (as its diagram correctness and figures suggest), *compatible-head* unification (as §49.7 suggests), or an otherwise specified reduction. Under the literal coloured syntactic equality reading, even the selected `+f(X)` / `−f(g)` fusion has no substitution; under either intended non-literal reading with `X↦g`, the retained edge fails compatible duality. **Neither branch is silently reconciled here.**


## 11. Discharging the fixed-ray compatibility bridge: an existential duality equivalence

This is **our mathematical derivation**, not a theorem explicitly stated in these words in either publication.

Let \(\mathrm{op}\) act on every function symbol of a polarised term (neutral symbols and variables are fixed; positive and negative variants are exchanged). Write \(t\asymp u\) when the two already-instantiated term trees have identical branching and corresponding function-symbol heads obey the thesis's §48.2 compatibility relation (same underlying symbol and either both neutral or opposite-coloured), with identical variables at corresponding leaves. Then a straightforward structural induction gives

\[
 t\asymp u\quad\Longleftrightarrow\quad t=\mathrm{op}(u).
\]

Crucially, \(\mathrm{op}(\theta(u))\) need **not** equal \(\theta(\mathrm{op}(u))\) for an arbitrary substitution \(\theta\) assigning **coloured terms** to variables. We therefore **must not** assert the same substitution witnesses the two definitions.

**Lemma (existential equivalence after renaming apart).** Suppose the variable supports of two rays \(r,s\) are disjoint, as in an α-unification problem with independently renamed sides. Then

\[
\begin{split}
 &\exists\theta,\ \theta(r)\asymp\theta(s)\\
 &\qquad\Longleftrightarrow\quad
 \exists\eta,\ \eta(r)=\eta(\mathrm{op}(s)).
\end{split}
\]

**Proof, left-to-right.** From \(\theta(r)\asymp\theta(s)\), obtain \(\theta(r)=\mathrm{op}(\theta(s))\). Define \(\eta(x)=\theta(x)\) for variables occurring in \(r\), and \(\eta(y)=\mathrm{op}(\theta(y))\) for variables occurring in \(s\). These clauses are consistent because the variable supports are disjoint. Extend \(\eta\) arbitrarily outside the union. Simultaneous first-order substitution implies \(\eta(r)=\theta(r)\) and \(\eta(\mathrm{op}(s))=\mathrm{op}(\theta(s))\); therefore \(\eta\) unifies \(r\) with \(\mathrm{op}(s)\).

**Proof, right-to-left.** Reverse the construction: define \(\theta(x)=\eta(x)\) on \(r\)'s variables and \(\theta(y)=\mathrm{op}(\eta(y))\) on \(s\)'s variables. Then \(\theta(r)=\eta(r)=\eta(\mathrm{op}(s))=\mathrm{op}(\theta(s))\), so \(\theta(r)\asymp\theta(s)\). \(\square\)

The source-specific requirements that **both rays contain selected colours** (2022 Definition 2.11) or are **polarised** (thesis §49.7) are independent eligibility predicates and must be added **identically on both sides**. This lemma does not equate the sources' possibly different selected-colour eligibility conditions. It establishes the compatibility/unification algebra after source-appropriate eligibility.

**Why α-scoping matters:** the proof uses the disjointness of the two rays' variables. For example, without renaming apart, \(+h(X,-g)\) and \(-h(+g,X)\) admit an *opposite-normalized* unifier \(X\mapsto-g\), but admit **no single compatible-head substitution using the same raw \(X\) on both sides**. The source's α-renaming rule prevents that misleading difference.

**Qualification:** the thesis's §49.7 does not give a complete standalone inductive definition of \(\asymp\) at the term level; the pointwise-compatible reading above is a **precise proposed interpretation**, motivated by §48.2 and §49.9. The lemma therefore settles equivalence **under that interpretation** (not the author-intended meaning of every notational shortcut in §49.30).

## 12. Stronger path: even one common *coloured* witness cannot save fusion

The earlier path in §1 used \(B=[g,-f(g)]\). Change **only one ray** to produce this *strengthened* fixture:

\[
\begin{array}{c|l}
\text{template }A & [\,+f(X),\ +h(X),\ g\,]\\
\text{template }B & [\,g,\ -f(-g)\,]\\
\text{template }C & [\,-h(-g)\,].
\end{array}
\]

Keep the **same three-vertex path** and selected links \(e_f:(A,0)\leftrightarrow(B,1)\), \(e_h:(A,1)\leftrightarrow(C,0)\). The different endpoint-position numbers and source-template labels, local ray injectivity, absence of loops, and globally free neutral rays are unchanged.

**The entire original *coloured* edge family is now jointly satisfiable by ONE substitution:**

\[
 \tau(X)=+g,\qquad
 \tau(+f(X))=+f(+g)=\tau(\mathrm{op}(-f(-g))),\qquad
 \tau(+h(X))=+h(+g)=\tau(\mathrm{op}(-h(-g))).
\]

Hence there is no original per-edge *coloured witness disagreement*. Both edges can simultaneously satisfy the 2022 printed opposite-ray equations. In particular, adding the seemingly natural premise *"all original links admit one jointly consistent coloured duality witness"* does **not** exclude this fixture.

**Nevertheless the colour-erased underlying problem still is**

\[
 P(\delta)=\{\,f(X)=f(g),\ h(X)=h(g)\,\}.
\]

Its selected equation has the **principal underlying** substitution \(\mu(X)=g\), forced at this variable. The first fusion then produces \(+h(g)\) in the fused star while preserving the still-unconsumed \(-h(-g)\) in template \(C\). Thus

\[
 +h(g)\not\bowtie -h(-g)
\]

for the printed 2022 Definition 2.11: its opposite-normalized equation compares the two different **ground constructors** \(g\) and \(+g\). The compatible-head reading also fails (neutral \(g\) versus negative \(-g\)). The remaining *erased* equation is the true reflexive equality \(h(g)=h(g)\).

**This fixture explicitly separates three notions:**

1. every originally selected link individually admits a coloured duality witness;
2. **all** links also admit **one common coloured duality witness** \(\tau(X)=+g\);
3. the principal unifier \(\mu(X)=g\) of the *erased* problem is **not** a coloured duality witness and destroys residual duality.

It follows that **mere joint coloured-witness existence is insufficient** to derive closure of source-valid diagrams under the prescribed erased-MGU contraction. A possible stronger repair condition would have to explicitly relate the coloured witness to the *specific erased-MGU action*, or change how fusion lifts/reconstructs polarities. Those would be new hypotheses/rules; neither is established as a source requirement.

**Algebraic verification performed independently in this research turn:** a small free-term constructor computation checked equality of both opposite-normalized original equations under \(\tau\), both underlying equations under \(\mu\), and failure of opposite-normalized residual duality under \(\mu\). This is a reproducible symbolic calculation, **not a Lean formal proof** of full diagram membership or the 2022/thesis theorem.

### Status relative to the published material

- **2022 paper:** Definition 2.11 and Definition 2.22 jointly produce the above conflict **if** Definition 2.22 is applied to the general nested-colour ray grammar of Definition 2.2 and retains the original surviving edge. The paper explicitly says its development uses **prefix-coloured rays only** (p. 9). The example is *outside that worked fragment*, so do not call this an established counterexample to the paper's MLL results or infer an authorial erratum.
- **2026 thesis:** §§48.6–48.10 **explicitly** distinguish subjective rays with internal colours and §49.34 correctness is erased-problem solvability. Under the *proposed* pointwise-compatible interpretation of §49.7 and the source-stated local substitution of §§49.30/49.33, the strengthened path is a countermodel to closure of the claimed source-diagram contraction. Full source theorem refutation still requires resolving how §49.30's printed unifier applies to opposite-polarity symbols, as well as the global constellation update/domain notation.

The new insight is **not** that the coloured constraints themselves are inconsistent; in this stronger example they are perfectly consistent. It is that the stated *erasure followed by principal unification* does not preserve their solution.

## 13. Next mathematical decision

The most discriminating next step is **not** to add a "global coloured coherence" premise; §12 shows it would be inadequate. Instead, decide among three rigorously different theories:

- **Objective-fragment restriction**: prove closure of *surviving dependency edges* for rays with head colours only and neutral arguments under a neutral-valued principal unifier (the conditional lemma in §9), then separately prove or refute graph contraction closure.
- **Coloured-solution lifting**: specify whether each uncoloured MGU \(\mu\) can be decorated into a coloured substitution that maintains **every** remaining duality condition, with explicit existence/failure criteria; such a lifted operation is **not** the printed erased-MGU action.
- **Dynamic interaction instead of precommitted diagrams**: compute available dual matches afresh after every fusion, without the claim that every original selected link survives as a valid edge. This differs from Definition 2.22's diagram-reduction proof obligation and from §49.33's contraction graph, even if it is meaningful as an independent computation model.

Which route reconstructs Girard's analytic operation plus test-induced logical correctness is a later research issue; none currently establishes Synthetic's semantic representation hypothesis.
