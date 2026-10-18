# Source-fidelity test: a three-vertex path obstructs coloured residual links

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
