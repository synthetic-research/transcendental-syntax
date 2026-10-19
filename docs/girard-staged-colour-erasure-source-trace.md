# Girard's staged colours versus Eng's recursive underlying erasure

**19 October 2026 · primary-source comparison and minimal source-syntax Lean diagnostic**

**Read with:** [the verified one-edge diagram](../TranscendentalSyntax/OneEdgeSubjectiveDiagram.lean), [the one-edge thesis audit](subjective-fusion-rule-disambiguation.md), and [the four-rule satisfaction audit](polarised-unification-four-rule-audit.md).

## Question, scope and source boundaries

**Question:** Is the inability of Eng's *literal recursively erased* underlying equation to expose \`+g(X)\` in thesis §49.50 a failure of ordinary principal unification, or a mismatch between *which polarities a given interaction eliminates* and *which the source's underlying-equation function erases*?

This note consults Girard's **original publicly accessible primary PDFs**, rather than attributing intended general subjective-ray semantics to them:

- Jean-Yves Girard, [*Transcendental Syntax I: Deterministic Case*](https://girard.perso.math.cnrs.fr/trsy1.pdf), revised June 2016, later published in *MSCS* 2017: **§§2.1–2.4, PDF pp. 6–9**, specifically prefix-only colours (§2.2) and uncoloured underlying-term matching (§2.3).
- Jean-Yves Girard, [*Transcendental Syntax II: Non-deterministic Case*](https://girard.perso.math.cnrs.fr/trsy2.pdf), September 2016: **§§2.3–2.4, PDF pp. 6–8**, specifically colours used only as prefixes, temporarily treating other colour pairs as ordinary function symbols, and the explicit qualification of staged Church–Rosser.
- Boris Eng, [*An exegesis of transcendental syntax*](https://hal.science/tel-04179276v2), uploaded HAL-v2 thesis PDF: **§§48.2–48.7 (PDF pp. 229–230), 49.7 (p. 234), 49.27–49.30 (pp. 239–240), 49.33–49.38 (pp. 242–244), 49.50–49.53 (pp. 246–247), and Appendix §§B.1.3, B.1.9, B.2.1 (pp. 396–400)**.
- Eng–Seiller, [*Multiplicative Linear Logic from a Resolution-Based Tile System* (2022)](https://arxiv.org/pdf/2207.08465): **Definition 2.2 and its prefix-only work-scope remark**, **Definitions 2.11, 2.21–2.23**. The general ray grammar admits internal colours, **but the actual 2022 development explicitly works in the prefix-only fragment**.

**Scope warning:** Girard I/II do not independently establish a complete calculus of arbitrary terms with nested signed function symbols, as permitted by Eng's thesis. In particular, do not read Girard II's selective-colour discussion as an already proved term-level semantics for arbitrary subjective rays, or cite it as a proof of the thesis's §49.37.

## 1. What Girard I and II actually say

### I: prefix-only colours, hence no distinction between two erasures

Girard I §2.2 explicitly assumes every coloured term has the form \(c(t)\) with \(c\) the colour constructor and \(t\) containing **no colours**. Its §2.3 connects the complementary colour wrappers and solves a first-order equation between the **uncoloured terms below them**. Because there are **no internal colours** in that fragment, both of the following give the same equation:

1. remove the selected outer colour, retain the argument;
2. recursively remove every colour everywhere.

This coincidence is a **mathematical consequence of the stated fragment restriction**, not a source theorem about subjective rays.

### II: the set of colours currently being eliminated is a choice

Girard II §2.3 again requires colours only in prefix. It explains how one can perform a colour-elimination pass while considering a *different* pair of colours as ordinary, non-interacting function symbols. Its §2.4 contrasts (a) eliminating two colour pairs simultaneously with (b) eliminating one pair, then enabling the other; it explicitly notes a small **Church–Rosser discrepancy**, and says its ensuing treatment glosses over that issue.

**Consequently:** the source supports the **idea of selected/active colour families** and makes it illegitimate to silently infer unrestricted multicolour confluence. It does **not** define our later “erase only the outermost signed constructor of any arbitrary nested-colour term” operation.

### Thesis: a strict extension of the syntactic domain

The thesis §48.6 motivates internal colours especially for second-order constructions; §48.7 explicitly admits arbitrary nested polarities and defines the **underlying** operation recursively on every subterm. Under its literal §49.27 construction, a selected edge between subjective rays forgets nested polarities even if they are not the polarities at the interacting outer heads.

This extension of the term grammar creates an **additional source-level adequacy question** which does not occur in Girard I's and II's restricted syntax.

## 2. Three precise mathematical projections — and which are published

Let the neutral bases \(f,g\) be unary, with distinct polarised variants \(\pm f,\pm g\). We distinguish these operations on signed terms:

- **\(E_{\rm all}\), recursive erasure (PUBLISHED thesis §48.7/§49.27):** replace *every* signed function symbol by its neutral base recursively.
- **\(E_{\rm outer}\), only outer-head erasure (OUR DIAGNOSTIC):** replace the term's *outermost* signed constructor by its base; do not modify subterms. This is formally named \`Term.eraseOuter\` in [SelectiveColourErasure.lean](../TranscendentalSyntax/SelectiveColourErasure.lean).
- **\(E_{C}\), erasure of selected active colours (PROPOSED GENERALISATION):** given a specified active family of colour bases \(C\), recursively erase signs **only of bases in \(C\)**, leaving all other signed symbols intact. Girard II supports a choice of active colour families in its own prefix-colour setting, but **does not supply this generalized recursive nested-colour function or a theorem for it**.

For the **single selected interaction at issue**, both \(E_{\rm outer}\) and \(E_{\{f\}}\) erase the outer \(\pm f\) and retain the internal \(+g\). They are **not the same operation in general**, e.g. if several active signed \(f\)'s occur at different depths. Do **not** globally equate them by definition.

### The thesis's one-edge source fixture

Use independent occurrence-variable scopes (writing \(X_L,Y_R\)):

\[
L=[-f(+g(X_L))],\qquad R=[Y_R,+f(Y_R)].
\]

The source **§49.50** gives the interaction result \([+g(X_L)]\). Its stated §49.27 **full underlying** equation instead is

\[
  E_{\rm all}(-f(+g(X_L)))=E_{\rm all}(+f(Y_R))
  \quad\Longleftrightarrow\quad
  f(g(X_L))=f(Y_R).
\]

Every ordinary solution \(\eta\) has \(\eta(Y_R)=g(\eta(X_L))\), with *neutral* outer \(g\), as independently **proved with Lean** on the correct two-vertex, one-edge, free-ray diagram.

Under the **candidate selected/outer projection**, one obtains:

\[
  f(+g(X_L))=f(Y_R)
  \quad\Longrightarrow\quad
  \theta(Y_R)=+g(X_L).
\]

This does reproduce the published §49.50 example's **coloured output** using ordinary first-order unification on **a different equation**.

**Exact inference:** *there exists a plausible colour-sensitive projection of the selected equation that agrees with the worked example while the source's printed \(E_{\rm all}\) does not*. That is **not yet** a reconciliation with the thesis's **published** definition, nor a proof that §49.50 uses \(\theta\) as an instance of §49.30's \`solution\` on the thesis's entire domain.

## 3. Positive exact result: conservative agreement on objective rays

Let \(r=h(t_1,\ldots,t_n)\) with every argument \(t_i\) completely uncoloured, so \(E_{\rm all}(t_i)=t_i\). Then

\[
\boxed{E_{\rm outer}(r)=E_{\rm all}(r).}
\]

**Proof:** By definition both operations replace \(h\) by its underlying neutral base. \(E_{\rm outer}\) retains the \(t_i\), while \(E_{\rm all}\) recursively erases them. Since \(E_{\rm all}(t_i)=t_i\) for every \(i\), the resulting terms are equal. \(\square\)

This is formalised **for arbitrary signature arities and arbitrary outer heads** as

\`\`\`lean
Term.eraseOuter_eq_underlying_of_neutral_args
\`\`\`

in [SelectiveColourErasure.lean](../TranscendentalSyntax/SelectiveColourErasure.lean). This is a precise theorem-level reason that the **published** recursive projection and the **proposed** root projection coincide in the earlier objective/prefix-only fragment; they do *not* coincide on the subjective one-edge input above.

The companion [PolarityOrientationExample.lean](../TranscendentalSyntax/PolarityOrientationExample.lean) checks in the **existing SourceStellar term syntax** that the selected outer-erased equation is solvable by the substitution which exposes \(+g\), whereas the full-erased equation has a neutral output; the earlier algebra already shows those output terms are not α-equivalent.

**Proof status:** these new Lean declarations are verified only when the corresponding GitHub Actions Lean build for the latest commit has passed. Do not cite an uncompiled draft as a theorem.

## 4. Why this does NOT instantly repair thesis §49.37

To reconcile the thesis's **small-step contraction** and **big-step actualisation** over arbitrary subjective rays, the source still needs some **single consistent equality/solution semantics** that explains all of the following:

1. the original link's **admissibility** under §49.7 (recall Appendix B's equality-only soundness convention versus the §48.2 nonreflexive compatibility relation);
2. the particular **coloured substitution** propagated by §49.30 and its apparent orientation dependence;
3. the effect of this substitution on **every residual source ray**, including internal colours;
4. which **global problem** §49.34 solves and which polarities that global problem retains;
5. when **iterating execution** (thesis §§49.50–49.53), which newly exposed colours count as active next;
6. how to guarantee **source-diagram contraction** is well typed (fresh indices, ray ports, graph-domain update) before using it in §49.37.

Simply defining \(E_{\rm outer}\) *instead* of \(E_{\rm all}\) would be a **change of the source definition**. A staged active-family solver may be worth studying as a **hypothesis**, but Girard II itself cautions against assuming that different colour-elimination schedules always yield the same result.

## 5. What has been ruled out, and next exact decision

**Ruled out mathematically:** the §49.50 output \([+g(X)]\) cannot arise from a principal or nonprincipal **ordinary syntactic solution of §49.27's printed recursively erased equation**. The stronger universal source-graph Lean theorem proves this for every solution of the one-link instance.

**Not ruled out:** an additional colour-retaining reconstruction rule, an explicitly staged active-colour projection, or a distinct meaning of §49.30's coloured \`solution\`. These are **unproved explanations**, not silently inserted assumptions.

**Next proof-critical task:** Check the source's treatment of **selected colour sets \(C\)** throughout §49 and Girard III/IV's use of internally marked locations. Establish (or refute) a precise soundness and principal-solution relation for **stage-selected coloured equations** on a stated fragment, then separately test **commutation/order dependence** for two different colour families. Do not replace the thesis without an explicit statement of the revised axiomatics and the observational goal.

## References

- Girard I, §2.2–2.4: https://girard.perso.math.cnrs.fr/trsy1.pdf
- Girard II, §2.3–2.4: https://girard.perso.math.cnrs.fr/trsy2.pdf
- Eng thesis, §§48–49: https://hal.science/tel-04179276v2
- Eng–Seiller 2022, Definitions 2.2, 2.11, 2.21–2.23: https://arxiv.org/pdf/2207.08465


## 6. Added Lean boundary tests for selected active colour families

To make the Girard-II-inspired *selection* question precise **without attributing a new definition to Eng**, [\`TranscendentalSyntax/ActiveColourErasure.lean\`](../TranscendentalSyntax/ActiveColourErasure.lean) now defines

\[
E_A(t) := \text{recursively erase only constructors whose colour base belongs to the active family }A.
\]

Its finite-signature implementation takes the Boolean predicate \(A\colon\mathbb{N}\to\mathrm{Bool}\) and retains inactive signed constructors unchanged. This is a **new comparison operation**, not the §49.27 source \(\lfloor-\rfloor\).

The elementary boundary laws are formalised generically over arity-correct terms:

\[
E_{\varnothing}(t)=t,\qquad
E_{\text{all}}(t)=\lfloor t\rfloor.
\]

They appear as **\`Term.eraseActive_none\`** and **\`Term.eraseActive_all\`**.

The companion [\`PolarityOrientationExample.lean\`](../TranscendentalSyntax/PolarityOrientationExample.lean) specialises to the thesis §49.50 ray \(-f(+g(X))\). For the first stage activating \(\pm f\) but *not* \(\pm g\),

\[
E_{\{f\}}(-f(+g(X)))=f(+g(X)),
\]

while \(E_{\{f\}}(+f(Y))=f(Y)\). The witness \(\theta(Y)=+g(X)\) **does satisfy** this selected equation.

For the fixed ray and active sets \(\{f\},\{g\}\), both compositions of *pure erasure projections* yield the same totally erased term:

\[
E_{\{g\}}(E_{\{f\}}(-f(+g(X))))
=\lfloor -f(+g(X))\rfloor
=E_{\{f\}}(E_{\{g\}}(-f(+g(X)))).
\]

The concrete equalities are checked by \`active_f_stage_unifies\`, \`active_f_then_g_fully_erased\` and \`active_g_then_f_fully_erased\`.

**Do not conflate projection commutation with Church–Rosser of execution.** These facts concern substitutions-free symbol transformations; execution additionally creates diagrams, unifies terms, consumes rays, exposes new interfaces and can change available matches. Girard II §2.4 *explicitly qualifies* the broad Church–Rosser picture for multicolour elimination. Nothing in these elementary Lean results proves that multi-stage *stellar interaction* is confluent.

This sharpens the next proof obligation:

> Can a published or explicitly revised operational relation specify its active-colour set, its local ordinary equation, and the timing at which that set changes, so that the result agrees with Eng's §49.50 and (under stated fragment assumptions) satisfies a valid global-actualisation theorem?

The present evidence proves a conservative *objective* boundary and a valid *subjective one-edge diagnostic*. It does not yet answer that question.


## 7. Critical source fidelity: thesis \(C\) is **not** the active-erasure family \(A\)

The previous §6's \(E_{\{f\}}\) is a **new operation with a new parameter**. It cannot be recovered by merely reinterpreting the thesis's original selected-colour set \(C\).

**Source:** Eng thesis **§49.10** defines a \(C\)-dependency edge only when (a) its endpoints are dual and (b)

\[
\mathrm{colours}(r)\cup\mathrm{colours}(r')\subseteq C.
\]

The colours appearing in a ray are defined **recursively at every depth** by §48.8, not only at its outermost constructor.

Therefore on the actual example \(r=-f(+g(X))\), \(r'=+f(Y)\), the dependency link **requires**

\[
\{-f,+f,+g\}\subseteq C.
\]

In particular, **\(C=\{-f,+f\}\) does NOT admit the displayed \(f\)-link** under §49.10, even though \(f\) is the interacting outer family and the internal \(+g\) is not yet exposed. In the source one-edge diagram fixture, the selected-colour eligibility predicate was deliberately set to allow **all** colours, consistent with this requirement.

**Source:** §49.27's recursively erased equation

\[
\operatorname{eq}(e)=
\alpha_v\lfloor r\rfloor
\stackrel{?}{=}
\alpha_{v'}\lfloor r'\rfloor
\]

contains **no \(C\)-dependent erasure operator**. \(C\) controls *which edges exist*, not *which polarities the underlying equation retains*. Consequently, choosing \(C\) to include both \(\pm f\) and \(+g\) admits the link but still produces the **fully erased** equation \(f(g(X))=f(Y)\), with the neutral output rigidity proved in Lean.

**Exact conclusion:** No adjustment of the thesis's **existing parameter \(C\) alone** can make the printed §49.27 equation preserve the internal positive \(g\) of this one-edge example. The Girard-II-inspired *active-family erasure parameter* \(A\) and the thesis's *dependency admissibility set* \(C\) are **mathematically different roles**, even if both happen to be described informally as “selected colours”.

Any future revised/staged theory would have to distinguish them or supply another explicit colour-sensitive rule. That separation is **our proposed extension**, not a definition found in Eng's thesis.

This is a particularly decisive reason to avoid presenting staged erasure as the *already intended* semantics of §§49.10–49.37.
