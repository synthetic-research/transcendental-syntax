# Stage-selected unification: a positive principal-solution fragment and an admissibility obstruction

**19 October 2026 · follow-up to PR #26 · primary-source comparison plus explicit candidate mathematics**

## Status and source boundary

The **published** operations are not being silently rewritten. Eng's 2026 thesis §48.2 defines polarity-sensitive symbol compatibility, §49.7 defines α-unifiability for **link admission**, §49.10 requires **all colours occurring anywhere on both linked rays** to be included in selected set \(C\), §49.27 constructs **fully recursively colour-erased** underlying equations (independently of \(C\)), and §49.34 uses those equations for **correctness and actualisation**. In §49.50 the thesis explicitly illustrates a first interaction exposing a previously internal \(+g\) polarity.

Girard's *Transcendental Syntax I–II* use **prefix-only colour syntax**; II describes selective activation of colour families and qualifies Church–Rosser for multiple colour pairs. Neither primary source defines our \(E_A\) below for general nested subjective rays. All new definitions are **research proposals**, not textual interpretations asserted as facts. Previous detailed source comparison: [Girard staged-colour trace](girard-staged-colour-erasure-source-trace.md); [Eng one-edge source audit](subjective-fusion-rule-disambiguation.md).

This note asks two logically different questions:

1. **Positive algebra:** can *stage-projected equations* be treated as ordinary first-order unification problems with a principality theorem on a stated class of substitutions?
2. **Negative adequacy:** does that projected equality coincide with Eng–Seiller's already published opposite-ray **admissibility** for subjective pairs?

The answers are **yes, conditionally, to (1)** and **no, in either direction, to (2)**.

## 1. New candidate stage-equation calculus

Let \(\Sigma\) be a free first-order signature with neutral symbols and distinct signed variants, and \(A\) a set of **neutral symbol bases** designated active in the current stage (not the thesis's dependency set \(C\)).

Define \(E_A(t)\) recursively:
- variable \(x\): \(E_A(x)=x\);
- neutral head \(f\): preserve \(f\) and recursively apply \(E_A\) to each argument;
- signed head \(\pm f\): replace it by neutral \(f\) **iff \(f\in A\)**; otherwise preserve the sign, recursively applying \(E_A\) to each argument.

These are **term projections**, not a complete stellar reduction. In the existing Lean source syntax see [\`ActiveColourErasure.lean\`](../TranscendentalSyntax/ActiveColourErasure.lean). The extreme cases are already Lean-verified:

\[
E_\varnothing(t)=t,\qquad E_{\mathrm{all}}(t)=\lfloor t\rfloor.
\]

Define \(A\)-**normal** terms by \(E_A(t)=t\), and an \(A\)-normal substitution by \(\forall x,\ E_A(\theta(x))=\theta(x)\).

For a fixed finite equation problem \(P\), define the **stage-projected problem** \(P_A=\{E_A(s)\stackrel?=E_A(t):(s\stackrel?=t)\in P\}\), and

\[
\theta \models_A P
\ \Longleftrightarrow\
\theta\text{ is }A\text{-normal}
\ \land\
\forall(s\stackrel?=t)\in P,\quad
\theta(E_A(s))=\theta(E_A(t)).
\]

The equation solver here is **ordinary syntactic first-order unification of \(P_A\)**, not unification using nonreflexive coloured compatibility. Inactive signed symbols are treated as *distinct uninterpreted constructors*.

### Proposition 1: projection is substitution-natural after projection of variable images

For any substitution \(\theta\) and term \(t\), define \(E_A\theta\) pointwise by \((E_A\theta)(x)=E_A(\theta(x))\). Then

\[
\boxed{E_A(\theta(t)) = (E_A\theta)(E_A(t)).}
\]

**Proof:** Induction on \(t\). At a variable it is the definition of \(E_A\theta\). At a constructor the head is either fixed or replaced by its neutral base, and the argument equalities follow by the induction hypotheses. If \(A\)-normality holds for \(\theta\), then \(E_A\theta=\theta\), so

\[
\boxed{E_A(\theta(t))=\theta(E_A(t)).}
\]

Therefore for \(A\)-normal \(\theta\),

\[
\theta(E_A(s))=\theta(E_A(t))
\quad\Longleftrightarrow\quad
E_A(\theta(s))=E_A(\theta(t)).
\]

These equalities are implemented as **\`eraseActive_subst\`** and **\`eraseActive_subst_of_fixed_images\`** in the source Lean module. Compiler verification must be checked on the final PR head; the source proposition and its proof are independent of the tooling.

### Proposition 2: normalized principal solutions exist whenever the stage problem is ordinarily unifiable

The problem \(P_A\) contains **no active signed head**. Therefore every standard Martelli–Montanari principal solution constructed from subterms already present in \(P_A\) (with fresh variables as needed, but no new constructor symbols) can be selected with **\(A\)-normal images**. This is a **claim about ordinary first-order free-term unification** and its standard subterm-based algorithm—not a generalized nonreflexive-compatibility theorem.

Let \(\mu\) be such an \(A\)-normal principal syntactic unifier of \(P_A\). Then for any \(A\)-normal solution \(\eta\) of \(P_A\), ordinary principality yields some ordinary substitution \(\rho\) with

\[
\eta = \rho\circ\mu.
\]

The map \(\rho\) need not be \(A\)-normal, but **can be normalized without changing the factorization**. Define \(\rho_A=E_A\rho\). For each variable \(x\),

\[
\eta(x)
=E_A(\eta(x))
=E_A(\rho(\mu(x)))
=\rho_A(E_A(\mu(x)))
=\rho_A(\mu(x)).
\]

Here the third equality is Proposition 1 and the last uses \(A\)-normality of \(\mu\). Consequently

\[
\boxed{\eta=\rho_A\circ\mu}
\]

and \(\rho_A\) is itself \(A\)-normal by idempotence \(E_A^2=E_A\). This is **relative principality in the subcategory of \(A\)-normal substitutions**. It does not prove that any source-coloured fusion procedure selects \(\mu\), nor that it preserves all starred observations.

**Not a formal Lean theorem yet:** the full conditional assertion about the standard first-order algorithm and the factorization of *arbitrary finite problems* is proved here at the paper-mathematics level, relying on the ordinary first-order unification theorem, and is **not** added as an axiom or assumed to be source-proved in the Lean repository. The substitution naturality theorem and the stage-normal projected-equation equivalence are **Lean-checked** on the branch; stage-projection idempotence is used here as an elementary structural-induction fact but its *general dependent-index Lean proof remains outstanding* and is **not** claimed as a compiled theorem.

## 2. Strong obstruction: source duality and stage solvability differ in BOTH directions

The earlier §49.50 example showed \(E_{\{f\}}\)-unification retaining a positive \(g\). It might tempt one to **replace** source duality by equality of \(E_{\{f\}}\)-projected terms. That is **mathematically wrong on general subjective rays**.

Consider the free unary signed constructors \(\pm f,\pm g\) and variable \(X\), and set \(A=\{f\}\), leaving \(\pm g\) inactive.

**Case D (source-opposite dual, but stage equation has no solution):**

\[
r=-f(+g(X)),\qquad s=+f(-g(X)).
\]

The published 2022 **opposite-ray equation** is satisfied even by the identity substitution:

\[
r=\operatorname{op}(s).
\]

Yet stage projection gives

\[
E_A(r)=f(+g(X)),\qquad
E_A(s)=f(-g(X)).
\]

These are **not ordinarily unifiable by any substitution**, because their corresponding inner heads are distinct \(+g\) and \(-g\).

**Case S (stage equation succeeds, but source-opposite duality fails):**

\[
r=-f(+g(X)),\qquad s'=+f(+g(X)).
\]

The stage projections are **literally identical**:

\[
E_A(r)=f(+g(X))=E_A(s').
\]

But the source opposite-normalized equation compares \(-f(+g(X))\) with \(\operatorname{op}(s')=-f(-g(X))\), which **cannot** be ordinarily unified: \(+g\) and \(-g\) are distinct ground-level constructors regardless of substitution.

Thus, writing \(\operatorname{Dual}_{\mathrm{op}}\) for the 2022 opposite-ray existential predicate and \(\operatorname{Solv}_A\) for ordinary solvability of the selected projection:

\[
\boxed{\operatorname{Dual}_{\mathrm{op}}\ \not\Rightarrow\ \operatorname{Solv}_A}
\qquad\text{and}\qquad
\boxed{\operatorname{Solv}_A\ \not\Rightarrow\ \operatorname{Dual}_{\mathrm{op}}}.
\]

**α-renaming qualification:** the examples share the displayed variable \(X\) for readability. In Case D, source α-renaming apart followed by a cross-side variable identification still witnesses duality. In Cases D and S, the unification *failure* is due to **opposite fixed inner function-symbol heads**, not variable identities; renaming apart cannot repair it.

**Source scope:** Eng–Seiller (2022) explicitly works with prefix-only rays for its MLL results, so these subjective examples challenge neither those theorems nor the source-defined **existential** duality predicate. They show that **our proposed stage-projected ordinary equation is not an equivalent implementation of that predicate**. For the thesis §49.10, all internal colours on a linked ray must be included in its eligibility set \(C\); this is a separate check, never silently replaced with \(A\).

The source-native [\`PolarityOrientationExample.lean\`](../TranscendentalSyntax/PolarityOrientationExample.lean) contains a **Lean-checked proof** of the opposite-ray identity for D, universal failure of the projected equation in D, literal projected equality in S, and universal failure of the opposite equation in S. These are *term-equality* propositions, not full source diagram actualisation theorems. The branch-wide Lean CI succeeded at commit \`eddee021\`; the general relative-principality theorem remains paper-level.

## 3. The correct *proposed* two-judgment interface

A source-faithful staged theory cannot simply *identify* a link's membership with the ability to solve its currently active projected equation. A clearer hypothetical interface, whose choices must be justified separately, has **two judgments**:

1. **Admissibility:** \(\operatorname{Eligible}_C(r,s)\), using the **published** opposite-normalized α-duality relation and the thesis's full-colour containment condition for \(C\) *if* those two sources' versions are being combined; do not conflate editions' rules without stating the choice.
2. **Stage solvability:** \(\operatorname{Solve}_A(r,s;\theta)\), using ordinary unification of **our proposed** \(E_A(r)=E_A(s)\) with \(A\)-normal result \(\theta\), with independent choice of active set \(A\).

The two gates can disagree as Case D and S show. Hence this proposed semantics must say what happens to a **dual but stage-unsolvable** link: reject the reduction step, defer it as a synchronization constraint, change the active set, or replace the stage equation. None of those choices is settled by the paper-mathematics above. Likewise, a stage-solvable but nondual pair must **not** be promoted into an original dependency edge automatically.

This is a **new research specification for an experiment**, not a claim about Girard's or Eng's intended operational semantics.

## 4. Why this is progress and where proof stops

- **Positive:** stage-selected projection gives an ordinary first-order problem with a coherent conditional *relative-principal* solution theory, without relying on the nontransitive \(\sim\)-compatibility relation of Eng §48.2 as equation equality.
- **Negative:** it does **not** reconstruct the full source-coloured **admissibility** relation on subjective rays. Thus stage projection and correct stellar execution must not be conflated.
- **Observations:** even a sound stage-solver theorem would not prove preservation of free rays, α-quotient identities, graph fusion, saturation, output multiplicities or hyperexecution. The prior correct one-edge source diagram witnesses the exact remaining erased-versus-colour-exposure discrepancy.

**Next source-level choice:** Rather than engineering more examples, compare the exact treatment of objective versus subjective rays and staged active interactions in *Girard III/IV* and Eng's §49.50–§51 before assigning any *operational* meaning to an unexecuted-but-source-dual link. In a revised calculus, the desired observable must also be fixed before stating a stage-fusion/actualisation theorem.
