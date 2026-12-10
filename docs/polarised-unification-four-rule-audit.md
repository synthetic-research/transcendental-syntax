# A four-rule semantic audit of polarised unification

> **Archive.** Notes, scripts and Lean code that this note cites and that are no longer in the repository are kept at the archive tag [`pre-reconstruction`](https://github.com/synthetic-research/transcendental-syntax/tree/pre-reconstruction), and its links to them point there.

**19 October 2026 · source-first pencil-and-paper analysis · not Lean-checked**

## 0. Exact source and claim boundary

The thesis **Appendix B.1.1–B.1.3 and B.2.1–B.2.3** (original uploaded 2026 HAL v2 PDF, PDF pp. **396–400**) introduces a general signature with an arbitrary symbol-compatibility relation but **explicitly specialises the appendix** to `f ~ g` iff `f=g` in §B.1.3. §B.1.9 defines a solution by **literal syntactic equality after applying the substitution**. §B.2.1 lists *Clear, Open, Orient, Replace*. The familiar unification algorithm correctness theorem of §B.2.3 is stated and cited there in that ordinary-equality setting.

The thesis's **§48.2** (PDF p. 229) chooses a different, polarised compatibility: two symbols of the same neutral base match only if they are **both neutral** or **oppositely signed**. The precise way to extend all of Appendix B.1.9/B.2.1/B.2.3 to that new relation is **not automatically supplied** by the ordinary-equality result. §49.7 (PDF p. 234) invokes compatible-symbol α-unification, §49.27/§49.34 (pp. 239, 243) use **colour-erased** underlying equations, and §49.50 (p. 246) provides the test output `[+g(X)]` from a subjective one-edge interaction.

The 2022 Eng–Seiller paper [arXiv:2207.08465v1](https://arxiv.org/pdf/2207.08465), Definition 2.11 (PDF p. 11) and Definitions 2.21–2.23 (PDF pp. 14–15), similarly distinguishes **opposite-normalised** link duality from **erased** diagram unification; its worked scope explicitly uses only prefix-coloured rays. That paper's mathematical results are **not** being refuted here.

**Every semantic relation defined next is our own explicit candidate**, not an attribution that Eng defined it this way. The theorem statements in this note are about those candidates, not about unknown intended semantics.

## 1. Three explicit candidate satisfaction relations

Assume a first-order term grammar with variables `X,Y,...`, neutral symbols `f,g,a,...` and symbols `+f,-f` over each neutral base. Write \(\sim\) for §48.2 polarised symbol compatibility; in the finite examples below `a,+a,-a` are **distinct nullary symbols** of the same underlying base. Assume arities match whenever the corresponding symbols are compared.

Given a substitution \(\theta\), consider:

- **Literal syntactic equality** \( \theta\models_{=}\{s\stackrel?=t\}\iff\theta(s)=\theta(t)\). This is **the actual definition of equation solution in thesis §B.1.9**, and no ambiguity arises in the equality-only appendix context.
- **Underlying/erased equality** \( \theta\models_E\{s\stackrel?=t\}\iff E(\theta(s))=E(\theta(t))\), where \(E\) recursively removes every polarity as in thesis §48.7 and §49.27.
- **Strict recursive compatibility (a proposed semantics)** \( \theta\models_\sim\{s\stackrel?=t\}\iff\theta(s)\,\mathcal C\,\theta(t)\). Define \(\mathcal C\) inductively by:
  - \(X\,\mathcal C\,X\) for the **same** variable, and no variable is compatible with a distinct variable or a constructor;
  - \(f(\vec s)\,\mathcal C\,g(\vec t)\) iff \(f\sim g\) and \(s_i\,\mathcal C\,t_i\) at **every** corresponding argument position.
  
Apply satisfaction conjunctively to all equations in a finite problem; \(\mathrm{Sat}_R(P)\) means \(\exists\theta\,\theta\models_R P\) for \(R\in\{=,E,\sim\}\). The strict relation \(\mathcal C\) is symmetric but **not reflexive** on polarised constructor terms, and **not transitive**.

The name "strict" is deliberate: the source's syntactic **Open/Clear procedure** does **not** itself define \(\mathcal C\), and the thesis need not be claiming this particular semantics.

## 2. The four source rule schemes, unchanged

We transcribe only the relevant shape of thesis **§B.2.1**; \(\sqcup\) denotes union of equations:

\[
\begin{array}{ll}
\mathrm{Clear}&P\sqcup\{t\stackrel?=t\}\ \rightsquigarrow\ P,\\
\mathrm{Open}&P\sqcup\{f(\vec s)\stackrel?=g(\vec t)\}\ \rightsquigarrow\ P\sqcup\{s_i\stackrel?=t_i\}_{i},
                \quad f\sim g,\\
\mathrm{Orient}&P\sqcup\{t\stackrel?=X\}\ \rightsquigarrow\ P\sqcup\{X\stackrel?=t\},\\
\mathrm{Replace}&P\sqcup\{X\stackrel?=t\}\ \rightsquigarrow\ \{X\mapsto t\}P\sqcup\{X\stackrel?=t\},\\
&\qquad X\in\operatorname{vars}(P),\quad X\notin\operatorname{vars}(t).
\end{array}
\]

The source writes an awkward side condition for *Orient* (printed `t ∉ vars(t)`); we do **not** silently substitute a standard occurs check. Our argument about *Orient* uses only the symmetry of a single equation and remains valid **wherever the printed rule is applicable**.

### The result (individual rule semantics, not an assertion of global algorithm completeness)

| Candidate satisfaction relation | Clear | Open (when \(f\sim g\)) | Orient | Replace |
| --- | --- | --- | --- | --- |
| **Literal equality** \(=\) | Preserves solutions | **Not sound** for opposite heads | Preserves solutions | Ordinary standard substitution step (equisatisfiable) |
| **Colour-erased equality** \(E\) | Preserves solutions | Preserves erased solutions | Preserves solutions | **Equisatisfiable** by standard unification after erasure |
| **Strict recursive compatibility** \(\mathcal C\) | **Not sound** | Preserves solutions | Preserves solutions | **Not sound** |

Here "not sound" means *a permitted rewrite changes an unsatisfiable input into a satisfiable result under the specified candidate satisfaction semantics*. "Preserves solutions" for Open/Clear/Orient means the same substitutions satisfy both sides; for Replace the normal MGU lifting is needed, so **equisatisfiability** is the correct statement rather than same-\(\theta\) equality.

These entries have elementary proofs/counterexamples:

### 2.1 Clear fails under strict compatibility

Let \(P=\varnothing\), \(t=+a\). The rule

\[
\{+a\stackrel?=+a\}\ \rightsquigarrow\ \varnothing
\]

is permitted by *Clear*. The left has **no strict-compatible solution** because \(+a\not\sim+a\); the right is satisfied by every substitution. The test is **ground**, independent of α-renaming, occurs check or substitution orientation. *Clear* is of course sound for literal or erased equality.

### 2.2 Open preserves strict compatibility, but fails for literal syntactic equality

For arbitrary \(\theta\), when \(f\sim g\) and the constructed terms have equal arity:

\[
\theta\bigl(f(\vec s)\bigr)\ \mathcal C\ \theta\bigl(g(\vec t)\bigr)
\quad\Longleftrightarrow\quad
\bigwedge_i\ \theta(s_i)\,\mathcal C\,\theta(t_i).
\]

This is **exactly** the defining constructor clause of \(\mathcal C\); Open preserves strict solution **sets**. If \(f,g\) are compatible oppositely signed symbols then \(E(f)=E(g)\), and the same argument using ordinary equality proves the Open step preserves erased-equality solution sets.

But for **literal equality**, \(\{+a\stackrel?=-a\}\rightsquigarrow\varnothing\) by Open on nullary compatible heads, although \(+a\ne-a\) as constructors. Thus no rule set that includes this enlarged Open can use literal equality as its general satisfaction semantics **without changing something else**. This does **not** challenge the appendix's equality-only convention §B.1.3.

### 2.3 Orient preserves all three candidate satisfaction relations

Literal equality and erased equality are symmetric. §48.2's symbol compatibility is symmetric; structural \(\mathcal C\) is therefore symmetric by induction. Hence \(\theta(s)\,R\,\theta(t)\) iff \(\theta(t)\,R\,\theta(s)\) for all three, independently of which side condition the source places on Orient.

### 2.4 Replace fails even at the *existence of a solution* under strict compatibility

Take the **two-equation problem**

\[
P_0=\{X\stackrel?=+a,\quad X\stackrel?=-a\}.
\]

Any \(\theta\) satisfying the first strict-compatible equation must give \(X\) a ground constructor **\(-a\)**. Any \(\theta\) satisfying the second must give \(X\) **\(+a\)**. No \(\theta\) can satisfy both; \(\neg\mathrm{Sat}_{\sim}(P_0)\).

The source's side conditions for Replace on \(X\stackrel?=+a\) **are met**: \(X\) occurs in the other equation, and \(X\notin\operatorname{vars}(+a)=\varnothing\). Replace yields

\[
P_1=\{X\stackrel?=+a,\quad +a\stackrel?=-a\}.
\]

But \(\theta(X)=-a\) satisfies **both equations** under strict compatibility. Therefore \(\mathrm{Sat}_{\sim}(P_1)\). This is a **real failure of satisfiability preservation**, not merely an issue with the principal substitution's chosen syntactic representative.

Moreover, syntactically *Open* on the ground \(+a\stackrel?=-a\) reduces \(P_1\) to the solved-form \(X\stackrel?=+a\); its ordinary underlying-substitution reading \(X\mapsto+a\) does **not** satisfy the strict interpretation of \(X\stackrel?=+a\) (because \(+a\not\sim+a\)). Thus *solved-form extraction* also needs a semantics in the polarised setting.

For erased equality, the images \(\{E(\theta X),E(\theta t)\}\) obey ordinary syntactic unification. The ordinary Replace argument goes through **after erasure**, because \(E(\{X\mapsto t\}(u))=\{X\mapsto E(t)\}(E(u))\) for every term \(u\). The **sets of coloured representative substitutions need not be identical**, but satisfiability is preserved.

### 2.5 Erasure supports rule soundness but not automatic algorithm completeness

Erased satisfaction equates neutral `a` and polarised `+a` because \(E(+a)=E(a)=a\). Consider

\[
Q=\{+a\stackrel?=a\}.
\]

It is **ground** and is **erased-satisfiable**, but *Clear* cannot apply (syntactically different terms), *Open* cannot apply (\(+a\not\sim a\) by §48.2), and neither variable rule applies. So no B.2.1 step is permitted, even though \(Q\) is erased-satisfiable and is not a solved form. **The four rule schemes are not complete for the erased-equality relation when reused unchanged with polarised compatibility.**

This is separate from the **fully ordinary neutral-signature** Martelli–Montanari algorithm in Appendix B, for which the source's soundness and completeness claims remain unchallenged.

### 2.6 Underlying structural reason: strict compatibility is not substitution-stable

The relation \(\mathcal C\) includes \(X\,\mathcal C\,X\), but for the substitution \(\theta(X)=+a\) one has
\[
\theta(X)=+a\not\mathcal C+a=\theta(X).
\]
Therefore \(\mathcal C\) is **not preserved by arbitrary substitution**. It also fails transitivity: \(+a\,\mathcal C\,-a\) and \(-a\,\mathcal C\,+a\), but \(+a\not\mathcal C+a\). Standard Replace arguments use **equality's transitivity** and its congruence under substitution; neither fact transfers to \(\mathcal C\).

This explains why the counterexample in §2.4 is structural rather than an accidental choice of constants. It also makes precise why a *successful rewrite run*, a *substitution satisfying source equations*, and a *post-substitution compatible ray pair* must be given separate definitions.

## 3. One independent finite check (diagnostic only)

The ground cases of §§2.1 and 2.4 were independently enumerated over the **three** allowed nullary images of \(X\), namely \(\{a,+a,-a\}\), in this research turn:

| Problem | Strict-compatible values of \(X\) |
| --- | --- |
| \(X\stackrel?=+a,\ X\stackrel?=-a\) | **none** |
| \(X\stackrel?=+a,\ +a\stackrel?=-a\) | **\(-a\)** |
| \(+a\stackrel?=+a\) | **none** |
| \(\varnothing\) | **all three** |

These are **algebraic demonstrations** whose universal validity follows from the single nullary base and the exact §48.2 sign rules; the finite enumeration is a sanity check, **not evidence about arbitrary terms or a new Lean theorem**.

## 4. What has — and has not — been proved

**Established about the candidate semantics:**

1. The *literal-equality* satisfaction relation makes enlarged polarised Open unsound.
2. The *strict pointwise-compatibility* satisfaction relation makes Clear and Replace unsound (the former even on a ground equation, the latter even for existential satisfiability).
3. The *erased-equality* satisfaction relation makes all four rewrites individually satisfiability-preserving, but the unchanged compatibility guard makes the solver incomplete for all erased-solvable coloured problems.
4. For ordinary first-order equality **with compatibility restricted to symbol equality**, the standard rule theory is not challenged by any of these counterexamples.

**Not established:**

- No universal impossibility theorem for *all* possible semantics of polarised unification; a different relation, directed judgment, explicit two-level solver or new rewrite rules may be mathematically coherent.
- No claim that Eng's thesis **intended** \(\mathcal C\) rather than an algorithmic/operational satisfaction relation.
- No refutation of thesis §49.35–§49.38 contraction, of 2022 MLL adequacy, or of source hyperexecution.
- No settled notion of *principal coloured solution up to α* for a generalized non-equality constraint problem.

## 5. Where this leaves the exact one-edge §49.50 example

The source example \([-f(+g(X))]+[Y,+f(Y)]\mapsto[+g(X)]\) is reproduced by extending **Open** to opposite heads and then solving the resulting **ordinary equality** \(+g(X)=Y\), as the prior [orientation audit](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/docs/subjective-fusion-rule-disambiguation.md) calculated. This means it is plausible that the **operational rewrite scheme**, not strict recursive satisfaction, explains the exposition.

**But the four-rule audit proves that this does not automatically make B.2.3's standard unification-correctness theorem applicable to all polarised rays.** Under strict recursive satisfaction the compatible-head rewrite/solution is not guaranteed sound; under erased satisfaction the rewrite scheme does not cover all solvable coloured constraints. A precise new statement is required to relate:

\[
\text{admissible source link}
\quad\longrightarrow\quad
\text{operational substitution}
\quad\longrightarrow\quad
\text{colour-retaining residual}
\quad\longrightarrow\quad
\text{erased actualisation/observation}.
\]

The next *source-first* task is to determine whether the published generalised `solution` notation is meant operationally (successful Open/Clear/Orient/Replace reduction), as a compatible-head relation, or as a different directed equality-like judgment. **Do not silently substitute one of these candidate relations into the published §49 theorem.** Once that is settled, formulate a new lemma connecting the selected substitution to the final residual and its observational meaning.

## References

- Eng, *An exegesis of transcendental syntax*, HAL v2, March 2026, original PDF **§48.2**, **§49.7**, **§49.27**, **§49.30–49.34**, **§49.50**, **§§B.1.1–B.1.12 and B.2.1–B.2.3**. https://hal.science/tel-04179276v2
- Eng & Seiller, *Multiplicative Linear Logic from a Resolution-Based Tile System* (2022), **Definitions 2.11 and 2.21–2.23**, https://arxiv.org/abs/2207.08465

**Research status:** exact elementary proofs and independently checked ground calculations; **not Lean-compiled**; no FiniteModel constructs or product-architecture claims.
