# A one-edge source-level disambiguation: three distinct subjective fusion substitutions

**19 October 2026 · revision/correction to PR #26's thesis comparison · no new Lean theorem**

## Why this document is necessary

The prior [three-vertex path audit](thesis-fusion-three-vertex-path.md) compared (i) the **2022** printed opposite-normalized ray-duality test and (ii) a proposed pointwise compatible-head reading of the **thesis** §49.7, against fusion using a principal **colour-erased** equation solution. That is a valid conditional calculation for the **erased-MGU operation** printed in **2022 Definition 2.22**, but it does **not** fix the meaning of the thesis's **separately presented §49.30 fusion** for internally coloured rays.

A further direct reading of the *uploaded 2026 HAL v2 typeset thesis PDF*, **§§49.27, 49.30, 49.33–49.34 and especially §§49.50–49.53**, reveals an example which forces us to distinguish **three** candidate substitutions. Do **not** describe the old path as a demonstrated counterexample to the intended thesis reduction theorem. This audit has priority over any less-qualified phrasing in the earlier exploratory ledger.

Primary-source anchors:

- Eng and Seiller (2022), [*Multiplicative Linear Logic from a Resolution-Based Tile System*](https://arxiv.org/pdf/2207.08465), **Definition 2.2** and immediate working-scope remark (PDF pp. 8–9), **Definition 2.11** (p. 11), **Definitions 2.21–2.23** (pp. 14–15).
- Eng, [*An exegesis of transcendental syntax* (HAL v2, March 2026)](https://hal.science/tel-04179276v2), uploaded **443-page PDF**, **§48.2 (PDF p. 229), §§48.6–48.9 (pp. 230–231), §49.7 (p. 234), §49.27 (p. 239), §49.30 (pp. 240–241), §49.33–49.34 (pp. 242–243), §49.50–49.53 (pp. 246–247)**. Page numbering is the **PDF page**, with the printed chapter page generally one lower.

## The one-edge calculation (from the thesis's own §49.50)

The thesis **§49.50** describes the interaction of two stars with internal polarity as producing a newly polarised ray. Rename the stars' local variables **apart** (as the thesis requires in §48.15/§49.27) so the input is:

\`\`\`text
L = [-f(+g(X))]
R = [Y, +f(Y)]
          ^
     surviving neutral ray Y
\`\`\`

The chosen link is \`-f(+g(X))\` / \`+f(Y)\`. Its **single surviving ray** is \`Y\` before substitution. Three genuinely different operations can now be specified:

| Candidate semantics | Equation solved or test performed | Substitution for Y | Surviving ray |
| --- | --- | --- | --- |
| **E. Erased underlying equation** | \`f(g(X)) = f(Y)\`, i.e. thesis §49.27 / 2022 Def. 2.21 | \`Y ↦ g(X)\` | \`[g(X)]\` |
| **P. Pointwise polarity-opposite matching** | \`+f(Y)=op(-f(+g(X)))=+f(-g(X))\`; matches **2022 Def. 2.11** duality witness | \`Y ↦ -g(X)\` | \`[-g(X)]\` |
| **H. Outer-head-only complement matching** | Match \`+f\` with \`-f\`, but solve their *original, unmodified internal argument terms* \`Y=+g(X)\` | \`Y ↦ +g(X)\` | \`[+g(X)]\` |

**Source observation:** Eng's **§49.50** explicitly gives the result **\`[+g(X)]\`**, as does the first-stage explanation of subjective dynamics in **§49.51**. Therefore **the example behaves as H, not E or P**. This does *not* prove the thesis explicitly defines H as a global fusion rule; it identifies the otherwise hidden requirement imposed by the stated example.

### Why E, P, H cannot be identified

All three substitutions have the **same erasure** when applied to Y:

\[
E(g(X))=E(+g(X))=E(-g(X))=g(X).
\]

But the concrete coloured residuals are different and the different signed outputs expose different future interactions. In particular:

- **§49.27/§49.34:** define source correctness and actualisation from the principal solution of **underlying colour-erased equations**, which for this one-link problem gives **E** on literal substitution.
- **§49.7 with §48.2:** describes duality through α-unification with a relation compatible at **every function-symbol head**. If extended pointwise into a substitution-unification procedure, the selected witness yields **P**. The precise generalized unification procedure is **not given as a standalone theorem** by those clauses.
- **§49.30:** defines star fusion with \`solution{φ₁[j] = φ₂[j′]}\` written on **coloured rays**, without the erasure brackets of §49.27. Ordinary *literal* syntactic equality of opposite heads has no solution; an additional unification convention is required.
- **§49.50/§49.51:** explicitly present **H** on this fixture: internal positive polarity survives the selected fusion and becomes newly exposed.

There may be distinct *intentional* operations for different roles. But **no equivalence of E/P/H is justified for internally coloured rays**, and no published theorem has been shown to connect the §49.50 result to §49.34's literal selected MGU.

This is a **source-definition/operation reconciliation problem**, more fundamental than whether a particular three-vertex diagram's residual retains a valid edge.

## Recalibration of the three-vertex path and coloured-lift discussion

The strengthened prior path used

\`\`\`text
A := [+f(X), +h(X), g]
B := [g, -f(-g)]
C := [-h(-g)]
\`\`\`

with the selected \`f\` edge first. **The post-selected residual depends on which candidate operation is meant**:

- **E (erased selected solution):** \`X↦g\`; retained \`+h(g)\` / \`-h(-g)\` is **not** 2022 Definition 2.11 dual. This is the **conditional erasure obstruction** in the earlier note.
- **P (pointwise opposite witness):** \`X↦+g\`; retained \`+h(+g)\` / \`-h(-g)\` **is** 2022-dual.
- **H (outer-head-only witness):** \`X↦-g\`; retained \`+h(-g)\` / \`-h(-g)\` is **not** 2022-dual.

In the earlier **paired** \`C_{\mathrm{neutral}}=[-h(g)]\` and \`C_{\mathrm{internal}}=[-h(-g)]\` example, the two candidate substitutions E and P actually give **opposite** residual-duality verdicts:

| Selected substitution | Residual with \`C_neutral\` | Residual with \`C_internal\` |
| --- | --- | --- |
| **E:** \`X↦g\` | dual | **nondual** |
| **P:** \`X↦+g\` | **nondual** | dual |
| **H:** \`X↦-g\` | **nondual** | **nondual** |

**Interpretation correction:** The paired example proves that **the erased data do not suffice to determine the residual coloured-link validity of the explicitly specified E step**, and similarly separate full-colour data under P. It does **not** show the same two-input *separation* for every proposed fusion rule: under H both displayed residuals fail. Any universal, calculus-independent statement beyond these exact hypotheses is withdrawn.

The prior **joint coloured-witness** fixture still establishes that a global coloured witness alone does not guarantee **E** preserves residual dependency edges. Under **P** the example instead succeeds, showing that a coloured/polarity-sensitive solver can change the answer. This is the very mathematical fork we must make explicit.

## Why hyperexecution does not resolve the missing rule by fiat

The thesis's **§49.52** explicitly defines *iterated/hyperexecution* using repeated applications of the denotational **AEx**, and **§49.53** cites first-stage \`[+g(X)]+[-g(+g(X)),a]\` followed by eventual \`[a]+[a]\`. These examples demand a mechanism exposing positive internal colour. But the **literal colour-erased actualisation (§49.34)** of the single \`[-f(+g(X))]\` / \`[Y,+f(Y)]\` diagram would expose **\`[g(X)]\`**, not \`[+g(X)]\`.

Hence *the definition of hyperexecution* and *its worked example* are mathematically separate issues. Hyperexecution can be denotationally **defined** by iteration independently of a constructive fusion theorem, but its claimed **subjective example** depends on making a consistent choice about the coloured output of AEx.

The thesis also directly acknowledges (§51.17–§51.19) that interactive execution can expose internal colours yet fails to reproduce all hyperexecution behaviours with the first strategy. This is **not** proof that P, E or H has already been made equivalent.

## Next question: a discriminating source-faithfulness obligation

Before proving or refuting a 2026 fusion theorem, settle the following *one-edge* source question:

> **What exact operation does \`solution{r = r′}\` denote on two opposite-head rays with internal colours, and how (if at all) does that operation relate to \`solution{⌊r⌋=⌊r′⌋}\` in actualisation?**

A complete answer must supply **one** independently specified function/relational semantics and state which statements it validates:

1. the 2022 opposite-normalized link **membership** (Definition 2.11);
2. the 2022 printed **erased-MGU fusion** (Definition 2.22), **inside its stated prefix-coloured working scope**;
3. the thesis §49.30 local fusion on coloured terms;
4. the thesis §49.34 colour-erased actualisation;
5. the thesis **§49.50/§49.53** internal-colour exposure examples.

There is no basis to declare these all the same for subjective terms by a change of variable names. Until then, do not say the three-vertex example refutes the thesis or that an invented coloured-lift operation repairs a proven source theorem.

**Status:** source comparison and direct algebraic derivations only; **not a newly formalised Lean theorem**. The source model variants, graph labels/free rays, and observational logical adequacy questions from #23 remain open.
