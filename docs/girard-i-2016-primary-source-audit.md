# Girard, *Transcendental Syntax I*: source-first mathematical audit

> **Archive.** Notes, scripts and Lean code that this note cites and that are no longer in the repository are kept at the archive tag [`pre-reconstruction`](https://github.com/synthetic-research/transcendental-syntax/tree/pre-reconstruction), and its links to them point there.

**20 October 2026 · Primary source: [Girard, *Transcendental syntax I: deterministic case*, revised 25 June 2016](https://girard.perso.math.cnrs.fr/trsy1.pdf), 22 PDF pages.**

**Tracking:** [#99 (primary-source reading)](https://github.com/synthetic-research/transcendental-syntax/issues/99); [#58 (research gates)](https://github.com/synthetic-research/transcendental-syntax/issues/58); [#30 (cross-edition fidelity/errata)](https://github.com/synthetic-research/transcendental-syntax/issues/30); [#17 (Lean provenance)](https://github.com/synthetic-research/transcendental-syntax/issues/17).

**Evidence status:** The specified sections were read directly from the author's June 2016 primary PDF, including inspection of typeset pages. This note reconstructs the definitions, reasoning and stated limitations; it **does not** claim to have independently verified every proof, the entire appendix, all exponentials, or the underlying external completeness results. No Lean theorem or repo implementation change is claimed. Distinguish statements in Girard I, mathematical inferences from them, and cross-source proposals.

## 1. What is being reconstructed (§§1.1–1.6, pp. 1–6)

Girard does not begin with stellar resolution as an independently sufficient graph-calculus foundation. His stated question is how logical objects can be both *created* and *used* without presupposing that two occurrences of a proposition carry the same pre-existing denotation (§1.1, pp. 1–2).

The four blocks are:

| | Analytic (locative) | Synthetic (meaningful) |
|---|---|---|
| **Explicit** | **Constat**: locations and observed output | **Usine**: finite gabarit/ordeal correctness tests |
| **Implicit** | **Performance**: computation by plugging/unification | **Usage**: cut, future consequences, compositional use |

Source §§1.3–1.5 makes *knitting* these blocks a goal, not a theorem obtained merely by naming them. **Usine** checks a vehicle against a specified finite family of tests; **usage** concerns potentially unbounded future interactions, which the finite tests do not enumerate. Girard distinguishes (i) convergence of cut-elimination and (ii) correctness of its output (§1.5, p. 5). Church–Rosser is relevant to composing future uses.

**Important qualification (§1.6, p. 6):** Girard explicitly calls the undertaking a *reconstruction* and says the construction uses translations of familiar proofs into **vehicles** and formula structure into **ordeals/gabarits** as examples. Thus the paper does not claim that a completely unspecified system of mathematical judgments spontaneously emerges from an arbitrary graph rewrite system. It seeks to explain why particular reconstructions are adequate.

## 2. The original analytic carrier (§§2.1–2.3, pp. 6–8)

The following conditions are **source definitions/restrictions**, not cosmetic representations:

1. **Terms and matching (§2.1):** first-order terms over denumerably many function symbols and variables. Girard states substitutions assign values to all variables, including variables outside a given equation. To match *separate occurrences* of terms, first rename their bound variables apart, and then unify. Non-matchability is called *disjointness*.
2. **Stars (§2.2):** a star consists of rays with **exactly the same variable set**; rays are pairwise **non-matchable**, a stronger condition than merely being syntactically distinct or even non-unifiable without renaming.
3. **Constellations (§2.2):** a **finite set** of stars, whose variables are local to their respective stars. The source additionally requires rays of the constellation to be pairwise non-matchable. It excludes zero-ray stars at this stage.
4. **Colour discipline (§2.2):** coloured terms have the form `c(t)` where the argument **contains no colours**. Colours occur at the outer prefix only. The paper uses complementary pairs (green/magenta, blue/yellow, red/cyan).
5. **Diagrams (§2.3):** **trees** with `N + 1` star occurrences and `N` edges; an edge pairs complementary-coloured rays. Each new step adjoins a **fresh occurrence** of a star from the constellation to a free coloured ray of an existing diagram. Source stars can therefore be reused in arbitrarily many distinct occurrences. The paper's trees are not an unqualified permission for arbitrary cyclic or self-looping connected ray-link graphs.
6. **Correctness/actualisation (§2.3):** edge equations are made on the **underlying uncoloured** terms. A diagram is *correct* when those equations are jointly matchable; it then yields the residual star of substituted free rays.

**Strong normalization in this source (§2.3, p. 8)** has *two* stated conditions: (SN1) finitely many correct diagrams, and (SN2) no correct closed diagram (without free rays). The normal form is the **finite set** of uncoloured residual stars from correct diagrams. Girard argues that it is again a valid constellation, including the non-matchability of residual rays, using the same-variable and disjointness hypotheses.

The paper also obtains a **third, derived obstruction** from SN1: in an actualised diagram, complementary free rays cannot admit substitutions that allow the diagram to be repeatedly chained with itself. This is not an independent third axiom of strong normalization (§2.3, end, p. 8).

**Cross-source boundary (interpretive, not a new equivalence theorem):** Girard I's source contract is substantially narrower than the later Eng–Seiller 2020/2022 and Eng thesis contracts that are differentiated in [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30). In particular, Girard I's tree requirement and **global disjointness of all rays of a constellation** cannot silently be replaced by ES2022's simple ray-link admissibility, nor by thesis ray-injectivity. Girard I's normal form as a **set** also should not be assumed to resolve Eng's subsequent indexed-output/multiplicity questions.

## 3. The order-of-execution qualification (§2.4, pp. 8–9)

Girard considers a choice between (a) eliminating two active complementary-colour pairs simultaneously and (b) eliminating one pair, then the other, treating inactive colours as ordinary unary constructors until selected. He states a Church–Rosser correspondence of results and says that simultaneous strong normalization implies staged strong normalization.

**The converse is explicitly said to fail** for stars of arity greater than two (§2.4, p. 9): an illustrated constellation is staged-normalizing but fails the full simultaneous condition. The proposed use of additional uncoloured duplicate symbols relaxes the initial non-matchability condition and is referred to the later non-deterministic theory.

Consequently, do **not** attribute to Girard I a general theorem of arbitrary staged active-colour elimination for nested subjective rays, nor a universally equivalent strong-normalization predicate across elimination schedules. Compare the separately scoped audit [girard-staged-colour-erasure-source-trace.md](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/docs/girard-staged-colour-erasure-source-trace.md).

## 4. Vehicles, gabarits and the actual correctness test (§§3.1–4.2, pp. 9–13)

Girard represents locations by unary terms such as `p_A(x)`, with fixed left/right tags `l`, `r` marking subformula locations (§3.1). A vehicle is the uncoloured constellation of identity links extracted from an ordinary MLL proof-net; the `⅋` and `⊗` rules relocate those locations (§3.2). This is **source translation**, not a proof that an arbitrary untyped constellation denotes a proof.

For a proof-net with conclusions `Γ`, a **gabarit** is the finite family of **ordeals** built from its `⅋` switchings and tensor/atomic/conclusion patterns (§3.3). The source introduces separate `q_A` locations to ensure that the lower testing layer is disjoint from the upper vehicle (§3.3, p. 10).

The source's correctness criterion (§4.1, p. 11), in schematic notation, is

```text
for every prescribed ordeal S:
    normalise(painted vehicle V + S) = [p_A(x) | A in Γ]
    AND this normalisation is strong in the paper's sense
```

There is also a **distinct cancelling ordeal** condition for atomic/propositional-variable selection:

```text
normalise(painted vehicle V + cancelling ordeal S) = empty constellation
```

The latter tests are not interchangeable with the usual one-star target. Girard uses them to forbid identity links between unrelated atoms or between two positive occurrences, without building that complementarity into the analytic link constructor (§4.1, pp. 11–12). His universal selection of a polarity for each propositional variable, consistently across its occurrences, is **another source requirement**.

Do not conflate: *(i)* the given finite gabarit and individual ordeal outcomes, *(ii)* the property of strong normalization, *(iii)* MLL proof-net correctness, and *(iv)* arbitrary future use. In particular, a finite list of test **inputs** does not by itself prove that evaluation/strong normalization is decidable.

## 5. How cut-elimination enters (§§4.2–4.4, pp. 12–15)

A cut is presented as a bracketed compound conclusion `[A ⊗ ~A]`. To perform it, colour matching locations of its two sides and add the explicit complementary feedback link (§4.2). For several cuts one can evaluate two active colours together or in stages, relying on the Church–Rosser discussion—with the explicit-form caveat (§4.2, pp. 12–13).

Girard then distinguishes correctness as **sense-as-format (usine)** from prospective consequence as **sense-as-use (usage)**. The latter predicts normalisation for future cuts that no finite test suite has enumerated (§4.3, p. 13). **Adequation** is the cut-elimination claim linking them (§4.4, pp. 14–15).

The presented argument sketches an atomic cut and a nontrivial multiplicative cut reduction. For `C = (A ⊗ B) ⊗ (~A ⅋ ~B)`, it relates a cut on `C` to cuts on `A` and `B` by analysing the appropriate ordeals and a three-star residual (§4.4, pp. 14–15). The text then explicitly notes that **an additional convergence argument for this rewriting remains needed** (last paragraph of §4.4, p. 15). Thus this passage should not be cited as a fully verified general cut-elimination metatheorem for every choice of tests or every calculus.

Similarly, §5 reworks exponentials through `A < B` and `A n B` with hidden conclusions and rejects treating isolated `!A`, `?A` and multiplicative units as free primitives of this reconstruction (§§5.1–5.2). Its §5.7 explicitly defers a serious independent-switching issue for exponentials to Girard II's non-determinism. That is a **stated dependency**, not a completed unrestricted exponential adequacy theorem in this paper.

## 6. A literal theorem-statement qualification (§2.1, Theorem 1, p. 7)

The source states both the existence of a principal unifier `θ₀` and that every unifier `θ` can be **uniquely** written `θ₀θ′`. In unrestricted substitutions, the *existence* is standard; **literal uniqueness of `θ′` is false unless extra conventions/equivalences are imposed**.

Elementary independent counterexample (no Lean formalisation claimed):

- Work in terms with variables `x,y` and distinct constants `a,b`; equation `x = y`.
- Let `θ₀ = [x ↦ y]`, fixing `y` and all other variables; this is a usual MGU.
- Let `θ = [x ↦ a, y ↦ a]`.
- Define `ρ₁ = [x ↦ a, y ↦ a]` and `ρ₂ = [x ↦ b, y ↦ a]`, fixing all other variables.
- For both `i=1,2`, `xθ₀ρᵢ = yρᵢ = a` and `yθ₀ρᵢ = yρᵢ = a`, while every other variable is fixed under `θ₀ρᵢ`; hence `θ₀ρ₁ = θ₀ρ₂ = θ` **as full substitutions**, yet `ρ₁ ≠ ρ₂` because their values on `x` differ.

**Conclusion:** The theorem's wording needs *some* residual-substitution normalization, domain restriction or equivalence relation before literal uniqueness is available. This finding does **not** refute MGU existence/principality, nor establish which intended qualification Girard had in mind. Record as a **source-statement caveat**, not a proof that execution is unsound. The existing Lean work must not quietly assume unique factorization where only factorization existence is justified.

## 7. Operational dependency map and bounded targets

| Claim or construction | Primary evidence | Status in this study | What remains |
|---|---|---|---|
| Matching = rename apart then unify | §2.1, p. 7 | Directly read | Compare precisely to chosen Lean matching primitives |
| Uniform variable sets + pairwise non-matchability | §2.2, p. 7 | Directly read | Treat as separate Girard-I contract |
| Connected tree diagrams + correctness | §2.3, p. 8 | Directly read | Do not import arbitrary later graph axioms |
| Finite correct diagrams + no closed correct diagram | §2.3, p. 8 | Directly read | Independently verify source's residual-disjointness argument |
| Strong normalization implies self-plugging obstruction | §2.3, p. 8 | Source argument inspected, not formalized | Formalize in Girard-I fragment or find boundary |
| Simultaneous vs staged evaluation | §2.4, p. 9 | Source caveat directly read | Reconstruct exact two-pair counterexample and its assumptions |
| Vehicle + ordeal + gabarit | §§3.2–4.1, pp. 10–11 | Directly read | Small independently checked MLL vehicle/ordeal pair |
| Cancelling atomic ordeals | §4.1, pp. 11–12 | Directly read | Concrete good/bad identity-link fixtures |
| Multiplicative cut preserved by testing | §§4.2–4.4, pp. 12–15 | Proof sketch read, **not verified** | Reconstruct local cut cases and missing convergence argument |
| Exponential development | §5, pp. 15–18 | Dependencies identified, **not proof-verified** | Follow into Girard II with exact non-deterministic switching semantics |
| Unique residual factor `θ′` | §2.1, Theorem 1 | Literal counterexample above | Seek intended restriction/equivalence, add to #30 |

## 8. Research consequence (our proposal, not Girard's theorem)

For a **source-specific** Girard-I calculus, a first adequacy experiment should encode a *vehicle* `V`, a *gabarit* `G`, a cut feedback `F`, and the observable success predicate on `V + S` for each `S∈G`. Ask whether correctness is preserved and whether cut feedback composes under the exact strong-normalization and colour-order assumptions.

Only **then** compare this to ES2022 diagram execution under an explicit translation. A common term datatype or a visually similar star graph does not imply equivalence of (a) the source admissible states, (b) permitted contexts, (c) normalization, or (d) counted outcomes.

For Synthetic, this is a **research test** of whether finite syntactic operations/tests support reliable future mathematical use; it is not already a proof of general mathematical interfaces, dependent judgments, or mathematical meaning.

## Next primary-source study

Proceed through Girard's [*Transcendental Syntax II: non-deterministic case*](https://girard.perso.math.cnrs.fr/trsy2.pdf), especially the exact status of (i) coherent alternatives, (ii) staged colour elimination, (iii) independent cut switching in exponentials, and (iv) correspondence with the deterministic fragment. Then inspect Girard III/IV for the subjective/orthogonality extensions **before** attempting a cross-paper theorem.

**Literature-evidence policy:** Every new claim gets a section/page and is tagged *direct reading*, *proof reconstruction*, *checked example*, *Lean theorem*, *suspected erratum* or *proposed extension*. #99 tracks reading; #30 receives confirmed fidelity discrepancies; #58 alone decides the research-priority gates.
