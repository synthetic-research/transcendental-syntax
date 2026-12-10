# Girard, *Transcendental Syntax III: Equality*: primary-source audit

> **Archive.** Notes, scripts and Lean code that this note cites and that are no longer in the repository are kept at the archive tag [`pre-reconstruction`](https://github.com/synthetic-research/transcendental-syntax/tree/pre-reconstruction), and its links to them point there.

**20 October 2026 · Primary source:** Jean-Yves Girard, [*Transcendental Syntax III: Equality*](https://girard.perso.math.cnrs.fr/trsy3.pdf), 25 February 2018, author's 21-page PDF, §§1–6.2.

**Research governance:** #99 tracks direct primary-source reading; #58 remains the **sole canonical theorem/counterexample research-priority tracker**; #30 records proved source-version discrepancies/errata; #17 tracks Lean theorem-to-source correspondence. Girard I and II are under source review in PRs #100 and #101.

**Evidence discipline:** This is a direct reading of the named sections, argument structure, examples, and stated limitations, including typeset formula inspection. It **does not** independently verify every theorem, every full normalization or soundness argument, or the purported general proof-theoretic meaning of equality. Independent calculations are labelled. No Lean results or cross-edition equivalence are claimed.

## 1. What "equality" means in this paper (§§1–2.1, PDF pp. 1–4)

Girard's complaint is that conventional predicate calculus treats equality as an extralogical axiomatized predicate, and Leibniz equality `a=b ⇔ ∀X(X(a)⇒X(b))` presupposes an external decision about which properties of an individual are legitimate. His proposed alternative changes **the nature of the individuals**: treat them as certain linear propositions and equality as **linear equivalence**

```text
a ≡ b := (a ⊸ b) & (b ⊸ a).
```

This is a proposed *logical reconstruction*, **not** first-order term unification, proof-assistant definitional equality, alpha equivalence, identity types, or independently established ordinary mathematical equality.

His opening objection to `∀x A ⇒ ∃x A` is about existence when no individual is given (an empty-domain-capable logic). **Qualification:** standard first-order logic with stipulated nonempty domains is not thereby shown unsound under its own assumptions. Girard questions that stipulation as a foundational choice. Treat this as a disagreement over intended logical foundations rather than a universally accepted error in FOL.

## 2. Individuals as multiplicative expressions (§§2.2–2.5, pp. 4–7)

The paper does **not** identify an individual with *every* proposition:

- §2.2 supplies a particular **phase-semantics illustration** with `ℤ` and a chosen orthogonality subset, showing that linear facts need not collapse to two truth values. This motivates the possibility of indefinitely many distinct logical individuals; it is not a full completeness result.
- §2.3 takes **multiplicative propositions** as individuals. Because **0-ary multiplicative connectives are disallowed**, there are **no closed designated individuals**. A term is a *parametric multiplicative expression* `C[αᵢ]` in variables, with repetitions permitted and without negative occurrences of the term variables.
- For `ρ=C[αᵢ]` and `σ=D[βⱼ]`, the account of `ρ≡σ` uses **two bijections** `φ` and `ψ` of variable-occurrence positions, matching their labels and satisfying connective inclusions `C⊆_φ D`, `D⊆_ψ C`. Girard says these inclusions imply isomorphism of the connectives; **when variables repeat, the two bijections need not be unique or mutually inverse** (§2.3, p. 6).

**Consequence for interpretation:** the proof of equivalence can retain *witness data*. Do not identify proof identity with deciding syntactic equality of expression values, and do not mistake this claim for proof irrelevance or a dependent identity-type computation rule. The precise proof-equivalence quotient is an **unresolved formalization question**.

### Injective pairing (§2.4, p. 6)

Girard proposes the multiplicative pairing expression

```text
pair(α, β) := (α ⅋ β) ⊗ (α ⅋ α ⅋ β).
```

The source relies on a **prime decomposition** of multiplicative connectives into tensor and par constituents (claimed unique up to indicated permutations/equivalences). Write `p` and `q` for the multiplicities of a fixed par-prime component in `α` and `β`. The two tensor factors then have multiplicities

```text
m = p + q;    n = 2p + q.
p = n − m;    q = 2m − n.
```

**Independent algebraic check:** this map is injective on any componentwise integer/nonnegative-multiplicity vectors on its image. **Independent finite diagnostic (Python, not Lean):** enumerate `p,q∈{0,1,2,3}³`; all **4,096** input pairs give distinct output pairs `(m,n)`, with **zero collisions**. This does **not** verify the source's essential **unique prime factorization lemma** for arbitrary multiplicative connectives, nor logical injectivity with all its proof-equivalence identifications. Those are the *actual* missing mathematical dependencies.

§2.5 **asks** whether suitable logical individuals could support the first-order Peano axioms and distinguishes classical limitations from potential nonsequential phenomena. **No construction of a fully adequate, axiom-free Peano arithmetic is established by this section**.

## 3. Derealism: moulds and épures (§§3.1–3.2, pp. 7–10)

Girard revisits the second-order encoding of iteration. For a translated existential statement, a vehicle `V` cannot alone determine an ordeal that should test an **unknown existential witness**. The witness is itself a **gabarit** (a testing structure). The proposal makes it part of the data: a subjective **mould** `M` carried together with the objective vehicle.

A compound object `V+M` is an **épure**; a remaining external ordeal `O` tests `V+M+O` for strong normalization and the prescribed conclusion.

The paper describes this as **derealism**: the object now contains a subjective/testing component. Crucially, Girard explicitly says that the mould can *postulate* its own **usine/usage** alignment. This is a foundational difficulty, **not** an established way to erase the difference between supplying evidence and justifying future composition.

§3.1 compares the mould with typing information carried inside a typed term while the vehicle resembles an erased lambda term. **This is an analogy, not a categorical/comprehension-model construction or a proof of dependent type theory from stellar graphs**.

## 4. Objective/subjective and animism (§4.1, pp. 10–11)

Girard extends the original **prefix-only** colour grammar:

- **Objective rays:** uncoloured `t`, or `c(t)` with no internal colours.
- **Subjective rays:** internally coloured terms, e.g. `x·cya(y)` or `red(red(r))`.
- **Animist stars:** contain a mixture of objective and subjective rays; a non-animist star has only one kind.
- **Épures:** constellations **without animist stars**; arbitrary constellations are **animæ**.

Girard says substitutions of non-animist stars preserve their classification as non-animist (though an objective star may become subjective), and **normal forms of épures remain épures**. These are *source claims* to be reconstructed in the exact Girard III calculus, **not** theorems already supplied by the ES2022 objective-prefix contraction modules.

**Source-level loss-of-information warning:** a decomposition `C=V+M` does **not** in general reconstruct `C`, because **nontrivial coherences may connect its vehicle and mould** (§4.1, p. 11). Treat independent storage of `V` and `M` as a candidate *inadequate interface*, not as a proved equivalent representation; a concrete source-admissible distinguishing context is left for #64.

Terminology caution: Girard III's *subjective* syntax cannot simply be equated with Eng's thesis's **recursive underlying erasure** or its §49.50 **exposed inner polarity**. Similar words do not establish equivalence of operational definitions; compare the existing direct [staged-colour audit](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/docs/girard-staged-colour-erasure-source-trace.md).

## 5. Consistency and cut preservation (§§4.2–4.4, pp. 11–14)

Section 4.2 gives explicit ordeals for the additive units and a cancelling case. §4.3 **strengthens what counts as a proof**:

1. The candidate is a compliant **épure** `V+M` (no animist star).
2. Its objective **vehicle is a sum of binary stars**.

Girard constructs a compliant **anima/preproof** for additive falsehood `0`, but argues **no compliant proof** exists: any would need a star mixing objective and subjective rays, forbidden in an épure. This is a **consistency argument in the stated source criterion**, not a universal no-contradiction theorem about all graph calculi.

§4.4 analyzes a nontrivial additive cut on `[⊤⊗0]` using an **η-expansion along three sublocations** and a family of ordeals, including cancelling ordeals. It establishes the targeted normalization relation for that example. **At the end, the source says proofness is preserved 'provided normalisation converges'**. Do not report unconditional global convergence, an unrestricted Church–Rosser theorem, or full quantified cut-elimination from that conditional argument.

## 6. First-order quantification is location-indexed (§5, pp. 14–19)

**Explicit source scope statement (§5 opening):** Girard treats the **usine side only** and **skips adequation with usage** in the first-order predicate-calculus development.

- **Variables (§5.1):** quantified `α,β,γ` are *declared addresses/locations*, distinct from the `x,y,z` used by first-order matching in rays. Sequents carry an explicit declaration context `⊢_β Γ`. The universal rule introduces/removes a generic name, while existential witnesses `σ` may involve **only previously declared variables**. There is no closed individual to invent a witness from the empty context; hence the paper blocks the undesired `∀α A⇒∃β A[β/α]`.
- **Explicit substitution (§5.2):** quantified variable occurrences are connected through visible addressing stars; occurrences in a formula body and in existential witnesses use **different marked sublocations**. Substitution is a part of the mathematical object being tested rather than a meta-level external substitution.
- **Universal and existential tests (§§5.3–5.5):** synchronise `α` with its dual, control genericity, and use a subjective mould for the witness. The paper works an example `σ=β⊗β` with positive/negative test components and copy-sensitive locations.
- **Predicate variables (§5.6):** explicitly described as a **sketch**. Girard finds that linear tensor/par switchings yield an **overstrong and faulty linearity principle** when used with arbitrary future existential moulds. He proposes instead using **nonlinear** connective switchings. The paper does not close the full logical adequacy proof for predicates.

None of these constructs are by themselves a complete context-indexed substitution/comprehension system of the sort required to interpret dependent judgments.

## 7. Epidictics names a missing foundation (§6, pp. 19–21)

For an existential witness, a pair `G, G̃` is *intended* to be genuinely dual. Girard notes an identity-style ordeal can check **one direction** of the comparison, but **the reverse direction needs cut-elimination/adequacy**. The two sides may therefore remain a **strict** and a **lax** representation of the same intended witness.

He compares this partiality to **Schütte's three-valued partial valuations**, **dinaturality and its compositionality conditions**, and **strict/lax versions of sets**. **Epidictics** is his name for **asserting totality of particular classes of moulds**, thereby restricting quantification to a domain where future use is supposed to be justified.

This source does **not** solve the problem of **one unrestricted, untyped quantifier** or full higher-order use. §6.2 explicitly says the structure of the epidictic layer remains a **blank frontier** and asks what is proved by type-theoretic judgments of the form **'A is a type'**. That is a foundational *question*, not a source-proved general dependent-type interpretation.

## 8. Evidence and proof-obligation ledger

| Claim | This study established | Remains unverified |
|---|---|---|
| Linear equivalence `a≡b` | Direct **definition/proposal** (§2.1) | Equivalence to intended mathematical or identity-type equality |
| Two possibly noninverse witness bijections | Direct **source statement** (§2.3) | Exact quotient on equal proofs and its compositionality |
| Pairing injectivity | **Algebraic inverse + 4,096-case diagnostic** (§2.4) | Full prime decomposition and logical injectivity theorem |
| `C=V+M` with cross-coherence | Direct **source warning** (§4.1) | Source-specific minimum sufficient interface and context distinguishing its loss |
| Excluding proofs of `0` | Source **consistency argument** (§4.3) | Independent formal normalization/ordeal proof |
| Cut preserves proofness | Source **conditional argument** (§4.4) | Convergence and comprehensive cases |
| Address-scoped quantifier system | Source **rules/tests** (§5) | The explicitly omitted *usine→usage* adequacy |
| Strict/lax mould totality | Source **open problem** (§6) | Mathematical characterization and proof of adequate classes |
| Synthetic's dependent judgments | **No theorem claimed** | External judgment/substitution/comprehension coherence (#58 D) |

**Next source study:** [Girard IV, *Logic Without Systems*](https://girard.perso.math.cnrs.fr/trsy4.pdf), to reconstruct its orthogonality, behaviour closure and proposed system-free logical meaning before comparing these with III's epidictic layer and Eng's concrete execution. Keep *source statement*, *mathematical reconstruction*, *checked example*, and *verified Lean theorem* separate. This issue does **not** reorder #58's research priorities.
