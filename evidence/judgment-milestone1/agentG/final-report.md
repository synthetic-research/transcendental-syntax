# Agent G: Girard's later transcendental syntax and Ludics, assessed against R1–R5 (#58, Milestone 1)

**Labels.**
- **[read]**: I read the passage in the source.
- **[secondhand: via X]**: I have it only through X.
- **[analysis]**: my own deduction from passages I read.
- **[hypothesis]** and **[analogy]** mean what they say.

**Pages.**
- **Girard's papers (TS I–IV, ヲ):** the printed page numbers of the author PDFs in S/next-phase/agentB.
- **Locus Solum (LS):** the MSCS preprint `girard-0`, where the PDF page equals the printed page. Its text layer is garbled, so I rendered the pages and read them as images.
- **Eng's thesis:** HAL v2 PDF pages.
- **arXiv and LMCS papers:** PDF pages.
- **Copies I have only as HTML:** section numbers.

I claim no novelty. The earlier audits on `main` (Girard I–IV, the staged colour-erasure trace, the subjective-erasure gate) were used and not redone.

**One correction to the brief:** TS III is about equality and first-order quantification. The exponentials are in TS I §5, TS II §4 and ヲ §§2.2.4, 2.4.2 and 4.3. I read all of these.

**How Girard forms judgements** [read]:
- **Sequent.**
  - TS I uses `⊢ Γ, Δ` with Γ nonempty and Δ the hidden, reusable conclusions (App. B, p. 21).
  - ヲ uses `⊢ Λ, Δ` with Δ nonempty and Λ "la partie non linéaire du contexte" (§2.2.4, p. 9).
- **Type.**
  - In TS I it is a gabarit, a finite set of ordeals (pp. 4, 10). TS IV A says "A type (Church style) is a (finite) battery of tests" (p. 22).
  - A behaviour is a biorthogonal (TS IV Def 1, p. 4). In ヲ (Def 9, p. 13) a behaviour also needs a base and an anti-base.
  - ヲ's superego is a finite preorthogonal: (18), p. 17.
- **Usine and usage.**
  - **Usine:** finite tests, checked *a posteriori*.
  - **Usage:** the cut (BHK), *a priori* and unbounded.
  - **Adequation:** cut elimination, delegated to set theory.
  - Sources: TS I §§1.4–1.5, pp. 4–5, and §4.3, p. 13; TS IV A.3; ヲ §2.4, pp. 16–17, where typing "ne se fait pas dans un système : il est lui aussi interactif".
- **Type formation.** "A is a type" is called *epidictic* and left open: "epidictics is but a name on a blank area" (TS III §6.2, p. 21).

---

## 1. The R1–R5 tables

### 1a. Girard's later transcendental syntax (TS I and II 2016, TS III 2018, TS IV 2022, ヲ 24 November 2026)

| | What it provides [read] | Under which hypotheses | Proved or claimed |
|---|---|---|---|
| **R1: open objects and contexts** | **The objects.** A proof is a located constellation (the vehicle), correct when `V+S` normalises to `⟦p_Γ(x)⟧` for every ordeal S (TS I §4.1, p. 11).<br>**Reusable assumptions** are hidden conclusions with copies `p_A(t·u)`: "no way to foresee neither the number n of instances nor the actual values of the tᵢ: they depend upon the ordeal" (TS I §5.2, p. 15).<br>**Sequents of behaviours** (ヲ Def 12, p. 14): F is cut with tests of all conclusions but one, and must land in the remaining one.<br>**Additive context:** an incoherent sum (TS II §3.1, p. 8); in ヲ, delocated three times and wired (§4.4.2, pp. 33–34).<br>**What must be kept:**<ul><li>coherence across copies (TS II, p. 2);</li><li>provenance: "two stars with the same rays are considered equal only if … built … from the same dendrite" (TS II, p. 4);</li><li>sharing: variables "qu'on peut changer globalement mais pas localement"; `∫f(x,y,y) ≁ ∫f(x,x,y)` (ヲ §2.2.5, p. 10).</li></ul> | <ul><li>deterministic constellations, with pairwise non-matchable rays (TS I §2.2, p. 7; ヲ Déf 2, p. 5);</li><li>the rays of a star share exactly the same variables (Déf 1);</li><li>strong normalisation;</li><li>sequents nonempty (ヲ pp. 7–8);</li><li>supports pairwise disjoint (Def 12)</li></ul> | <ul><li>Definitions.</li><li>Superegos are given connective by connective, often with one-line proofs ("Fastoche", "Immédiat": ヲ pp. 14, 16, 28).</li><li>A representative superego is open: ヲ §3.2.5, pp. 24–25.</li><li>I found no separation theorem.</li></ul> |
| **R2: substitution as interaction** | **Unification** acts on stars and on coherence ideals `θ⁻¹I` (TS II §§2.1–2.2, pp. 5–6).<br>**Context re-addressing:** `p_C(t·u) ↦ p_C(t·(u·y))` under promotion (TS I §5.3, p. 16; TS II §4.1, p. 11). The exponential cut ♯D cuts with associator stars `⟦Lᵢ[(x·y)·Z], L′ᵢ[x·(y·Z)]⟧` (ヲ §2.3.3, p. 16).<br>**Contraction** is diagonalisation, "le passage de f(x, y) à f(x, x)" (ヲ p. 31).<br>**Explicit substitution:** through relays at pα (TS III §5.2, pp. 15–16). The second-order version is "bien pénible… je m'en dispense" (ヲ p. 37). Substitution among witnesses "n'a nullement besoin d'être internalisée", and the passage is left "en pointillé" (ヲ §4.5.4, p. 39). | **Strictness:** only for locative, partial operations. Example: A⊗(B⊗C) = (A⊗B)⊗C, whereas the total version "n'obtient que des isomorphismes" (ヲ §1.3, p. 3; §4.2, p. 27; Annex A, pp. 41–42). | **Claimed:**<ul><li>Church–Rosser: TS I §2.4, pp. 8–9; TS II, p. 8 ("slightly incorrect"); ヲ p. 7, invisible stars, "je n'ai pas vérifié les détails".</li><li>Expansionnelles: the CR condition (20) is "sensible à la substitution" (ヲ p. 18).</li><li>The cut theorem: one line, "composition des fonctions" (ヲ p. 16). TS IV p. 3: there is "no univoque way" to read a merger of designs as a composition.</li><li>First-order usage is skipped (TS III, p. 14).</li></ul>**No coherence theorem.** |
| **R3: context extension** | <ul><li>Extension by a fresh disjoint support (ヲ pp. 11, 14).</li><li>Declared variable lists `⊢^β Γ`, with ∀ discharging the variable (TS III §5.1, p. 15; TS IV, p. 17).</li></ul> | — | **Absence:** no comprehension (extension by a dependent type) in TS I–IV or ヲ |
| **R4: dependency, Π and Σ** | **First order:**<ul><li>individuals are multiplicative propositions, "only… parametric expressions" (TS III, p. 5);</li><li>∀α through the switches ∀⊗, ∀⅋ and ∀Id (p. 16);</li><li>∃α through moulds that depend on the declared variables, "always subjective" (p. 17).</li></ul>**Second order:**<ul><li>∀ is ∩ and ∃ is `∼∼(∪)` (TS IV (7)–(8), p. 20; ヲ (31), p. 36);</li><li>superegos from three values per variable, nine for two (ヲ (32), p. 36).</li></ul>**Families:**<ul><li>parametric candidates `G_{m,n}` with a uniform base (TS IV (12), p. 21);</li><li>epidictic primitives `E[i, τ, u₁…u_k]` (ヲ, p. 37).</li></ul>**Pointwise is not uniform:** "holds pointwise but… the proofs do not proceed from a common design" (TS IV, p. 19). | <ul><li>Moulds are only partially complementary: ordeals check `∼G̃ ⊸ G`, and "the converse cannot be checked" (TS III §6.1, p. 19).</li><li>The second-order superego is justifiable only in ZF: "rebelle à toute justification interactive" (ヲ pp. 39–40).</li></ul> | First order is given at the usine level only. **Dependent Π and Σ over terms are not provided.** Dependency is reduced to propositional parametricity: "quantification is a matter of propositional logic" (TS III, p. 20). |
| **R5: identity** | **Equality of individuals:**<ul><li>linear equivalence `t = u := (t⊸u) & (u⊸t)` (TS III §2, pp. 4–6; TS IV, p. 18);</li><li>a proof has content, "two unrelated bijections" (TS III, p. 6).</li></ul>**The identity link** is checked *a posteriori*; the cut is *a priori* (TS I §4.3, p. 13).<br>**Generic three-value tests** are sufficient, not necessary (TS IV A.1, p. 23).<br>**In ヲ:**<ul><li>Thm 1: identity is a delocation wire (p. 15);</li><li>フ ≡ ヲ holds only "normatively", and is invisible (p. 26).</li></ul> | **Transport** is linear as justified, "definitely faulty" in general. The proposed non-linear fix is "rather sketchy" (TS III §5.6, p. 19). | **One level of identity only.** There is no identity of families and no elimination principle. |

### 1b. Ludics (Locus Solum and its successors)

| | What it provides | Hypotheses | Status |
|---|---|---|---|
| **R1** | **Contexts** are pitchforks Ξ ⊢ Λ, with disjoint loci and at most one handle (LS Def 2, p. 6); open normalisation is §2.1.4, p. 17 [read].<br>**Separation:** `D ≼ D′` iff `D′ ∈ D^⊥⊥`, a partial order (LS Thm 2, pp. 25–26; Curien II Thm 4.14, p. 39) [read].<br>**Closure principle** (LS Thm 5, p. 29) [read].<br>**Relative to a type:** equal verdicts against `G^⊥` iff equal incarnations (LS Def 47 and Prop 16, p. 59) [read]. | <ul><li>Affine: contraction would ruin normalisation and separation (LS, p. 103).</li><li>Daimon tests: `Opp_c` (Def 19, p. 25).</li><li>Polarity makes normalisation deterministic (p. 16).</li><li>Incarnation rests on stability (Thm 3, p. 28; Thm 8, p. 31).</li></ul> | Proved.<br>**With repetitions** separation fails (Basaldella–Faggian, Ex. 6.5, p. 32) and is dropped. Internal and full completeness (MELLS) are recovered with non-uniform tests (pp. 33–35; Thm 11.17, p. 58) [read]. |
| **R2** | **Delocation by cut with the fax:** `⟦Fax,D⟧ = ρ(D)`, `⟦Fax,D,E⟧ = ⟦ρ(D),E⟧`, and faxes compose (LS (17)–(19), p. 19). Relative locations compose (p. 76).<br>**Associativity**, "without hypotheses of totality" (Thm 4, p. 29).<br>**With variables** (Basaldella–Terui, Thm 1.12, p. 9): `⟦D[N/y]⟧ = ⟦⟦D⟧[⟦N⟧/y]⟧`; full Church–Rosser is open (p. 10).<br>**The category BV** composes through delocations plus incarnation, because "composites of material designs need not be material" (Def 41, p. 52). Its laws are not proved there. | **The "spiritual dilemma"** (LS §4.2.2, pp. 38–39; Rem. 9):<ul><li>partial and strict ("real equalities, not isomorphisms");</li><li>or total and delocated ("only (canonical) isomorphisms").</li></ul>LS chooses strict and partial (p. 39). | **Proved:** strict associativity and the delocation laws.<br>**Type substitution:** MALL2 cut elimination needs η-expansion to repair substituted proofs (Thm 27, p. 74).<br>**Reindexing of families:** absent. |
| **R3** | Extension of a pitchfork by a disjoint locus only. Sironi's Σ-pairs with projections (Sironi §4.2, pp. 24–25) [read]. | — | **Absence:** no dependent context extension or comprehension in the sources I searched |
| **R4** | **Quantifiers:**<ul><li>`∀d G_d` is ∩ and ∃ is `(∪)^⊥⊥` (LS Defs 42–43, p. 54);</li><li>first order is an intersection over an external set D, with equality `=_{d,d′} ∈ {1, 0}` (Def 44, p. 57);</li><li>"∀d∃e G_{d,e} = ∃f∀d G_{d,f(d)} is badly wrong" ((112), p. 57);</li><li>LS does not treat usual first order (p. 53). Uniformity would need PERs (§7, pp. 58–65; p. 116).</li></ul>**Sironi:**<ul><li>`Π_{x∈A}B(x) := {D minimal | ∀A ∈ A, ⟦A,D⟧ ∈ B(A)}`;</li><li>`(Π)^⊥⊥ = ∩ₓ (x ⇒ B(x))^⊥⊥`: Prop 9, p. 22; the closure is "really crucial" (Rem. 3, p. 23);</li><li>Π and Σ are principal (Props 10–11, pp. 23–24);</li><li>β by associativity (table, p. 23);</li><li>"first order in Ludics is still an open question" (p. 2) [read].</li></ul>**Fleury–Quatrini 2004:** first-order quantifiers with a uniformity property on families of designs; full completeness extended from MALL2 [secondhand: publisher abstract; Lecomte–Quatrini 2009, p. 8 fn. 3]. | Families are indexed externally, by a set or by canonical designs. Affine. | Sironi's propositions are proved for her definitions. **Missing:** contexts beyond one variable, substitution laws for families, and identity types. |
| **R5** | <ul><li>Identity is observational (separation; Prop 16).</li><li>Bihaviours: PERs introduced interactively (Defs 49–51, p. 60; (137), p. 65).</li><li>**Polymorphic lemma:** a uniform design at a variable is a weak fax, "which enables one to reconstruct the identity axioms" (Thm 31, p. 81).</li></ul> | Linearity | Proved.<br>**Missing:** identity types.<br>**Locativism against "everything up to isomorphism"** (LS dictionary, p. 160). |

### 1c. D3's hypotheses

| | Associative operation | Measurement | Closure or coherence |
|---|---|---|---|
| **TS / ヲ** | <ul><li>Flows compose associatively with a 0 and a neutral `x ⊸ x` (TS I A.1.1, p. 19).</li><li>Church–Rosser of normalisation is only claimed (see R2).</li></ul> | <ul><li>Weights 2−k and −k (TS IV §§3.3–3.6, pp. 10–13).</li><li>The gain, with `$(D_E) + $(E_D^−) = 2` for alethic interactions (ヲ Defs 18–19, pp. 23–24).</li><li>Truth (Def 20).</li><li>Stability under consequence: a sketch (p. 25).</li><li>The representative superego is open (p. 25).</li></ul> | <ul><li>Biorthogonals with a base and an anti-base (ヲ Def 9).</li><li>Coherence spaces on stars, through finitely generated ideals (TS II, p. 6).</li></ul> |
| **Ludics** | Proved:<ul><li>LS Thm 4;</li><li>Curien II Thm 4.16, p. 40;</li><li>Basaldella–Terui Thm 1.12;</li><li>Basaldella–Faggian Thm 4.25, p. 19, with repetitions.</li></ul> | <ul><li>Convergence to the daimon.</li><li>Maurel's coefficients [secondhand: via Basaldella–Faggian pp. 60–61; Curien II, p. 45].</li><li>Basaldella–Faggian's indexed silent actions.</li></ul> | <ul><li>Behaviours (Def 20, p. 31).</li><li>Internal completeness (Thms 10–11, pp. 39–40; Def 22, p. 33).</li><li>Stability and separation.</li></ul> |

---

## 2. Obstacles, R2 first

1. **Strict against total.** In both frameworks, on-the-nose laws hold only for locative, partial operations. Total operations need delocation and give canonical isomorphisms.
   - Girard derives their canonicity "des égalités sous-jacentes" (ヲ p. 3; LS pp. 38–39).
   - Dependent substitution needs reindexing that is both total and strictly functorial, and neither framework constructs it.
   - [analogy] Locations as a strictification device, like a fixed choice of names.
2. **Variables against addresses** [analysis].
   - Ludics designs have no variables, so its equalities are literal.
   - In stellar resolution variables are local to stars, so its equalities hold at best up to renaming. The repository's composition holds "up to padding and renaming" (foundational report §6.1).
   - So the answer to "up to which equality" depends on this choice of syntax.
3. **The sources stop short of a substitution law justified by interaction.**
   - First order is given only at the usine level (TS III, p. 14).
   - Second-order explicit substitution is left unwritten, and substitution among witnesses is left external (ヲ pp. 37, 39).
   - Church–Rosser, and with it associativity, is unverified (ヲ p. 7).
   - Girard flags that types embedded in designs make Church–Rosser "sensible à la substitution" (ヲ p. 18).
4. **Witnesses are only half-checkable.**
   - Ordeals check `∼G̃ ⊸ G` but not the cut; the "hexagonal" diagrams show "a want of compositionality" (TS III §6.1, pp. 19–20).
   - The choice of witness pairs is epidictic and justified in ZF (ヲ pp. 37–40). What is substituted must be total, and interaction verifies only half of that.
5. **Reuse breaks observation.**
   - Contraction is excluded from Ludics because "normalisation and/or separation would fail": `F^⊥` is a hyperplane, while `{φ(A)⊗ψ(A)}` is "a quadratic variety" (LS, p. 103).
   - Repetitions kill separation (Basaldella–Faggian, p. 32). Types are recovered only with non-uniform or non-deterministic tests (Basaldella–Faggian, p. 35; Basaldella–Terui, p. 28: "when proofs admit contraction, models have to be nondeterministic").
   - Dependent contexts reuse variables, so linear results do not transfer: Ludics separation, and the repository's M2.9 under H3.
6. **Transport along an identity needs reuse.** It is justified only linearly, and the non-linear fix is a sketch (TS III, p. 19).
7. **Dependency is indexed externally.**
   - Ludics' first order is an intersection over a set, and choice fails ((112), p. 57).
   - Uniformity needs PERs.
   - Sironi's families are given externally, and her Π needs the closure.
   - No source derives the structure of a family from interaction.
8. **Canonical forms are not closed under composition.** BV re-incarnates its composites (LS, p. 52), and Sironi uses inclusion-minimal designs. So substitution can at best be strict on representatives taken up to incarnation, that is, up to observational equivalence relative to the type (LS Prop 16) [analysis].

---

## 3. How the repository's results bear on this scope (real connections only)

- **M2.9 and Ludics separation, with LS Prop 16.**
  - Both identify objects by observation, linearly: LS literally, with daimon tests; M2.9 up to `~E`, with acceptance by failure for the class partition.
  - Ludics' proof uses affinity (Curien II, Rem. 4.15, p. 40) and fails with repetitions. M2.9 assumes H3.
  - Prop 16 is the relative version that the plan's generated-test question needs.
- **Theorem P, Proposition F, the exact covers, and Girard and LS.** The same mechanism recurs beyond TS I §4.1:
  - TS III §5.3, p. 16: ∀Id excludes "an épure making use of the sole sublocations (lx)y and (rx)y";
  - TS IV §3.5, p. 12;
  - ヲ (32), p. 36, with X1 = ヲ "pour éviter un gag", that is, pre-split designs (p. 38).

  In PI⚓ the uninstantiated tests, Des(Γ) with Lemma B (each leaf held once), seem to do X1's job. That fits ablation (e) [analysis; to check].
  - The exact-cover theorem says how small Girard's 3^k-value superego can be.
  - LS Thm 31 derives the identity axioms from uniformity over all valuations: another mechanism for the same selection.
  - TS II A.2 (p. 14) imposes binary proofs by decree; Theorem P derives them.
- **I_cl and TS II Annex A.4.**
  - A.4's equation (1), `C[…Dᵢ…] = C^⊥[…Dᵢ^⊥…]^⊥⊥`, is "the abstract form of sequentialisation… the adequation of l'usine (C₀) w.r.t. l'usage (C)", for a dense subset such as the switchings (pp. 15–16). Girard argues it by η-expansion and a cut-elimination argument (pp. 16–17).
  - Its formula-level case appears to be (S4), which A.12 proves by the same route (cut, then Lemma K).
  - The foundational report credits Danos–Regnier and Acclavio–Maieli only. `girard-ii-2016-primary-source-audit` lists A.4 as "inspected, not verified".
  - `Pass_cl = Pass_I` instantiates ヲ's open question "comment savons-nous que ce surmoi est représentatif ?" (p. 17) for MLL in PI⚓.
  - [reading + analysis; the attribution should be checked]
- **Composition.**
  - The laws of the generalised calculi (A.11) work out what ヲ asserts in one line (Thm 2) and what LS defines for BV.
  - LS shows the extra step that strictness needs: re-incarnation.
- **H3.**
  - The reasons H3 matters are on LS pp. 16 and 103 (polarity, contraction). R11's recovery of H3 parallels Ludics' polarity [analogy].
  - The R01 dead stars are non-incarnated parts. ヲ restricts to incarnated designs, "toutes les étoiles… utilisées par les tests" (Prop 7, p. 29): a source-backed restriction for the open dead-star question.
- **The contextual-sharing counterexamples** match:
  - ヲ, p. 10 (global but not local renaming);
  - Déf 1 (shared variables in a star);
  - TS II, pp. 2 and 4 (coherence across copies, provenance);
  - LS orthogonality against a whole family (E_σ) of counter-designs (Def 17, p. 25).
- **Measurement.** ヲ's gain identity (p. 24) is the tree case of the multiplicative phase's `w(P) + w(Q) = 2(c − β₁)`.
- **Witness multiplicity (B1.0).** In TS II (pp. 4, 7), equal stars that come from different dendrites stay distinct.

---

## 4. Candidate falsifiable targets

**T1 [B1.5, positive half; D4]. Relative incarnation as the interface for generated contexts.**
- **Setting.** R01, on the polarised linear sector. A context is a cut with designs, followed by generated tests: the closure principle's form.
- **Conjecture A.** Contextual equivalence equals equality of pairings (the forgetful map of §3.4), so groupings are invisible.
- **Conjecture B** (from LS's daimon tests). In R00, where tests accept by failure, the generated formula tests already separate fibre-mates.
- **Template.** LS Prop 16, which needs stability. Check the stellar analogue first: is there a least sub-constellation fixed by the test class?
- **What decides it:**
  - one separating context refutes A;
  - a hand proof that the unique classes visit only pair edges proves A, with stated restrictions;
  - incompatible visited parts refute the incarnation formulation.
  - The 8-leaf family behind M2.9 gives a finite computation.

**T2 [D1, with a D2 sub-check]. First-order explicit substitution on the usage side (TS III §5).**
- **Setting.** `⊢^β Γ` with multiplicative individuals; Girard's own example is σ = β⊗β (p. 17). Encode with prefix colours, and a ν-marker in place of the inner grn and mag (ヲ §3.2.1).
- **Claim.** The cut ∀β/∃β with witness τ executes to the proof whose moulds are those of σ[τ/β], and the relays compose with a unit. State the equality reached: presentation, or padding.
- **Prediction from §6.1.** It holds for an actual-negation mould pair and fails for a partial pair that passes the ordeal. That would locate where interaction stops justifying substitution.
- **What decides it:** one executed cut. A counterexample is a cut whose output fails the ordeals of the conclusion.
- **Sub-check, preliminary** [analysis]. I decoded the greyscale PDF with the key words on pp. 13 and 17: "magenta" is an unframed light box, "green" a framed light box, "blue" a framed dark box.
  - Under head-only stripping, the relays link grn↔grn and mag↔mag through qα.
  - Under the thesis's recursive erasure (§48.7, §49.27), the two relays of p. 16 become linkable to each other. They then actualise into the direct connection `⟦p_{αᵢ}, q_{αᵢ}⟧`, which Girard writes the construction avoids.
  - Also under recursive erasure, the two same-paint rays of the ∃ ordeal (p. 18) get one underlying term, which violates TS I §2.2's disjointness.

**T3 [D3; B1.4]. ヲ's associativity claims.**
- **(a) Invisible stars** (§2.1.3, pp. 6–7). Prove Church–Rosser, one step against two, for deterministic constellations, or refute it on a finite example. Start from ⟦x,x,x⟧, whose magenta/green normal form Girard states as {·⟦x,x⟧}.
- **(b) Expansionnelles** (p. 18). Find a constellation where condition (20) forces G = J in two steps but not in one, as Girard himself warns. Or prove Church–Rosser when copies carry fresh variables or ground indices only.
- **Why it matters.** ヲ's cut theorem and its superegos need an associative operation.

**T4 [D1/D3; Ludics, independent of the substrate]. Strict reindexing up to incarnation.**
- **Setting.** Extend Sironi's Π and Σ to two-variable contexts (x:A, y:B(x)) via Σ-pairs.
- **Test.** Substitution of designs, and composition along f ∈ A′ ⇒ A:
  - expected strictly functorial on incarnated designs, by LS Thms 3, 4 and 8 and Prop 16;
  - expected not to be on raw or minimal designs, since composites need not be material (LS, p. 52).
- **What decides it:** a proof, or a finite counterexample, for instance one where minimal designs are not unique.
- **Use.** The result fixes what a stellar substrate must supply: an analogue of stability.

---

## 5. Subjective colours (D2)

- **Colours are prefix-only** in TS I §2.2 (p. 7), TS II §2.3 (p. 6) and ヲ §2.1.1 (p. 5: "ne peuvent apparaître que comme premier symbole d'un rayon") [read].
- **Inner colours appear only in TS III** [read]:
  - the subjective rays (§4.1, p. 11);
  - relays "which make our intermediate locations subjective" (p. 16);
  - moulds, where the inner colours are a gabarit's former colours, left as plain symbols once the mould is repainted blue (p. 17).
- **The thesis** [read]:
  - §48.6 (PDF p. 230) motivates inner colours from TS III §4.1.
  - In footnote a to §48.10 (PDF p. 231), Girard calls them "totally useless", "a trick so to make sublocations of subjective rays subjective".
- **ヲ** splits loci into alethic and normative "(autrefois objectif/subjectif)", using a constant ν whose sublocations stay normative, and it feeds the weights (p. 23) [read].
- **No re-activation.** I found no passage in TS I–IV or ヲ where an inner colour becomes active during normalisation, as it does in the thesis's §49.50 (PDF p. 246).
- **Recommendation** [analysis]: restrict the claim to prefix colours plus a normative class of loci. Treat thesis §§49.50–49.61 as Eng's extension. T2's sub-check tests whether recursive erasure is compatible with TS III at all.

---

## 6. Sources

**Read:**
- **Girard:** TS I–IV (full); ヲ (2026, full).
- **Locus Solum** (rendered pages): contents; pp. 5–6, 16–19, 24–41, 52–65, 72–81; dictionary pp. 103, 107, 115–116, 135, 160, 169; index.
- **Eng's thesis:** §§44.12–44.20, 48.5–48.10 and 49.50–49.51 (PDF pp. 221–222, 230–231, 246).
- **Sironi**, arXiv:1402.2511 (full).
- **Curien**, *Introduction to linear logic and ludics, Part II*: pp. 38–45.
- **Basaldella–Faggian**, LMCS 2011: abstract and introduction, pp. 19, 32–35, 58, 60–61.
- **Basaldella–Terui**, LMCS 2010: pp. 1, 9–10, 28–29.
- **Lecomte–Quatrini**, arXiv:0910.1484: p. 8.
- **Fouqueré–Quatrini:**
  - LMCS 2013: pp. 3, 32–33;
  - 2018 (HTML of arXiv:1403.3772): introduction, Thm 4.2, §6.
- **Pavaux**, arXiv:1707.08925 (HTML): §§1–2, contributions.
- **Repository:** the plan, #58, #6, #7, #20; the phase reports (§0, §§2–9, A.12); the literature map; the references; the docs on contextual sharing, Girard II, colour erasure and the subjective gate.

**Secondhand:**
- Fleury–Quatrini, MSCS 2004: publisher abstract, and Lecomte–Quatrini p. 8.
- Terui, *Computational ludics*, TCS 2011: via Pavaux §2 and Basaldella–Faggian p. 61.
- Maurel's exponentials: via Basaldella–Faggian pp. 60–61 and Curien II p. 45.

**Unavailable:**
- Fleury–Quatrini, full text (paywalled).
- Sironi's PhD thesis, 2015: not found.
- Terui 2011, full text.
- Girard, *Le point aveugle* / *The Blind Spot*.
- Girard, *Schrödinger's cut* I–III: cited by ヲ, not read.
- Two core.ac.uk PDFs (267182632, 47852328): HTTP 403, not retried.

**No other dependent-type treatment** in the Ludics literature turned up in my searches. A search summary said Sironi does not treat Π; her body text does (pp. 22–24).

**Files:** in S/next-phase-2/agentG:
- `dl-*`: the PDFs;
- `txt/`: the extracted texts;
- `ls-render/`: the Locus Solum pages;
- `ts3-render/`: TS III pp. 13 and 15–18.

---

## 7. My slips

- **A read-only command in the worktree.** I ran `git log -1` in the read-only d2-reading worktree. This was the only command there apart from `cd` and reading docs, and it changed nothing.
- **Failed commands:** an invalid `pdftoppm -ppm` flag and a missing `file` command. Both harmless.
- **The greyscale decoding behind T2's sub-check is preliminary.** The local TS III PDF has no colour: box styles stand for colours.
- **The worktree's head** was c00059e, as the brief said.
- **Usage limit.** The run was cut once by the usage limit. I repeated one search after the reset, and fetched no refused URL twice.
- **The rules held otherwise.** No commands in the user's checkout, no git or GitHub writes, no Lean, and no other agents. Every Python run that read downloads used `python3 -I`.