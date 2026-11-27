## R2's report for #58, Milestone 1: realisability and orthogonality constructions

**Labels.**
- [read] means [reading: read]: I read the statement in the source, at the page given.
- [secondhand: via X] means I took it from X.
- [hand] is my own derivation or check, not in any source and not in Lean.
- [hypothesis] and [analogy] mean what they say.

Pages are PDF pages unless marked "printed".

**Where things are.** Downloads and notes are in `/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/next-phase-2/agentR`, one `dl-*` folder per source. My page-grep helper is `pg.py` in the same folder.

### Headline

1. **Strict substitution comes from a separate layer in every dependent model in my scope.** That layer is extensional: Set-indexing in triposes, the underlying sets of assemblies, or syntactic closed instances in meaning explanations.
   - Interaction and orthogonality supply the fibres: types, entailment and the equality of realisers.
   - A uniformity condition ties the two layers together.
   - Stellar resolution has no such layer: a constellation is both the realiser and the object.
2. **In the GoI family, composition is execution.**
   - This covers interaction graphs (IG), Lucquin–Pellissier–Seiller (LPS), Gastaldi–Jarvis–Seiller–Terilla (GJST) and Ragot–Seiller–Tortora de Falco (RST).
   - Execution is associative only under a locality premise, or after moving the operands to fresh locations ("delocation").
   - None of these frameworks has families, comprehension, Π or Σ over objects.
3. **For D3, the measurement hypothesis reduces to associativity [hand].**
   - Take the class count, in GJST's coboundary form, with each object weighted by its own size.
   - Then ES2022's ⊥¹ and ⊥ᶠⁱⁿ become exactly LPS's weighted-element orthogonalities.
   - On the fragment of #341, this needs nothing beyond #341's associativity theorem (T1).
   - The real obstructions are three: identities, an exponential, and the indexing layer.

### 1. R1–R5 tables, one per framework

**(a1) Krivine's classical realisability**

| | What it provides, and under which hypotheses | Status and source |
|---|---|---|
| R1 | An open term is adequate when every closing instance by realisers of its hypotheses realises its conclusion. Truth values are the terms orthogonal to all stacks of the falsity value. | Proved: Adequacy lemma, Thm 1.3. Krivine, arXiv 1005.2395v4 §1, pp. 6–7 [read] |
| R2 | Realisers are substituted syntactically, and substitution commutes with evaluation (Lemma 1.1, Thm 1.2). Individuals range over a set P, and ∀x is interpreted uniformly over P. | Proved: pp. 4–5, 7 [read] |
| R3 | None in the algebra itself. Comprehension appears only after the tripos and topos constructions. | [secondhand: via Miquel IA1 Thm 4.19, p. 49, and the abstract of Ferrer Santos et al., arXiv 1410.5034] |
| R4 | Impredicative ∀X, interpreted as a union over all predicate parameters. No Π or Σ over realisers. With control operators, dependency must be restricted:<br>• to "negative-elimination-free" (nef), value-like proofs, because two copies of a proof can behave differently in different contexts and yield inconsistency (Miquey, arXiv 1805.09542v2, pp. 1, 3);<br>• to terms observationally equivalent to a value (Lepigre, arXiv 1603.07484v2, abstract p. 1);<br>• by the no-go theorem of the "fire triangle" (substitution, dependent elimination, effects). | p. 7 and Miquey/Lepigre [read]; fire triangle [secondhand: abstract only, POPL 2020 page] |
| R5 | Not examined in Krivine. In Lepigre, the equality type t ≡ u is observational equivalence of untyped programs, interpreted as ⊤ or ⊥. | Lepigre p. 1 [read] |
| D3 data | No associative operation: evaluation is a preorder ≻ given by combinator rules. The pole is a terminal segment for ≻, that is, closed under anti-evaluation. No measurement. | RA1 p. 3 [read] |

**(a2) Miquel's implicative structures, algebras and triposes**

| | What it provides, and under which hypotheses | Status and source |
|---|---|---|
| Data | A complete lattice with an implication that is anti-monotone in its first argument and commutes with meets in its second (Def 2.1, p. 5). Application is a·b := ⋀{c : a ≼ b→c} (Def 2.11, p. 10). A separator is upward closed, contains K and S, and is closed under modus ponens (Def 3.1, pp. 21–22). An abstract Krivine structure gives P(Π) with a→b := a^⊥⊥·b, its pole closed under anti-evaluation (Def 2.33 and pp. 18–19). | Miquel, arXiv 1802.00528v4 [read] |
| R1 | The interpretation of λ-terms is closed under substituting separator elements for variables. | Proved: Prop 3.4, p. 22 [read] |
| R2 | P(I) = A^I/S[I]. Reindexing is precomposition a∘f, and its functoriality is "obvious from the definition", so it is strict because the base is Set. Entailment is uniform: a ⊢ b iff ⋀ᵢ(aᵢ→bᵢ) ∈ S. | Proved: Thm 4.11, p. 43 [read] |
| R3 | Through the tripos-to-topos construction. Implicative assemblies form a quasitopos with a natural numbers object. | [secondhand: via Castro–Miquel–Worytkiewicz, arXiv 2304.10429v1, p. 2]; quasitopos result, abstract p. 1 [read] |
| R4 | ∃_f and ∀_f along every set map, with Beck–Chevalley. "Higher-order types are modeled by sets." | Def 4.7, pp. 39–40; Remarks 4.8, p. 40 [read] |
| R5 | Extensional equality, =_I := ∃_δ(⊤). | p. 41 [read] |
| Scope | Every Set-based tripos is implicative. | Proved: IA2, arXiv 2011.09085v1, Thm 1.1, p. 1 [read] |
| D3 data | No associativity and no measurement. Combinatory completeness comes from K and S being in the separator. | |

**(b1) Assemblies, PERs and modest sets: models of extensional MLTT and of CC**

| | What it provides, and under which hypotheses | Status and source |
|---|---|---|
| R1 | Contexts are assemblies. A term is a section tracked by a single realiser that works uniformly over the context. | Uemura, arXiv 1803.06649v3 §5, p. 13 [read] |
| R2 | A type over Γ is a family indexed by Γ's underlying set. Substitution is precomposition, and all operators are "stable under base changes" (a category with families, p. 3), so substitution is strict. | [read] |
| R3 | Γ.A is the Σ-assembly with paired realisers. | p. 13 [read] |
| R4 | Π, Σ, extensional Id, unit, coproducts and natural numbers. An impredicative universe PER classifies modest families, which gives CC. | Stated on p. 13 with citations; proofs [secondhand: via Uemura's refs 23, 25, 28, 44] |
| R5 | Extensional identity types. Modest assemblies are the same as PERs, so elements are identified at the level of realisers. | p. 13 [read] |
| Caveat | When types are display maps rather than indexed families, strictness is lost: van den Berg's model of CC is given "modulo the usual coherence problems". | van den Berg, arXiv 1803.10113v2, abstract p. 1 [read] |
| D3 data | Any non-trivial partial combinatory algebra (PCA), which is neither associative nor total. | p. 13 [read] |

**(b2) Cubical assemblies (Uemura)**

| | What it provides, and under which hypotheses | Status and source |
|---|---|---|
| All | A model of cubical type theory with a univalent, impredicative universe, built in cubical objects in assemblies. It needs a model of extensional dependent type theory with Π, Σ, extensional Id, propositional truncation, an interval with connections, and a dependent right adjoint to (I→−) (Orton–Pitts axioms, pp. 2–3). R1–R4 and strictness are inherited from the internal language. | Proved [read] |
| R5 | Path types and univalence. Propositional resizing fails for the impredicative universe. | Thms 22–23, p. 15 [read] |

**(b3) Computational cubical type theory: meaning explanations as PER semantics**

| | What it provides, and under which hypotheses | Status and source |
|---|---|---|
| R1 | Open programs are explained "by functionality: types and elements must respect equality in their free variables". Open judgments quantify over equal closing instances, given jointly and telescopically. | CHTT I, arXiv 1604.08873v2, abstract p. 1; CHTT III, arXiv 1712.01800v1, Defs 23–25, p. 18 [read] |
| R2 | Substitution is syntactic. Evaluation commutes with dimension substitution only up to the type's PER, and that coherence is built into the definitions of types and elements. Coherent expansion: Lemma 40, p. 22. | Defs 9–11, p. 10 [read] |
| R3 | Contexts are telescopes. | Def 23 [read] |
| R4 | Dependent functions, pairs, paths, Eq, universes and V-types. | CHTT III, p. 15 [read] |
| R5 | Judgmental equality is a PER and carries no evidence. Identifications are lines satisfying Kan conditions; the universes are univalent. | Def 22, p. 17; canonicity, CHTT I abstract [read] |
| D3 data | A deterministic operational semantics. No associativity and no measurement. | |

**(c1) Hyland–Schalk, glueing and orthogonality**

Pages are those of the 8 Feb 2001 preprint, not the TCS 2003 version.

| | What it provides, and under which hypotheses | Status and source |
|---|---|---|
| Data | A symmetric monoidal closed category C (∗-autonomous for classical logic). An orthogonality relates points I→R and copoints R→J and satisfies four conditions: isomorphism, tensor, implication and identity. A focused orthogonality, given by a focus F ⊆ C(I,J), is the categorical pole. | Def 6, pp. 30–31; Examples 5.1(2), p. 32 [read] |
| R1 | Objects are triples (R, U, X): a carrier with a set of points and a set of copoints. Precise orthogonalities give a multicategory, or a ∗-polycategory. | Def 8, p. 32; Def 10 and Prop 5.8, pp. 37–38 [read] |
| R2 | Composition is inherited from C. The only reindexing is invariance under isomorphisms. | Def 6(i) [read] |
| R3–R5 | None, and no observational quotient. | |
| D3 data | Associativity is presupposed. The measurement is replaced by a relation. | |

**(c2) Seiller's interaction graphs (IG), with his habilitation (HdR, 2024)**

| | What it provides, and under which hypotheses | Status and source |
|---|---|---|
| Data | Execution F::G is the set of alternating paths. The measurement sums m over alternating closed paths. A project is a pair (wager, graph) with a carrier. Orthogonality: ⟪a,b⟫ ∉ {0,∞}. | IG multiplicatives, arXiv 1205.6558v1: Def 11, p. 7; Def 14, p. 9; Defs 18–21, p. 13 [read] |
| R1 | Projects are located. Elements are identified relative to a type: a ≅_A b iff ⟪a,c⟫ = ⟪b,c⟫ for every c in A's orthogonal. | IG additives, Def 66, p. 26 [read] |
| R2 | Execution is associative only when no vertex is shared by all three graphs (Prop 12, p. 7). The counterexample is three graphs on one vertex (Remark, p. 8). A category is obtained by moving operands to fresh locations, so that composition is associative (Defs 29, 31–32 and Prop 33, pp. 15–17). There are "no elements in A ⊸ A": identities are delocations (p. 16). The tensor is associative only "up to a natural transformation" (p. 18). Second-order quantification across carriers needs partial isometries between them. | IG multiplicatives [read]; IG graphings p. 4 [read] |
| R3 | None. | |
| R4 | Second-order quantification only. | IG full, IG graphings; abstracts only |
| R5 | Type-relative equivalence is a congruence, and the quotient is ∗-autonomous. | IG additives p. 3; Cors 87–89, p. 35 [read] |
| D3 data | The adjunction is a theorem: Thm 15, p. 9. The trefoil follows from a geometric bijection when no vertex is shared by three graphs: HdR PDF p. 164, eq. 9.2. The localised realisability situation has execution Ex: P_A×P_B→P_{A⊻B}, associative and trefoil "when defined" (HdR Def 10.3.1, PDF p. 179). If execution uses each edge only once ("elementary paths"), it fails the adjunction; the repair is a coherence relation on edges (HdR PDF p. 183, printed p. 176). | [read] |
| Claim | HdR PDF p. 188 (printed p. 181): ludics and transcendental syntax are realisability situations whose Ex "is associative", with measurement 0 if execution is defined and ∞ otherwise; the trefoil then says that definedness is associative. | Claimed, not proved [read] |

**(c3) Lucquin–Pellissier–Seiller (LPS), arXiv 2602.06576v1**

| | What it provides, and under which hypotheses | Status and source |
|---|---|---|
| Data | A linear realisability situation: a set P, a total associative Ex, and a measurement satisfying the trefoil. Projects carry a weight α ∈ Θ, and the pole is any subset of Θ. | Defs 10–11, p. 3 [read] |
| R1 | Typing contexts Γ = x₁:a₁, …, read "as the substitution". | Def 7, p. 3; p. 2 [read] |
| R2 | Substitution into linear λ-terms only (Prop 23, p. 5; Prop 42, p. 8). No reindexing of types. | [read] |
| R3 | None. The quotient is not a Heyting algebra and "resemble[s] … a residuated lattice"; a linear tripos "has remained elusive". | p. 6; p. 2 [read] |
| R4 | IMLL (Props 28, 30). With an exponential separator, a→b := !a⊸b gives an intuitionistic implicative structure (Thm 52, p. 8). Additives, and a fixpoint exponential (Prop 62, p. 11). No quantifiers over terms. | Proved [read] |
| R5 | Interderivability modulo the separator. | Def 32, p. 6 [read] |
| Main theorem | Thm 39, p. 7: a consistent linear implicative algebra, if the measurement is symmetric (printed as "the measurement Ex is symmetric") and there exist elements id and τ (an identity and an exchange) with Ex(id,p) = p, Ex(Ex(τ,p),q) = Ex(q,p), and zero measurement. | Proved; editorial TODOs on pp. 5, 6 and 9 |
| Claims | Remark 40, p. 7: transcendental syntax is a realisability situation, so its types form a linear implicative algebra; this cites HdR and is not proved in LPS. §4.2, p. 9: some GoI and IG models give Miquel implicative algebras through Thm 52. LPS itself notes that the models in the literature are localised (p. 7). | Claimed [read] |

**(c4) Gastaldi–Jarvis–Seiller–Terilla (GJST), arXiv 2606.03369v2**

The local copy is v2 of 6 Nov 2026. The repository's audit read v1; the numbers of the statements cited here match it.

| | What it provides, and under which hypotheses | Status and source |
|---|---|---|
| Data | A set C, a total associative product, and an arbitrary function p: C→ℝ. M := p(ab) − p(a) − p(b), and the trefoil is automatic. | Def 11 and Prop 12, p. 10 [read] |
| R1 | Weighted orthogonality, α+β ≤ M(a,b). Middle types are tested against two-sided contexts (x, z): "what is missing from a binary … type is information about an element placed between a left context and a right context". | Eq. 3.3, p. 11; eq. 6.2 and p. 20 [read] |
| R2 | None. Closed binary products are not associative (Prop 26, Ex. 27, pp. 18–19). The middle product is associative (Prop 36, p. 23), with a unit when C has one (Prop 39, p. 24). | [read] |
| R3 | None. | |
| R4 | A noncommutative Lambek calculus. | Props 46–48 |
| R5 | Types correspond to the points of an Isbell nucleus. The proof (pp. 12–15) uses M only as a profunctor, never associativity. | Thm 21, p. 15 [read]; proof check [hand] |
| v2 | Thm 56, p. 37, "two-out-of-three coherence", relates three nucleus constructions. It is not a coherence of substitution. | [read] |

**(c5) Ragot–Seiller–Tortora de Falco (RST), with the second-order short paper**

| | What it provides, and under which hypotheses | Status and source |
|---|---|---|
| R1 | Untyped nets with ordered conclusions, composed by cuts at matching positions. | Def 41, p. 10, arXiv 2411.17486v1 [read] |
| R2 | S::(T∥R) = (S::T)::R when #S ≥ #T + #R (Prop 48, p. 10). Substitution of formulas for propositional variables occurs in typing only (p. 9). | [read] |
| R3 | None. | |
| R4 | ∀X is an intersection over a set Ω of types (Defs 7 and 9). Soundness for second-order MLL (Thm 10). MLL completeness when a net realises the intersection over all interpretations of the atoms (Thm 8). | CEUR vol. 3587, paper 3998, p. 5 [read] |
| R5 | Nets up to isomorphism (p. 4). Orthogonality means some reduction to the daimon exists. | Def 42 and footnote 8, p. 10 [read] |

### 2. Obstacles, R2 first

**O1. Strictness has an extensional source.**
- Triposes reindex by precomposition over Set (Miquel Thm 4.11).
- Assemblies index over underlying sets (Uemura p. 13).
- Meaning explanations substitute closed terms syntactically (CHTT III Defs 23–25).
- When types are display maps instead, coherence becomes a problem (van den Berg).
- Stellar resolution has no extensional layer, so strict substitution cannot come from where these models get it [hand].

**O2. Composition by execution is strict only up to relocation.** In IG, associativity holds only when no location is shared by three operands, or after delocation, and structural maps are natural isomorphisms. The localised stellar model follows the same pattern (multiplicative report §6.3; blueprint rows 404–452):
- the laws of a semicategory hold up to the sites of plain rays;
- relocation commutes with execution up to sites, but not up to presentation alone (`not_frozenContraction_relocate`, `not_cut_relocate`).

So R2's equality is presentation or `~ps`, never identity. A strict structure needs a quotient that is a congruence, or a coherence construction (agent C's scope).

**O3. Identities.**
- LPS Thm 39 needs an element id with Ex(id,p) = p for every p.
- Located models have no such element (IG multiplicatives p. 16).
- In the stellar model, the canonical identity is a unit only on admissible arrows (`identity_law_fails_morphism`, `no_left_identity_tensor`).
- So Thm 39 does not cover located models as stated, and Remark 40's claim for transcendental syntax is not proved.

**O4. Dependency needs copying.**
- LPS reaches a tripos (with Miquel Thm 4.11) only through an exponential separator: K!, W!, F, D and δ (Thm 52).
- Vákár (arXiv 1405.0033v5, p. 7): comprehension forces the base to be cartesian, and dependency on linear variables conflicts with counting occurrences.
- The repository's positive fragment rests on H3, under which no star is reused (multiplicative report §7.2, P6).
- Allowing reuse brings back competition for a ray (#283) and loses Lemma A (foundational report §2.7).
- IG repairs the analogous failure with coherence, not with linearity (HdR PDF p. 183).

**O5. Context-sensitive realisers cannot serve as indices** [analogy].
- Classical realisability restricts dependency to value-like objects (Miquey; Lepigre; the fire triangle).
- Stellar objects are context-sensitive: acceptance by failure, and sharing decides ⊥¹ (#281).

**O6. The grain of observation decides identity (R5)** [hand, immediate].
- Under the one-class pole, or ⊥¹, every member of a behaviour A gives exactly one class against every test in A's orthogonal.
- So IG's type-relative equivalence collapses A to a single point.
- Non-trivial identities need varying ⊥ᶠⁱⁿ counts, outputs, or tests outside the orthogonal, as M2.9 uses.
- Outputs by root observation (⊥ᴿ) depend on the presentation (B1.6), so they do not descend to the α-quotient.

**O7. The measurement is not the bottleneck.**
- In the coboundary form, the trefoil follows from associativity alone (GJST Prop 12).
- IG's geometric form (closed classes, with the open part as execution) needs multiplicities [hand]. Take Φ₁ = [+a]+[+b], Φ₂ = [−a], Φ₃ = [−b]:
  - counting classes, both sides equal 2;
  - on sets of entries, the two sides are 2 and 1.

**O8. Krivine's pole condition is Lemma 5.2.**
- Krivine's adequacy needs a pole closed under anti-evaluation, and ES2022 p. 51 asks for the same.
- Its stellar counterpart is ES2022 Lemma 5.2. It fails for ⊥ᶠⁱⁿ without normalisation (#291).
- It holds for located pairs under `ColourSeparated` (#292).

### 3. How the repository's results bear on this scope

- **#282 is IG multiplicatives' Remark after Prop 12, transposed** [read + hand].
  - ES2022 p. 50 cites Seiller (its refs [98] Prop 12 and [99] Thm 24) for its premise.
  - But ES2022 states the premise on shared variables, through Def 3.15.
  - IG's premise is on vertices. The thesis's §64.7, "no ray shared by the three constellations", is the vertex version.
  - #282's triple has no variables and puts all three constellations on one ray.
- **#341 (`LinearTrefoil`) is the first proved instance of HdR's reading of transcendental syntax, on a fragment.**
  - Associativity: same entries; equivalent presentations, multiplicities included, when there are finitely many classes (`executionAssoc_presentationEquivalent`, `LinearTrefoil.lean` lines 195–211 at c00059e).
  - Trefoil and adjunction for colour-separated linear pairs.
  - #283's competition for a ray is the stellar form of HdR's failure of the adjunction under elementary-path execution (an execution forgets that two interactions used one resource) [analogy]. The repository repaired it by linearity; IG repairs it by coherence.
- **Studies 12–13 and the 2026 audit.** These totalised fragments already meet GJST's and LPS's minimal data. T1(a) answers the audit's warning: the canonical weights reproduce ES2022's own orthogonalities.
- **M2.9, the forgetful map, and the type-relative equivalence.**
  - M2.9's `~E` is an identity relative to the whole universe of tests; realisability identifies elements relative to their type.
  - Under the one-class pole the type-relative identity collapses (O6). In R00, a non-trivial identity of members therefore needs tests outside the type: that is the realisability reading of the plan's "groupings visible to universe tests".
  - The forgetful map F is a strict morphism of ∗-polycategories (foundational report §3.4), so its kernel is a congruence and a candidate notion of "point".
- **Theorem P and second-order quantification.** It is of the same kind as RST's Thm 8 and Krivine's ∀: passing every interpretation. That is R4 at second order only, with no dependency on terms.
- **The negative half of B1.5 (#70, #281)** [analogy]. Meaning explanations quantify over closing instances given jointly (CHTT III Defs 24–25). So a stellar R1 interface must at least be a joint relation, playing the role of a telescope or Σ.

### 4. Candidate falsifiable targets

**T1 [D3, B1.4]: a stellar linear realisability situation on #341's domain, and its boundary.**
- **Domain:** #341's triples, with finitely many classes, under `hMGU`.
- **Data:** Ex(a,b) := ray-injective execution of a ⊎ b, counting classes; p := the number of stars; M := p(Ex(a,b)) − p(a) − p(b); canonical weighted element (p(a), a).
- **(a)** [hand, a near-corollary still to be checked].
  - The trefoil holds up to presentation, from `executionAssoc_presentationEquivalent` and the invariance of p under presentation equivalence.
  - Canonical weighted elements are closed under execution, and the weighted measurement equals |Ex(a⊎b)|.
  - Hence LPS orthogonality with pole {1} is ES2022 Def 5.1's ⊥¹, and with pole ℕ it is ⊥ᶠⁱⁿ.
- **(b)** The extension to test:
  - from colour-separated linear pairs to all triples at pairwise apart sites in linear located universes;
  - from finitely many classes to the infinite case.
- **Decided by:** a proof that apart sites imply #341's condition, or an apart triple whose two bracketings differ in class count.
- **What it would not give:** LPS Thm 39, a tripos, or any dependency.

**T2 [B1.5 positive half, D1, D4; R5]: which identity of elements does a stellar type carry?**
- Compare three equivalences:
  - E1, equal class counts against every test in the type's orthogonal;
  - E2, presentation-equivalent outputs against the same tests;
  - E3, M2.9's `~E`.
- E1 is total under the one-class pole (O6).
- **Target:** does E2 separate fibre-mates of the forgetful map, and is E2 a congruence for located cut (#312)? This is the analogue of IG additives Cor 87.
- **Decided by:**
  - first, whether M2.9's separating tests (the colour tree on `tqPart`, and blank ⊎ colour tree) lie in the type's orthogonal, at the smallest sequent that needs MIX and has a tensor;
  - then, either a test in the orthogonal that separates fibre-mates, or a proof that no test does;
  - for congruence, a located cut that splits an E2 class, or a proof by T1.

**T3 [D1, Exit D, D3, D4]: realised families and the substitution lemma.**
- **Setting:** located linear semantics. The points of A are A modulo E, taken from T2 (or presentation equivalence if T2 fails).
- A map between points is tracked by a located F. A family over A is realised by a located K, as B_K([Φ]) := Ex(K⊎Φ)^⊥⊥.
- **Claims to test:**
  - B_K is well defined on points;
  - B_K∘f = B_{Ex(K⊎F)}, and composition is associative, both as functions on points;
  - Π_A B_K is a behaviour, stable under reindexing.
- **Decided by:** a lemma that located typing implies #341's condition for (K, F, Φ), or a well-typed triple in which K and F compete for a ray of Φ.
- **Predicted obstruction** [hypothesis, from O4]: under H3, a family whose fibres really vary consumes its point, so no element of Π can also read that point.

**T4 [D3, B1.4; optional]: coherence instead of linearity.**
- Annotate each output with the ray-uses it consumed, as in HdR PDF p. 183.
- Does this restore ES2022 Cor 5.22 for #283's two triples, while allowing two partners per ray?
- **Decided by:** computing #283's two triples under the annotated execution, then a theorem or a counterexample.

### 5. Sources

**Read.**
- LPS (pp. 1–11).
- GJST v2 (pp. 1–4, 10–15, 18, 20, 23–24, 37).
- Seiller's habilitation, from his site (PDF pp. 163–165, 179, 183, 187–188).
- IG multiplicatives (pp. 7–9, 13–18).
- IG additives (pp. 3, 5, 26, 35).
- IG graphings (p. 4).
- RST (pp. 1, 4, 9–11) and its second-order short paper (pp. 1–5).
- Hyland–Schalk preprint (pp. 30–32, 37–38).
- Krivine RA1 (pp. 3–7).
- Miquel IA1 (pp. 5, 10, 18–23, 39–44) and IA2 (p. 1).
- Castro–Miquel–Worytkiewicz (pp. 1–2).
- Ferrer Santos et al., arXiv 1410.5034 (p. 1).
- Uemura (pp. 1–3, 13–15).
- van den Berg (pp. 1–2).
- CHTT I (pp. 1–2) and CHTT III (pp. 10, 17–18, 22).
- Vákár (pp. 1, 7–8).
- Miquey, dLPAω (pp. 1, 3).
- Lepigre (p. 1).
- ES2022 (pp. 5, 44–45, 50–51).
- The repository at c00059e, read-only: the documents in the brief, plus `located-linear-semantics.md`, `contextual-sharing-counterexample.md`, `two-port-forest-stellar-interface.md`, blueprint rows 165–167 and 402–452, and the statement of the associativity theorem in `LinearTrefoil.lean`.

**Secondhand.**
- Hyland–Johnstone–Pitts on triposes, and Streicher 2013: via Miquel IA1 and Ferrer Santos et al.
- Hyland–Pitts, Longo–Moggi, van Oosten, Jacobs: via Uemura's references.
- Hyland–Robinson–Rosolini: via van den Berg.
- Allen, Harper, Martin-Löf: via CHTT.
- The fire triangle: abstract only.
- Melliès–Tabareau–Tasson: via LPS.

**Unavailable.**
- Pédrot–Tabareau, full text: refused by HAL (an anti-bot challenge) and by CORE (403).
- Miquey, TOPLAS 2019: refused by HAL. The ESOP 2017 version: Springer served a JavaScript challenge. I read arXiv 1805.09542 instead.
- Krivine's "Realizability in classical logic": refused by HAL. I fetched the irif.fr copy but did not use it.
- Streicher 2013: no open copy found.
- Abramsky–Haghverdi–Scott 2002: only a PostScript file is online, with no converter available here.
- Hyland–Pitts 1989, Streicher's 1991 book, van Oosten's 2008 book: not attempted.

### 6. Slips

- I named one download folder with a Cyrillic "а"; I renamed it to `dl-oca` at once.
- I hit three HAL URLs before learning they are behind an anti-bot challenge. I retried none of them.
- I requested one URL on Pédrot's site that I had guessed; it returned 404.
- My first arXiv API call used http and came back empty; I reissued it over https.
- I ran `python3 -I` from inside `agentR/dl-arxiv-api`, a download subfolder holding only API XML. Some `cd` targets were that subfolder rather than the agentR folder itself. Isolated mode keeps that directory off the module path, but both are deviations from the rules.
- In my working notes I wrote "Miquel" for Étienne Miquey; the report uses his name correctly.
- In the d2-reading worktree I ran one read-only `git log` and read one Lean file. I wrote nothing there, and ran nothing in the user's checkout.
