# C2 report: the categorical semantics of dependent types, with HoTT as target structure

*#58, next phase ("From interaction to mathematical judgment"), Milestone 1. No Lean, nothing implemented, no GitHub writes.*

**Labels.**
- **[reading]**: I read the passage in the source; the page is given. The PDF page equals the printed page unless stated otherwise.
- **[secondhand: via X]**: I did not read the source itself.
- **[repo]**: a module header or document read in the d2-reading worktree at c00059e. I read headers and docstrings, not proofs, and quote the repository's own evidence label.
- **[hand: mine]**: a short argument of my own that nobody has checked.
- **[derived: mine]**: two cited results composed by me, also unchecked.
- **[hypothesis]**, **[analogy]**, **[assessment]**: what the words say.

No novelty is claimed. Studies 27–29 were not available to me; my reading overlaps their topic but I did not use them.

---

## 0. Summary

1. **Strictness of substitution is not, by itself, the central obstacle; what the coherence constructions presuppose is.**
   - **Why the syntax forces strictness.** The term laws only "type-check" if the type laws hold on the nose (Hofmann 1997 §3.1, preprint PDF p. 24 [reading]). So a direct model must be split, with strictly stable structure (Lumsdaine–Warren (LW) pp. 2, 7–8 [reading]).
   - **The bare problem is already solved.** For a bare comprehension category, every cloven fibration has two equivalent split replacements:
     - (−)*, from Bénabou, used by Hofmann;
     - (−)!, from Giraud: local universes (LW §2.2 pp. 8–9; Clairambault–Dybjer (CD14) Lemma 1 p. 12 [reading]).
   - **What the splittings need:**
     - (i) a genuine category of contexts, with laws on the nose for a declared equality;
     - (ii) reindexing by cartesian lifts, that is, determined up to *unique isomorphism* by a universal property;
     - (iii) stability of the logical structure: pseudo-stable structure lifts to (−)* (LW Lemma 2.4.2); weakly stable structure lifts to (−)! when the base has finite products and dependent exponentials, condition (LF) (LW Thm p. 4, Thm 3.4.1).
   - "Equal up to observation" supplies none of (i)–(iii) automatically [assessment].
2. **Comprehension (R3) is the decisive gate, and the sources place it in duplication and discarding.**
   - A CwF's comprehension represents C(−,Γ) × Tm(−,A). For constant types this is a cartesian product (Castellan–Clairambault–Dybjer (CCD) Remark 5 p. 18, Thm 3 p. 23 [reading]).
   - Every precedent read gets dependent types from linear or interactive structure through an exponential or a cartesian base:
     - Vákár: comprehension ⇔ !-types, given Σ with Beck–Chevalley and Frobenius (Thm 11 p. 28);
     - games: the co-Kleisli ccc of !, and comprehension still fails until contexts are formal lists (Abramsky–Jagadeesan–Vákár (AJV) Thms 2, 4, 5);
     - realisability: pairing, with a non-linear PCA tracking sections (Hofmann 1997 §3.4; Uemura §5) [reading].
   - The repository's base is linear: H3, no star reuse. From `defect_nonneg` [Lean main], the sign-tested sector has no terminal object and no diagonal Xᵢ → Xᵢ ⊗ Xᵢ [hand: mine, §3.5].
3. **The non-dependent base (gate G1) is largely met on a restricted sector.**
   - G-nets up to ~E (equivalently, sign-tested arrows up to ~E) form a ∗-polycategory with units, whose composition is the regime's execution [repo: Lean main, `netIsoPE`, `gnetIso`].
   - M2.9 identifies ~E with observational equivalence there.
   - ~E is a congruence for cuts, relocation and unions [repo: Lean main].
   - So on this sector, the strict equality of a candidate base and observational equality coincide, and observation is a congruence [derived: mine, §3.2].
   - **Missing entirely:** the type level and comprehension. The repository's "indexed behaviours" are indexed by *locations*, not by points.
4. **R5: M2.9 gives an extensional, proof-irrelevant identity at a fixed placement.**
   - The matching targets are an extensional identity type (CCD Def 24) or setoid-style propositional equality (Hofmann thesis §5.1) [analogy].
   - Intensional Id needs a stable choice of J (Awodey Remark 17; LW p. 13).
   - Univalence needs, in every model read, a universe with simplicial or cubical Kan structure over a cartesian closed, indeed topos-like, base (Kapulkin–Lumsdaine (KL); Orton–Pitts; Uemura) [reading].
   - Families over a proof-irrelevant equivalence need transport maps whose coherence makes the identifications proof-relevant (Hofmann thesis §5.2 pp. 186–187) [reading].
5. **D1, made precise (§4.1).** Build the strict half of a natural model by interaction, then test representability. There are four targets:
   - **T1:** strict substitution for interaction-defined type codes;
   - **T2:** a linear no-go for comprehension, plus a reuse test;
   - **T3:** observational identity as an internal extensional identity type;
   - **T4:** internal completeness: are terms what they do to points?

---

## 1. The frameworks against R1–R5

The abbreviations are expanded in §5. "Proved" means proved in the source; conjectures and heuristics are flagged.

### 1.1 Contextual categories (Cartmell 1978/1986; C-systems)

| | Requires or provides | Status and hypotheses | Sources |
|---|---|---|---|
| R1 | Contexts are objects of a category with terminal object 1 and a tree structure rooted at 1. Every object is uniquely an iterated extension of 1. Open objects are sections of the projections | Needs strict equality of objects; the conditions are not invariant under equivalence | Cartmell thesis §2.2 Def. items 1–3, p. 2.3 [reading]; KL Def 1.2.1 p. 6 [reading]; ALN Def 8 p. 6, Remark 7a pp. 5–6, p. 19 [reading]; sections as terms: LW p. 6 [reading] |
| R2 | Chosen pullbacks f\*B, q(f,B), strictly functorial: id\*B = B, q(id,B) = id; (ff′)\*B = f\*(f′\*B), q(ff′,B) = q(f,f′\*B)∘q(f′,B) | Definition. Pseudo maps out of a contextual category strictify, by induction on length (ALN Prop 46, proved) | Cartmell (I)–(II) p. 2.3 [reading]; KL Def 1.2.1(9)–(10) p. 6 [reading]; ALN Prop 46 p. 16 [reading] |
| R3 | Comprehension consists of the projections and the canonical pullbacks. Universe route: p: Ũ → U with chosen pullbacks, in a category with 1, gives a contextual category C_U, independent of the choices up to iso. Every small contextual category is C_U for a presheaf universe | Proved (KL Props 1.3.3–1.3.4, after Voevodsky) | KL Defs 1.3.1–1.3.2, Props 1.3.3–1.3.4 pp. 9–10 [reading]; Voevodsky [secondhand: via KL] |
| R4 | Π-type structure: Π(A,B), λ, app, β and stability under substitution (f\*Π(A,B) = Π(f\*A, f\*B), λ(f\*b) = f\*λ(b), …). Stability "corresponds … to clauses … in the inductive definition of substitution". On a universe in an LCCC: Π: U^Π → U with Π\*Ũ ≅ Π_{α_gen}B_gen, and Σ likewise; these induce the type structure on C_U | Defs; Thm 1.4.15 proved. Initiality of the syntactic contextual category is **Conjecture 1.2.9** | KL Def 1.2.4 and fn 6 p. 8, Conj 1.2.9 p. 8, Defs 1.4.1–1.4.4 pp. 11–13, Thm 1.4.15 p. 15 [reading] |
| R5 | Id-structure on a universe: Id: Ũ ×_U Ũ → U, r factoring the diagonal, and an internal lifting operation J, with lifts chosen to commute with pullback. Id and universes "are not characterised by strict category-theoretic universal properties". Identity of types is equality of objects | LCCC base assumed | KL p. 12, p. 14 Def 1.4.8 [reading] |

### 1.2 Categories with families (Dybjer 1996; CCD; CD14), and categories with attributes

| | Requires or provides | Status and hypotheses | Sources |
|---|---|---|---|
| R1 | Contexts form a category C with a terminal object; Awodey calls the terminal object "purely conventional". Ty(Γ) and Tm(Γ,A) are primitive sets. In the term model every sort is quotiented by definitional equality. The framework presupposes the equality of open objects; it has no observational quotient | Definition | Dybjer Def 1 (preprint p. 2) [reading]; CCD Def 1 pp. 6–7 [reading]; Hofmann 1997 §3.1 PDF p. 24 [reading]; Awodey p. 5 [reading] |
| R2 | T: C^op → Fam is a functor: (Ty-Id), (Ty-Comp), (Tm-Id), (Tm-Comp) hold on the nose, "the former two … required for the two latter to type-check". As a generalised algebraic theory it includes the associativity and identity laws of C. Morphisms between CwFs may be pseudo; the structure itself is strict | Definition | Hofmann 1997 §3.1 PDF p. 24 [reading]; CCD Remark 2 pp. 7–8, Def 23 p. 34 [reading]; ALN Def 40, Prop 41 pp. 14–15 [reading] |
| R3 | Γ.A, p, and q ∈ Tm(Γ.A, A[p]), with a unique ⟨γ,a⟩ such that p∘⟨γ,a⟩ = γ and q[⟨γ,a⟩] = a. Dybjer: cwfs "avoid reference to pullbacks". For constant types, comprehension represents C(−,Γ) × Tm_A(−), and contextual scwfs with unit and product types ≃ cartesian categories | CCD Thm 3 proved | Dybjer Def 1 p. 2 [reading]; CCD Def 1 p. 7, Remark 5 p. 18, Thm 3 p. 23, Defs 2–3 pp. 8–9 [reading] |
| R4 | Σ and Π with stability: Σ(A,B)[γ] = Σ(A[γ], B[⟨γ∘p,q⟩]), Π(A,B)[γ] = Π(A[γ], B[⟨γ∘p,q⟩]); Tm(Γ.A,B) ≅ Tm(Γ,Π(A,B)), stable under substitution. Hofmann's construction from a category: Σ always; extensional Id with finite limits; Π if locally cartesian closed | Defs; CD14 Lemma 1 proved | CCD Defs 26, 28 pp. 36, 40 [reading]; CD14 Lemma 1 p. 12 [reading] |
| R5 | Extensional Id: I_A(a,a′) and r_{A,a}, where inhabitation forces a = a′ and c = r (reflection), and I_A(a,a′)[γ] = I_{A[γ]}(a[γ],a′[γ]). Intensional Id as for natural models (§1.5), which are equivalent to CwFs | Definition | CCD Def 24 p. 35 [reading]; Awodey Prop 2 p. 5 [reading] |
| CwA | Presheaf Ty, functor (−.−): ∫Ty → C, and p natural with pullback squares; strict CwFs ≃ strict CwAs. Context extensions in CwAs need not be unique up to iso | ALN Prop 41 proved | ALN Def 37 p. 13, Prop 41 p. 14 [reading]; Hofmann 1997 §3.2 PDF pp. 30–31 [reading] |

### 1.3 Comprehension categories (Jacobs 1993), with their non-split syntax

| | Requires or provides | Status and hypotheses | Sources |
|---|---|---|---|
| R1 | Contexts are objects of C; types are objects of the fibre over Γ; terms are sections of χ(A). Non-full ones have type morphisms not induced by terms (coercive subtyping) | Definition | ALN Def 1 p. 4 [reading]; LW Def 2.1.1 p. 5, p. 6 [reading]; Najmaei et al. pp. 1–2 [reading]; Jacobs [secondhand: via ALN, LW, Najmaei Def 2.6 p. 4] |
| R2 | p: T → C is a cloven fibration, and reindexing is pseudo-functorial unless p is split. The syntax gives a split one, initial among split ones with strictly stable structure. Split replacements (−)\* and (−)! exist for every cloven fibration. CCTT is a non-split syntax with explicit substitution and isomorphisms i^id, i^comp; it is sound in every comprehension category, but its judgement Γ ⊢ s ≡ s′ : Δ is interpreted as **equality in C** | LW Props 2.1.3–2.1.4 proved for the theories stated; split replacements classical (LW §2.2); CCTT soundness proved (Thm 3.10); its coherence equations are omitted and **conjectured** unnecessary (Remark 3.9) | LW p. 5, pp. 7–9 [reading]; Najmaei §3.4 and Remark 3.5 p. 8, Remark 3.9 p. 9, Thm 3.10 p. 10 [reading]; Curien–Garner–Hofmann (CGH) pp. 1–2 [reading] |
| R3 | χ: T → C^→ over C sends cartesian maps to pullback squares; "full" when χ is fully faithful, which an exact match with the syntax needs | Definition | ALN Defs 1, 7 pp. 4–5 [reading]; LW Def 2.1.1 p. 5 [reading]; Vákár Remark 3 p. 18 [reading] |
| R4 | Π and Σ come with a stability level: strict, pseudo or weak. Pseudo-stable structure lifts to (−)\*; weakly stable structure lifts to (−)! under (LF) | LW Lemma 2.4.2, Lemma 2.4.3, Thm 3.4.1 proved | LW §§2.3–2.4 pp. 9–13, Thm 3.4.1 pp. 18–19 [reading]; Najmaei Defs 4.6, 4.19 pp. 13, 17 [reading] |
| R5 | Id_A over Γ.A.A, with r_A factoring the diagonal and diagonal fillers j. Stability levels: strict, pseudo, partially pseudo, weak, Beck–Chevalley. Id-elimination "is not canonically determined … so does not commute with substitution"; homotopy models are usually only partially pseudo-stable, so (−)\* does not apply, while (−)! does under weak stability and (LF) | LW Lemma 3.4.3.2 proved | LW Defs 2.3.1–2.3.6 pp. 9–11, p. 13, Lemma 3.4.3.2 p. 26 [reading] |

### 1.4 Display-map categories (Taylor 1986/1999; Hyland–Pitts 1989)

| | Requires or provides | Status and hypotheses | Sources |
|---|---|---|---|
| R1 | Contexts are objects; types are display maps, a replete class stable under pullback along all maps; terms are sections | Definition | ALN Def 11 p. 7 [reading]; Taylor, Hyland–Pitts [secondhand: via ALN Defs 11, 18, 26, 29] |
| R2 | Substitution is pullback, so (Ty-Comp) and (Ty-Id) "only hold up to isomorphism". Types are identified with their projections, so type identity is invariant under iso (repleteness). Display-map categories ≅ replete subcategorical comprehension categories (strict maps), ≃ with pseudo maps | ALN Thm 16 proved | Hofmann 1997 §3.2 PDF p. 31 [reading]; LW p. 8 [reading]; ALN Thm 16 p. 8 [reading] |
| R3 | Context extension is the domain of a display map; comprehension is the inclusion D ⊆ C^→. Pullbacks of display maps are required | ALN Lemma 14 proved | ALN Lemma 14 p. 7 [reading] |
| R4 | Σ needs closure under composition (clans); Π needs right adjoints to pullback along display maps. In Vákár's display-map category: Σ iff closed under composition; Id iff closed under post-composition with diagonals | Vákár Thm 12 proved | Vákár Thm 12 p. 28 [reading]; ALN Def 29 p. 11 [reading] |
| R5 | Extensional: the comprehension of Id_A is iso to the diagonal. Intensional: the right maps of a weak factorisation system as display maps, with a functorial path-object choice stable under substitution, give a form of MLTT with Id. J need not satisfy Beck–Chevalley, so the theory is stated without it or with explicit substitution. In 2009 the authors called strictification "an open question"; it was resolved later (LW; Awodey Thm 32) | Awodey–Warren Thm 3.1 proved | LW fn 2 p. 12 [reading]; ALN Example 13 p. 7 [reading]; Awodey–Warren Thm 3.1 p. 7, §4.1 p. 9, §4.2 pp. 9–10 [reading] |

### 1.5 Natural models (Awodey 2018; Fiore)

| | Requires or provides | Status and hypotheses | Sources |
|---|---|---|---|
| R1 | A category C; types and terms are presheaves U and Ũ; an open object is an element of U(Γ), that is a map yΓ → U (Yoneda) | Definition | Awodey p. 3 [reading] |
| R2 | Strict by construction: (Aσ)τ = A(σ∘τ), (aσ)τ = a(σ∘τ), A1 = A. Representability is taken as structure: a choice of pullbacks "(no coherence)" | Definition | Awodey pp. 3, 5 [reading] |
| R3 | p: Ũ → U representable. (σ,a) satisfies p_A∘(σ,a) = σ, q_A(σ,a) = a, (σ,a)∘τ = (σ∘τ, aτ), (p_A,q_A) = 1. Natural models are CwFs. Every stable class D gives a representable π: D₁ → D₀, a strictification by the left-adjoint splitting | Prop 2, Prop 23 proved | Awodey Def 1 p. 2, pp. 3–4, Prop 2 and Def 3 p. 5, Remark 22 and Prop 23 pp. 35–36 [reading] |
| R4 | Π: maps λ and Π out of the polynomial P(X) = Σ_{A:U} X^{[A]}. Square (13) is a weak pullback with a section iff elimination and β hold, and a pullback iff η also holds. Stability is automatic for maps out of P(U); Σ likewise. Supported when D is *closed*: 1 exists, every map to 1 is in D, D is closed under composition, and pullback along D has right adjoints preserving exponentials | Prop 8, Cor 9, Prop 12, Prop 28 proved | Awodey Prop 8 p. 12, Cor 9 pp. 16–17, Remark 10 p. 17, Prop 12 p. 19, Def 27 and Prop 28 p. 40 [reading] |
| R5 | Extensional Id: square (29) a pullback over the diagonal. Intensional Id: (δ,i) has a left-lifting structure j against p, over U. Stability j(c)σ = j(cσ) is not automatic, because J is not unique; it is obtained by giving j once, in the universal case. Supported when D is closed, stable and factorizing. Examples: Kan complexes, groupoids, πh-tribes, syntactic categories | Props 15, 20, 30 and Thm 32 proved. Remark 34 credits LW as prior and calls the results "essentially the same" (a claim) | Awodey Prop 15 p. 23, Remark 17 pp. 27–29, Prop 20 p. 32, Prop 30 p. 46, Thm 32 p. 53, p. 54 [reading] |

### 1.6 Clans, π-clans, tribes (Joyal 2017)

| | Requires or provides | Status and hypotheses | Sources |
|---|---|---|---|
| R1 | A clan is a category with terminal object and fibrations that contain the isos, are closed under composition and base change, and include every X → 1. Joyal calls it "a categorical version of the theory of dependant types, without product and propositional equality" | Definition; the description is informal | Joyal Def 1.1.1 p. 5, p. 4 [reading] |
| R2 | Base change exists for fibrations ("carrable") up to iso; there is no splitting in the notes. Clans ≃ rooted, replete, composition-closed comprehension categories | ALN Thm 31 proved | ALN Def 29, Thm 31 p. 11 [reading] |
| R3 | Context extension is a fibration; every object is a context; Σ is composition | Definition | Joyal Def 1.1.1 p. 5 [reading] |
| R4 | π-clan: internal products Π_f(E,p) along fibrations, with a fibration as structure map | Definition | Joyal Def 2.4.1 p. 43 [reading] |
| R5 | Tribe: every map has an anodyne–fibration factorisation, and anodyne maps are stable under base change along fibrations; path objects factor the diagonal. A π-tribe adds Π preserving anodyne maps. "Univalent tribe … remains to be introduced" | Definitions; univalence not treated | Joyal Defs 3.1.1, 3.1.6, 3.1.15, 3.8.1 pp. 50, 52, 54, 83; p. 4 [reading] |

### 1.7 Target structure: identity types and univalence (HoTT and its models)

These are kept as targets only.
- **Intensional identity.** Formation, refl, and path induction J computing on refl. Propositional equality is distinct from judgemental equality; transport is "indiscernibility of identicals" (HoTT book §1.12, §1.12.1, pp. 47–48 [reading]).
  - **Semantics.** A factorisation of the diagonal as a stable trivial cofibration followed by a fibration, "choices of all data (including liftings) … which commute with pullbacks in the base" (KL p. 14 [reading]).
  - **Strictified by** Awodey Thm 32 or LW Lemma 3.4.3.2 [reading].
- **Univalence.** idtoeqv: (A =_U B) → (A ≃ B) is an equivalence (HoTT Lemma 2.10.1, Axiom 2.10.3, p. 86 [reading]).
  - **Simplicial model:** a univalent universe of α-small well-ordered Kan fibrations, assuming inaccessible cardinals (KL Def 3.2.10 p. 28, Thm 2.3.4 p. 23, Thm 3.4.1 p. 35, Thm 3.4.2 p. 36 [reading]).
- **Cubical.**
  - Cohen–Coquand–Huber–Mörtberg: cubical sets, Kan composition, glueing; univalence provable (abstract p. 1 [reading: abstract and contents only]).
  - Orton–Pitts Fig. 1 p. 4 [reading]: a topos with an interval I (connected, 0 ≠ 1, connections) and cofibrant propositions (ax5–ax8), plus a strictness axiom ax9.
    - ax2–ax6 give Π, Σ and propositional Id;
    - ax7 gives definitional Id;
    - ax8–ax9 give glueing (p. 5);
    - the univalent universe cannot be built internally (p. 2).
- **Realisability.** In ω-sets or assemblies:
  - types over Γ are families indexed by the underlying *set* of Γ;
  - terms are sections with one uniform tracker;
  - Γ.A is realised by pairs through a pairing bijection;
  - Π comes from untyped application and abstraction (s-m-n).

  Strict substitution is precomposition of set functions (Hofmann 1997 §3.1 PDF p. 25, §3.4 PDF pp. 38–39; Uemura §5 pp. 12–13 [reading]). Cubical assemblies are the Orton–Pitts axioms in presheaves of assemblies (Uemura Thm 14 pp. 10–11). They give a univalent impredicative universe, and propositional resizing fails (abstract) [reading].
- **Setoids and groupoids** (Hofmann thesis) [reading].
  - **Setoid model (§5.1, pp. 159–163):** propositional equality is the PER, but dependency exists only at the level of relations. Morphisms are compared by definitional equality: identifying "provably equal" morphisms "would render the semantic equality undecidable" (p. 161).
  - **Groupoid model (§5.2, pp. 186–188):** families over related contexts need maps reindex[p; x] "used computationally". Propositional equality is isomorphism, and UIP fails.
- **Games** (AJV): Id[Y](σ,τ,τ′) := τ ∩ τ′. The I-, E- and β-rules hold, UIP holds and FunExt fails (Thms 7–10 pp. 10–11) [reading].

### 1.8 Linear and interaction-based precedents (R2, R3)

- **Linear dependent types** (Vákár) [reading].
  - **The model** (Def 1 pp. 17–18): a strict indexed symmetric monoidal category over a base C with terminal object, and a comprehension schema representing x ↦ L(dom x)(I, A{x}). "The crucial point is the identification of intuitionistic terms with linear terms without linear assumptions: they can be freely copied and discarded."
  - **Comprehension lands in a display-map model** of intuitionistic type theory (Thm 5, Remark 4, pp. 18–19).
  - **Dependency is restricted to intuitionistic types,** because a linear x is used once, while B(x) and b each need it (p. 7).
  - **Thm 11 (p. 28):** comprehension ⇔ !-types, given Σ with Beck–Chevalley and Frobenius.
  - **Strict indexing** reflects strict substitution (fn 2 p. 5).
- **Games for dependent types** (AJV) [reading].
  - Dependent games are point-indexed: continuous functions from strategies to subgames.
  - Change of base is B{f}(σ) := B(!(σ); f), which is strict (Thm 3 p. 7).
  - The construction rests on the co-Kleisli ccc Game! (Thm 2 p. 5).
  - The indexed category **fails the comprehension axiom** (Thm 4 p. 8). This is repaired by formal context lists, which give a CwF (§4, Thm 5 pp. 8–9). Composition of context morphisms uses the promotion ⟨f₁…f_m⟩†, that is, duplication of the input context.

---

## 2. Coherence, #20's gate, and the obstacles

### 2.1 Why substitution must be strict

- **The syntax is strict.** Substitution is defined by recursion on types and satisfies (Ty-Id/Comp) and (Tm-Id/Comp) on the nose; the term laws presuppose the type laws (Hofmann 1997 §3.1 PDF p. 24 [reading]).
  - LW: "This holds in the syntax of type theory; so it must hold in any direct model of the theory" (p. 2) [reading].
  - The syntax is initial among split models with strictly stable structure (LW Props 2.1.3–2.1.4 p. 7 [reading]). KL state initiality for contextual categories as Conjecture 1.2.9 (p. 8) [reading]. ALN Remark 10 (p. 6) cites Streicher and de Boer for the 1-categorical form [reading of ALN; secondhand for those].
- **Stability of type formers is substitution's own clauses** (KL fn 6 p. 8) [reading].
- **Seely's interpretation.** Interpreting substitution by pullback gives these laws only up to iso: "type substitution is already defined by induction on the structure of types … It is not clear that the pullbacks can be chosen to coincide with this interpretation" (CD14 p. 2; CCD p. 2) [reading].

### 2.2 The solutions, and what each presupposes

- **Hofmann (Bénabou's right adjoint).** A type over Γ is a *functorial family* C/Γ → C^→ that chooses a pullback square for every substitution; "this choice is split, hence solving the coherence problem" (CD14 §5.1 and Lemma 1, pp. 11–12 [reading]).
  - (−)\* lifts pseudo-stable structure (LW Lemma 2.4.2 p. 12 [reading]). Hence extensional type theory in any LCCC (LW Thm 2.4.1, citing Hofmann 1995 Thms 2 and 4 [reading of LW; Hofmann 1995 secondhand]).
  - It fails for homotopy-theoretic Id, whose J is not canonically determined (LW pp. 2, 13; KL p. 9 [reading]).
  - CGH: either "unstrictify" the syntax (Curien's explicit coercions) or strictify the model (Hofmann) (pp. 1–2 [reading]).
- **Local universes (Lumsdaine–Warren)** [reading].
  - **Definition:** a type over Γ is (V_A, E_A ∈ T(V_A), ⌜A⌝: Γ → V_A), a "delayed substitution" (pp. 3, 13–14). Reindexing is precomposition with ⌜A⌝, which is strict; logical structure is built over the universes, "to the right of Γ".
  - **Hypotheses:** a full comprehension category whose base has finite products and dependent exponentials along display maps, condition (LF) (Thm p. 4, Def 3.1.3 p. 15).
  - **Result:** weakly stable Π, Σ, Id, +, 0, 1 and W lift to strictly stable structure (Thm 3.4.1 pp. 18–19).
  - **Not for type-equality rules:** "Heuristic 4.1.1" (pp. 31–33) is explicitly heuristic.
- **Universes** (Voevodsky; KL §1.3) [reading]. A single universe gives C_U, with structure given by maps on U in an LCCC (Defs 1.4.1–1.4.8, Thm 1.4.15).
- **Natural models** [reading]. Strictness comes free with presheaves; any stable class of maps gives π: D₁ → D₀ (Awodey Prop 23).

**Common presuppositions** [assessment from the readings]:
- a category of contexts on the nose;
- reindexing fixed up to unique iso by a universal property;
- for (LF), local universes and universe structures: finite products, often a locally cartesian closed base.

### 2.3 What Π, Σ and Id each need

- **Σ.** Closure of display maps under composition (Joyal Def 1.1.1; Vákár Thm 12), or a Σ-structure with stability (CCD Def 26; Awodey Prop 12). AJV: Σ is concatenation of context lists (p. 10). Σ needs comprehension.
- **Π.** Right adjoints to pullback along display maps (CCD Def 30; π-clan; Awodey Def 27), with λ/ap an iso stable under substitution (CCD Def 28). In realisability, uniform trackers built from application and abstraction (Hofmann 1997 §3.4). In linear dependent type theory, a dependent ⊸ over !-types (Vákár Thm 2, p. 13 [reading: statement only]).
- **Id.**
  - Extensional Id needs only finite limits (CD14 Lemma 1).
  - Intensional Id needs a factorisation of the diagonal stable under pullback, and a *stable choice* of J (Awodey Prop 20, Remark 17; LW Lemma 3.4.3.2 with (LF); KL Def 1.4.8).
  - Univalence needs a universe and an equivalence-respecting transport structure: Kan, cubical or simplicial (§1.7).

### 2.4 #20's gate, stated precisely

A target dependent fragment requires the following, for a declared regime of interaction.

| | Requirement |
|---|---|
| G1 | A category C of contexts and substitutions. Composition must be associative and unital on the nose for a declared equality ≈_C. A terminal object is needed if closed terms are wanted (comprehension categories may be unrooted: ALN Remark 9 p. 6) |
| G2 | Ty: C^op → Set, strictly functorial modulo a declared ≈_Ty: (Ty-Id), (Ty-Comp) |
| G3 | Tm over ∫Ty, strictly functorial: (Tm-Id), (Tm-Comp) |
| G4 | **Comprehension and the variable rule.** Γ.A, p_A, and q_A ∈ Tm(Γ.A, A[p_A]). For every σ: Δ → Γ and a ∈ Tm(Δ, A[σ]), a unique ⟨σ,a⟩ with p_A∘⟨σ,a⟩ = σ and q_A[⟨σ,a⟩] = a. The substitution laws ⟨σ,a⟩∘τ = ⟨σ∘τ, a[τ]⟩ and ⟨p_A, q_A⟩ = id follow (Awodey p. 4; AJV Def 13 p. 9) |
| G5 | The type formers of the fragment, with their stability equations (§2.3) |
| G6 | The identity notion, declared: which equality is strict (≈) and which is propositional. Extensional Id (CCD Def 24), intensional Id with stable J (Awodey Prop 20), or none |
| G7 | Provenance. Each of G1–G6 is a theorem about interaction-defined data, or is explicitly marked as postulated (#20's acceptance criteria) |

**Relaxations the literature permits:**
- G2–G3 may hold up to coherent iso, if the target syntax is non-split (Curien; CGH; CCTT) or if a splitting applies: (−)\* for pseudo-stable structure, (−)! for weakly stable structure under (LF).
- G1 is not relaxed in any framework read: even CCTT interprets equality of substitutions as equality in C (Najmaei Thm 3.10). Comprehension bicategories are mentioned in Najmaei §6.1 p. 25 [secondhand].

**Go/no-go** [assessment].
- **Go**, for a foundational dependent representation relative to a regime 𝓡, only if:
  - G1–G4 are theorems for 𝓡;
  - ≈ is shown to be a congruence and to equal (or refine) the regime's observational equality;
  - at least one of Σ or Π holds with its stability law (G5);
  - a declared identity holds (G6).
- **No-go** for 𝓡: a minimal witness refuting G1 (the laws modulo ≈ on the admissible class) or G4 (non-representability).

### 2.5 What an interaction-based construction would have to supply (D3's three hypotheses)

- **An associative operation.** Composition of substitutions by execution or cut, associative and unital modulo ≈ on an admissible class.
  - Realisability shows that what is needed is the associativity of the *induced action on points or classes*, not of the raw operation on all realisers. Morphisms of assemblies are set functions merely tracked by realisers (Uemura p. 12; Hofmann 1997 PDF p. 38 [reading]) [assessment].
- **A measurement.** The observation fixes ≈. It must descend to the classes it compares (the lesson of B1.6) and be a congruence for substitution (#7).
- **Closure and coherence:**
  - typing preserved by substitution;
  - reindexing coherent with relocation;
  - comprehension: pairing, duplication and discarding;
  - stability of type formers;
  - a stable choice of J.

### 2.6 The obstacles

**R2, strictness.**
- **(a) The equality.** "Up to observation" is an equivalence relation, not an isomorphism with a universal property; the splitting theorems need the latter. There are two routes:
  1. quotient by a congruence, after which the quotient must keep the universal properties needed;
  2. keep a finer strict equality and read observation as a propositional identity, as in Hofmann's setoid model (thesis p. 161 [reading]).
- **(b) The base category.** It needs associativity and units modulo ≈, which is B1.4's terrain. In the repository this fails for unrestricted execution and holds on restricted classes (§3.1).
- **(c) Reindexing as relocation.** It commutes with execution only when every moved ray is linked, or modulo ~ps (§3.3).
- **(d) Families.** The cheap route to strict type reindexing indexes families by points and reindexes by precomposition: Sets^Γ (LW p. 8), ω-sets (Hofmann 1997 PDF p. 39), games (AJV Thm 3). But it makes families external set functions, so dependency is *presupposed, not justified*. Families justified by interaction must be codes (constellations) whose reindexing is the cut, on the universe or natural-model route. Strictness then becomes associativity again [assessment].

**R3, comprehension.** Γ.A must represent C(−,Γ) × Tm(−,A), which needs:
- the projection p_A (discarding);
- pairing ⟨σ,a⟩, in which Δ is used twice (duplication).

Every precedent read supplies these through an exponential or a cartesian base:
- Vákár: Thm 11 (p. 28), and dependency restricted to !-types (p. 7);
- AJV: Thm 2, Thm 4, and the formal lists of §4;
- realisability: pairing realisers, and non-linear trackers λn.⟨n, e n⟩, which copy n (Hofmann 1997 PDF p. 39; Uemura p. 13) [reading; the copying remark is mine].

The repository's base is linear (§3.5).

**R5, identity.**
- **Extensional and proof-irrelevant identity** is the natural fit for observational equality [analogy]. Even it requires an interaction object that decides the identity *internally* (T3).
- **Intensional Id** needs a stable J, through a universal case or (LF).
- **Univalence** needs a universe plus simplicial or cubical structure; all models read sit over a cartesian closed or topos-like base with an interval or Kan fibrations (§1.7). The MLL substrate supplies none of this [assessment].
- **Dependency over a proof-irrelevant equivalence** needs transport maps with coherence equations, which forces proof relevance (Hofmann thesis §5.2 pp. 186–187 [reading]). A proof-irrelevant equality alone gives only setoid-style dependency, at the level of relations (thesis §5.1 p. 159 [reading]).

---

## 3. Bearing of the repository's results

Only real connections are listed.

### 3.1 The base category (R2, G1)

- **`admissible_category`** [repo: Lean main, `Experiments/LocalisedStellar/AdmissibleCategory.lean`].
  - Root-admissible two-formula members, composed by the wired cut at the roots, with canonical identities, satisfy the category laws compared by ~ps (`PlainSiteEquivalent`), under `hMGU`.
  - At other addresses, the laws hold "each with the relocation that it states"; no quotient is taken.
  - The admissible morphisms are the largest class on which the canonical identities are units.
  - For all members, only a semicategory holds (`semicategory_laws`), and the identity law fails (`identity_law_fails_morphism`).
- **Associativity.**
  - `wiredCut_assoc` [repo: Lean main]: for arbitrary members at apart addresses, the two bracketings are equivalent presentations.
  - `AssociativityCounterexample` [repo: Lean main, Calibration, #282]: unrestricted execution is not associative. With [+c], [−c], [−c], the two [−c] compete for one ray; this fails on sets of entries and up to presentation.
  - `LinearAssociativity` vs `IndexedAssociativityExamples` [repo: Lean main]: the indexed tensor and par are associative in the linear base, but not over an arbitrary base.
  - So **composition holds only up to presentation, and only at apart addresses or in the linear base.**
- **NetP and NetE.** G-nets up to presentation, and up to ~E, are isomorphic ∗-polycategories with units. Composition is static fusion, equal to execution under `hMGU` (`netIsoPE`). NetE is isomorphic to the sign-tested arrows up to ~E (`gnetIso`, A1) [repo: Lean main; multiplicative report §§2.3–2.4, §3.2]. Its unary part S is the natural base for T1 and T2.

### 3.2 The equality (R2 "up to which equality", R5)

- **The chain of equalities.** Presentation ⊂ ~ps ⊂ ~E, and the inclusion of ~ps in ~E is proper (`clsE_not_injective`).
  - ~E is a congruence for the frozen and wired cuts, relocation (`erasedEquivalent_relocate`), union and normalisation.
  - It is a congruence for every context built from these (`orthogonal_context_iff`) [repo: Lean main, `ErasureCongruence`].
- **M2.9** (`erasedEquivalent_iff_orthogonal`) [repo: Lean main, experimental library, promoted in #446]. On sign-tested members of a nonempty apart placement, ~E holds iff the members are orthogonal to the same tests of the universe.
  - Qualifications: every test of the universe, acceptance by failure in one case, static saturation, and H3.
- **[derived: mine]** For sign-tested Φ₁ and Φ₂:
  - observational equivalence at Θ ⇒ ~E (M2.9, ⇐);
  - ~E ⇒ every context built from cuts, relocations and unions gives composites orthogonal to the same tests at every location (`orthogonal_context_iff`).
  - So **on the sign-tested sector, observational equivalence at a placement is a congruence for this context language.** The CwF's strict equality and observational equality can coincide there.
  - **G1 modulo observation therefore holds** for the unary part of NetE, under `hMGU` [derived: mine, from `netIsoPE`, `gnetIso` and M2.9].
- **B1.6** (`roots_depends_on_presentation`) [repo: Lean main, Calibration]. ⊥R does not descend to the α-quotient. An observation that does not descend cannot serve as ≈.

### 3.3 Reindexing by relocation (R2)

- **`AddressDependence`** [repo: Lean main]. Up to presentation, the frozen contraction does not commute with relocation, and composites depend on the interface addresses: `comp_address_dependent` gives composites equal as morphisms but not equivalent as presentations. Up to ~ps they commute (`AddressIndependence`, `CutRelocation`).
- **`StableRelocation`** (#294) [repo: Lean main]. A relocation is an injective map of sites. Executions commute with it "when every moved ray is linked"; an unlinked moved ray keeps its colour in an entry.
- **#326** [repo: `docs/located-linear-semantics.md`]. The interpretation ⟦A⟧ is natural under relocation for every formula; "commutation of execution with relocation is not proved" in general.
- **`IndexedBehaviours`** [repo: Lean main]. Behaviours are indexed by *sets of stable sites*. So the repository's present "dependency" is on locations (names), and its reindexing is relocation. **Dependency on points (R4) is absent.**

### 3.4 Typing closure, and Π (R2, R4)

- **#317** (`denotational_counterexample`) [repo: doc]. The located denotational cut fails for arbitrary members, over a basis that is not flip-closed. It holds for derivation-generated inputs (#324, #326, #330) and correct linking inputs (#351). **Substitution is proved to preserve typing for syntactically generated realisers only.**
- **B1.4** [repo: #58 body].
  - ES2022 Cor 5.22's adjunction fails as printed (#283), because two constellations compete for a ray.
  - It holds on sets of entries under a recolouring condition (#284).
  - Associativity of the total tensor holds by currying (#289).
  - This adjunction is the non-dependent shadow of Π's λ/app isomorphism.

### 3.5 Linearity (R3)

- **H3 (P6): no star reuse in a diagram** [repo: multiplicative report §§7.1–7.2]. PI⚓ keeps H3 in the interpretation but drops it in the instantiation unions, which "permit reuse by design" [repo: foundational report §§7.1, 7.4].
- **[hand: mine]**, from `defect_nonneg` [Lean main, `DefectGrading.lean`]: a member of a nonempty apart placement that passes a colour test has nonnegative defect, where δ = n − 2(k⊗+1).
  - **(i) No terminal object.** For any object T and m > n(T) − 2k⊗(T), the sequent ⊢ (Xᵢ⅋…⅋Xᵢ)^⊥, T, with m copies, has δ = n(T) − m − 2k⊗(T) < 0. So no sign-tested morphism Xᵢ^{⅋m} → T exists, and no object is terminal, not even weakly. In particular ⊢ Xᵢ^⊥ has δ = −1, so the empty context is not terminal.
  - **(ii) No diagonal into the tensor.** ⊢ Xᵢ^⊥, Xᵢ⊗Xᵢ has δ = −1.
- **MLL is without units here,** and ES2022's two units collapse into one neutral object at no site (#299, #300) [repo: doc].

### 3.6 Contextual sufficiency (R1)

- **B1.5's negative half** (#281) [repo: #58 body]. No interface that reads each ray separately determines ⊥1. A per-port equality therefore cannot serve as a congruent ≈.
- **Groupings** (foundational report §3.4) [repo]. They are visible to tests of the universe outside the generated ones. That R01's generated tests are blind to them is a hypothesis. This is the obstruction pattern for T4.

---

## 4. D1 made precise, and four targets

### 4.1 D1

Fix a regime 𝓡: a universe and pole, an admissible class 𝒜, a declared equality ≈, composition by the wired cut relocated to canonical addresses, and the relocation action. Let C_𝓡 have apart placements at canonical addresses as objects, and 𝒜-members of ⊢ Δ^⊥, Γ modulo ≈ as morphisms Δ → Γ.

- **D1-S, the substitution half.** Interaction-defined presheaves U (type codes) and Ũ (typed terms) on C_𝓡, and p: Ũ → U, such that:
  - (S1) C_𝓡 is a category;
  - (S2) U and Ũ are presheaves and p is natural, modulo ≈: this is strict substitution, (Ty-Id/Comp) and (Tm-Id/Comp);
  - (S2′) internal reindexing (the cut) agrees with external reindexing on points;
  - (S3) closure: substitutes of terms are terms;
  - (S4) ≈ is a congruence;
  - (S5) relocation is coherent with composition.
- **D1-C, the comprehension half.** p is representable: an object Γ.F with C(Δ, Γ.F) ≅ {(σ,t) : σ ∈ C(Δ,Γ), t ∈ Ũ(Δ) over F{σ}}, naturally in Δ.
- **Up to which equality.** ≈ is declared among presentation ⊂ ~ps ⊂ ~E ⊆ observational equivalence. D1 asks for the finest ≈ validating (S1)–(S5), and whether it equals observation.
  - Coherence theorems may be used for *type* reindexing only if it is pseudo-functorial with universal properties.
- **Success,** toward Exit D: D1-S proved for a declared 𝓡, with ≈ shown to equal an observational equality; and D1-C proved, or refuted by a minimal witness. No Π, Σ or Id claim before D1-C.
- **Minimal obstructions:**
  - for D1-S: an associativity failure inside 𝒜 (competition for a ray); a congruence failure (the B1.5 pattern); a closure failure (the #317 pattern);
  - for D1-C: a pair (Γ, F) whose comprehension presheaf is not representable.

### 4.2 Targets

**T1. Strict substitution for interaction-defined type codes: the strict half of a natural model.**
- **Gates:** D1 (main), #20 work items 1–2, D3 (associative operation, coherence), B1.4. **Requirements:** R2, R4.
- **Regime 𝓡₀:**
  - R00: H3, the one-class pole, static saturation, under `hMGU`;
  - the base is S, the unary part of NetE (sign-tested arrows up to ~E);
  - a reserved location L_U for codes.
- **Data:**
  - **Codes.** U(Γ) consists of sign-tested members F of ⊢ Γ^⊥ together with a placement at L_U, modulo ~E.
  - **Reindexing.** F{σ} := the cut of σ and F.
  - **Decoding.** El_F(γ) := the behaviour at L_U generated by the cut of a point γ of Γ with F (this choice is to be fixed).
  - **Terms.** Ũ(Γ) consists of pairs (F,t) such that, for every point γ, the cut of γ with t lies in El_F(γ).
- **Statement:** (S1); (S2) presheaves modulo ~E; (S2′) El_{F{σ}} = El_F ∘ σ̂; (S3) closure.
- **Success:** a hand proof, giving the strict substitution laws by interaction at ~E, which M2.9 identifies with observation on this sector.
- **Minimal obstruction:**
  - a triple in 𝓡₀ whose two bracketings differ modulo ~E;
  - a failure of the unit law for points (the `frozen_identity_fails` mechanism);
  - (S2′) failing because staged and joint execution differ (B0's boundary).
- **Deciding evidence:** `wiredCut_assoc`, AddressIndependence, the unit laws (`admissible_category`, `UnitLaws`, `netP_rightStarUnits`) and ErasureCongruence; or an explicit counterexample checked by hand.
- **Prior [hypothesis]:** it holds. Each step reduces to associativity at apart addresses plus units. With terms defined through points, closure follows from associativity. Even full success gives only the strict half: the codes vary with points, but representability (T2) is untouched.

**T2. Comprehension needs duplication: a linear no-go, and a reuse test.**
- **Gates:** #20 work item 3 (its "minimal example"), D1, D3 (closure). **Requirement:** R3.
- **(a) Negative statement.** In S:
  - no object is terminal;
  - for Γ = A = Xᵢ, the presheaf S(−,Γ) × S(−,A) is not representable.
  - So no CwF comprehension exists over S, not even for constant types (CCD Remark 5).
- **Evidence already available:** (i) and (ii) of §3.5 [hand: mine].
- **Still to decide:** whether every other candidate object P fails. The route is degree additivity under cut ("degrees add", multiplicative report, Abstract), binary dual linkings at degree 0, and path composition.
- **(b) Repair statement.** Find a regime with controlled star reuse, dropping H3 for designated stars as the instantiation unions do, in which some subcategory has finite products. Then test Vákár's Thm 11 criterion: comprehension ⇔ !-types.
- **Success:**
  - (a) proved by hand: under H3, occurrence scoping and unification cannot supply comprehension;
  - (b) a regime with products, then comprehension for constant types, then for dependent ones.
- **Minimal obstruction to (b) [hypothesis]:** reuse that yields a diagonal either breaks H3 in a way the pole rejects, or creates a cycle and hence infinitely many classes (`not_finiteClasses_of_onCycle`). Duplication would then be incompatible with the finite-class pole.
- **Prior:** (a) holds [hypothesis, supported by Vákár, AJV and the realisability models].

**T3. Observational identity as an internal extensional identity type.**
- **Gates:** R5, D1, D4 (what a representation must preserve), B1.5's positive half (#6, #7).
- **Statement:**
  - **(a) Relocation invariance:** Φ₁ ≡_Θ Φ₂ ⇔ ρΦ₁ ≡_{Θ′} ρΦ₂.
  - **(b) Substitution stability.**
  - **(c) An internal identity:** an interaction-defined code over the placement Γ, A, A, whose decoding at (γ, a, b) is inhabited exactly when a ≡ b, with Id_A{σ} = Id_{A{σ}} modulo ~E (the stability law of CCD Def 24).
- **Known [derived: mine]:**
  - (b) follows from M2.9 and `orthogonal_context_iff`;
  - (a, ⇒) follows from M2.9, `erasedEquivalent_relocate` and `orthogonal_erasedEquivalent_iff`;
  - (a, ⇐) needs relocation to preserve sign-testedness, which is to be checked.
- **Open:** (c).
- **Success:** observation supplies extensional, proof-irrelevant identity with its stability law. That is extensional Id, not intensional Id.
- **Minimal obstruction:** no interaction object decides ≡, so identity would be observable but not internal [hypothesis]. Comparing two points uses both linearly, and M2.9's separating tests need a dual test and, in one case, acceptance by failure.
- **Beyond extensional Id:** out of reach on this substrate (§1.7) [assessment].

**T4. Internal completeness: are terms what they do to points?**
- **Gates:** B1.4 (the adjunction), B1.5's positive half, D1 (closure; #317), D3 (the measurement and the trefoil property). **Requirements:** R1, R2, R4.
- **Regime:** the located linear semantics: the linear base, apart sites, counting classes.
- **Statement:** A ⊸ B, defined by orthogonality, equals {t : for every a ∈ A, the cut of a with t lies in B} (the realisability definition: Hofmann 1997 §3.4 [reading]). The dependent form: Π(A,B) := {t : ∀a ∈ A, the cut of a with t lies in B(a)}, with stability Π(A,B){σ} = Π(A{σ}, B{σ.A}).
- **Why it matters:** it decides whether T1's term predicate (through points) agrees with typing through tests. If it fails, either the CwF identifies objects that observation separates, or typing is not closed under substitution (#317).
- **Known:** #283, #284 and #317 (§3.4).
- **Success:** the equation in the stated regime. Once T2 supplies comprehension, this gives Π for point-indexed families.
- **Minimal obstruction:**
  - #283's competition pattern inside the regime;
  - or an element of the right-hand side outside the left-hand side, because a test is not generated by points (the groupings pattern).
- **Overlap:** agent A's scope. My contribution is the CwF reading.

### 4.3 Suggested order

1. **T2(a):** cheapest, and it supplies #20's minimal example.
2. **T1:** mostly assembles Lean main results, and gives the first interaction-defined presheaf pair.
3. **T4:** decides the term predicate.
4. **T3:** needs T1.

---

## 5. Sources

### Read [reading]

1. **ALN:** Ahrens, Lumsdaine, North, *Comparing semantic frameworks for dependently-sorted algebraic theories*, arXiv 2412.19946v2. Read in full.
2. **LW:** Lumsdaine, Warren, *The local universes model*, arXiv 1411.1736v2. §§1–2, §3.1–3.2, Thm 3.4.1, §3.4.1, §3.4.3 (Id), §4.
3. **Awodey:** *Natural models of homotopy type theory*, arXiv 1406.3219v4. §1; §2 (Props 6, 8, 12, 15, 20; Cor 9; Remarks 10, 17); §3 (Prop 23, Def 27, Props 28, 30, Thm 32, pp. 53–55).
4. **Joyal:** *Notes on clans and tribes*, arXiv 1710.10238. p. 4; §1.1; Defs 2.4.1, 3.1.1–3.1.6, 3.1.15, 3.8.1.
5. **CCD:** Castellan, Clairambault, Dybjer, *Categories with families: unityped, simply typed, dependently typed*, arXiv 1904.00827v2. §1, §2.2, §§4.1–4.2, Defs 23–30.
6. **CD14:** Clairambault, Dybjer, *The biequivalence of locally cartesian closed categories and Martin-Löf type theories*, arXiv 1112.3456v1. §1, §5.1.
7. **KL:** Kapulkin, Lumsdaine, *The simplicial model of univalent foundations (after Voevodsky)*, arXiv 1211.2851. §§1.2–1.4, Thm 2.3.4, §§3.1–3.2 definitions, Thms 3.4.1–3.4.3.
8. **Vákár:** *Syntax and semantics of linear dependent types*, arXiv 1405.0033v5. §0.1, §1, Def 1, Thm 5, Remarks 3–5, Thms 11–12.
9. **Awodey–Warren:** *Homotopy theoretic models of identity types*, arXiv 0709.0248. pp. 2, 7, 9–10.
10. **Najmaei et al.:** Najmaei, van der Weide, Ahrens, North, *From semantics to syntax: a type theory for comprehension categories*, arXiv 2503.10868v2. §§1–2.2, §§3.4–3.5, §5, §6.1.
11. **AJV:** Abramsky, Jagadeesan, Vákár, *Games for dependent types*, arXiv 1508.05023v1. pp. 1–2, 5–11.
12. **Uemura:** *Cubical assemblies, a univalent and impredicative universe and a failure of propositional resizing*, arXiv 1803.06649v3. pp. 1–2, 10–13.
13. **Orton–Pitts:** *Axioms for modelling cubical type theory in a topos*, arXiv 1712.04864. pp. 1–5.
14. **Cohen–Coquand–Huber–Mörtberg:** *Cubical type theory*, arXiv 1611.02108v1. Abstract and contents only.
15. **The HoTT book,** arXiv 1308.0729. §1.12 (pp. 47–48) and §2.10 (pp. 85–86); printed page = PDF page − 12.
16. **Hofmann 1997:** *Syntax and semantics of dependent types*. A preprint copy from a Paris Diderot course page, whose provenance I did not verify; §§3.1, 3.2, 3.4, cited by PDF page, not by the CUP pagination (pp. 79–130).
17. **Hofmann's thesis** (Edinburgh, ECS-LFCS-95-327; nLab copy). §5 intro, §5.1.1, §5.2 opening; printed page = PDF page − 12.
18. **CGH:** Curien, Garner, Hofmann, *Revisiting the categorical interpretation of dependent type theory* (preprint on nLab). pp. 1–3.
19. **Dybjer:** *Internal type theory* (author's preprint). §2.1, Def 1 only, read from a rendered page image.
20. **Cartmell's thesis** (Oxford 1978; nLab scan). §2.2 Definition (p. 2.3), read from a rendered page image.
21. **Repository** (d2-reading, c00059e).
    - Docs: phase-report-foundational §§0, 2–3, 6–9; phase-report-multiplicative Abstract, §§1–2, 6–9; literature-first-post23-2026; references; located-linear-semantics; contextual-sharing-counterexample.
    - Module headers: AdmissibleCategory, SemicategoryLaws, WiredCut, AddressDependence, ErasureCongruence, ErasedSeparation (M2.9), StableRelocation, IndexedBehaviours, LinearAssociativity, Calibration/AssociativityCounterexample, Calibration/IndexedAssociativityExamples, DefectGrading.
    - Issues #58, #6, #7, #19, #20, and the plan comment 7214134663.

### Secondhand

- **Jacobs 1993:** via ALN Def 1, LW Def 2.1.1, Najmaei Def 2.6.
- **Cartmell 1986:** via ALN and KL.
- **Hofmann 1995** (CSL '94): via LW Thm 2.4.1, CD14 §5.1, CGH.
- **Curien 1993 and Seely 1984:** via CD14 p. 2, CCD p. 2, CGH p. 1.
- **Taylor 1986/1999 and Hyland–Pitts 1989:** via ALN.
- **Voevodsky (C-systems, universes):** via KL §1.3.
- **Giraud and Bénabou:** via LW §2.2 and CGH.
- **Gambino–Larrea, and Ahrens–North–van der Weide:** via Najmaei Remark 5.2 and §6.1.
- **Hofmann–Streicher 1998:** via Hofmann's thesis §5.2.
- **Streicher 1991 and de Boer 2020:** via ALN Remark 10.
- **Stekelenburg and van den Berg** (realisability attempts): via Uemura p. 2.

### Unavailable or not attempted

- **Refused:**
  - Jacobs 1993 at ScienceDirect: HTTP 403, not retried.
  - Cartmell 1986 at ScienceDirect: HTTP 403, not retried.
  - Hofmann 1997 at an LMU URL: HTTP 404, not retried; another copy was used.
- **Unreadable:** the Dybjer 1996 preprint's text layer is garbled (Type 3 fonts), so only §2.1 was read.
- **Not attempted:** Hofmann 1995, Curien 1993, Seely 1984, Taylor's book, Hyland–Pitts, Streicher's book, Voevodsky's C-system papers, Gambino–Larrea, van den Berg–Garner, Shulman 2019, observational type theory (Altenkirch et al.; Pujet–Tabareau), Hofmann–Streicher 1998.

---

## 6. Slips

- **The cd rule, broken once.** My first shell command began `mkdir -p <my folder> && cd <my folder> || exit 1`, so the mkdir ran before the cd; it only created my own folder. Every later command began with `cd <dir> || exit 1`, into my folder or the d2-reading worktree.
- **A failed read.** One `gh issue view` call combined `--comments` with `--json` and failed, with no effect. All GitHub access was read-only.
- **Refused downloads, not retried.** Two ScienceDirect requests returned 403; their HTML was saved in my folder. One LMU request returned 404.
- **Unverified copy.** Hofmann 1997 was read from an unverified preprint copy; pages are its PDF pages.
- **Headers, not proofs.** I read repository headers and docs, not proofs. The [derived: mine] compositions in §3.2 and T3, and the [hand: mine] degree arguments in §3.5 and T2, are unchecked.
- **Web searches.** WebSearch was used three times, with bibliographic queries only.
- **Not done:** no command in the user's checkout; no git or GitHub writes; no Lean; no contact with other agents.
- **Python.** Python was run only with `-I`, from a scripts folder separate from the downloads.
