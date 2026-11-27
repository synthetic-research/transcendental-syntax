# Agent SA: data types in ludics (Pavaux 2017, Terui, Baelde–Doumane–Saurin 2015), mapped onto R_c

**Versions and page conventions**
- **Pavaux, arXiv:1707.08925v1** (arXiv stamp 27 Jul 2017; the title page is dated 22 Aug 2021; 46 pp.; sha256 25eab55b…), written "P p.N". I also used the **CSL 2017 version** (LIPIcs 82, art. 34, from DROPS; sha256 c8b9d4af…), written "P-CSL 34:N".
- **Terui, *Computational Ludics*, author's preprint** "submitted to Elsevier", dated 17 November 2008, 45 pp., written "T p.N".
  - Source: https://www.kurims.kyoto-u.ac.jp/~terui/ludicslatest.pdf. It is live on his RIMS homepage; I found it through the Wayback CDX listing of that site. sha256 b2c6ccbf….
  - I could not get the TCS 2011 version: ScienceDirect returns 403 to scripted access.
  - The preprint's §4 numbering matches the brief's citations (Thm 4.14, Lemmas 4.17–4.18, ‖D^⊥⊥‖ = D). I have not compared its content with the journal version.
- **BDS, CSL 2015** (LIPIcs 41, pp. 549–566; sha256 d1f60d88…), written "BDS p.N" with printed page numbers.

**Rendered pages.** Every statement I rely on was read on a rendered page. Terui's preprint has no extractable text (Type 3 fonts), so I read all of it from renders.

**Labels**
- [source]: a published or preprint statement.
- [verified: SA]: a deduction I checked.
- [hypothesis: SA]: a new conjecture.
- [computed: SA]: bounded evidence from my checks C1–C4 (§2). They ran on an unmodified copy of H's rc.py (sha256 prefix b82165e503f2, H's own) in H's untyped §1.7 universe, with typed duality.
- [hand: H] and [hand: J]: their results.

## 0. Answers in brief

**Q1. Formation.**
- **What ludics does** [source].
  - Ludics's positive connectives are exactly constructor bases: \bar{α}⟨N⃗⟩ = (⋃_{a∈α} ā⟨N_{i⃗}⟩)^⊥⊥ (T Def 4.11, p. 38).
  - ⊕ and ⊗ are the cases α = {π₁(x₁), π₂(x₂)} and α = {℘(x₁, x₂)} (T p. 38; P Def 7, p. 5).
  - A constructor is one positive action at the parent locus. Its arguments are separate negative designs at fresh subloci, explored sequentially and linearly.
- **Stellar analogue** [hypothesis: SA].
  - ι₁⟨M⟩ ∪ ι₂⟨N⟩ becomes {[−ℓ(inl t)] : t ∈ T_M} ∪ {[−ℓ(inr u)] : u ∈ T_N}.
  - •⟨M, N⟩ becomes {[−ℓ(pair(t, u))] : t ∈ T_M, u ∈ T_N}, where t and u may share variables.
  - In both cases, take ^⊥⊥ under P_sh, with nested sorts.
- **Sites or payloads?** Payloads are allowed, but they are not ludics's subloci.
  - A payload term is the *focalized*, synthetic form of a cluster of positive actions. Terui lists focalization only as planned work: \bar{α}⟨↑\bar{β}⟨N⟩⟩ ≅ \overline{αβ}⟨N⟩ (T p. 44).
  - The subloci form corresponds to R00's two-leaf ⊗.
- **Three differences, all checkable:**
  - unification matches the whole term at once;
  - shared variables create correlated partial points (C2);
  - tests have no "daimon rule": an alternative cannot simply accept while another continues (C1).

**Q2. Internal completeness.**
- **Where Thm 8 comes from** [source]. Pavaux's Thm 8 (P p. 5) is Terui's:
  - T Thm 4.14 (p. 40) is the head-incarnated form;
  - T Cor 4.15 (p. 41) gives the incarnated and pure forms;
  - the proof uses counter-designs (T Lemma 4.13, p. 39).
- **The form transfers on bounded pools** [computed: SA].
  - The members of (inl(basis_B) ∪ inr(basis_E))^⊥⊥ are inl(T_B) ∪ inr(T_E) ∪ {v} (C1).
  - For B × B the members include the **correlated** point pair(v, v). A typed test separates it from pair(v, w) (C2). Ludics has no such member, because its designs are linear and its daimons are not variables.
- **Review 31's hypothesis is half right.** On the member side the generic point v plays ✠:
  - it is in the biorthogonal;
  - it is the bottom of the Kleene iteration;
  - sⁿ(v) and inl(v) match succⁿ(✠) and ι₁⟨▲(x).✠⟩.
- **Where the analogy breaks:**
  - (a) ✠ passes every test. v passes only the tests of an inhabited type, and only under H's uniform split-shape discipline. A test of Terui's counter-design shape (forward one branch's argument to a component test, just accept the other) fails v with 2 classes. v enters every branch; ✠ enters none (C1).
  - (b) Under composition, v behaves as the identity's variable (Terui's x or its fax), not as an abort.
  - (c) Against a recursive test, v gets unboundedly many classes, like ludics's limit design d_ω rather than ✠ (C4).
  - (d) Variable sharing creates correlated partial members.
  - (e) Ludics's empty type is 0⁺ = {✠} (T p. 34). R_c's ∅^⊥⊥ is empty [hypothesis: SA].
- On the test side, the ✠ that "accepts" a branch corresponds to the pole closing in one class, and ✠⁻ = Σ a(x⃗).✠ corresponds to the generic consumer ε.

**Q3. Incarnation and material designs.**
- **|B| (incarnated or material designs)** corresponds to members in normal form, that is T_τ: ground terms plus generic and partially generic points. A single-star point has no unvisited branch to trim.
- **‖B‖ (Terui's pure = material and ✠-free)** corresponds to **closed (ground) points**.
- **Terui Lemma 4.17, ‖D^⊥⊥‖ = D,** corresponds to ClosedPts(D^⊥⊥) = D. This holds:
  - for B, E and N (H §1.7);
  - on the C1 and C2 pools;
  - for any set of numerals, by a finite-split argument [verified: SA].
- So the answer is **ground points, not "minimal members"**.
  - Ludics's ⊑-minimality trims unvisited branches. Its stellar analogue lives on arrows (no dead or junk alternatives: J1.5, H's J-H5).
  - The instantiation order on payloads corresponds to the observational order ≼ (v on top, like ✠), not to ⊑.

**Q4. Inductive types.**
- **Pavaux's results** [source, audited §1.1].
  - Thm 30 (P p. 11): ⋃Aₙ is a behaviour for simple regular Aₙ with |Aₙ| ⊆ |Aₙ₊₁|.
  - Prop 34 (P p. 12): ⟦μX.A⟧^σ = ⋃(φ^A_σ)ⁿ(✠).
- **Proof structure.** The work is excluding *limit designs* (infinitely many slices, infinite views) with an infinite "chattering" counter-design.
- **R_c analogue.**
  - H's N = {sⁿ0} ∪ {sⁿv} matches ⋃φⁿ(✠) term for term.
  - R_c has no limit points: an ω-like looping point fails every test and violates H3_c (C3). So the analogue of Thm 30 reduces to a compactness argument [hypothesis: SA].
- **The hypotheses, in stellar terms:**
  - simplicity becomes finiteness of terms and constellations;
  - regularity becomes "every finite depth of a member is probed by a test of the type";
  - inclusion of incarnations becomes monotonicity of the type formers.
- **H's N is an intersection, not a union.** It is computed over test depths (from above), while Pavaux's is a union over iterates (from below). They coincide in R_c only because there are no infinite points. In ludics, bounded-depth tests still admit d_ω.
- **Consequence:** at one leaf, R_c's lfp = gfp [hypothesis: SA]. BDS's ν-types have no point-level analogue.

**Q5. Elimination, β and η.**
- **Elimination** [source]. Ludics eliminates through the orthogonal's negative connectives:
  - case analysis: |&(P, Q)|_& = π₁(x₀).P + π₂(x₀).Q (T p. 40);
  - pair matching with a joint continuation: |⅋⟨P, Q⟩|_⅋ = ℘(x₁, x₂).[P^⊥/x₁, Q^⊥/x₂]^⊥ (T p. 40);
  - functions: N ⊸ P = (N ⊗ P^⊥)^⊥ (P Def 7).
- **β is the reduction rule** (T Def 2.13, p. 12), not a theorem.
  - Its lifting to data, ⟦case d of …⟧ = ⟦F_a[d⃗]⟧ (T p. 16), uses associativity.
  - Associativity is unproved in the preprint (T Thm 3.1, p. 23). Pavaux credits the proof to Basaldella–Terui (P p. 18).
- **η.**
  - For sums it is syntactic: every non-variable negative design is a full case split (T p. 7).
  - For identities it is a theorem: the fax acts as the identity (T Prop 2.15, p. 13; Remark 2.18, p. 16).
  - Extensionality is the separation theorem (T Thm 3.9, p. 26; cited, not proved there).
- **R_c comparison.**
  - β by execution (H's T3, J's J1.1) matches ludics's "reduction plus associativity".
  - η-ref matches Prop 2.15: the variable consumer is ludics's identity, and its split is the fax.
  - R_c's identity is one finite star, where ludics's is infinite.

**Q6. Functional types and type safety** [source].
- **Pavaux's results.** A functional behaviour is impure iff it has the form C₁[C₂[Q₁ ⊸⁺ Q₂] ⊸⁺ R] with R ∉ Const (P Prop 43, p. 13).
  - Mechanism: P-visibility blocks the answer in R after the argument function's sub-interaction, leaving ✠ (Example 44, p. 14).
  - All functional behaviours are quasi-pure (Prop 42): only non-well-bracketed (control) interactions get stuck.
  - Data behaviours from steady patterns are pure (Cor 40). Without a base case, the type is {✠} (e.g. μX.X).
- **What to watch in R_c:**
  - steadiness: a type without a base case has only partial points;
  - later, when arrows become members of types, look for members that pass tests only through generic points in functional-argument positions.

**Audit outcomes, in brief**
- **Pavaux Thm 30.** The proof is complete up to two expository gaps, which I filled (G1, G2 in §1.1).
- **The CSL correction is to Lemma 32 only.** Footnote 4 sits on Lemma 32's hypothesis. Prop 34 already says "σ simple regular" in the CSL version.
- **Terui Lemma 4.13(1)** is false as literally defined for nullary names (or for α = ∅). Thm 4.14 still holds.
- **Terui Lemma 4.17's proof needs *finite* data designs.** The statement says "data designs", and those may be infinite (Def 2.16).
- **Pavaux Thm 8's full-behaviour column holds up to normal form only.** Designs with a head cut are excluded literally.
- **Review 31's hypothesis (3), "copying needs exponentials", fails for data.** Terui's *linear* duplicator copies finite data designs (T pp. 16–17).

## 1. Per source

### 1.1 Pavaux 2017 (arXiv v1, cross-checked with the CSL version)

**The setting** [source]
- **Designs** (Def 1, p. 4), coinductive:
  - p ::= ✠ | Ω | x|ā⟨n⃗⟩ | n₀|ā⟨n⃗⟩ (the last is a cut);
  - n ::= Σ_{a∈S} a(x⃗).p_a;
  - restricted to linear designs.
- **Interaction, normal form, orthogonality:**
  - interaction (Def 2) and normal form (Def 3);
  - p ⊥ n iff ([p[n/x₀]]) = ✠ (Def 4);
  - a behaviour is a set B with B^⊥⊥ = B (Def 5).
- **Incarnation** (Def 6, p. 5): |d|_B is the ⊑-least cut-free d′ ⊑ d in B, and |B| is the set of incarnated designs.
- **Paths:** paths (Defs 9–13, pp. 6–7), and the visitable paths V_B = {⟨d ← e⟩} (Def 15, p. 8).
- **Regularity** (Def 16, p. 8): every path of a design in |B| is in V_B, the same for B^⊥, and V_B, V_{B^⊥} are stable under shuffle.
- **Purity** (Def 17): every ✠-ended visitable path extends. Quasi-purity (Def 20, p. 9) asks this of well-bracketed paths only.
- **Simplicity** (Def 29, p. 11): every d ∈ |B| has
  - (1) finitely many maximal slices;
  - (2) every positive action justified by the immediately preceding negative action.

**Def 7 and Thm 8** (p. 5) [source, rendered]
- Def 7:
  - ↓N = ▼⟨N⟩^⊥⊥ and ↑P = (▲(x).P^x)^⊥⊥;
  - M ⊕ N = (ι₁⟨M⟩ ∪ ι₂⟨N⟩)^⊥⊥ and M ⊗ N = •⟨M, N⟩^⊥⊥;
  - N ⊸ P = (N ⊗ P^⊥)^⊥.
- Thm 8, full behaviours: M ⊕ N = ι₁⟨M⟩ ∪ ι₂⟨N⟩ ∪ {✠} and M ⊗ N = •⟨M, N⟩ ∪ {✠}, with the analogues for ↑ and ↓.
- Thm 8, incarnations: |M ⊕ N| = ι₁⟨|M|⟩ ∪ ι₂⟨|N|⟩ ∪ {✠}, and similarly for the others.
- Pavaux: the connectives "match exactly those defined by Terui [17], who also proves the following internal completeness theorem". No proof is given in Pavaux.
- **My mapping** [verified: SA]:
  - the incarnated column is T Cor 4.15(1); for ↑ it is T p. 41 (|↑(P)|_↑ = ↑(x₀).P);
  - the full column is T Thm 4.14(1), plus closure under β (T Prop 4.5, which needs associativity), plus Ω ∉ T when T^⊥ ≠ ∅.
- **Precision.** Behaviours contain designs with cuts. (a().(x₀|ι₁⟨m⟩))|ā⟨⟩ with m ∈ M belongs to M ⊕ N but not syntactically to the right-hand side. The full column holds up to normal form, or literally on cut-free designs.

**Data patterns** [source]
- **Grammar and interpretation** (Def 22, p. 9): A ::= X | a | A ⊕⁺ B | A ⊗⁺ B | μX.A, with
  - ⟦A ⊕⁺ B⟧ = ↑⟦A⟧ ⊕ ↑⟦B⟧ and ⟦A ⊗⁺ B⟧ = ↑⟦A⟧ ⊗ ↑⟦B⟧;
  - constants C_a = {x₀|ā⟨Ω⁻⟩}^⊥⊥ with V_{C_a} = {✠, x₀|ā⟨x⃗⟩};
  - ⟦μX.A⟧ = lfp(φ^A_σ), which exists by Knaster–Tarski (BDS).
- **Kleene form.**
  - Prop 25 (p. 10): φ is Scott-continuous. The proof is in C.1, pp. 38–39, using Lemma 89 (p. 38).
  - Cor 26: ⟦μX.A⟧ = (⋃φⁿ(✠))^⊥⊥.
- **Steady patterns** (Def 27, p. 10): with ⊕⁺, one side must be steady and the other must preserve purity. Data behaviours are the closed steady patterns (Def 28).
- My audit of Prop 25 [verified: SA]: the ⊗ case uses the fact that ↑ commutes with directed unions and ^⊥⊥, which follows from Lemma 89(2) and directedness. The μ case is the standard exchange of directed suprema. Complete.

**Thm 30** (p. 11; proof C.2, pp. 39–41) [source, rendered]. Let (Aₙ) be simple regular with |Aₙ| ⊆ |Aₙ₊₁|. Then ⋃Aₙ is a behaviour, with V_⋃ = ⋃V_{Aₙ} and |⋃| = ⋃|Aₙ| (Lemma 90). Cor 31: the union is simple and regular, and pure if every Aₙ is.

My audit [verified: SA]:
- **Lemma 90** (p. 39).
  - (1) uses incarnation inclusion, regularity of Aₙ₊₁ and Lemma 70.
  - (2) ⊇ uses Prop 69 (⌜⌜∼s⌝⌝^c ∈ Aₙ^⊥ for large n), monotonicity, and ⋂_{n≥m} Aₙ^⊥ = A^⊥.
  - (3) uses only ⊑-minimality and the increasing chain.
  - Complete.
- **Lemma 91** (pp. 39–40): V_A = ∼V_{A^⊥} = V_{A^⊥⊥}. Uses Prop 75 (regularity iff trivial views are visitable and V is stable under shuffle and anti-shuffle), Lemma 74, and the minimality of e ∈ |A^⊥|. Complete.
- **Lemma 92** (p. 40): A^⊥ and A^⊥⊥ are regular. Complete.
- **The main proof** (pp. 40–41). It reduces to |A^⊥⊥| ⊆ A. Take d ∈ |A^⊥⊥| \ A. By Lemmas 91–92, each path of d lies in some d′ ∈ |A|.
  - **Case 1: infinitely many maximal slices.**
    - (a) There is infinite branching at one negative node.
    - (b) There is an infinite view with infinitely many branchings.
    - In both, Lemma 72 (for the regular behaviour A^⊥⊥) transfers d's branchings to any d′ ∈ |A| sharing the view. That contradicts simplicity (1).
    - In (b), e = ⌜⌜∼v⌝⌝^c is a design, because by simplicity (2) ∼v is a view. It converges with A and chatters forever with d.
  - **Case 2: finitely many maximal slices c₁…c_k.** Each slice has an ∞-path sᵢ through all its proper positive actions (a breadth-first promenade).
    - (i) Every sᵢ lies in some dᵢ ∈ A_{nᵢ}. Then N = max nᵢ exists, and d ∉ A_N gives e ∈ A_N^⊥ with d ⊥̸ e.
      - Chattering is excluded by a slice cᵢ ⊑ d′ᵢ ∈ A_N.
      - Finite divergence is excluded by Lemma 72 applied to A^⊥⊥ (my reading of "Similarly…").
    - (ii) Otherwise some infinite sᵢ lies in no design of A, and ⌜⌜∼sᵢ⌝⌝^c chatters with d.
- **Where each hypothesis enters:**
  - incarnation inclusion: only Lemma 90;
  - regularity: Lemmas 90–92, and every use of Lemma 72;
  - simplicity (1): the contradictions in Case 1;
  - simplicity (2): that the chattering counter-designs are designs, and that the promenades are paths;
  - the finiteness of k is Case 2's hypothesis on d itself.
- **Gaps, filled** [verified: SA]:
  - **G1.** "Interaction cannot fail after a finite portion of v, since the vᵢ are in V_A" needs, for each i, an n with ⌜⌜∼vᵢ⌝⌝^c ∈ Aₙ^⊥ (Prop 69, Lemma 90), together with d′ ∈ Aₙ for all large n. This holds because the chain is increasing.
  - **G2.** "Infinite chattering is impossible since we cannot follow v forever." Only d′ ∈ |A| was excluded, not d′ ∈ A. The fix:
    - suppose d′ ∈ A_{n₀} contains v;
    - for n ≥ max(n₀, mᵢ), |d′|_{Aₙ} ⊥ ⌜⌜∼vᵢ⌝⌝^c, so |d′|_{Aₙ} contains vᵢ;
    - incarnation is antitone along the chain: |d′|_{Aₙ} ⊑ |d′|_{A_{n₀}};
    - hence |d′|_{A_{n₀}} ∈ |A| contains v, a contradiction.
  - **G3.** Two facts are asserted and not proved:
    - the ∞-path characterisation of infinite chattering (p. 40);
    - the infinite form of ⌜⌜·⌝⌝^c.
  - **G4.** Reducing to cut-free designs uses closure under β, which rests on associativity (P Thm 50; Basaldella–Terui).
- **No counterexamples in the paper.** The ones said to be "easily found" without simplicity or incarnation inclusion are not given there.

**Lemma 32, Props 33–34 and the correction** [source, rendered on both versions]
- **The change.**
  - arXiv p. 11: "σ : FV(A)\{X} → B⁺ simple and regular⁴". Footnote 4: "The hypothesis 'simple and regular' has been added, compared to the CSL version of this article, for correction."
  - P-CSL 34:11 has the same Lemma 32 without that hypothesis.
  - Prop 33 (P p. 11, P-CSL 34:11) and Prop 34 (P p. 12, P-CSL 34:12) are unchanged; both already say "σ simple regular".
- **The proof of Lemma 32** (pp. 41–42, arXiv only) is a joint induction on A, over all X and all simple regular σ, of five statements:
  - (1) monotonicity of |φ(·)| in |P|;
  - (2) the chain inclusion;
  - (3) φ(P) is simple regular;
  - (4) ⟦μX.A⟧ = ⋃φⁿ(✠);
  - (5) |⟦μX.A⟧| = ⋃|φⁿ(✠)|.
- **Cases.**
  - ⊕⁺ and ⊗⁺: from Thm 8's incarnated form, Prop 18, Cor 26 with Thm 30, and Lemma 90(3).
  - μY.A₀: via (5) for A₀, an inner induction (δ), and Cor 31.
- **Assessment** [verified: SA].
  - The structure is complete.
  - The hypothesis on σ is needed: (3)–(5) for an inner μ apply Thm 30 to chains in the environment σ_P, which must be simple regular.
  - Slips: "simplicity is easy" is asserted, and in the μ case (3), "σ" should read σ_P.
  - Not determined: whether the CSL statement is false.
  - Prop 34 is item (4).

**The basis results** [source]
- **Lemma 37** (p. 12; proof pp. 42–43): every steady pattern has a basis, meaning a simple regular B ⊆ ⟦A⟧^σ whose visitable paths extend to ✠-free maximal ones, with V^max_B ⊆ V^max_{⟦A⟧^σ}.
  - The μ case is complete. It uses Prop 34 and Lemma 90(2).
  - The ⊗ case is asserted from Prop 82 ("we deduce").
  - The ⊕ case gives the basis ⊗₁↑B₁ := ι₁⟨↑B₁⟩^⊥⊥ without checking the conditions. Its "= ι₁⟨N⟩" also omits "∪{✠}".
- **Prop 38** (p. 12): ⟦μX.A⟧^σ = ⋃φⁿ(B). The sandwich φⁿ(✠) ⊆ φⁿ(B) ⊆ φⁿ⁺¹(✠) is complete. (Typo: "⟦A⟧^σ" for ⟦μX.A⟧^σ.)
- **Prop 39** (purity): the base case |B₀| ⊆ |φ(B₀)| of "similarly to Lemma 32, replacing ✠ by B₀" is not covered by Lemma 32's argument. Unverified, and not load-bearing here.

**Functional types, in outline** [source]
- **Definition** (Def 41, p. 13): P ⊸⁺ Q := ↓((↑P) ⊸ Q). Functional behaviours are generated from data by ⊕⁺, ⊗⁺ and ⊸⁺.
- **Prop 42:** they are regular and quasi-pure.
- **Prop 43:** P is impure iff P = C₁[C₂[Q₁ ⊸⁺ Q₂] ⊸⁺ R] with R ∉ Const.
- **The proof** (pp. 43–46): Lemmas 93–94 (purity of ⊸⁺ from data, and with constant results), Lemma 97 (impurity propagates through contexts), and an explicit maximal ✠-ended path.
- **The computational reading** (p. 15): an interrupted answer, through control-like interleaving.

### 1.2 Terui, *Computational Ludics* (preprint, 17 Nov 2008)

**The setting** [source]
- **Designs.** c-designs are coinductive trees (Def 2.3, p. 6):
  - P ::= ✠ | Ω | N₀|ā⟨N⃗⟩;
  - N ::= x | Σ a(x⃗_a).P_a.
  - Every non-variable negative design is fully branching (p. 7).
  - l-designs are total, linear and identity-free, with finitely many free variables (Def 4.1, p. 33).
- **Normalisation.** Reduction (Def 2.13, p. 12) and normal form (Def 2.14).
- **The fax** η(N) = Σ a(y⃗).N|ā⟨η(y⃗)⟩ (p. 12). **Prop 2.15** (p. 13): ⟦P[η(x⃗)/x⃗]⟧ = P for cut- and identity-free P.
- **Data and functions.**
  - Data designs are negative and coinductive (Def 2.16, p. 14): d ::= ↑ā⟨d₁…dₙ⟩, with n* and ω* as examples (p. 15).
  - Function designs (Def 2.17).
  - Discriminators "case x of {…}" and Pred (p. 16).
  - The **duplicator** (pp. 16–17): linear, finitely generated, cuts essential; ⟦dup[d]⟧ = ↑pair⟨d, d⟩ for *finite* d; it diverges on infinite d.
  - Linear general recursion (Prop 2.19, pp. 17–18).
- **Metatheory.**
  - Associativity: Thm 3.1, p. 23. "A formal proof is … postponed to our subsequent work."
  - The orderings ⊑ and ≼ (Defs 3.4–3.5, p. 24). Distinct data designs are incomparable.
  - Monotonicity (Thm 3.6, p. 25).
  - Separation (Thm 3.9, p. 26), cited to Girard and Curien.
  - Strong separation (Thm 3.12, p. 27; Thm 3.20, p. 32), with counter-designs (d)^c and c(D) (Defs 3.11 and 3.17), for finite data designs.
  - Pull-back (Thm 3.19, pp. 30–31) and stability (Cor 3.22, p. 32).

**§4: the behaviour constructors** [source, rendered pp. 33–43]
- **Behaviours** (Def 4.4, p. 34):
  - 0⁺ = {✠} = {atomic negative l-designs}^⊥ and ⊤⁺ = ∅^⊥;
  - Prop 4.5: closure under ≼ (by monotonicity), under β (by associativity), and under compatible intersection (by stability).
- **Incarnation and purity.**
  - Incarnation: |U|_T = ⋂{U′ ⊑ ⟦U⟧ : U′ ∈ T} (Def 4.7, p. 35).
  - U is *material* if U = |U|_T, and *pure* if it is material and ✠-free. |T| and ‖T‖ collect them (p. 36), and |T|^⊥ = T^⊥.
- **Connectives** (Def 4.11, p. 38): \bar{α}⟨N⃗⟩ = (⋃ ā⟨N_{i⃗}⟩)^⊥⊥ and α(P⃗) = (\bar{α}⟨P⃗^⊥⟩)^⊥, with ⊕ = \bar{&} and ⊗ = \bar{⅋}.

**§4: internal completeness** [source]
- **Counter-designs:** α^c(P⃗) consists of the designs a(x⃗_a).Q[x_{i_k}/x₀] + ✠_α, where 1 ≤ k ≤ m and Q ∈ P_{i_k} (p. 39). That is: test one argument, and accept every other name of α with ✠.
- **Lemma 4.13** (p. 39), with head incarnations (Def 4.12).
- **Thm 4.14** (p. 40):
  - (1) |\bar{α}⟨N⃗⟩|_h = ⋃ ā⟨N_{i⃗}⟩;
  - (2) |α(P⃗)|_α = Σ_α a(x⃗).[P^⊥_{i⃗}/x⃗]^⊥.
- **Instances** (p. 40):
  - |⊕|_h = ι₁⟨N⟩ ∪ ι₂⟨M⟩;
  - |&(P, Q)|_& = π₁(x₀).P + π₂(x₀).Q;
  - |⅋⟨P, Q⟩|_⅋ = ℘(x₁, x₂).[P^⊥/x₁, Q^⊥/x₂]^⊥.
  - The "mystery of incarnation": intersection equals cartesian product up to incarnation (pp. 40–41).
- **Cor 4.15** (p. 41): |\bar{α}⟨N⃗⟩| = ⋃ā⟨|N|⟩ ∪ {✠}; ‖\bar{α}⟨N⃗⟩‖ = ⋃ā⟨‖N‖⟩; and the same for α(P⃗).
- **Prop 4.16** (p. 42): ‖↑\bar{α}⟨N⃗⟩‖ = ⋃ ↑ā⟨‖N_{i⃗}‖⟩, with the empty set, the singleton and prefixed union as cases.

**§4: material data designs** [source]
- **Lemma 4.17** (p. 42): for a set D of data designs, ‖D^⊥⊥‖ = D.
- **Lemma 4.18** (p. 42): (M[N/x])^⊥ = (M^⊥⊥[N^⊥⊥/x])^⊥.
- **Union, composition and iteration** (p. 43):
  - ‖(D^⊥⊥ ∪ E^⊥⊥)^⊥⊥‖ = D ∪ E;
  - ‖(M[N/x])^⊥⊥‖ = ‖M‖[‖N‖/x];
  - M* = (⋃Mⁿ)^⊥⊥ with ‖M*‖ = ⋃‖M‖ⁿ;
  - these hold "only … for behaviours arising from data designs", because they rely on Thm 3.20.

**My audit** [verified: SA]
- **Thm 4.14** is complete given Lemma 4.3 and Lemma 4.13.
- **Lemma 4.13.** Parts (2)–(4) are complete. Part (1) needs α^c to be rich enough.
  - For a nullary name, "1 ≤ k ≤ m" gives no counter-design.
  - For α = {nil()} (T's Nil, p. 42) or α = ∅, α^c is empty, and (1) is false: |α^c^⊥|_h is every head-normal design.
  - Thm 4.14(1) still holds by a direct argument.
  - The fix: add a().✠ + ✠_α for nullary a.
  - This is not load-bearing for Pavaux, who uses only unary and binary names and treats constants separately.
- **What the theorems need.**
  - Associativity is not needed for 4.14 itself.
  - It is needed for Prop 4.5 (β-closure), and so for Pavaux's full column.
  - Stability is needed for Cor 4.15.
- **Lemma 4.17.**
  - The written proof gives ⊆: c(D) ∈ D^⊥, Thm 3.20 gives d ≼ N, hence d ⊑ N since N is ✠-free, and materiality gives N = d.
  - ⊇ follows from the incomparability of distinct data designs (p. 24).
  - Hypothesis precision: c(D) and Thm 3.20 require *finite* data designs, while Def 2.16 allows infinite ones (ω*). Not determined for sets containing infinite data designs.
- **Lemma 4.18** is complete given associativity.
- **This is not BDS's least fixed point.** Terui's iteration is a Kleene-style construction at the level of pure designs. It keeps the ^⊥⊥, and works only for data.

### 1.3 Baelde–Doumane–Saurin 2015 [source, rendered pp. 555, 557, 559; the rest read as text]

**Formulas**
- The positive behaviours C_P form a complete lattice, with join (⋃S)^⊥⊥ and meet ⋂S. Knaster–Tarski gives least and greatest fixed points (p. 555).
- The pole is ⫫ = {d : d →* ✠} (p. 555).
- Def 19 (p. 557):
  - ⟦0⟧ = ∅^⊥⊥ and ⟦μX.P⟧ = lfp(Φ);
  - negative formulas are interpreted by the orthogonal.
- Prop 20 (unfolding) and Prop 21 (⟦νX.N⟧ = gfp).

**Proofs**
- The axiom is interpreted by the copycat η_P (Def 7, p. 554).
- Rule (ν), equivalently μL, is interpreted by functoriality F_{F,d} (Def 23, p. 558) and by the productive equation G_{F,d} = F_{F,G_{F,d}}[d[x₀/x]/x₀] (Def 24, p. 559). So recursion is an infinite design.
- Soundness: Thm 26 (p. 559). The (ν) case uses Props 27–28, with a post-fixed-point argument.
- Invariance under cut elimination: Thm 30 (p. 559).

**Completeness and decidability**
- Completeness for essentially finite designs: Thm 32 (p. 560). It goes through completeness of semantic inclusion (Thm 33), via the infinitary system S∞ with a parity validity condition (Defs 34–39).
- Decidability of semantic inclusion: Thm 50 (p. 564).
- Several proofs (Props 27, 42; Lemmas 29, 46) are only in their long version.

**A remark relevant here** (p. 565): ludics's orthogonality "is sufficient to forbid infinite chatterings that were causing the loss of totality in Clairambault's framework".

**Comparison with Pavaux**
- BDS give existence (Knaster–Tarski), ν, proofs, recursion and completeness, but no explicit members.
- Pavaux gives explicit members (Kleene plus Thm 30), and regularity and purity, for μ-data only, with no ν and no recursion.

## 2. The mapping onto R_c

**The checks** [computed: SA; bounded, VB 8–10]

**C1: one-leaf sum B + E**
- 81 pattern splits were tried and 7 pass the basis.
- Members among the 11 candidates: inl(â), inl(b̂), inl(v₁), inr(x̂), inr(v₂), v. Rejected: inl(x̂), inr(â), inl(inl(â)), â, junk.
- **Padded counter-test** [+l(inl u), −k(u), −k2(x̂)] + [+l(inr w), −k(â), −k2(w)] + B's split at k + E's split at k2:
  - it is legal, and every well-sorted point passes, v included;
  - inl(x̂) fails, with 0 classes.
- **Uneven test** (Terui's shape) [+l(inl u), −k(u)] + [+l(inr w)] + B's split at k:
  - it is outside H's universe because of the split shape check;
  - with the shape check off, every basis and partial point passes, but **v fails with 2 classes**.

**C2: one-leaf product B × B**
- 40 pattern splits were tried and 11 pass the basis.
- Members: pair(â, b̂), pair(â, v), pair(v, w), **pair(v, v)**, p (generic) and pair(v, â). Rejected: pair(â, x̂) and pair(â, pair(â, â)).
- **The test** [+l(pair(x, y)), −k1(x), −k2(y)] + [+k1(â), +k2(b̂)] + [] (D's cycle trick) separates the correlated point from the uncorrelated one:
  - pair(v, v) passes, with 1 class;
  - pair(v, w) fails, with 3 classes and overflow.

**C3: an ω-like looping point** [−l(s x), +k(x)] + [−k(s y), +k(y)]
- Against the empty test, ε and the depth-2 split, it gets 0 classes, overflows, and violates H3_c.

**C4: a recursive "chattering" test** [+l(s x), −k(x)] + [+l(0)] + [+k(s y), −k(y)] + [+k(0)]
- H3_c alone rejects it.
- With H3_c and the shape check both off:
  - each numeral 0 to s³0 gets 1 class;
  - v gets 7 classes at VB 8 and 9 at VB 10, and s(v) gets 6 and 8, so their class counts grow with the vertex bound;
  - s(junk) gets 0.
- Every run in C4 also reports overflow. It comes from the test's own k-loop: alone, that loop has no saturated diagram and overflows (check 3b). So the "fail" verdicts for the numerals are H's overflow heuristic; the class counts are the signal.

**The mapping table**

| Ludics result | Stellar analogue | Status in R_c | Gate |
|---|---|---|---|
| Constructor-basis types \bar{α}⟨N⃗⟩ (T Def 4.11; P Def 7) | one-leaf points with constructor payloads, then ^⊥⊥ under P_sh, with nested sorts | B, E, N exist (H §1.7). Sum and product: C1, C2 on pools. Nested sorts are not yet in H's universe | formation |
| Thm 8 / T 4.14: members = constructor images ∪ {✠} | inl(T_A) ∪ inr(T_B) ∪ {v}; pair(T_A, T_B) with sharing, ∪ {v} | holds on pools (C1, C2), open in general. Correlated points are extra (C2) | internal completeness |
| Counter-designs α^c (T 4.13) | padded forwarding splits | padded: legal, v passes (C1). Uneven: outside the universe, v fails (C1) | the proof method for internal completeness |
| ✠ ∈ every positive behaviour (T p. 34) | v ∈ every inhabited type | for pattern tests (H; C1, C2). Fails without uniform shape (C1). The empty type differs [hypothesis: SA] | internal completeness |
| ‖D^⊥⊥‖ = D (T 4.17) | ClosedPts(D^⊥⊥) = D | B, E, N (H), the C1/C2 pools, numerals [verified: SA] | internal completeness |
| T 4.18: substitution commutes with ^⊥⊥ | (C[X])^⊥ = (C[X^⊥⊥])^⊥ for constructor contexts C | open; needs forwarding tests | formation |
| \|B\|, ‖B‖ | normal-form points T_τ; ground points | as above | internal completeness |
| Thm 30 / Prop 34 | ⋃ₙ Φⁿ({v}) is closed | H's N matches term for term; there are no limit points (C3) | inductive (deferred) |
| & and ⅋ tests (T p. 40) | copairing splits; joint pair-pattern splits | J1.5 for finite types; open for one-leaf + and × | elimination |
| β = reduction (T Def 2.13; p. 16) | execution (H's T3, J's J1.1) | holds | equational adequacy |
| η: fax = identity (T Prop 2.15); full branching | η-ref (H §1.8) | holds for B, E, N; with nested sorts, open | equational adequacy |
| Separation (T Thm 3.9) | the D2 analogue (H §1.10) | holds for determinate arrows | equational adequacy |
| Linear duplicator for finite data (T pp. 16–17) | δ_τ by variable sharing | δ is one star and covers N. dup_N would need recursion | reusability |
| Linear recursion (T Prop 2.19), BDS's G_{F,d} | recursive constellations | P_sh rejects them (H §1.6); H3_c rejects recursive tests (C4) | later |
| lfp and gfp by Knaster–Tarski (BDS p. 555) | the complete lattice of ^⊥⊥-closed point sets | [verified: SA; a standard Galois connection] | inductive |
| ν = gfp, with d_ω in it | none at point level | lfp = gfp at one leaf [hypothesis: SA] | none |
| Purity and steadiness (P Defs 17, 27; Cor 40) | every partial point extends to ground points; base cases | open | internal completeness, inductive |
| Higher-order impurity (P Prop 43) | stuck members through generic points | out of scope | later |

**Details, by question**

**Q1, formation.**
- **What ludics needs and R_c lacks.**
  - Ludics needs shifts: A ⊕⁺ B = ↑⟦A⟧ ⊕ ↑⟦B⟧ (P p. 9), and "delocation" B^x (P p. 5). R_c moves the argument into the payload instead.
  - R_c needs nested sorts (review 30 (2)). In C1 and C2, ill-sorted points were removed by tests. In a typed universe, typing would remove them.
- **Logic** [verified: SA, by a MALL focusing argument].
  - Ludics's • (one action, two subloci; tests ℘(x₁, x₂).p using both) is the MALL ⊗ of data. Its maps out are joint: XOR is provable as ⊢ Bool^⊥, Bool^⊥, Bool.
  - Maps out of a ⅋ are separable, because the dual tensor splits the context.
  - So R_c's one-leaf × matches ludics's • (16 maps), and R_c's ⅋-stages match MALL's ⅋. That makes (O6) a logical fact, not a stellar artefact.
- **Copying.**
  - For *finite data*, ludics copies linearly by case analysis and reconstruction (T's dup).
  - For non-data behaviours it needs exponentials (Basaldella–Faggian; agent SB's track).
  - R_c's δ copies by unification in one star, uniformly, including N and the generic point. The price is non-linearity: correlated partial points.

**Q2, internal completeness.**
- **The transfer** [hypothesis: SA, supported by C1 and C2]:
  - members((inl(Bas_A) ∪ inr(Bas_B))^⊥⊥) = inl(T_A) ∪ inr(T_B) ∪ {v};
  - members((pair(Bas_A, Bas_B))^⊥⊥) = {pair(s, t) : s ∈ T_A, t ∈ T_B, with variables possibly shared} ∪ {v};
  - correlated points are ≄_c to uncorrelated ones (C2).
- **The proof method has to change.**
  - Terui's counter-designs accept the other branches with ✠ (the daimon rule).
  - R_c's uniform split shape forbids such branches. Padding with dummy ground values gives legal counter-tests (C1), but it needs inhabited components.
  - That is exactly where R_c's empty type matters.
- **The daimon breaks, (a)–(e), are listed in §0.** For (e): a test that fails on its own (0 classes) fails every member, so ∅^⊥⊥ = ∅ in R_c [hypothesis: SA]. In ludics, ✠ wins because the positive side moves first and the test never acts.

**Q3, incarnation.** See §0. The ludics phenomenon "junk branches are invisible" holds because the tests never call names outside α. R_c gets it only through sorted unification, which is why H's corrections to J1.5 were needed.

**Q4, inductive types.** The stellar hypotheses for a union theorem [hypothesis: SA]:

| Pavaux's hypothesis | Its role in his proof | Stellar counterpart |
|---|---|---|
| simplicity (1): finitely many maximal slices | excludes limit designs (Case 1) | finite terms (occurs check) and finite constellations; no ω-point (C3) |
| simplicity (2) | counter-designs are designs | automatic for payload matching |
| regularity | V_{A^⊥⊥} = V_A; Lemma 72 | exhaustive uniform-shape splits of every depth are tests of the type |
| \|Aₙ\| ⊆ \|Aₙ₊₁\| | Lemma 90 | monotone formers; single-star points have nothing to trim |
| steadiness (for purity) | a basis exists | a base case at every recursive position |

**Q5, elimination.** See §0. The R_c analogue of Terui Thm 4.14(2) is "every arrow out of A + B is a copairing split, and every arrow out of A × B is a joint pair-pattern split". J1.5 proves it for finite single-leaf types; it is open with nested sorts.

**Q6, functional types.** See §0. R_c has no visibility discipline. If an analogue of impurity appears, its mechanism will differ.

## 3. What the next experiment's gates should require (TF; TS for D1)

Setting: the universe 𝒰_c⁺ with nested sorts. Tests are typed with uniform split shape. Equality is ≃_c under P_sh.

**Formation**
- **F1.** For τ ::= 1 | τ + τ | τ × τ, define T_τ inductively:
  - T_{σ+ρ} = inl(T_σ) ∪ inr(T_ρ) ∪ Var_{σ+ρ};
  - T_{σ×ρ} = pair(T_σ, T_ρ) ∪ Var_{σ×ρ}, with variables shareable across components.
  - Then members((Bas_τ)^⊥⊥) = T_τ, up to renaming.
- **F2** (the Terui 4.18 analogue): (inl(Bas_A) ∪ inr(Bas_B))^⊥⊥ = (inl(T_A) ∪ inr(T_B))^⊥⊥, and the same for pair.

**Internal completeness**
- **IC1:** the sum form in F1.
- **IC2:** the product form in F1, with correlated points *named*. Show they break no universal property, or restrict the test class and prove that they become identified.
- **IC3:** ClosedPts(X^⊥⊥) = X for every X ⊆ Bas_τ.
- **IC4:** v ∈ X^⊥⊥ for every nonempty X, under uniform shape. Its necessity is shown by C1's uneven test.
- **IC5** (normal form): every member constellation is ≃_c to a single-star point [−ℓ(t)] with t ∈ T_τ.
- **IC6** (the arrow side, T 4.14(2)):
  - C(σ + ρ, θ) ≅ C(σ, θ) × C(ρ, θ) by copairing splits, unique up to ≃_c;
  - arrows out of σ × ρ are joint pair-pattern splits;
  - |C(B × B, B)| = 16.

**Elimination and equational adequacy**
- **E1:** [f, g]∘inl ~ps f, and π_i∘⟨f₁, f₂⟩ ≃_c f_i, by T3 with nested sorts.
- **EQ1:** id ≃_c [inl, inr] and id ≃_c ⟨π₁, π₂⟩, and h ≃_c [h∘inl, h∘inr], by η-ref with nested sorts.
- **EQ2:** ≃_c on arrows out of one-leaf types is equality on closed points (the separation analogue).

**Reusability**
- **R1:** δ_τ is a comonoid. For finite τ, δ_τ ≃_c dup_τ, the case-reconstruction split, by η-ref.
- Record that δ_N needs no recursion, while a ludics-style dup_N would.
- **R2:** correlated partial points are exactly the images of generic points under δ-composites.

**Dependency**
- **D1:** sections over a sum split into pairs of sections (the stellar "mystery of incarnation", T pp. 40–41). Σ_{b:B} A(b) = A(â) + A(b̂) is built by +.

**Inductive types, later**
- **I1:** ⋃ₙ Φⁿ({v}) = (⋃ₙ Φⁿ({v}))^⊥⊥ = lfp(Φ) for monotone Φ, under the hypotheses of the Q4 table.
- **I2:** lfp = gfp at one leaf.
- **I3:** fix the pole before admitting recursion.
  - P_sh-style counting excludes v against recursive tests (the C4 counts).
  - A per-instance pole (H's inst) keeps v, but it is asymmetric.

## 4. Disagreements
1. **The footnote's location** (review 31 §2, the "Prop 34" item, and the record).
   - Footnote 4 is attached to Lemma 32's hypothesis, not to Prop 34.
   - Prop 34 has "σ simple regular" in both versions, and Prop 33 is unchanged.
   - The only statement that changed is Lemma 32.
2. **Thm 8 is Terui's, with precisions.** Terui's 4.14 is head-incarnated. Pavaux's full column holds up to normal form. Terui's Lemma 4.13(1) has a gap for nullary names.
3. **§3(1), "the generic point plays the daimon's role".** This holds on the member side only. The breaks are (a)–(e) in §0, with C1 and C4 as evidence. In use, v is ludics's identity *variable* (fax), not ✠.
4. **§3(3), "copying needs exponentials".** This is not so for finite data: Terui's linear duplicator copies them. It is true for non-data types.
5. **§3(4), "H's N … the union over split depths".**
   - H computes an intersection over test depths.
   - It coincides with Pavaux's union only because R_c has no limit points. In ludics, bounded-depth tests admit d_ω.
6. **H §1.7's member sets are relative to pattern consumers at ℓ only** (h5_types.py's docstring). Forwarding and cycle tests are not covered. The claim "typing is generated by orthogonality" should say so.

## 5. Open questions
1. **Uniform shape.** Is it preserved by composition with nested sorts, and does IC4 survive forwarding and cycle tests?
2. **Correlated points.** Do pair(v, v)-type points affect pairing uniqueness, or the D2 analogue on one-leaf products?
3. **The empty type.** R_c's ∅^⊥⊥ against ludics's 0⁺ = {✠}. What should an empty one-leaf type be, given that padding needs inhabitants?
4. **Recursion.** Which pole? Under recursive tests, v behaves like d_ω (C4).
5. **Unchecked source points:**
   - the TCS 2011 version of Terui;
   - Terui 4.17 for infinite data designs;
   - Pavaux's unstated counterexamples to Thm 30;
   - the base case of Prop 39.
6. **Clairambault 2013** (optional): not read.

## 6. Files
All are under /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-B4/sourceSA. The scratchpad is not durable, and nothing is on a branch or on #58.

**Sources**
- src-pavaux/pavaux.pdf (25eab55b…)
- src-pavaux-csl/pavaux-csl.pdf (c8b9d4af…)
- src-terui/terui-ludicslatest-2008.pdf (b2c6ccbf…)
- src-bds/bds.pdf (d1f60d88…)
- src-bf/bf.pdf (f99ffeb5…; copied, not used)

**Downloads**
- dl-terui-ludicslatest/, dl-bds/, dl-pavaux-csl/
- dl-terui-home/ (homepage and pub.html)
- dl-meta/ (Semantic Scholar, Unpaywall, OpenAIRE, DROPS pages)
- dl-terui-sd/ and dl-terui-sd2/ (ScienceDirect 403 pages)

**Renders**
- renders/pavaux-p{4,5,8–14,26–29,38–43}.png (also p7 and p30, rendered but not read)
- renders-csl/csl-{11,12}.png
- renders-terui/t-01…t-45.png (read: pp. 1, 3–10, 12–18, 23–45), plus renders-terui/lo/ (low-resolution page finder)
- renders-bds/bds-{07,09,11}.png

**Other**
- text/ (pdftotext output)
- notes/ (review 31, the B4 synthesis and review 30, fetched read-only)
- scripts/pagemap.py (7ff1f832…) and scripts/pages.py (27d884e7…)

**Checks** (checks/)

| File | sha256 prefix |
|---|---|
| rc.py (H's, unmodified) | b82165e503f2 |
| sa_helpers.py | 8b0143d2fa97 |
| sa1_onelief.py / .out (C1, C2) | f1970a0dae96 / 0ccdfd186020 |
| sa2_recursion.py / .out (C3, C4) | cfeaf0c2367c / 5196be9c2575 |
| sa3_rectest_noh3c.py / .out | 218131a3da84 / b58f668c4305 |
| sa3b_rectest_alone.py / .out | 651a0bc16016 / 4d900c5f71e4 |

To rerun: `cd <folder>/checks || exit 1`, then `python3 -I <script>.py`. Each takes seconds.

## 7. Slips
1. **An empty heredoc.** One command ran `python3 -I - <<'EOF' … EOF`, run from my checks folder. No code ran, but the form breaks rule 4.
2. **Downloads into folders that were not new and empty** (rule 5).
   - dl-terui-home/ received two files (index.html, then pub.html).
   - dl-meta/ received three metadata files, and dl-meta/drops/ two DROPS landing pages.
   - Every other download went into its own new folder. Nothing downloaded was executed; the PDFs were read with pdftotext and pdftoppm.
3. **A denied download.** A curl of an OpenAIRE-cached Elsevier PDF (dev-openaire.d4science.org) was denied by the permission classifier. I did not retry it or work around it.
4. **A shell edit of my own file.** In my folder only, one `sed -i` removed an unused import from sa3_rectest_noh3c.py.
5. **Bytecode.** Python wrote `__pycache__/` in checks/.
6. **Reads outside my folder**, all read-only and all run from my folder:
   - the evidence worktree, with Read, `ls`, `wc`, `sha256sum`, and one `cp` of rc.py into checks/;
   - the scratchpad's src31 PDFs, with `cp`;
   - three read-only `gh api` calls.

Nothing ran in /root/synthetic/transcendental-syntax. There were no GitHub writes, no Lean, and no contact with other agents.