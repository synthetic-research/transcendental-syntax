# Agent SB: completeness and reuse in ludics (Locus Solum, Basaldella–Faggian 2011, Basaldella–Terui 2010), mapped onto R_c

**Labels**
- [source: …]: a published statement, with its page and version. I checked it on a rendered page unless the label says "text".
- [verified: me]: my own deduction, or my step-by-step check of a proof.
- [computed: me, SBn]: my scripts. They are evidence only. Each runs agent H's executor `rc.py`, copied unchanged.
- [hand: H] and [computed: H]: agent H's results.
- [secondhand: SA/VH]: results relayed by the coordinator.
- [hypothesis: me]: my conjecture.

**Versions** (in each, the printed page number equals the PDF page number)
- **BF:** LMCS 7(2:13) 2011, pp. 1–85, published 17 May 2011. This is the scratchpad copy of arXiv:1104.0504 (sha256 f99ffeb5…). arXiv lists v1 (4 Apr), v2 (5 Apr) and v3 (14 May 2011).
- **LS:** Girard's own preprint of *Locus Solum*, from girard.perso.math.cnrs.fr/0.pdf. It is headed "Under consideration for publication in Math. Struct. in Comp. Science", has 192 pp., a PDF dated 2003-10-09, and sha256 625db358….
  - The journal version (MSCS 11(3) 2001, 301–506) is paywalled, and I could not obtain it. Its theorem numbers may differ.
- **BT:** LMCS 6(4:11) 2010, pp. 1–35, published 22 Dec 2010, from lmcs.episciences.org/1066/pdf (sha256 017a7f57…). It matches arXiv:1011.1625 v2, of the same day.

## 0. Answers in brief

1. **Girard's ⊕ result and its conditions.** [source: LS Thm 11, p.40; Def 29 and Prop 8, p.38]
   - The statement: "If the index set is non-empty, then ⊕ₖ Gₖ = ∪ₖ Gₖ."
   - ⊕ is defined only on pairwise *disjoint* behaviours. These have the same polarity and disjoint directories, that is, no first-action ramification in common. The base is atomic (ch. 4, p.36).
   - For the total, delocated ⊕ (G ⊕ H := φ(G) ⊎ ψ(H)), the equation becomes G ⊕ H = φ(G) ∪ ψ(H), provided ∅ ∉ ¶G, ¶H (p.38, fn 33).
   - No "∪ {Dai}" is needed. Every behaviour contains the daimon (p.31), and G ∩ H = {Dai} (p.40).
   - BT restate the result for linear deterministic designs (Thm 2.19, p.19), and show that it fails for non-linear designs (Ex 2.20, p.20).
2. **The Dai of BF Prop 5.1** (p.25).
   - Dai = {†}, the positive strategy made only of the daimon action (Ex 4.7, p.15).
   - [[Dai, E₁…Eₙ]] = Dai for any counter-strategies (Ex 4.27, p.20). So Dai lies in every positive behaviour, but not in N₁•…•Nₙ, whose members all have the proper root (ξ, Iₙ)⁺.
   - It is the only extra member: the test x⁻.† forces the root of every other member to be x⁺.
   - Logically it is the daimon rule, which closes any sequent (p.13). It makes behaviours non-empty and gives enough tests. Proofs exclude it: they are daimon-free (Thm 5.5), or "stubborn" in LS (Def 57).
3. **BF §5 proofs** [verified: me].
   - Props 5.1 and 5.3 are complete. They rely on three things: the dynamics, the linearity of the root (Remark 5.2), and Nᵢ = Nᵢ⊥⊥.
   - Full completeness (Thm 5.5) follows by induction from Props 5.1, 5.3 and 4.39, together with the linear splitting of the context. Prop 4.39 is the closure principle, which follows from associativity. Separation is not used.
4. **Repetitions** (BF §§6–10).
   - Negative internal completeness (IC) is unchanged (Prop 10.8).
   - Positive IC holds literally only when the root occurs once (Prop 10.9).
   - In general it holds for σ(D), the design with one occurrence of the root renamed: σ(D) = D₁′•…•Dₙ′ with Dᵢ′ ∈ ⊢ N_σi, P_ξ (Cor 10.12). The type stays in the context, so this is contraction.
   - It needs non-uniform tests (τ-sums, Lemma 10.10) and the copy equation (Prop 8.15).
   - Separation is lost (Ex 6.5). Winning designs must be finite, deterministic, daimon-free and material (Def 11.11).
5. **BT.**
   - **Completeness for proofs** (Thm 3.8): D ⊢ Λ is derivable iff D ⊨ Λ. Every non-proof is defeated by an explicit countermodel, built from an open branch of the proof search with König's lemma.
   - **Contraction** is sound for every behaviour and complete for logical ones (Thm 2.15). The countermodel for a variable used several times is the conjunction of countermodels, which is universal nondeterminism.
   - **IC.** Positive IC fails without linearity (Ex 2.20), so BT use only negative IC (Thm 2.17).
6. **Reuse (Q1).** Ludics has two copying mechanisms.
   - **Data** are copied linearly, by case analysis and reconstruction. MALL proves A ⊢ A⊗A and A ⊢ 1 for every A built from 1, ⊕ and ⊗ [verified: me]. Terui's linear duplicator does the same in ludics [secondhand: SA].
   - **Arbitrary behaviours** are reused through repetitions (exponentials). That costs non-uniform tests and separation.
   - **R_c's variable sharing, finite case types.** It is an η-presentation of the first mechanism: δ_τ ≃_c the case-analysis copier, by H's η-ref [verified: me, conditional on η-ref]. It is not a hidden exponential.
   - **Its costs:**
     - it needs the typed universe;
     - it creates correlated generic points, pair(v, v), which are separated from pair(v, w) [secondhand: SA; computed: H];
     - for N it hides a structural recursion inside unification.
   - **What it cannot do:** reuse arrows.
   - **R00's atomic literals are different.** There, variable sharing is a contraction that MALL lacks, because ⊢ X, X⊥, X⊥ is unprovable [verified: me]. This is where (O2) applies.
7. **Stellar repetitions.**
   - BF's repetitions correspond to a leaf queried several times. These are ES2022's replicating constellations [secondhand: H §1.1].
   - BF's τ-sums correspond to tests whose copies may choose different alternatives.
   - H3_c excludes both. Without H3_c, H's copycat test separates id_B from η_B [computed: H].
8. **The daimon (Q2). The generic point v is not R_c's daimon.**
   - **v is not a member** of the biorthogonal of the basis in four cases:
     - in the untyped universe [VH; reproduced in SB4a];
     - for non-exhaustive bases: [+ℓ(â)] ⊎ [] rejects v from {b̂}⊥⊥ (SB4b);
     - at a location with one extra site, even for the full basis B (SB1, SB3a);
     - and no point passes every test: the blank star [] rejects all of them, so ∅⊥⊥ = ∅ (SB3c), whereas ludics has 0 = {Dai}.
   - **v is a member only** for full sorts, in 𝒰_c, at the type's own location (H; SB4c).
   - **The reason:** P_sh counts classes over the whole union. So S ⊎ [] passes exactly the points that S faces but does not match, and tests are anti-monotone. Ludics behaviours, by contrast, are upward-closed under "more defined", with the daimon at the top (LS Thm 2, Thm 7).
   - **Closer ludics counterparts:**
     - id_τ, the arrow behind v, is the fax (LS Ex 2, p.9), and η_τ is the pseudo-fax (Ex 3). Ludics identifies them by incarnation; R_c identifies them by η-ref.
     - The accept-all consumer ε plays the negative daimon Dai⁻ as a test. In R_c it is legitimate, as the counit.
9. **Conditions for IC (Q3).**
   - **What ludics needs:**
     - the root is linear (each locus is used once);
     - the components are closed under ⊥⊥;
     - a closure principle, from associativity;
     - for ⊕, disjoint directories and the superposition of tests;
     - with repetitions, non-uniform tests.
   - **Status in R_c:**
     - linearity is H3_c, which holds;
     - closure of the components is H §1.7, which depends on the location;
     - the closure principle would be an adjunction for P_sh, which is open (H's open problem 1), and fails for tests with internal sites (SB2);
     - for ⊕, distinct tags hold, but superposing tests needs H's even-split shape;
     - repetitions are excluded.
10. **Full completeness (Q4).** BF's route is a proof plan for J1.5 on generated types: IC for each constructor, then the closure principle, then induction on the type, with separation needed only for injectivity. BT's countermodel route is the fallback.
11. **Separation (Q5).**
    - LS Thm 2 is absolute: the observational order is T0 and equals "more defined". Its separating tests end with a daimon.
    - R00's D2 is its analogue.
    - R_c's ≃_c = ~Eη is a relative separation, like LS's equality of incarnations (Ex 5, p.32).
    - It is needed only for the injectivity halves of the results.
12. **Logical completeness (Q6).**
    - **R_c lacks:**
      - a test-synthesis theorem;
      - a notion of derivation that is independent of the imposed shape (C4);
      - monotone types.
    - **R_c does not need** BT's nondeterministic tests, because H3_c forbids re-query.

## 1. Per source

### 1.1 Basaldella–Faggian (LMCS 2011)

**The linear setting (§4)** [source; rendered pp.15, 20, 22–24]
- **Linearity** (Def 4.9, p.15): each name is used by one occurrence of an action. So strategies have a single root (p.16).
- **Ex 4.7** (p.15): Dai = {†}; Fid is the empty positive strategy; these are the only strategies on the empty interface. **Def 4.8:** a strategy is total when it is not Fid.
- **The daimon** (p.13): the daimon rule closes any open branch; "In the semantics, the daimon is a special action which acts as a termination signal."
- **Ex 4.27** (p.20): [[Dai, E₁…Eₙ]] = Dai and [[Fid, …]] = Fid.
- **Def 4.31** (pp.21–22): D ⊥ (E) iff [[D, (E)]] = Dai.
- **Ex 4.33** (p.22): 0 = (∅)⊥⊥ = {Dai}. **Remark 4.34:** in BF's strictly linear setting, negative behaviours can be empty.
- **Def 4.35** (p.23):
  - N₁⊗…⊗Nₙ := (N₁•…•Nₙ)⊥⊥, where • adds the root (ξ, Iₙ)⁺;
  - N₁⊥⅋…⅋Nₙ⊥ := (N₁•…•Nₙ)⊥.
- **Remark 4.36:** 1 = {(ξ,∅)⁺, Dai}. **Prop 4.37:** these behaviours are non-empty, and so are their members.
- **Prop 4.39** (p.24): D ∈ ⊢ Γ, A iff [[D, F]] ∈ ⊢ Γ for every F ∈ A⊥. The proof uses associativity (Thm 4.25, cited from [22, 9, 23]).

**§5: statements** [source; rendered pp.24–29]
- **Prop 5.1** (p.25): for non-empty negative behaviours N₁…Nₙ (n ≥ 0), N₁⊗…⊗Nₙ = N₁•…•Nₙ ∪ {Dai}.
- **Remark 5.2** (p.26): the proof uses only "the dynamics (normalization), and the fact that the root is the only action on the name ξ".
- **Prop 5.3** (p.26): x⁻.E ∈ N₁⊥⅋…⅋Nₙ⊥ ⇔ E ∈ ⊢ N₁⊥,…,Nₙ⊥.
- **Thm 5.5** (p.27): a daimon-free strategy in the interpretation of an MLLS sequent interprets a proof. BF: "While the proof in [22] relies on separation, we give a direct proof which uses only the properties of the dynamics" (p.26).

**Audit of §5** [verified: me]
- **Prop 5.1**, in four steps:
  - (0) x⁻.† ∈ (N₁•N₂)⊥, so a member's root is either †, and then the member is Dai, or x⁺.
  - (i) For E ∈ N₁⊥, [[x⁻.E, x⁺.{D₁,D₂}]] = [[E, D₁]] (⋆): once x has matched, E acts only on names extending ξ1, and these occur only in D₁.
  - (ii) By (⋆), x⁻.E ∈ (N₁•N₂)⊥.
  - (iii) So D₁ ∈ N₁⊥⊥ = N₁.
  - The proof is complete. It relies on the normal form (Defs 4.21–4.23; Thms 4.24–4.25, which BF cite and do not prove), on the linearity of the root, and on Nᵢ = Nᵢ⊥⊥.
  - The non-emptiness hypothesis is not used here. It serves Prop 4.37, and the shape x⁻.E in Prop 5.3.
- **Prop 5.3:** [[x⁻.E, x⁺.{D₁,D₂}]] = [[E, D₁, D₂]], then Def 4.38. The proof is complete for members of the form x⁻.E. That every member has this form needs linearity (a single root) and N₁•…•Nₙ ≠ ∅.
- **Thm 5.5** (pp.28–29), by induction on the connectives.
  - **Positive case.** The root of C = [[D,(E)]] is still (ξ,Iₙ), because it is visible.
    - Prop 5.1 gives C = C₁•…•Cₙ.
    - Linearity splits the context into a weakened part Π₀ and parts Πᵢ, one for each Dᵢ.
    - Then [[D,(E)]] = [[D₁,(E)₁]]•…•[[Dₙ,(E)ₙ]], and Prop 4.39 gives Dᵢ ∈ ⊢ Πᵢ, Nᵢ.
  - **Negative case:** Props 5.3 and 4.39.
  - The proof is complete relative to these results. One slip: the interpretation of proofs is in §11.3, not in §11.5 as the text says.

**§§6–10: statements, repetitions** [source; rendered pp.33–35, 44–53]
- **Eq. (6.1)** (p.30) and **Prop 8.15** (p.44): [[D, E]] = [[σ(D), E, E[σ/ξ]]]. Interaction creates a copy of E for each occurrence of a repeated action (p.31).
- **Problem 1, separation** (Ex 6.5, after Maurel; Fig. 6, pp.32–34): two strategies D₁ and D₂ that no test separates. BF: "In this work, we ignore separation all together" (p.33).
- **Problem 2, enough tests** (p.34): proving σ(D) ∈ ⊢ P_ξ, P_σ needs σ(D) ⊥ {E, F[σ/ξ]} for independent E and F. Eq. (6.1) only gives two copies of the same E: "strategies in the type P⊥ … are uniform".
- **§6.4** (p.35): "The need for having enough tests appears similar to the one which has led Girard to the introduction of the daimon rule."
  - The fix is the τ-sum τ.E + τ.F, with orthogonality required for every choice.
  - (6.3): D ⊥ (τ.E+τ.F) implies D ⊥ E and D ⊥ F.
- **Non-uniform strategies** (Defs 7.2, 7.5, 7.7):
  - **Lemma 9.2** (p.45): orthogonality to a τ-sum implies orthogonality to each summand.
  - **Ex 9.3:** the converse fails.
  - **Lemma 9.4** (p.47): (a) x⁺.{E} ⊥ x⁻.D iff {E} ⊥ D; (b) a family is orthogonal to D₁⊕τD₂ iff it is orthogonal to both.
  - **Prop 9.6** (p.48): every behaviour is non-empty; every negative behaviour contains Dai⁻ = Σ_I (σ,I)⁻.†.
- **The types** (p.50): F⁺ := (N_ξ1•…•N_ξn)⊥⊥ and F⁻ := (…)⊥. **Remark 10.3:** "The repetitions of occurrences of x are obtained via the closure by biorthogonality".
- **Prop 10.8** (IC of F⁻, p.51): x⁻.D ∈ F⁻ ⇔ D ∈ ⊢ P_ξ1,…,P_ξn.
- **Prop 10.9** (p.51): a member whose root is a linear occurrence of a proper action is D₁•…•Dₙ with Dᵢ ∈ N_σi.
- **Lemma 10.10** (pp.51–52):
  - (1) N_ξ is closed under τ-sums of its single-rooted members;
  - (2) P_ξ = (N_ξ⟨x⟩)⊥, so single-rooted tests suffice.
  - BF add that (1) "does not hold in general, for arbitrary behaviours".
- **Lemma 10.11** (p.52): if D ∈ P_ξ has a proper root, then σ(D) ∈ ⊢ P_ξ, P_σ.
- **Cor 10.12** (pp.52–53): σ(D) = D₁′•…•Dₙ′ with Dᵢ′ ∈ ⊢ N_σi, P_ξ.
- **Winning and full completeness:** Def 11.11 (p.55): winning = finite, deterministic, daimon-free and material. Thm 11.17 (p.58): full completeness for MELLS.

**Audit of §10** [verified: me]
- **Lemma 10.10(1)** follows from Prop 10.8 and Lemma 9.4(b), and is complete.
- **Lemma 10.10(2)** is complete given Lemma 8.10, which I did not audit.
- **Lemma 10.11** combines 10.10(2), 10.10(1), Prop 8.15 and Lemma 9.2 (used twice). It is complete: it makes the argument of §6.4 exact.
- **Cor 10.12** combines Lemmas 10.4, 10.11, 10.1, Prop 10.6, Lemma 10.2 and Prop 10.9. It is complete. Typo: the last factor should be [[Eₙ, A]].
- **Gaps:**
  - Prop 8.15 rests on Prop 8.14, whose formal proof is only sketched ("induction on the length of the pointing strings", p.44).
  - Lemma 11.20 omits "lengthy but straightforward steps" (p.60).
  - Thm 11.17 cites "Proposition 10.12", which is Cor 10.12, and assumes finiteness (Remark 11.12).

**What BF answer**
- **How exponentials give reuse.** MELLS formulas are ?_P(N₁⊗…⊗Nₙ) and !_N(P₁⅋…⅋Pₙ) (p.34, p.56).
  - Semantically, reuse is the repetition of an action: a design may play its root action again.
  - Normalization re-enters the counter-strategy each time (Prop 8.15).
  - The positive rule is interpreted as (σ,Iₙ)⁺.{D₁…Dₙ}[ξ/σ] (p.57).
- **What IC becomes.** It holds relative to a context that keeps the type, which is contraction (Cor 10.12).
- **What is lost or changed:**
  - separation;
  - Opponent's uniformity, replaced by τ-sums, which occur only in tests: winning designs are deterministic;
  - IC for arbitrary behaviours;
  - winning now requires finiteness and materiality as well.

### 1.2 Girard, Locus Solum (preprint)

**The daimon and its role** [source; rendered pp.8, 9, 25, 26, 31, 32, 40, 47, 68, 69, 86]
- **Def 3** (p.8): one of the three rules of designs is the Daimon, which concludes any ⊢ Λ. "The rule ✠, which has no focus, is considered as a positive rule, but an improper one."
- **Ex 1** (p.8): the daimon Dai. p.9: "there is only one design of base ⊢, namely the daimon".
- **Def 17** (p.25): D ⊥ (E_σ) when the normal form is Dai.
- **Ex 15–16** (p.31): {Dai} = ∅⊥⊥ is the smallest behaviour. "Since the daimons are orthogonal to all designs, every behaviour contains the daimon of the right polarity. The nightmare of empty types is definitely fixed."
- **Def 19** (p.25): the separating tests Opp_c end with "an appropriate daimon" when needed "to ensure positivity". The daimon lets a test stop.
- **p.32:** one winning condition is "not to play the daimon, i.e., not to give up". One = (ξ,∅) is "perfectly winning, since Opponent can only react by a daimon".
- **Def 57** (p.68): a design is stubborn when it uses no daimon. **Def 60** (p.69): winning = uniform, stubborn and parsimonious.
- **Cor 26.1:** G and G⊥ cannot both be true. **Remark 17:** "Obstination is the only exclusive condition … in charge of … consistency".
- **§10.3** (p.86): full completeness extends to non-stubborn designs once a DAIMON rule is added.

**Behaviours and biorthogonality** [source; rendered pp.25, 31, 32, 36, 38]
- **Def 20** (p.31): a behaviour is a set of designs equal to its biorthogonal.
- **Ex 16:** D⊥⊥ = {D′ : D ≼ D′}, where **Def 18** (p.25) sets D ≼ D′ iff D⊥ ⊆ D′⊥.
- **Thm 7** (Closure, p.31): D ≼ E and D ∈ G imply E ∈ G.
- **Def 26** (p.36): the directory of G is ¶G = {I : Ram_(⟨⟩,I) ∈ G}.
- **Def 29** (p.38): G and H are disjoint when their directories are disjoint. ⊕ and & are ⊎ and ⩀ restricted to pairwise disjoint behaviours.
- **Prop 8** (p.38): positive G and H are disjoint iff G ∩ H = {Dai}; negative G and H are disjoint iff their material designs are pairwise disjoint.

**Internal completeness for ⊕** [source; rendered pp.39–40]
- **Thm 11** (p.40), as in §0.1. Girard: "In other terms we have found a complete ethics for the connective Plus." I infer the sense of "complete ethics" from pp.40 and 50; I did not read its definition.
- **Thm 10** (p.39), the mystery of incarnation: |G & H| = |G| × |H|.
- **Thm 12** (p.40): every positive behaviour is the ⊕ of connected behaviours, in a unique way.
- **Audit of Thm 11** [verified: me].
  - The proof argues by contradiction. Take D ∈ (G∪H)⊥⊥ − (G∪H), and material E ∈ G⊥ and F ∈ H⊥, neither orthogonal to D.
  - By Prop 8, E ∩ F = ∅, so E ∪ F is a design. By Thms 7 and 2, it lies in G⊥ ∩ H⊥.
  - The last step, "not orthogonal to D", is implicit. I fill it in:
    - D ≠ Dai, so D starts with some (⟨⟩, I);
    - by materiality and disjointness, the premise I of the root of E ∪ F comes from E alone, from F alone, or from neither;
    - so ⟪D | E∪F⟫ is ⟪D|E⟫, ⟪D|F⟫, or an immediate divergence, and never Dai.
  - The proof relies on Thm 8 (through Thm 7 and the stability Thm 3, not audited), Prop 8 and Thm 2.

**Internal completeness for ⊗** [source; rendered pp.49–51]
- **Thm 19** (Projection, p.49): if E is connected, then E⊥⊥↾X = (E↾X)⊥⊥. Girard calls it "one of the deepest results of the theory, the essential key to completeness". Its proof uses materiality, weakening and the designs Ram.
- **Def 38** (p.50): independence.
- **Thm 20:** if G and H are positive and independent, G ⓒ H is a complete ethics for G ⊛ H. For one of the four tensors this holds only up to incarnation.
- **Def 39:** behaviours are alien when their reservoirs are disjoint. Alienation collapses the four tensors into ⊗ and ensures independence.
- **p.51:** ⊗ and ⅋ are partial, and their total variants hold only up to isomorphism. The unit is 1 = {Dai, One} (p.47).
- I did not audit Thm 19's proof or the locative tensors (pp.43–47).

**Separation** [source; rendered pp.25–26]
- **Thm 2** (p.26): ≼ is a partial order, so the topology is T0, and D ≼ D′ iff D is more defined than D′.
- **Its uses:**
  - "the closure principle, which is nothing but a combination of separation and associativity" (p.25);
  - the uniqueness of adjunctions (p.45);
  - |E| = E in the principal behaviour (p.32).

**Incarnation** [source; rendered pp.9, 31, 32]
- **Thm 8 and Def 21** (p.31): the incarnation |E|_G is the smallest E′ ⊆ E in G.
- **p.32:** it is "the part of E which can be interactively recognised via cuts with anti-designs taken from G⊥". **Ex 5:** |D|_G = |D′|_G iff the two have equal disputes against all of G⊥.
- **p.9:**
  - **Ex 2, the fax**, is the generic identity, "the ludic version of the familiar copycat strategy", with root directory ℘_f(ℕ).
  - **Ex 3, the pseudo-fax**, is an η-expansion relative to a formula.
  - Girard: "Whether they are the same … belongs to the theory of subtyping and incarnation."

**Full completeness in LS** [source; rendered pp.80, 85, 86]
- **Thm 29:** "The essential ingredient of the proof is uniformity."
- **Thm 32:** full completeness for MALL₂ holds only with exactness in place of parsimony. The counterexamples are Exercises 12–13, due to Faggian.
- **p.86:** a satisfactory result needs "parallel actions and reuse of actions, with possible non-deterministic aspects … But this is another story." This is the gap BF fill.

### 1.3 Basaldella–Terui (LMCS 2010)

**Statements** [source; rendered pp.13–15, 18–22, 24, 27, 28; pp.4, 5, 8 from the text]
- **Designs** (Def 1.1, p.4):
  - the daimon is the empty conjunction (p.5);
  - normal forms make nondeterminism universal (Def 1.9, p.8);
  - associativity is Thm 1.12 (p.9).
- **Identities and faxes:**
  - a variable alone is "an identity" (p.4);
  - standard designs are cut-free and identity-free (Def 2.1, p.13);
  - identities are compensated by "their infinitary η expansions, called faxes": η(x) = Σ a(y⃗).x|a⟨η(y₁),…⟩ (p.13).
- **Orthogonality** (Def 2.2, p.13): P ⊥ N iff ⟦P[N/x₀]⟧ = ✠.
- **Remark 2.4** (p.14): separation fails, even for deterministic designs.
- **p.15:** 0⁺ = {✠}, and behaviours are never empty. **Lemma 2.8:** the closure principle.
- **Thm 2.15** (p.18): (1) contraction is sound for every behaviour; (2) for logical P, (3) duplicability and (4) closure of P⊥ under conjunction ⋀. **Remark 2.16:** internal soundness and completeness of contraction.
- **Thm 2.17** (p.19): negative IC, "immaterial". **Remark 2.18:** & is an intersection, isomorphic to the product up to materiality, "the mystery of incarnation".
- **Thm 2.19** (p.19) and **Ex 2.20** (p.20): as in §0.1. BT: "This motivates us to directly prove completeness for proofs, rather than deriving it from internal completeness".
- **Def 3.2** (p.21): a proof is a total, deterministic, daimon-free design; a model is a linear design, "to emphasize the remarkable fact that linear designs do suffice for defeating any failed proof attempt that is possibly nonlinear".
- **p.22:** the positive rule involves implicit contraction.
- **Thm 3.8** (p.24): D ⊢ Λ is derivable iff D ⊨ Λ.
- **Cor 3.12** (p.27): a defeating model can be taken countable; for linear P, finite and deterministic.
- **p.28:** "when proofs admit contraction, models have to be nondeterministic".

**Audit of Thm 3.8** [verified: me]
- Soundness is Thm 3.5, using Lemma 2.8 and Thm 2.15(1).
- **Completeness:**
  - König's lemma applies, because the proof-search tree is deterministic and finitely branching.
  - M(x) = ⋀{M(j) : P_j has head variable x} is the conjunction over all uses of x. This is where contraction meets universal nondeterminism.
  - Lemma 3.10 proceeds by induction on behaviours and uses Thm 2.17 and Thm 2.15(4). Lemma 3.11 reduces along the branch to Ω.
- The proof is complete, modulo the corecursive definition (Remark 3.9 justifies it through [30], or through limits) and the negative case, which BT say is "easily adapted".
- **Their answers:**
  - contraction is free for proofs;
  - its completeness and the countermodels need tests closed under ⋀, the same role as BF's τ-sums;
  - only negative IC is used.

## 2. The mapping onto R_c

| Ludics | Stellar analogue | In R_c | Gate |
|---|---|---|---|
| Dai in every positive behaviour; 0 = {Dai} (BF Ex 4.33; LS p.31) | a point orthogonal to every test | **fails**: [] rejects every point; ∅⊥⊥ = ∅ (SB3c) | G7 |
| fax vs pseudo-fax (LS p.9); identity vs η(x) (BT pp.4, 13) | id_τ (generic) vs η_τ (split) | η-ref [hand: H] | G5 |
| Dai⁻ (BF Prop 9.6) | ε = [+o(w)] | holds; ε is legitimate (counit) | — |
| ⊗ IC (BF 5.1; LS Thms 19–20) | one-leaf pair IC | open; (⋆) holds for free constructors [verified: me] | G2× |
| ⊕ IC (LS Thm 11; BT 2.19) | tagged-sum IC | open; tags disjoint; superposing tests needs even shape | G2+ |
| negative IC (BF 5.3, 10.8; BT 2.17; LS Thm 10) | copairing out of A+B | open, expected easy | G2→ |
| closure principle (BF 4.39; LS Thm 21; BT 2.8) | adjunction for P_sh | open (H problem 1); fails with internal sites (SB2) | G3 |
| full completeness (BF 5.5, 11.17; LS Thm 29) | J1.5 | conditional (J-H2–H6) | G4 |
| separation (LS Thm 2) | D2 (R00: ~E); D2 analogue (R_c: ~Eη) | [hand: D]; [hand: H] | injectivity only |
| repetitions, copies, τ-sums (BF §§6–10) | a leaf queried twice; per-copy alternatives | excluded by H3_c | G6 |
| linear data duplicator (Terui; MALL A ⊢ A⊗A) | δ_τ by variable sharing | ≃_c case copier, finite τ [verified: me]; N has a shared tail | G6 |
| monotone types (LS Thm 7) | an order with a top | fails: S ⊎ [] is anti-monotone (SB3c, SB4b) | G0, G7 |
| locativity (LS) | the test location L | the generic point depends on L (SB1); R00 Lean `tensor_closure_not_local`, `hBC_fails` | G0 |
| completeness for proofs (BT 3.8) | test synthesis | partial (P4; J-H5, J-H6 are sketches) | G8 |

### Q1: reuse

**Three mechanisms compared**

| | BF repetitions | Terui's linear duplicator | R_c variable sharing |
|---|---|---|---|
| Copies | any behaviour | finite data | first-order payloads, closed or generic |
| How | play the action again; the opponent is copied (Prop 8.15) | case analysis, then reconstruction | unification instantiates a shared variable |
| Linearity | non-linear | linear | linear reading (H3_c); non-linear payload variables |
| Uniformity | needs τ-sums | — | the copies meet independent consumers, so non-uniformity is automatic |
| Separation | lost | kept | kept, modulo η |
| Partial objects | — | diverges on infinite data [SA] | correlated points pair(v,v), separated from pair(v,w) [SA; H J-H3c] |
| Arrows | yes | no | no |

**Variable sharing on finite types** [verified: me, as an instance of H's η-ref]
- δ_τ = [+in(x), −a(x), −b(x)] has a non-ground guard at a case-typed input.
- η-ref refines x into the constants ĉ, giving Σ_c [+in(ĉ), −a(ĉ), −b(ĉ)], the case-analysis copier. So δ_τ ≃_c that copier.
- **MALL derives the same copier without exponentials** [verified: me]:
  - 1 ⊢ 1⊗1;
  - A₁⊕A₂ ⊢ A⊗A, where A = A₁⊕A₂, by & on the left and ⊕ on the right;
  - ⊗ by pairing the copies;
  - and weakening A ⊢ 1.

**Variable sharing on N** [verified: me]
- Every exhaustive disjoint family of N-patterns has a non-ground alternative s^k(y) (J1.6). So every case-defined presentation of δ_N keeps a shared variable.
- In other words, unification copies data of unbounded depth in one step, while P_sh rejects recursion. In μMALL this copy would need induction [hypothesis: me].

**Variable sharing on R00's atoms** [verified: me]
- R00's atomic literals get a contraction from variable sharing that MALL lacks, since ⊢ X, X⊥, X⊥ is unprovable by atom count.
- The cost of this contraction is (O2) and (O6). I accept SA's reading that (O6) is a MALL focusing fact.
- MALL also shows that the ⊗ of data is both jointly usable and copyable [verified: me]:
  - XOR is ⊢ Bool⊥, Bool⊥, Bool, and all 16 functions are derivable;
  - copying is by case analysis.
- So the second half of (O2), "⊗-stages cannot be copied", is about atoms, not about the ⊗ of data. B×B as a one-leaf type is the MALL ⊗ of data [hypothesis: me].

**The stellar analogue of BF's repetitions** [hypothesis: me]
- A leaf queried twice: ES2022's replicating constellations [secondhand: H §1.1].
- The analogue of (6.1) is the repetition of stars in a diagram.
- τ-sums correspond to tests in which each copy chooses its own alternative, with success required for every choice.
- H3_c excludes this (H §1.2; T2 [hand: H]).
- Without H3_c, the copycat test [−i(â), −i(b̂)] + [+o(w)] passes η_B and fails id_B [computed: H]. So repetitions would cost R_c its η-law, where in ludics they cost separation. The directions are opposite: ludics comes to identify more, R_c would identify less.

### Q2: the daimon

**The roles of ✠ in ludics** [source]
1. It signals success.
2. It is universal: it belongs to every positive behaviour, and 0 = {Dai}.
3. It lets tests stop: x⁻.†, Opp_c, and Dai⁻.
4. It is the extra member in IC: BF 5.1; in LS Thm 11, G ∩ H = {Dai}.
5. It is excluded from proofs: daimon-free in BF, stubborn and consistent in LS.
6. It is the top of the "more defined" order, which makes behaviours upward-closed (LS Thms 2 and 7).

**The generic point in R_c** [computed: me, unless marked otherwise]
- **Untyped universe:** not a member. VH's test [+ℓ(l)] ⊎ [] rejects it (SB4a, reproducing VH).
- **𝒰_c, at the type's own location {ℓ}:** a member of B⊥⊥ (H).
  - I checked one family: every test built from typed consumers, the empty test, and up to two blank stars. Among these, the tests that pass both â and b̂ are exactly ∅, ε and the split, and v passes all three (SB4c, 15 tests).
- **𝒰_c, non-exhaustive basis:** not a member. [+ℓ(â)] ⊎ [] passes b̂ and rejects v (SB4b).
  - **A unifying statement** [verified: me]: v ∉ X⊥⊥ as soon as some legitimate consumer split S at ℓ matches no point of X.
    - Untyped, such an S always exists: VH's [+ℓ(l)].
    - Typed, it exists iff X misses some closed value of the sort.
- **𝒰_c, with one more site q:** not a member, even for B. Take T = [+ℓ(â), −q(l)] + [+ℓ(b̂), −q(r)] + [+q(l)].
  - T is an even split, typed, and satisfies H3_c.
  - â and b̂ pass T. v gets two classes and fails (SB1, SB3a).
  - A uniform variant, in which both alternatives reach the consumer, passes v (SB3b).
  - At the arrow level, id_B and η_B fail [−i(u)] + T@o for a generic u, and pass for closed u (SB1 §4).
- **At the interface only, I found no such test.** With the ⅋-point as input, non-uniform alternatives also kill the closed inputs (SB3d; one family).
- **No constellation passes every test:**
  - X ⊎ [] needs X to have 0 classes, while X ⊎ ∅ needs it to have 1;
  - so ∅⊥⊥ = ∅ (SB3c). SA wrote "probably empty"; this computes it.

**The mechanism**
- P_sh counts classes over all components. An incorrect component contributes 0 classes, and a blank star contributes 1. So S ⊎ [] passes exactly the points that S faces but does not match.
- Ludics cannot express this: [[Fid, …]] = Fid (BF Ex 4.27), and tests are monotone (LS Thm 7).

**How the daimon's roles split in R_c**
1. Success: the one-class count.
2. Universality: nothing plays this role.
3. Stopping tests: ε, which is legitimate in R_c.
4. The extra IC member: v, but only for full sorts, in 𝒰_c, at the own location.
5. Exclusion from proofs: there is nothing to exclude, so R_c has no winning/losing distinction and no reading of truth or consistency (LS §8).
6. The top of an order: none.

**The generic point's real ludics counterpart is the identity.**
- id_τ is the fax: LS Ex 2, and BT's identity variable (p.4).
- η_τ is the pseudo-fax: LS Ex 3, and BT's η(x) (p.13). For N the expansion never ends, like BT's infinite fax.

### Q3: internal completeness conditions

**⊗ (BF 5.1; LS Thms 19–20).** Ludics needs three things, and R_c has a counterpart for each.
- **(i) A linear root on disjoint subloci.** In R_c: H3_c, which holds [source: H §1.2], plus one pair constructor at the head of the payload, plus distinct argument positions carrying their own sorts (review 30's nested sorts, still to be imposed).
- **(ii) Components with Nᵢ = Nᵢ⊥⊥.** In R_c: H §1.7, which depends on the location.
- **(iii) The dynamics (⋆): a test of one component extends to the tensor.** In R_c: lift a test S of A to S↑, replacing each pattern p by pair(p, y) with y fresh of sort B. Then [−ℓ(pair(s,u))] ⊥_c S↑ ⇔ [−ℓ_A(s)] ⊥_c S, because pair is a free constructor [verified: me, for syntactic unification]. The class count is immediate for one-ray tests, and remains [to do] for richer ones.

**⊕ (LS Thm 11; BT Thm 2.19).** Ludics needs disjoint directories, linear deterministic designs, and the superposition E ∪ F of tests.
- R_c: distinct tags correspond to disjoint guards, which hold.
- Determinate, disjoint arrows (H) are the counterpart of BT's linear deterministic designs.
- Superposition means that a test for A (on inl-patterns) and a test for B (on inr-patterns) must form one even split. That is automatic for one-ray consumers. H's shape condition may block it for richer tests [hypothesis: me].

**Exponentials (BF 10.10–10.12).** R_c excludes repetitions, so these conditions are not needed. If repetitions were added, the analogue of Lemma 10.10(1) would have to be proved first.

**The closure principle.** Every ludics proof uses it, and it comes from associativity.
- R_c has associativity of execution (T3(d), up to ~ps [hand: H]), but no adjunction for P_sh.
- SB2: executing SB1's test gives T* = [+ℓ(â)] + [+ℓ(b̂), −q(…)]. T* lies outside 𝒰_c: its split is uneven, and H3_c fails [computed: me]. So tests with internal sites are not closed under execution, which argues for interface-located tests, as in ludics.

**Location.** LS works on an atomic base, with delocations.
- R00 proves that closures depend on the location (`tensor_closure_not_local`, `hBC_fails`, Experiments/LocalisedStellar/Associativity.lean:901–942 [Lean main, read in d2-reading]).
- SB1 is the R_c instance.

### Q4: full completeness from internal completeness

**The ludics route** (BF Thm 5.5): IC, then the closure principle, then the visible root, which survives the cut, then induction. Separation is not used.

**For R_c**, the same plan:
1. G2× and G2+.
2. G3.
3. The arrow's alternatives at its input leaf survive composition (T3: branchwise substitution [hand: H, J]).
4. Induction on the type.
5. The D2 analogue is needed only for injectivity, as in J1.5's "Injectivity is (J-H3b)".

**A difference from BF.**
- R_c's pairing, the joint refinement (J1.7), shares its input, as in BF's MELLS rule.
- R_c needs no σ(D) step, because δ copies data for free.

**BT's alternative.** Prove G8 directly from G2→. This is the route to take if positive IC stays location-dependent.

### Q5: separation

**In ludics**
- LS Thm 2 is absolute (T0), and its tests end with a daimon.
- Its roles there: the closure principle, uniqueness, and incarnation.
- With repetitions it fails (BF Ex 6.5; BT Remark 2.4), yet IC and full completeness survive.

**In R00 and R_c**
- R00's D2 (pass/fail = ~E) [hand: D] is the analogue of Thm 2.
- R_c's ≃_c = ~Eη (H §1.10) is weaker: it is relative to the typed universe, since untyped tests separate id from η.
- It corresponds to LS's equality of incarnations (Ex 5, p.32), and to the identification of fax and pseudo-fax.
- H's probes play the role of Opp_c, with ε-like consumers stopping them instead of a daimon.
- R_c keeps separation through linearity (H3_c). Ludics loses it when repetitions enter.

### Q6: logical completeness (BT)

**What testing gives in BT:**
- proofs and countermodels live in one space;
- derivability equals membership, with no finiteness assumption;
- countermodels are explicit, through König's lemma;
- universal nondeterminism handles contraction;
- linear proofs have finite models.

**R_c already has:**
- tests that are constellations;
- verdicts by execution;
- the typed observation regime;
- totality tests (P4);
- separating probes;
- η as a theorem.

**R_c lacks:**
- (i) a test-synthesis theorem. J-H6 gives one for totality only, and J-H5 is a sketch;
- (ii) a notion of derivation that is independent of the shape imposed by admissibility (C4);
- (iii) monotone types.

**R_c does not need ⋀**, as long as H3_c forbids re-query.

## 3. What the next experiment's gates should require

**Setting.** Generated one-leaf types T ::= 1 | T+T | T×T at a designated leaf ℓ; 𝒰_c with nested sorts; P_sh. Every statement names its location L.

- **G0, location.**
  - At L = {ℓ}: basis(T)⊥⊥ = the closed points of T, together with the partially generic points.
  - At L ∪ {q}: the closed points only.
  - Calibrations: SB1, VH's test, SB4b, and the blank star.
- **G1, formation.** The term languages T_T as biorthogonals, by induction on T.
- **G2×.** [−ℓ(t)] ∈ (pair basis)⊥⊥ iff t = pair(s,u) with s ∈ T_A and u ∈ T_B, or t is a variable of sort A×B. The variable case is dropped at larger L.
  - Proof plan: a root-forcing test [+ℓ(pair(x,y))], the analogue of x⁻.†; the lift S ↦ S↑; (⋆); and T_A = T_A⊥⊥.
- **G2+.** [−ℓ(t)] ∈ (inl/inr basis)⊥⊥ iff t = inl(s) with s ∈ T_A, or t = inr(u) with u ∈ T_B, or t is a variable of sort A+B.
  - Proof plan: superposition, in which S_A^inl ⊎ S_B^inr is an even split. State the shape condition this needs.
- **G2→.** f ∈ ⊢ (A+B)⊥, C iff its inl-alternatives and its inr-alternatives are members of their sequents. So C_c(A+B, C) ≅ C_c(A,C) × C_c(B,C), up to ≃_c.
- **G3, the adjunction.** Φ ⊥_c (Ψ ⊎ K ⊎ T) ⇔ Ex(Φ ⊎ K ⊎ Ψ) ⊥_c T.
  - Corollary: f ∈ ⊢ A⊥, B iff Ex(f∘a) ∈ T_B for every point a of A.
  - Calibration: SB2.
- **G4.** Every member of ⊢ A⊥, B is ≃_c a case-defined arrow, and for finite A its ≃_c-classes correspond to functions. Prove it by induction from G2→, G3, G2× and G2+. D2 is needed only for injectivity.
- **G5.** η-ref with nested sorts, stated for each L, with its necessity calibrations: untyped tests, an extra site, the blank star, and the copycat test.
- **G6, reusability.**
  - δ_T ≃_c the case-analysis copier, for every finite generated T.
  - The comonoid laws.
  - Every member satisfies H3_c. This is the stated boundary: no reuse of arrows.
  - Say whether pair(v,v) and pair(v,w) are members, and that they are separated.
  - XOR, and |C(B×B, B)| = 16.
- **G7, the empty type.** ∅⊥⊥ = ∅. Is 0 initial up to ≃_c? [hypothesis]
- **G8, test synthesis (BT).** Every located Φ is either ≃_c a case-defined arrow or defeated by an explicitly constructed typed test.
- **G9, dependency.** As in review 30. G2× and G2+ supply the generated total spaces.

## 4. Disagreements

1. **Review 31 §3(1) and the B4 synthesis.** They state "generic point included" and "the generic point plays the daimon's role". This holds only in 𝒰_c (VH), at the type's own location (SB1), and for exhaustive bases (SB4b). In general R_c has no element like the daimon (SB3c). The better analogy:
   - the generic point (id_τ) is the fax;
   - η_τ is the pseudo-fax;
   - ε is the negative daimon, as a test;
   - nothing is the positive daimon.
2. **H §1.7.** The computed pools (one-ray consumers at ℓ, no blank stars, no extra sites) support the claim for that family only. The statement must name L and the family.
3. **Review 31 §3(1)'s T_{B×B}.**
   - As generalised points, v ≃_c pair(x, y) by η (review 30 (2)), so v is no extra element at the arrow level.
   - As absolute points, the set contains both pair(v,v) and pair(v,w), and these are distinct.
4. **Review 31 §3(3): "copying needs exponentials".**
   - Data are copied linearly: in MALL [verified: me], and by Terui's duplicator [SA].
   - Exponentials are needed only for non-data behaviours.
   - BF's MELLS puts ? on every positive formula. That is a choice of calculus, not a necessity.
5. **My record of review 31 §2 (BF).**
   - "With repetitions, Props 10.8 and 10.9": the general positive result is Cor 10.12, which decomposes σ(D) with P_ξ kept in the context. Prop 10.9 covers only linear roots.
   - "Under certain conditions": the conditions are LS Def 29 and Thm 11.
6. **H and J.** I disagree with none of H's or J's results; I use H's η-ref, T3 and D2 analogue as hand results. One addition for J: the surjectivity half of J1.5 should not need D2.

**On the coordinator's three findings**
- **(1) VH.** Agree; reproduced (SB4a). The typed refinements in SB1 and SB4b, and SB3c, extend it.
- **(2a) SA on copying.** Agree. I add:
  - the η-ref link between δ_τ and the case copier;
  - the MALL derivations;
  - the irreducible tail of δ_N;
  - that R_c's reading stays linear, which is why separation survives.
- **(2b) SA on (O6).** Agree. I add that the ⊗ of data is copyable, so the second half of (O2) concerns atoms.
- **(2c) SA's five breaks.**
  - (1): agree, with a refinement. H's uniform split shape is not enough, since SB1's T is an even split; the location and the exhaustiveness of the basis also matter.
  - (2): agree; it is supported by LS p.9 and BT pp.4, 13.
  - (4): agree.
  - (5): agree, and now computed (SB3c).
  - (3), the limit design d_ω: outside my sources.
- **(3) Pavaux's footnote.** Outside my sources.

## 5. Open questions

1. **The test location.** Should tests sit at the type's own sites only, as R00's placedSites does, or at any L? The answer decides whether the generic point is a member.
2. **Blank stars and disconnected components.** Should they be tests? They make tests anti-monotone and produce an empty type. If they stay, H's pools must include them.
3. **The adjunction for P_sh.** It is needed for G3 and G4, and it requires interface-located tests (SB2).
4. **A replicating extension.** Would it give reuse of arrows? Its predicted costs are the η-law (H's copycat test), separation (BF), and an analogue of Lemma 10.10(1).
5. **δ_N and induction.** Is δ_N's shared tail the stellar form of copying N by μMALL induction? This could be compared with SA's Terui and BDS findings.
6. **Superposition for ⊕.** Does H's shape condition block LS's route to G2+?
7. **Points or arrows?** IC for points could be stated for closed points only, with the generic point treated as the input of the fax.
8. **Not audited:** LS Thm 19, the locative tensors and Thm 3; BF Lemma 8.10 and Prop 8.14.
9. **LS numbering** in the journal version.

## 6. Files

**Folder** (scratchpad, not durable; nothing is on a branch, in a PR or on #58): /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-B4/sourceSB

| File | sha256 prefix | Content |
|---|---|---|
| `notes/source-notes.md` | 8a2b41af781b | extracts, with page numbers |
| `notes/slips.md` | 3a3397bf2b3a | running log of slips |
| `scripts/splitpages.py` | dc5865338576 | splits pdftotext output into pages |
| `scripts/sb1_generic_point.py` / `out/sb1_generic_point.out` | 5a3ec1d40290 / 2c653e368f75 | SB1 |
| `scripts/sb2_closure_and_empty.py` / `out/sb2_closure_and_empty.out` | d1d1b65c5ea2 / d7c437735319 | SB2 |
| `scripts/sb3_location_controls.py` / `out/sb3_location_controls.out` | 5353b0792968 / 17a8625b9ea3 | SB3 |
| `scripts/sb4_blank_star_tests.py` / `out/sb4_blank_star_tests.out` | dfc35f5933e5 / b1d15b30ff41 | SB4 |
| `ref-H/rc.py` | b82165e503f2 | H's executor, copied unchanged |
| `src-bf/bf.pdf` | f99ffeb57d21 | BF, copied from the scratchpad |
| `dl-locus/0.pdf` | 625db358787c | Locus Solum, downloaded |
| `dl-bt/bt-lmcs.pdf` | 017a7f572637 | BT, downloaded |
| `review31.md`, `b4-synthesis.md`, `review30.md` | bb348423a50c, 02bf82b10255, d4ae01e26c70 | the three #58 records, fetched read-only |

- `text/`: pdftotext output, split by page.
- **Renders** (150 dpi):
  - `renders/bf`: pp. 2, 3, 13, 15, 20, 22–29, 33–35, 44, 45, 47–53, 55, 58;
  - `renders/bt`: pp. 5, 13–15, 18–22, 24, 26–28;
  - `renders/locus`: pp. 1–72 and 79–86.
- **Rerun:** `cd <folder> || exit 1`, then `python3 -I scripts/sbN_….py > out/sbN_….out`. Each takes under a minute.

## 7. Slips

1. **A Python `-c`.** `python3 -I -c 'print(1)'` ran once, inside a `which` check for OCR tools, from my folder. This breaks rule 4. The code was a constant print, and its output was discarded.
2. **Bytecode.** Python created `ref-H/__pycache__/` in my folder.
3. **Shell edits** (not a rule break, listed for transparency): I appended to my own notes file with shell heredocs, inside my folder.
4. **Reads outside my folder**, all read-only:
   - the evidence worktree, with Read, `ls` and `grep`, and one `cp` of `rc.py` into `ref-H/`;
   - d2-reading, with Read, `grep` and `ls`;
   - the scratchpad `bf.pdf`, copied into my folder;
   - three read-only `gh api` calls.
5. **Downloads.** Locus Solum and BT went into new, empty subfolders. I read them only with pdfinfo, pdffonts, pdftotext, pdftoppm and Read, and executed nothing from them. I also used WebSearch, and WebFetch on Girard's archive page and the arXiv abstract pages.
6. **A harmless `which` call.**

No command ran in /root/synthetic/transcendental-syntax, and every Bash command began with `cd <my folder> || exit 1`. There were no GitHub writes, no Lean, and no contact with other agents.