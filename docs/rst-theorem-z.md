# Theorem Z for the RST model: a derived result

*25 November 2026. Part of #58 (C3). A hand result: no Lean declaration in the repository states or
proves anything in this document.*

**Source.** A. Ragot, T. Seiller, L. Tortora de Falco, *Linear Realisability over nets:
multiplicatives*, arXiv 2411.17486v1 (27 November 2024, <https://arxiv.org/abs/2411.17486v1>),
called RST below. "Theorem Z" is our name for the result of §5; it is not a theorem named in RST.

**What is here.**
- **Theorem Z** (§5). Let `Γ` have `n` leaves and `k⊗` tensors, with `n = 2(k⊗ + 1)` (zero defect).
  For every cut-free net `S` with `S |≃ᵃᵗ Γ`: `S ⊢MLL Γ` exactly when `S ∈ ⟦Γ⟧₁` and
  `S ∈ ⟦Γ⟧_{B_c}` for every orientation `c` of a family satisfying (C1) and (C2).
- **The obstruction at positive defect** (Prop Z′, §6): with `n > 2(k⊗ + 1)` the converse fails.
- **A conservation law** (§7): RST's conflict sector has no odd degrees.

**Status.**
- Theorem Z is **not a Lean theorem**, and formalising it is not planned as a prerequisite of
  anything: promotion package 3 documents it here and promotes no Lean for it.
- The proof is **complete modulo the paper results it relies on** (§8): the appendix proofs of
  Prop 48, 51, 54, Thm 64 (E.3), Prop 83 (G.4), Prop 164 (F.3) and Thm 76 (F.4), and Thm 40, the
  Danos–Regnier theorem, which the paper imports.
- It is recorded on #58: issuecomments 7158574242 and 7159268252 (the proof) and 7159624681 (the
  conservation law).

**Labels.**
- [text]: the paper, verbatim, with symbols restored: ✠ for "z", ⅋ for "`", ≻ for the lost sign of
  "functional composition", ⟦·⟧ for "J·K";
- [reading]: a close paraphrase of the paper;
- [derived]: proved here, by hand;
- [computed]: checked by local scripts, which are not repository artifacts and are not in the
  repository: exhaustive enumerations of small nets, a check and not a proof;
- [hypothesis]: not proved.

**References into the paper.** L = line of a plain-text extraction of the v1 PDF made for this
reading (not in the repository); p. = page of the PDF. The rules of Fig 3–4 are read from the
rendered page 6.

**Outcome: a complete proof.**
- The only external result is the Danos–Regnier theorem, which the paper imports as Thm 40.
- Every other paper result used is proved in the paper's appendix (table in §0).
- Where the paper is only sketched or silent, the needed argument is proved here:
  - output order of daimons → Lemma O;
  - replay with extra outputs (Prop 125–128) → Lemma R;
  - Rem 89 and Rem 90 (stated without proof) → Prop A, Lemma M, Prop Z′;
  - the exchange case of Thm 64 → §4;
  - Prop 82's two-line proof → an alternative route in Step 1 of §5.

**Relation to #58's localised stellar model** [reading of the two developments, no Lean]. Theorem
Z is an independent instance of the degree-0 phenomenon of C3: at zero defect, testing by
orientations characterises the proofs. The two models differ in positive degrees (§7).

## 0. Paper results used, checked against the text

| Item | Line, page | Wording (exact, abridged with …) | Proof in paper |
|---|---|---|---|
| Def 1 (isomorphism) | L147-150, p. 3 | "fE preserves the target and source of a link, i.e. s2(fE(e)) = f*V(s1(e)) and t2(fE(e)) = f*V(t1(e)) … Along this work we work with hypergraphs up to isomorphism." | definition (targets are **sequences**) |
| Notation 3 | L154-156 | "u[i ← v] the sequence u<i · v · u>i" | – |
| modules | L239 | "A module is an hypergraph which is target–disjoint and source–disjoint, which means that for each position p there exists at most one link e such that s(e) (resp. t(e)) contains p." | – |
| links | L266 | "z-labelled links that have no inputs (they are initial links), cut-labelled links that have exactly two inputs and no outputs" | – |
| Def 13 | L274 | "A multiplicative net is a multiplicative module S = (\|S\|, a(S)) where \|S\| is target–surjective." | – |
| Fig 3 + Def 19 | p. 6, L330 (caption), L301-302 | gluing "⟨⊲✠ p̄⟩ + ⟨p_i, q_j ⊲cut⟩ + ⟨⊲✠ q̄⟩ → ⟨⊲✠ p̄[i ← ε], q̄[j ← ε]⟩"; "⟨p1, p2 ⊲⅋ p⟩ + ⟨p, q ⊲cut⟩ + ⟨q1, q2 ⊲⊗ q⟩ → ⟨p1, q1 ⊲cut⟩ + ⟨p2, q2 ⊲cut⟩"; "In the step of the glueing cut we assume the two daimons to be distinct i.e. the cut is acyclic."; Def 19: "contextual closure (with respect to the sum)" | definition |
| Fig 4 + Def 22 | p. 6, L372 | "⟨q1, q2 ⊲⅋ q⟩ + ⟨q, p ⊲cut⟩ + ⟨⊲✠ ā, p, b̄⟩ → ⟨q1, p¹ ⊲cut⟩ + ⟨q2, p² ⊲cut⟩ + ⟨⊲✠ σ(ā), p¹, τ(b̄)⟩ + ⟨⊲✠ σ′(ā), p², τ′(b̄)⟩" with "sequences that define a partition … and σ, σ′, τ, τ′ are permutations"; "⟨p1, p2 ⊲⊗ p⟩ + ⟨p, q ⊲cut⟩ + ⟨⊲✠ q<i, q, q>i⟩ → ⟨p1, q¹ ⊲cut⟩ + ⟨p2, q² ⊲cut⟩ + ⟨⊲✠ q<i, q¹, q², q>i⟩"; "p¹, p², q¹, q² are fresh positions" | definition |
| → | L469 | "the union of the homogeneous and non–homogeneous cut elimination i.e. →h ∪ →nh" | – |
| Rem 18 / Rem 43 | L295 / L638 | "(up to isomorphism) this plays no role during cut elimination" / "the reduction steps do not depend on the order of the inputs of a cut link" | remarks |
| Rem 26 | L400 | "a cyclic cut is not reducible" | from Fig 3 |
| Def 31 + Fig 8 | L538, L515 | "A net represents a proof of MLL whenever it represents a proof of MLL✠ where every sequent conclusion of a (✠)–rule has shape A, A⊥ for A ∈ Form." | definition |
| Def 34, Fig 7, Rem 35 | L557, L504, L560-563 | "The left reduction →l⅋ destroys p1 and makes p2 a conclusion"; "every normal form is a par–free net"; "the new conclusion is made last conclusion" | – |
| Def 36 | L564 | "Two partitions P and Q of a set X are orthogonal if the multigraph G(P, Q) is acyclic and connected." (E = X) | – |
| Rem 38, Not 39 | L571, L573 | "the sets p1 ↑ⁱ S, …, pn ↑ⁱ S form a partition of the initial positions of S"; "The partition {t(d1), …, t(dn)} … is denoted by P✠(S)" | – |
| Thm 40 | L576 | "Given a cut–free net S, the following assertions are equivalent: 1. S is a proof net of MLL✠; 2. For every switching σS of S, the partitions P✠(S) and ↑ⁱσS of the set of initial positions of S are orthogonal; 3. …" | **imported** ("from [5]") |
| Def 41 | L626 | "\|S :: T\| ≜ \|S\| + \|T\| + Σ_{1≤i≤min(#S,#T)} ⟨S(i), T(i) ⊲cut⟩" | – |
| Def 42, fn 8 | L636, L668 | "Two nets S1 and S2 are orthogonal if S1 :: S2 →* ✠0"; "we require the existence of such a reduction" | – |
| Def 44, Rem 45 | L642, L644 | "A type A is a set of multiplicative nets such that A⊥⊥ = A."; "two orthogonal nets have the same number of conclusions" | – |
| Prop 48 | L657 | "Given three net S and T and R such that #S ≥ #T + #R: the interaction S :: (T ∥ R) is equal to (S :: T) :: R." | D.1.1, L1663 ✓ |
| Def 49, Rem 50 | L661, L666 | "A ≻ B ≜ {S \| for any T ∈ A⊥, S :: T ∈ B and #S ≥ #A}", "A ∥ B ≜ {S ∥ T \| S ∈ A, T ∈ B}⊥⊥" | – |
| Prop 51, Prop 54 | L713, L720 | "(A ∥ B)⊥ = A⊥ ≻ B⊥ and (A ≻ B)⊥ = A⊥ ∥ B⊥"; "(A ≻ B) ≻ C = A ≻ (B ≻ C)" | D.2.3 ✓ |
| Def 55 | L721 | "A ⊗ B ≜ {S + ⟨S(1), S(2) ⊲⊗ p⟩ \| S ∈ A ∥ B}⊥⊥ … A ⅋ B ≜ {S + ⟨S(1), S(2) ⊲⅋ p⟩ \| S ∈ A ≻ B}⊥⊥" | – |
| Def 57, Def 58 | L744, L750 | "Each net in ⟦X⟧_B has one conclusion. … ⟦X⊥⟧_B ⊆ ⟦X⟧⊥_B"; "⟦H1, H2⟧_B ≜ ⟦H1⟧_B ≻ ⟦H2⟧_B" | – |
| Var | L528 | "The set Var comes with an (explicit) involution (·)⊥; for each atomic variable X there exists its dual atomic variable X⊥ in Var." | – |
| Thm 64 | L779 | "Let B be an approximable basis. For any net S and sequent Γ S ⊢MLL✠ Γ ⇒ S ⊩_B Γ." | E.3, L2247-2310 ✓ (base, IND·1 ⅋, IND·2 ⊗, IND·3 cut; **no exchange case**) |
| Def 66, Rem 68 | L794, L809 | atomic labelling; "S \|≃ᵃᵗ Γ iff S without its ✠–links is the syntactic forest of (the formulas of) Γ" | – |
| Def 74, Prop 164 | L835, L2649 | "T is a test of A iff T \|≃ᵃᵗ A⊥ and for some switching σS of S we have Nat_T(P✠(T)) = Nat_S(↑ⁱσS)" | F.3 ✓ |
| Thm 76 | L843 | "S ⊢MLL✠ A1, …, An if and only if S is orthogonal to tests(A1) ∥ · · · ∥ tests(An)" | F.4 ✓ |
| Prop 82, Prop 83, basis 1, Rem 84 | L893, L905, L902-904, L906 | "This basis, denoted 1, maps each atomic formula to {✠1}⊥⊥"; "if S ∈ ⟦Γ⟧1 then S \|≃ Γ" | Prop 83: G.4 ✓; Prop 82: L2805 (two-line sketch) |
| Rem 89 | L931 | "given an interpretation basis B (not necessarily approximable) such that for each propositional variable X we have ⟦X⊥⟧_B = ⟦X⟧⊥_B, for any net S, if S ⊢MLL Γ then S ∈ ⟦Γ⟧_B." | **none** (appendix B–G searched) |
| Rem 90 | L966 | "for any integer k and for any two orthogonal nets S1 and S2 with one conclusion, the interaction ✠_{k+2} :: (S1 ∥ S2) has at least one reduction to ✠_k" | **none** (Fig 12 only) |
| Def 122 | L1739 | "d ⋈ d′ = ⟨⊲✠ p̄, q̄⟩ … S ⋈^(d,d′) S′ the net S0 + S′0 + (d ⋈ d′)" | definition |
| Prop 125–128 | L1761–1830 | Prop 128: "S′ a net obtained from S by adding n conclusions to some (eventually distinct) daimons of S then S′ :: T reduces to ✠n" | sketch; its proof identifies ⟨⊲✠ p, u, q⟩ with ⟨⊲✠ p, q, u⟩ |

Conventions [reading]:
- In S :: T the positions of S and T are disjoint (Def 6 takes the union of vertex sets; Fig 1c and Rem 12 rename).
- Cut links are written without regard to orientation (Rem 43).
- "Fresh" positions are chosen outside every net under discussion.

## 1. Rewriting lemmas

**Lemma O (order and orientation)** [derived].
- Write N ≈ N′ when N′ arises from N by renaming positions, permuting the output sequence of daimon links, and reversing cut links.
- Claim: if N ≈ N′ and N → M, then N′ → M′ for some M′ ≈ M. Hence N →ⁿ ✠₀ iff N′ →ⁿ ✠₀.
- Proof by the four rules (Rem 43 covers orientation):
  - *gluing*: the same two daimons (hence still distinct) and the same cut. The contractum is a concatenation of the two permuted sequences minus the cut positions, a permutation of the original one.
  - *⅋/⊗*: no daimon involved.
  - *⅋/✠*: the rule allows every partition of the context and every permutation, so N and N′ have the same contracta up to ≈.
  - *⊗/✠*: q¹, q² replace q wherever q sits in the permuted sequence, again a permutation.
- ✠₀ is ≈ only to itself.
- The paper uses this tacitly, e.g. Prop 125's proof writes the glued daimon as ⟨⊲✠ p, u, q⟩ and as g_{a,b}(d1,d2) ⋈ ✠1 = ⟨⊲✠ p, q, u⟩.

**Lemma C (closed daimons)** [derived].
- (i) No redex contains a daimon without outputs: a redex is a cut plus the two links whose outputs are its inputs.
- (ii) Every contractum is non-empty: 1, 2, 4 and 3 links in Fig 3–4.
- Hence if N = ⟨⊲✠⟩ + K with K non-empty, every reduct of N is ⟨⊲✠⟩ + K′ with K′ non-empty, and N ↛* ✠₀.
- Corollary: in a reduction M₀ → ⋯ → M_n = ✠₀, no M_j with j < n contains a closed daimon. If M_j = ⟨⊲✠⟩ + K, then K = ∅ by the above, so M_j = ✠₀ has no redex and j = n.

**Lemma K (trap)** [derived].
- Statement: let N contain a daimon δ = ⟨⊲✠ z₁, …, z_r⟩ (r ≥ 1, any order), unary daimons ⟨⊲✠ w₁⟩, …, ⟨⊲✠ w_r⟩ and cuts ⟨z_i, w_i⟩, and at least one further link. Then N ↛* ✠₀.
- Proof: let K be these 2r+1 links.
  - By target- and source-disjointness (L239), z_i and w_i occur in no link outside K. So every redex lies inside K or is disjoint from K.
  - A redex inside K is a gluing of ⟨z_i, w_i⟩. The daimons are distinct, so the step is allowed, and it turns δ into ⟨⊲✠ z̄ minus z_i⟩: a smaller trap, or ⟨⊲✠⟩ when r = 1.
  - Along any reduction, the K part therefore either still contains a cut, or has become ⟨⊲✠⟩ while the outside part stays non-empty (Lemma C(ii)).
  - By Lemma C, ✠₀ is never reached.

**Lemma R (replay with inert outputs)** [derived].
- Setting:
  - N is a net, δ a daimon of N with output sequence d̄, and ρ : N = M₀ → ⋯ → M_n = ✠₀ (n ≥ 1).
  - ē = (e₁, …, e_r) are positions not occurring in ρ.
  - N^ē is N with δ replaced by ⟨⊲✠ d̄ · ē⟩.
  - C is a hypergraph such that N^ē + C is a net, the e_i are inputs of links of C, and C shares no other position with any M_j.
- Claim: N^ē + C →ⁿ ⟨⊲✠ ē⟩ + C, by the reduction built below.
- *Construction.* For each j choose a daimon δ_j of M_j (the carrier). Let M_j^ē be M_j with the elements of ē inserted into the output sequence of δ_j, keeping their relative order. Start with δ₀ = δ, M₀^ē = N^ē. For the step M_j → M_{j+1} of ρ with redex R_j:
  - **(a) δ_j ∉ R_j** (this includes every ⅋/⊗ step). R_j is a sub-net of M_j^ē + C with the same links. Do the same step (contextual closure, Def 19/22); δ_{j+1} := δ_j.
  - **(b) gluing, δ_j one of the two daimons.** Say R_j = ⟨⊲✠ p̄⟩ + ⟨p_i, q_k ⊲cut⟩ + ⟨⊲✠ q̄⟩ with δ_j = ⟨⊲✠ p̄⟩. In M_j^ē the first daimon is ⟨⊲✠ p̄^ē⟩; the cut and the second daimon are unchanged.
    - *Side condition*: the two daimons are distinct links in M_j, and inserting outputs identifies nothing, so they are distinct in M_j^ē. A cut that is cyclic in M_j^ē is cyclic in M_j and is never a redex of ρ.
    - The rule gives ⟨⊲✠ p̄^ē[i′ ← ε], q̄[k ← ε]⟩, which is ρ's contractum with ē inserted in order. δ_{j+1} := the merged daimon. Symmetric if δ_j = ⟨⊲✠ q̄⟩.
  - **(c) ⊗/✠ on δ_j.** The rule applies with q at its index in the extended sequence and yields ⟨⊲✠ …, q¹, q², …⟩ with ē in order. δ_{j+1} := that daimon.
  - **(d) ⅋/✠ on δ_j, the split.** ρ chose ⟨⊲✠ σ(ā), p¹, τ(b̄)⟩ + ⟨⊲✠ σ′(ā), p², τ′(b̄)⟩. In M_j^ē the context is ā and b̄ with ē inserted: ē = ē₁ · ē₂, where ē₁ lies before p and ē₂ after p.
    - Choose the partition and permutations giving ⟨⊲✠ σ(ā)·ē₁, p¹, τ(b̄)·ē₂⟩ and ⟨⊲✠ σ′(ā), p², τ′(b̄)⟩. Fig 4 allows any partition and any permutations.
    - The result is ρ's contractum with ē inserted, in order, into the first new daimon, which becomes δ_{j+1}.
  - In every case M_{j+1}^ē + C is the reduct, and no link of C is in a redex. Even a cut of C with an input e_i is simply not reduced during the replay.
- *End.* M_n = ✠₀ is a single link, so δ_n = ✠₀ and M_n^ē = ⟨⊲✠ ē⟩, **with ē in its original order**.
- *No intermediate ✠₀.* The construction does not need it, because the carrier is tracked at every step. It does hold: by the corollary to Lemma C, δ_j is not closed for j < n. So ē is never stranded on a daimon that ρ has stopped touching.
- *Relation to the paper*: this is Prop 125–128 with a context C added and the output order handled.

**Lemma M (mediation)** [derived].
- Statement: let N be a net and 𝒦 a set of its cut links. N^𝒦 replaces each ⟨x, y⟩ ∈ 𝒦 by ⟨x, a⟩ + ⟨⊲✠ a, b⟩ + ⟨b, y⟩ with a, b fresh. If N →* ✠₀ then N^𝒦 →* ✠₀.
- Proof: induction on the length n of ρ : N →ⁿ ✠₀, for all 𝒦 and up to ≈ (Lemma O).
  - n = 0: N = ✠₀ and 𝒦 = ∅.
  - Otherwise ρ's first step eliminates c₀ with redex R₀.
  - **c₀ ∉ 𝒦**: R₀ is unchanged in N^𝒦 (mediation replaces only cut links of 𝒦, and the gluing daimons are the same links). Do the same step and apply the induction hypothesis to M₁ with 𝒦.
  - **c₀ = ⟨x, y⟩ ∈ 𝒦**, with x, y outputs of ℓ_x, ℓ_y:
    - (i) *ℓ_x, ℓ_y distinct daimons.* Glue ⟨x, a⟩ (ℓ_x ≠ mediator), then ⟨b, y⟩ (still distinct from ℓ_y). The result is ≈ M₁^{𝒦∖c₀}.
    - (ii) *ℓ_x = ⟨x₁, x₂ ⊲⊗ x⟩, ℓ_y a daimon.* Glue ⟨b, y⟩, so ℓ_y now has a in place of y (up to order). Then ⟨x, a⟩ is ρ's ⊗/✠ redex up to renaming; perform it. The result is ≈ M₁^{𝒦∖c₀}.
    - (iii) *ℓ_x a ⅋, ℓ_y a daimon*: as (ii), with ρ's partition.
    - (iv) *ℓ_x = ⟨x₁, x₂ ⊲⅋ x⟩, ℓ_y = ⟨y₁, y₂ ⊲⊗ y⟩*, where M₁ has ⟨x₁, y₁⟩ + ⟨x₂, y₂⟩.
      - First ⊗/✠ on ⟨b, y⟩: the mediator becomes ⟨⊲✠ a, b¹, b²⟩ with ⟨y₁, b¹⟩ and ⟨y₂, b²⟩.
      - Then ⅋/✠ on ⟨x, a⟩, splitting the context as {b¹} | {b²}. This gives ⟨x₁, a¹⟩ + ⟨x₂, a²⟩ + ⟨⊲✠ a¹, b¹⟩ + ⟨⊲✠ a², b²⟩.
      - That is exactly M₁^{𝒦′} with 𝒦′ = (𝒦∖c₀) ∪ {⟨x₁,y₁⟩, ⟨x₂,y₂⟩}.
    - Clash cuts and cyclic cuts are not redexes of ρ.
  - In each case the induction hypothesis applies to M₁ (n−1 steps).
- **Corollary M′.** If u ⊥ v (one-conclusion nets) then ✠₂ :: (u ∥ v) →* ✠₀. Indeed ✠₂ :: (u ∥ v) is u :: v with its unique cut mediated (Def 41). This is the case k = 0 of Rem 90's property, which the paper does not prove.

## 2. Bases

- A **literal** is an element of Var. Its **variable** is the pair {X, X⊥}; The involution is read as fixed-point-free [reading].
- ✠_⅋ := ⟨⊲✠ a⟩ + ⟨⊲✠ b⟩ + ⟨a, b ⊲⅋ c⟩ (Rem 86's "z⅋"). ✠⊗′ := ⟨⊲✠ u₁, u₂⟩ + ⟨u₁, u₂ ⊲⊗ q⟩.
- Facts [derived]:
  - (A1) ✠₁ ⊥ ✠₁: one gluing.
  - (A2) ✠⊗′ ⊥ ✠_⅋: ⅋/⊗ gives ⟨a, u₁⟩ + ⟨b, u₂⟩; gluing gives ⟨⊲✠ u₂⟩; gluing gives ✠₀.
- An **orientation** c picks one literal P_c(v) in each variable v. L is **c-positive** if L = P_c(var L).
- **B_c**: ⟦L⟧ = {✠_⅋}⊥ if L is c-positive, {✠_⅋}⊥⊥ otherwise. **1**: every literal ↦ {✠₁}⊥⊥ [text, L902-904].
- **Admissible** bases: for each variable, either both literals ↦ {✠₁}⊥⊥ (type 1), or the variable is oriented as in some B_c (type ⅋). Mixing across variables is allowed. 1 and every B_c are admissible.
- *Def 57 holds* [derived]:
  - One conclusion: {✠_⅋}⊥ is orthogonal to ✠_⅋; {✠_⅋}⊥⊥ is orthogonal to ✠⊗′ ∈ {✠_⅋}⊥ (A2); {✠₁}⊥⊥ is orthogonal to ✠₁ ∈ {✠₁}⊥ (A1). Then apply Rem 45.
  - Inclusion: type ⅋ gives equalities ⟦P⊥⟧ = {✠_⅋}⊥⊥ = ⟦P⟧⊥ and ⟦P⟧ = {✠_⅋}⊥⊥⊥ = ⟦P⊥⟧⊥. So **B_c is exact**.
  - Type 1: ✠₁ ∈ {✠₁}⊥ gives {✠₁}⊥⊥ ⊆ {✠₁}⊥⊥⊥ = {✠₁}⊥.

## 3. Tests and wrapped tests

**Lemma T (shape of tests)** [derived from Def 74, Prop 164, Fig 7, Def 37, Rem 38].
- For a formula A and a choice σ of a side for each ⅋ of A, define the partition Q_σ(A) of A's leaf addresses and its main block M_σ(A):
  - literal: Q = {{ε}}, M = {ε};
  - A₁ ⊗ A₂: Q = (Q₁∖{M₁}) ∪ (Q₂∖{M₂}) ∪ {M₁ ∪ M₂}, M = M₁ ∪ M₂;
  - A₁ ⅋ A₂ with side s: Q = Q₁ ∪ Q₂, M = M_s.
- Let S₀ be A's syntax tree with a unary daimon on each leaf (S₀ |≃ᵃᵗ A).
  - Its switchings are its par-free normal forms (Rem 35). Each ⅋ is switched independently, and by Fig 7 the chosen premise stays attached while the other becomes a new conclusion.
  - So ↑ⁱσS₀ = Q_σ(A), with leaves identified with addresses (Rem 71).
- By Prop 164: **T is a test of A iff T is cut-free, T |≃ᵃᵗ A⊥ and P✠(T) = Q_σ(A) for some σ** (A⊥ has A's tree shape). Hence:
  - A literal: T = ✠₁ (Rem 68: one position, one class).
  - A = A₁ ⅋ A₂: no block meets both sides, so T = (T₁ ∥ T₂) + ⟨T₁(1), T₂(1) ⊲⊗ r⟩ with T_i a test of A_i.
  - A = A₁ ⊗ A₂: T = R + ⟨R(1), R(2) ⊲⅋ r⟩ with R ≈ T₁ ⋈^(D₁,D₂) T₂ (Def 122). Here T_i is a test of A_i and D_i is T_i's daimon on M_{σ_i}(A_i), obtained by splitting the daimon of the block M₁ ∪ M₂.

**Wrapping.**
- For an admissible B and a test T of A, define T^w = T^w_B. At each leaf α whose literal L_α (as written in A) has an oriented variable, rename T's output t_α to a_α inside its daimon D, and:
  - if ⟦L_α⟧ = {✠_⅋}⊥: add ⟨⊲✠ b_α⟩ and ⟨a_α, b_α ⊲⅋ t_α⟩;
  - if ⟦L_α⟧ = {✠_⅋}⊥⊥: put b_α right after a_α in D and add ⟨a_α, b_α ⊲⊗ t_α⟩.
- Type-1 leaves are unchanged.
- T^w is a net with T's arrangement: new positions are fresh, and t_α keeps its role below.
- Wrapping is leafwise, so it commutes with Lemma T:
  - (T₁ ∥ T₂ + ⊗)^w = T₁^w ∥ T₂^w + ⊗;
  - (T₁ ⋈ T₂ + ⅋)^w ≈ T₁^w ⋈^(D₁^w, D₂^w) T₂^w + ⅋.
- For a literal, T^w is ✠₁ (type 1), ✠_⅋ (positive) or ✠⊗′ (negative), up to renaming.

**Lemma W** [derived]. Let B be admissible.
- **(W1)** For every MLL formula A and every test T of A, T^w ∈ ⟦A⟧_B⊥.
- **(W2)** If Γ = A₁, …, A_m, T_i is a test of A_i, and S ∈ ⟦Γ⟧_B, then S ⊥ T₁^w ∥ ⋯ ∥ T_m^w.

*Proof of W1*, by induction on A. Membership in a ⊥ depends only on orthogonality, so it is invariant under ≈ (Lemma O).

**Base.**
- Type 1: ⟦L⟧⊥ = {✠₁}⊥⊥⊥ = {✠₁}⊥ ∋ ✠₁ by (A1).
- Positive: ⟦L⟧⊥ = {✠_⅋}⊥⊥ ∋ ✠_⅋.
- Negative: ⟦L⟧⊥ = {✠_⅋}⊥ ∋ ✠⊗′ by (A2).

**A = A₁ ⅋ A₂.** T^w = (T₁^w ∥ T₂^w) + ⟨r₁, r₂ ⊲⊗ r⟩ with r_i = T_i^w(1).
- ⟦A⟧ = G⊥⊥ with G = {R + ⟨R(1), R(2) ⊲⅋ p⟩ | R ∈ ⟦A₁⟧ ≻ ⟦A₂⟧} (Def 55, 58). Since G⊥⊥⊥ = G⊥, it suffices that T^w ⊥ g for every g ∈ G.
- (a) T^w :: g = T^w + g + ⟨r, p⟩. One ⅋/⊗ step gives T₁^w + T₂^w + R + ⟨r₁, R(1)⟩ + ⟨r₂, R(2)⟩ = R :: (T₁^w ∥ T₂^w) (Def 41).
- (b) #R = 2. By the induction hypothesis T₂^w ∈ ⟦A₂⟧⊥, so every element of ⟦A₂⟧ has one conclusion (Rem 45). And R :: T₁^w ∈ ⟦A₂⟧ by Def 49, since T₁^w ∈ ⟦A₁⟧⊥ by the induction hypothesis.
- (c) By Prop 48, R :: (T₁^w ∥ T₂^w) = (R :: T₁^w) :: T₂^w. Since R :: T₁^w ∈ ⟦A₂⟧ and T₂^w ∈ ⟦A₂⟧⊥, this reduces to ✠₀ (Def 42).
- So T^w ⊥ g.

**A = A₁ ⊗ A₂** (the main case).
- Set T^w ≈ R^w + ⟨R^w(1), R^w(2) ⊲⅋ r⟩ with R^w := T₁^w ⋈^(D₁^w, D₂^w) T₂^w and arrangement (T₁^w(1), T₂^w(1)).
- ⟦A⟧ = H⊥⊥ with H = {S + ⟨S(1), S(2) ⊲⊗ p⟩ | S ∈ ⟦A₁⟧ ∥ ⟦A₂⟧}. It suffices that T^w ⊥ h for every h ∈ H.
- *Step 1 (pointwise).* Let s₁ ∈ ⟦A₁⟧, s₂ ∈ ⟦A₂⟧, and N_i := T_i^w :: s_i. By the induction hypothesis N_i →* ✠₀. Let d̄₂ be the output sequence of D₂^w.
  - By Def 41 and Def 122, R^w :: (s₁ ∥ s₂) = N₁^{d̄₂} + C, where:
    - N₁^{d̄₂} is N₁ with D₁^w replaced by D₁^w ⋈ D₂^w = ⟨⊲✠ d̄₁ · d̄₂⟩;
    - C := N₂ − D₂^w, which contains T₂^w's other links, s₂ and the cut ⟨T₂^w(1), s₂(1)⟩.
  - The positions d̄₂ are inputs of links of C (T₂^w's syntax or wrap links, or that cut) and are fresh for any reduction of N₁.
  - The reduction of R^w :: (s₁ ∥ s₂): take any ρ : N₁ →* ✠₀ and replay it by Lemma R, with carrier D₁^w and ē = d̄₂. This gives R^w :: (s₁ ∥ s₂) →* ⟨⊲✠ d̄₂⟩ + C.
  - ⟨⊲✠ d̄₂⟩ + C = D₂^w + (N₂ − D₂^w) = N₂ **exactly**: D₂ is restored because ē keeps its order (Lemma R, End).
  - Then continue with a reduction N₂ →* ✠₀.
- *Step 2.* R^w ∈ (⟦A₁⟧ ∥⁻ ⟦A₂⟧)⊥ = ((⟦A₁⟧ ∥⁻ ⟦A₂⟧)⊥⊥)⊥ = (⟦A₁⟧ ∥ ⟦A₂⟧)⊥ (Def 49). So R^w ⊥ S for every S ∈ ⟦A₁⟧ ∥ ⟦A₂⟧, and #S = 2 (Rem 45).
- *Step 3.* For h = S + ⟨S(1), S(2) ⊲⊗ p⟩: one ⅋/⊗ step on ⟨r, p⟩ turns T^w :: h into R^w + S + ⟨R^w(1), S(1)⟩ + ⟨R^w(2), S(2)⟩ = R^w :: S, which reduces to ✠₀ by Step 2. ∎ W1

*Proof of W2.*
- Prop 54 gives ⟦Γ⟧ = ⟦A₁⟧ ≻ (⟦A₂⟧ ≻ (⋯ ≻ ⟦A_m⟧)).
- Def 49, applied with T_i^w ∈ ⟦A_i⟧⊥ (W1), gives: S :: T₁^w ∈ ⟦A₂, …, A_m⟧; …; (⋯(S :: T₁^w)⋯) :: T_{m−1}^w ∈ ⟦A_m⟧; and then the last interaction with T_m^w reduces to ✠₀.
- By Prop 48 (#S = m), that net is S :: (T₁^w ∥ ⋯ ∥ T_m^w). ∎

## 4. The direction (⇒): adequacy for B_c

- [text] Rem 89 is stated (L931) and proved nowhere. E.3 proves Thm 64 for approximable bases only.
- **Prop A** [derived]: let B satisfy ⟦L⊥⟧_B = ⟦L⟧_B⊥ for every literal L (every B_c does). If S represents an MLL proof π of Γ with atomic axioms, then S ∈ ⟦Γ⟧_B.
  - The hypothesis holds when S is cut-free, S |≃ᵃᵗ Γ and S ⊢MLL Γ: the daimon outputs are labelled by variables, so the axioms are atomic.
- The proof is by induction on π, following E.3:
  - **Axiom ⊢ L, L⊥**, represented by ✠₂ (Fig 8). For u ∈ ⟦L⟧⊥ and v ∈ ⟦L⊥⟧⊥ = ⟦L⟧⊥⊥ = ⟦L⟧ we have u ⊥ v. So ✠₂ :: (u ∥ v) = (✠₂ :: u) :: v →* ✠₀ (Cor M′, Prop 48). Hence ✠₂ :: u ∈ ⟦L⊥⟧⊥⊥ = ⟦L⊥⟧, and ✠₂ ∈ ⟦L⟧ ≻ ⟦L⊥⟧ (Def 49; #✠₂ = 2 ≥ 1). The order L⊥, L is symmetric, using ⟦L⊥⟧⊥ = ⟦L⟧.
  - **⅋ and ⊗**: IND·1 and IND·2 of E.3 (L2276-2293) verbatim. They use only Def 49, 55, Prop 48 and Prop 121, with no hypothesis on B [reading]. Their final step, from pointwise testers γ ∥ δ to the closure, is the density argument of Prop 54's proof.
  - **Exchange.** E.3 omits this case, and E.3 and Fig 8 put the main formula at different ends. Suppose S₀ ∈ ⟦Δ₁, A, B, Δ₂⟧ and S′ is S₀ with the two adjacent conclusions swapped in the arrangement.
    - Unfold Def 49 along a right bracketing (Prop 54).
    - The net obtained by cutting S′ successively with testers t̄ (for Δ₁), then β ∈ ⟦B⟧⊥, then α ∈ ⟦A⟧⊥ is the same hypergraph, with the same remaining arrangement, as the net obtained by cutting S₀ with t̄, then α, then β (Def 41).
    - The latter is in ⟦Δ₂⟧, or reduces to ✠₀ against the last tester if Δ₂ = ∅, because S₀ ∈ ⟦Δ₁, A, B, Δ₂⟧. So S′ ∈ ⟦Δ₁, B, A, Δ₂⟧.
  - **Cut**: IND·3 holds for every basis (Rem 59). It is not needed for cut-free S.
- Membership in 1: Thm 64, since 1 is approximable and an MLL proof is an MLL✠ proof (Def 31).

## 5. Theorem Z (final form)

**Setting.**
- Γ = A₁, …, A_m is an MLL sequent with n leaf occurrences and k⊗ occurrences of ⊗. Lit(Γ) is the set of literals occurring in Γ.
- 𝒞 is a set of orientations such that:
  - **(C1)** every L ∈ Lit(Γ) is c-positive for some c ∈ 𝒞;
  - **(C2)** for all L, L′ ∈ Lit(Γ) with var L ≠ var L′, both are c-positive for some c ∈ 𝒞.
- All 2^{#var} orientations work. For one variable, the two orientations work.

**Theorem Z** [derived]. If **n = 2(k⊗+1)**, then for every **cut-free** net S with **S |≃ᵃᵗ Γ**:

  S ⊢MLL Γ  ⟺  S ∈ ⟦Γ⟧₁ and S ∈ ⟦Γ⟧_{B_c} for every c ∈ 𝒞.

- (⇒) holds for every Γ and every orientation (§4).
- If n < 2(k⊗+1), both sides are false: steps 2 and 4 below force a unary daimon, and an MLL proof net has exactly k⊗+1 binary daimons.
- If n > 2(k⊗+1), (⇐) fails (Prop Z′).

**Role of each basis:**
- 1 gives MLL✠ correctness, hence k⊗+1 daimons (steps 1–2).
- An orientation making L positive (C1) forbids unary daimons on L-leaves (step 4), and binary daimons {L, L} (step 6).
- An orientation making L and L′ positive (C2) forbids binary daimons {L, L′} with var L ≠ var L′ (step 6).
- Dual pairs {L, L⊥} are never refuted (⇒).

**Proof of (⇐).**

**Step 1.** S ⊢MLL✠ Γ.
- Prop 83 gives S |≃ Γ. Prop 82 then applies with the approximable basis 1; this is the argument of G.5, L2997-3004.
- Since Prop 82's own proof is a sketch, here is an independent route. Lemma W with B = 1 (where T^w = T) and W2 give S ⊥ T₁ ∥ ⋯ ∥ T_m for all tests. That is orthogonality to tests(A₁) ∥ ⋯ ∥ tests(A_m), because pointwise testers suffice: X⊥⊥⊥ = X⊥, with Prop 48 as in Prop 54's proof. Thm 76 then gives S ⊢MLL✠ Γ.

**Step 2 (count).**
- S has no closed daimon. A ✠-rule with empty conclusion has no premise and no formula on which ⊗, ⅋, cut or ex could act, so it could only be a whole proof of the empty sequent (Fig 8); here n ≥ 2.
- The daimon outputs are exactly the n leaves: by target-disjointness and target-surjectivity, and because daimons are the only initial links (L266, Rem 68).
- A switching σS has m + k⅋ conclusions: each switching step adds one conclusion (Fig 7, Rem 35). Since n − m = k⊗ + k⅋, this is n − k⊗. By Rem 38 these give n − k⊗ non-empty blocks.
- By Thm 40, G(P✠(S), ↑ⁱσS) is a tree with n edges (Def 36), so it has n + 1 vertices. Hence **|P✠(S)| = k⊗ + 1**.

**Step 3 (address invariant).**
- Fix c ∈ 𝒞, a switching of each A_i, the tests T_i, and W := T₁^w ∥ ⋯ ∥ T_m^w wrapped for B_c. By W2, S ⊥ W, so some reduction S :: W →* ✠₀ exists.
- Addresses:
  - At a non-leaf address α of A_i, S has a ⊗/⅋ link with output u_α, and T_i^w has the dual link with output w_α (same premise order).
  - At a leaf address α, S has a daimon output u_α, and w_α = t_α is the output of the wrap link (every variable is oriented in B_c).
- **(I)** Along every reduction of S :: W, every cut is either an address cut ⟨u_α, w_α⟩ or a cut between two daimon outputs. The links of S and W at and above α are untouched until the address cut at α is created.
  - Proof: the initial cuts are the root address cuts. ⅋/⊗ applies only to non-leaf address cuts and creates the address cuts of the two children.
  - ⅋/✠ and ⊗/✠ need a daimon output, which an address cut has only at a leaf. There they create ⟨a_α, x¹⟩ and ⟨b_α, x²⟩, both between daimon outputs. Gluing creates no cut.
- Consequences:
  - **(I1)** A daimon d of S is in no redex before an address cut at one of its leaves is eliminated.
  - **(I2)** A unary wrap daimon ⟨⊲✠ b_α⟩ is in no redex before the ⅋/✠ step at α. After that step its only output is in the cut ⟨b_α, x²⟩.
  - **(I3)** In a reduction to ✠₀, every ⅋-wrap is consumed, which needs a cut on t_α. By (I) the only such cut is the address cut at α. So that cut is created and then eliminated by ⅋/✠, the only rule for a ⅋/✠ cut.

**Step 4 (no unary daimon).**
- Suppose d = ⟨⊲✠ x⟩ is a daimon of S, with x labelled L. Take c with L c-positive (C1), and let ρ be any reduction of S :: W to ✠₀.
- By (I3) and (I1), ρ contains the ⅋/✠ step at x, applied to d itself with empty context. It produces ⟨a_x, x¹⟩ + ⟨b_x, x²⟩ + ⟨⊲✠ x¹⟩ + ⟨⊲✠ x²⟩.
- With (I2), the reduct contains the trap ⟨⊲✠ x²⟩, ⟨⊲✠ b_x⟩, ⟨b_x, x²⟩, plus the further link ⟨⊲✠ x¹⟩. By Lemma K it cannot reach ✠₀. Contradiction.
- So S ∉ ⟦Γ⟧_{B_c}, against the hypothesis. Hence **S has no unary daimon.**

**Step 5.** k⊗+1 daimons, each of arity ≥ 2, with arities summing to n = 2(k⊗+1): **all daimons are binary.**

**Step 6 (dual labels).**
- Suppose d = ⟨⊲✠ x, y⟩ (either order) has non-dual labels L_x, L_y. Take c with both c-positive: by (C1) if L_x = L_y, by (C2) if their variables differ. Same variable and non-dual means equal, so these are all the cases.
- Let ρ be any reduction to ✠₀. By (I3) it contains the ⅋/✠ steps at x and at y. By (I1), d is intact until the first of them; say it is at x (the other case is symmetric). The context {y} is split:
  - **(B) y goes with x¹.** Trap ⟨⊲✠ x²⟩, ⟨⊲✠ b_x⟩, with the further link ⟨⊲✠ x¹, y⟩.
  - **(A) y goes with x².** We get ⟨⊲✠ x¹⟩ and δ = ⟨⊲✠ x², y⟩. The outputs of δ are x² (cut with the unary b_x, by (I2)) and y (only its address cut, by (I)). So the next step involving δ is one of:
    - **(A1)** the gluing ⟨b_x, x²⟩, leaving ⟨⊲✠ y⟩. This is intact until the ⅋/✠ step at y, which gives the trap ⟨⊲✠ y²⟩, ⟨⊲✠ b_y⟩ with the further link ⟨⊲✠ y¹⟩.
    - **(A2)** the ⅋/✠ step at y on δ, with context {x²}. Either ⟨⊲✠ y¹, x²⟩ + ⟨⊲✠ y²⟩, a trap at y²; or ⟨⊲✠ y¹⟩ + ⟨⊲✠ y², x²⟩, a trap with r = 2 (b_y and b_x). The further link is ⟨⊲✠ y¹(, x²)⟩.
  - One of these steps must occur, since ρ eliminates ⟨b_x, x²⟩.
- Every case contradicts Lemma K. So S ∉ ⟦Γ⟧_{B_c}, a contradiction. Hence **every daimon is ⟨⊲✠⟩ on L, L⊥.**

**Step 7.**
- By Step 1, S represents an MLL✠ proof π. By Fig 8, the ✠-rules of π correspond to the daimons of S, with the labels of their outputs as conclusions. These labels are forced by the syntactic forest (Def 66, Rem 68).
- So every ✠-rule introduces L, L⊥, which is "shape A, A⊥" (Def 31). Hence **S ⊢MLL Γ**. ∎

## 6. Obstruction at positive defect

**Prop Z′** [derived]. Let X, Y be variables (possibly equal), Γ₀ = X, X⊥, Y, Y⊥ (n = 4, k⊗ = 0, defect 2) and ✠₄ = ⟨⊲✠ p₁, p₂, p₃, p₄⟩. Then:
- ✠₄ is cut-free and ✠₄ |≃ᵃᵗ Γ₀;
- ✠₄ ∈ ⟦Γ₀⟧₁, and ✠₄ ∈ ⟦Γ₀⟧_B for **every exact basis B**, hence for every B_c;
- but ✠₄ ⊬MLL Γ₀.

So for every 𝒞 the right-hand side of Theorem Z holds while the left fails: the hypothesis n = 2(k⊗+1) cannot be dropped.

Proof:
- **Basis 1**: Thm 64, since ✠₄ represents the one-rule MLL✠ proof (Fig 8).
- **Exact B**:
  - Unfold Def 49 with Prop 54. It suffices that, for t₁ ∈ ⟦X⟧⊥, t₂ ∈ ⟦X⊥⟧⊥, t₃ ∈ ⟦Y⟧⊥ and t₄ ∈ ⟦Y⊥⟧⊥, the net (((✠₄ :: t₁) :: t₂) :: t₃) :: t₄ = ✠₄ + Σ t_i + Σ ⟨p_i, t_i(1)⟩ reduces to ✠₀.
  - Exactness gives t₂ ∈ ⟦X⟧, hence t₁ ⊥ t₂; similarly t₃ ⊥ t₄.
  - By Lemma M, (t₁ :: t₂) mediated by ⟨⊲✠ p₁, p₂⟩ reduces to ✠₀.
  - By Lemma R, with ē = (p₃, p₄) carried by ⟨⊲✠ p₁, p₂⟩ and C = t₃ + t₄ + ⟨p₃, t₃(1)⟩ + ⟨p₄, t₄(1)⟩, the net reduces to ⟨⊲✠ p₃, p₄⟩ + C = ✠₂ :: (t₃ ∥ t₄).
  - That reduces to ✠₀ by Cor M′.
- **Not MLL**: ✠₄ has no connective link, so every proof it represents is one 4-formula ✠-rule (plus ex). That is not of the shape A, A⊥ (Def 31). ∎
- Combining Lemmas M and R in the same way gives Rem 90's property for every k, by induction on k.

## 7. A conservation law: no odd degrees in RST's conflict sector

**Lemma (conservation)** [derived]. Let `S` be an MLL✠ proof net on `Γ` (so `S ∈ ⟦Γ⟧₁`, with
`k⊗ + 1` daimons), `c` an orientation, and `W` a wrapped Danos–Regnier test of `Γ` for `B_c` (§3).
If `S :: W →* ✠₀`, then `Γ` has as many `c`-positive leaves (`⅋`-wrapped) as `c`-negative ones
(`⊗`-wrapped).
- *Proof.* Count `Φ = #daimons − #cuts`.
  - Steps (Fig 3–4): gluing and `⅋/✠` keep `Φ`; `⅋/⊗` and `⊗/✠` lower it by 1.
  - Steps in a reduction to `✠₀`: by the address invariant of §5, Step 3, there are exactly
    `n − m` steps of type `⅋/⊗` (one per non-leaf address) and exactly one `⊗/✠` per
    `⊗`-wrapped leaf.
  - At the start: `Φ₀ = (k⊗ + 1) + (n − k⊗) + #⅋ − m`, counting the daimons of `S`, the test's
    blocks and the unary daimons of the `⅋`-wraps, less the `m` root cuts. At the end, `✠₀` gives
    `Φ = 1`.
  - So `n + 1 + #⅋ − m − (n − m) − #⊗ = 1`, that is `#⅋ = #⊗`.
- By Lemma W, `W ∈ ⟦Γ⟧⊥_{B_c}`, so `S ∈ ⟦Γ⟧_{B_c}` gives a reduction `S :: W →* ✠₀` and, with
  it, **one equation per orientation**: `Γ` has as many `c`-positive leaves as `c`-negative ones.
  In charges, `Σᵢ εᵢ(c) qᵢ = 0`, where `qᵢ = #Xᵢ − #Xᵢ⊥` and `εᵢ(c) = ±1` records which literal of
  `Xᵢ` is `c`-positive. Hence:
  - **If `n` is odd, `S ∉ ⟦Γ⟧_{B_c}` for every orientation `c`.** The equation makes `n` even, and
    the degree `n − 2(k⊗ + 1)` has the parity of `n`. One orientation is enough for this.
  - **Balance per variable needs more than one orientation.** If `S ∈ ⟦Γ⟧_{B_c}` for every
    orientation `c`, flipping one variable subtracts two equations, so every `qᵢ = 0`. (C1) and
    (C2) alone do not give it: with four variables, the orientations making exactly two of the
    `Xᵢ` positive satisfy (C1) and (C2), and `q = (1, 1, 1, 1)` satisfies all their equations.
- **The sector meant.** RST's conflict sector is here the set of MLL✠ proof nets `S` on `Γ` with
  `S ∈ ⟦Γ⟧_{B_c}` for every `c` in a family satisfying (C1) and (C2), as in Theorem Z. Every daimon
  there has at least two outputs: none is unary (step 4 of §5, by (C1)), and none is empty, as a
  proof net's switchings are connected. So the degree is at least 0, and by the parity it is even.
- **Every nonnegative even degree is inhabited there** [derived]: `✠_{2k+2}` on `k + 1` dual
  pairs, by Lemmas M and R (Rem 90's property, §6). So the inhabited degrees are exactly the
  nonnegative even ones.
- [computed] For each orientation separately, no net with `#⅋ ≠ #⊗` passed: 260 162
  net–orientation pairs at `n = 3`, 81 128 at `n = 4`, 25 608 at `n = 5` and 7 306 at `n = 6`.

**The two sectors differ in a precise way.**
- RST's conflict sector inhabits exactly the nonnegative even degrees [derived, above].
- In #58's localised stellar model, every degree `d ≥ 0` is the degree of some sequent with a
  sign-tested arrow, and no negative degree is: `LocalisedStellar.signTestedHom_degree_iff`, in Lean
  on `main` since #408, under `hMGU`. It is existential over sequents: it does not say that every
  sequent of nonnegative defect has a sign-tested arrow.
- The law is RST's linearity: reduction conserves `#daimons − #cuts` up to the `⊗` steps. In the
  stellar model, a variable occurring once in a star (a lone leaf) takes or gives any value without
  being matched.
- **Odd degrees in the stellar model need an unbalanced variable** [derived, elementary]. If every
  variable occurs exactly twice, every star has even arity, so every degree is even. That is not
  sign balance: in `[+u(x), −v(x), −w(y), −z(y)]` on `⊢ X, X⊥, Y⊥, Y⊥` the variable `y` is
  negative twice. Balance per variable means one positive and one negative occurrence of each
  variable, or more generally as many of each sign; it also gives even arity.
- **Positive degrees do not need non-linear occurrences.** The fused-wires star
  `[+0(x), −1(x), +2(y), −3(y)]` on `⊢ Xᵢ, Xᵢ⊥, Xⱼ, Xⱼ⊥` (`LocalisedStellar.FusedWires`, #404)
  has degree 2 with each variable once of each sign, and it passes the sign test
  (`fusedStar_signTest`, layer 15b, PR #406). So odd degrees force a variable whose two signs occur
  unequally often, while positive even degrees can come from fusing balanced classes into one star.
- [computed] At `n = 6`, nets whose daimons are not balanced one by one, only the whole sequent,
  pass every enumerated wrapped test. Lemma W gives necessary tests, not a characterisation of
  `⟦Γ⟧_{B_c}` at positive defect, so whether these nets lie in the sector is open. Nothing is
  inferred here about inclusion between RST's sector and the stellar model's.
- What both models share is degree 0.

## 8. Status

- **Complete**, modulo the paper's appendix proofs of Prop 48, 51, 54, Thm 64 (E.3), Prop 83
  (G.4), Prop 164 (F.3) and Thm 76 (F.4), and the imported Thm 40.
- Supplied here because the paper is silent or sketchy:
  - Lemma O (output order and cut orientation);
  - Lemma R (Prop 125–128 with a context, order-exact);
  - Lemma M and Prop Z′ (Rem 90);
  - Prop A (Rem 89 for atomic MLL proofs and exact bases);
  - the exchange case of E.3;
  - an alternative to Prop 82's sketch.
- [computed] Consistent with exhaustive local checks: 0 exceptions, over 204 042 nets at `n = 4`
  and 23 980 at `n = 6`.
- **Not a Lean theorem.** Nothing here is formalised, and formalising Theorem Z is not planned as a
  prerequisite.
