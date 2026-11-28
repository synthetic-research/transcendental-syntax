# Agent IF (P3, review 32): infinite formation and internal completeness for N = μX. 1 + X in R_c⁺

**Labels**
- [hand: IF]: my argument.
- [hand: X] or [verified: X]: another agent's result. I say whether I re-derived it.
- [computed: cN]: my scripts. Bounds and overflow are in §4 and in each output.
- [published: …]: read on my own render, with the page.
- [Lean: …]: read in d2-reading.
- [hypothesis]: a conjecture.

**Setting of every result, unless stated otherwise**
- **The regime.** R_c⁺ as fixed in TFa's brief: typed duality, 𝒰_c with nested sorts, H3_c with bundles, P_sh, VH's repairs, interface tests, blank stars and pads.
- **One supplied extension, (S-N).** The sort N with fresh constructors z (nullary) and s (unary), N-sorted variables and sorted constructors. Z2 (no variable of an uninhabited sort) is automatic, because every sort used here is inhabited. This is H's N inside the nested sorts, and it is the same item as IK's (S-N1).
- **More sorts, supplied the same way** (§1.7–1.8): N + N, N × N, 2 × N, and the list sort L2 = μX. 1 + 2 × X with nil and cons.
- **Location and points.** L = {ℓ}. A point is P_t = [−ℓ(t)]. ⟦t⟧ is the set of closed instances of t: ⟦sⁿ(z)⟧ = {n}, and ⟦sⁿ(y)⟧ = ↑n := {m ≥ n}.
- **Tests.** (G, k) is a set of consumers [+ℓ(g)], g ∈ G, with pairwise non-unifiable guards, plus k blank stars. A set is *realisable* if it is ⟦G⟧ for some finite such G.
- **Behaviours over τ.** 𝔅_τ = {X ⊆ T_τ : X = X^⊥⊥}, with points taken up to renaming.
  - It is a complete lattice: meets are ∩, joins are (⋃)^⊥⊥, the bottom is ∅ = ∅^⊥⊥, and the top is T_τ.
  - U_X := ⋃_{x∈X} ⟦x⟧.
- **Equality** is ≃_c, TFa's. On points it is equality of instance sets (Theorem 1 with singleton guards).
- **The broader class.** Candidates are arbitrary typed constellations at L. Biorthogonals and φ are defined by orthogonality alone, and the category of determinate arrows is never presupposed.

## 0. Answers in brief

### F, infinite formation
**F1, the carrier: fixed.**
- N with z and s; Z2; L = {ℓ : N}; the lattice 𝔅_N.
- φ(X) := ({P_z} ∪ s(X))^⊥⊥.
- φ is TFa's generated sum 1 + X, transported along fold = [z, s]. Fold preserves instance sets and realisable sets.
- Its formula: φ(X) = {z} ∪ s(X) ∪ (Var_N iff U_X = ℕ).
- Supplied, as the finite sorts' constructors were: the sort, z, s, sorted constructors, Z2, and the presentation fold.

**F2, Kleene in closed form: theorem.**
- φ preserves all non-empty joins. This is Pavaux's Prop 25 analogue.
- φⁿ(∅) = {0, …, n−1}.
- (⋃φⁿ(∅))^⊥⊥ = Bas_N^⊥⊥ = T_N = lfp φ.
- T_N is the only fixed point of φ in 𝔅_N, and even its only pre-fixed point.

**F3, Theorem 30 and Prop 34: SC's two findings are proved. The analogue of Theorem 30 is false, and the break is located.**
- **The hypotheses.** Under the natural mapping, every hypothesis holds on both chains:
  - a single-star point has one slice;
  - regularity is read through correct diagrams;
  - incarnation is the identity on points.
- **From ∅** the conclusion fails: ⋃φⁿ(∅) = Bas_N, and its closure adds exactly the points sⁿ(y), n ≥ 0.
- **From {v}** it holds:
  - φⁿ({v}) = {0..n−1} ∪ {v, …, sⁿ(v)};
  - this matches Pavaux's φⁿ(✠) member by member, under v ↦ ✠;
  - the union T_N is a behaviour.
- **The exact R_c⁺ replacement (a tail criterion).** For an increasing chain in 𝔅_N, the union is a behaviour iff every tail ↑m that lies in the union's support, and contains some member's instance set, already lies in the support of some single stage.
- **Pavaux's proof (arXiv pp. 39–41).**
  - Lemmas 90–92 have counterparts. The blank-star tests give V_{A^⊥⊥} = V_A.
  - It breaks at its two refutation devices:
    - ✠-padding: R_c⁺'s observational preorder on points is ≃_c, so there is no ≼-top;
    - infinite chattering: at the interface, a point–test union has at most 1 + k classes, so nothing diverges.
- **Chattering is matched outside the interface.**
  - The cyclic tests T_m at {ℓ, q, q′}, with q, q′ : 2, pass every closed numeral. They fail sʲ(v) exactly when j ≤ m, with infinitely many classes [computed on three executors].
  - So at that location, among the points [−ℓ(t)], Bas_N^⊥⊥ = Bas_N, and the chain from ∅ needs no closure. The price is G1.
- **v and ✠, reconciled.**
  - v takes ✠'s place on the member side: the "∪ {✠}" of sums, the Kleene seed, and partial data.
  - It does not take ✠'s order role: ✠ is the bottom of the lattice, belongs to every behaviour, and is the ≼-top.
  - The watershed is Locus Solum's (34): in ludics principal behaviours are ≼-cones over ✠; in R_c⁺ they are ≃_c-classes.

**F4: theorems.**
- lfp = gfp = T_N in 𝔅_N. *Precision:* this is not true in the lattice of all behaviours at L.
- ν with finite terms: ν = μ for N, since there is no d_ω. Patterns with no base case (νX. 2 × X, μX. 2 × X, Pavaux's List′) give uninhabited sorts, so they are the empty type.
- μX.X = ∅^⊥⊥ = ⟦0⟧ in both theories: {✠} in ludics, ∅ in R_c⁺.
  - In R_c⁺ it is ET's empty type.
  - In ET's supplied extension it is the strict initial object.

**F5, beyond N: theorems.**
- **Lists over 2.**
  - Kleene's closed form holds.
  - From ∅, the closure adds exactly the open-ended spines, the analogue of Pavaux's ✠-ended lists.
  - From {w}, no closure is needed.
- **N + N.** G1, the co-points, exact biorthogonals, and TFa's sum formula for all G, H ∈ 𝔅_N.

### IC, internal completeness
- **IC1: theorem.**
  - Bas_N^⊥⊥ = T_N, with the generic and partial points.
  - Every member of every non-empty X^⊥⊥ is a single-star point.
- **IC2: theorem.**
  - The co-points of N are ∅ and the exhaustive splits D_m = {z, …, s^{m−1}(z), s^m(y)}, one for each m ≥ 0, with D_0 = ε.
  - Up to ≃_c there are two: ∅ and ε.
- **IC3: theorem.**
  - TFa's Theorem 2 formula holds for every set of N-points, infinite ones included.
  - **General criterion:** the formula holds for all sets at a sort τ iff no term of T_τ repeats a variable of an infinite sort, iff every V ∖ ⟦t⟧ is realisable.
  - It holds for N, N + N, 2 × N, L2 and every finite sort. It fails for N × N, lists over N and trees.
- **IC4, N × N.**
  - (a) SC's counterexample: theorem.
  - (b) The exact biorthogonal: theorem, by an explicit escape criterion for correlated points.
  - (c) Internal completeness for the type survives: G1, IC5, the co-points (with linear guards only), Terui's form, and "member iff exhaustive".
  - Three things fail:
    - the instance-set description of the sub-behaviours generated by infinite sets;
    - TFa's (×) formula for infinite components;
    - the Theorem 30 analogue, even from the generic seed.
- **IC5: theorem.**
  - ClosedPts(X^⊥⊥) = X for every set X of numerals.
  - More generally, ClosedPts(X^⊥⊥) = ClosedPts(X) for every set of points of every sort, N × N included.
- **IC6: obstruction confirmed.**
  - Locus Solum's Theorem 11 superposes possibly infinitely many counter-designs, using infinite directories. R00's universe has finite support.
  - The cost: as the sum of its points, N's closure adds the generic points of every cofinite sub-sum.

### Conservativity
Unchanged:
- verdicts and ≃_c on the finite types and on R00 constellations;
- M_c^gen ≃ FinSet_{≠∅}.

This is by hand, and computed: 0 differences in 440 cases. The only changes to the regime are the supplied sorts and constructors.

### IK's relay (issuecomment-7238107856)
- Items 1–3 are confirmed independently, by my own proofs and computations.
- Item 4 (T_fix) does not affect my verdicts: every cyclic verdict here is decided on two executors.
- Item 5 is not used.

## 1. Results

### 1.1 Base lemmas at infinite sorts [hand: IF; computed: c1]
**Lemma A.** At every sort built from 1, N, + and ×, and at L2:
- (i) every term has a closed instance;
- (ii) two terms renamed apart unify iff their instance sets meet;
- (iii) T_τ is closed under mgus.

*Proof:* TFa's proof, with N's clauses added. s(t) = s(t′) decomposes at sort N, and z = s(t) clashes. The occurs check fails exactly on empty intersections, for example pair(x, s(x)) against pair(y, y). This is the same as IK §1.0.

**Lemmas B and C** (TFa) are structural, and I re-derived them:
- **B:** a typed interface test that some point passes is (G, k) up to pads, with #classes = [G = ∅, or t meets ⟦G⟧] + k.
- **C:** anything that passes ∅ and ε is a point.

**Theorem 1 at infinite sorts.** P_t ⊥_c (G, k) iff one of:
- G = ∅ and k = 0;
- G ≠ ∅, k = 0 and ⟦t⟧ ∩ ⟦G⟧ ≠ ∅;
- G ≠ ∅, k = 1 and ⟦t⟧ ∩ ⟦G⟧ = ∅.

No point passes any other typed test at L.

[computed: c1, on executors A and B, and also C for N]
- Pairs per executor: N 2,010; N×N 24,180; N+N 3,036; L2 920.
- Results: 0 mismatches and 0 overflow.
- No point passes any malformed test: a − ray, two + rays in one star, a mixed star, unifiable guards, or an ill-typed payload.
- The predictions are computed by matching closed values in a window, with no unification.

**Lemma R_N.** The realisable subsets of ℕ are exactly the non-empty finite and cofinite sets. A split is exhaustive iff it is some D_m. This is IK's split lemma.

**The observational preorder** (new). Write t ≼ t′ when every test that t passes is passed by t′. At every sort:
- on points, t ≼ t′ iff ⟦t⟧ = ⟦t′⟧, using the tests ({c}, 0) and ({c}, 1);
- by Lemma C, no constellation at L is ≼-above a point without being ≃_c to it.

### 1.2 IC1 and IC2: the members and co-points of N [hand: IF]
- **G1 and IC5.** Bas_N^⊥⊥ = T_N. This is Theorem 2_N (§1.3) with U = ℕ, since every term has a closed instance. Members of a non-empty X^⊥⊥ are points, by Lemma C, since ∅ and ε lie in X^⊥.
  - [computed: c2(b)] Bas = 0..6, as deep as every guard: the biorthogonal is all 11 candidate points and none of the 6 non-point candidates, on A and B.
  - SC's n_check, rerun from a copy, is byte-identical apart from timing.
- **The co-points.** A test that every point passes has k = 0, and either G = ∅ or ⟦G⟧ = ℕ (Lemma B). By Lemma R_N, the second kind are exactly the D_m.
  - D_m ≃_c ε, by VH's η-ref [verified: VH; H's 145 ε_N tests].
  - ∅ ≄_c ε: the observer [] separates them.

### 1.3 IC3: Theorem 2 at N, and when it is exact [hand: IF]
**Theorem 2_N.** For every set X ⊆ T_N, finite or infinite:

X^⊥⊥ = {P_t : ⟦x⟧ ⊆ ⟦t⟧ ⊆ U_X for some x ∈ X}.

*Proof.*
- By Theorem 1, X^⊥ is {∅} ∪ {(G, 0) : ⟦G⟧ meets every ⟦x⟧} ∪ {(G, 1) : G ≠ ∅, ⟦G⟧ ∩ U_X = ∅}.
- A point passes every (G, 1) in X^⊥ iff ⟦t⟧ ⊆ U_X, because singletons are realisable.
- It passes every (G, 0) in X^⊥ iff some ⟦x⟧ ⊆ ⟦t⟧. Otherwise Y = ℕ ∖ ⟦t⟧ is realisable (it is [0, m) or ℕ ∖ {m}), non-empty, and meets every ⟦x⟧, and t fails (Y, 0). ∎
- This confirms SC [verified: SC], who corrected TFa's "needs finite V_τ".
- [computed: c3, c2(d)] Random finite X, on A and B: 0 mismatches.

**The exactness theorem.** Take a sort τ with a finite signature, every sort inhabited, and Z2. These are equivalent:
- (i) Theorem 2's formula holds for every set of τ-points;
- (ii) for every t, V_τ ∖ ⟦t⟧ is empty or realisable;
- (iii) no term of T_τ has a variable of an infinite sort at two positions.

For a finite X the formula holds at every sort.

*Proof.*
- **(ii) ⇒ (i)** is the proof for N.
- **(i) ⇒ (ii).** Suppose V ∖ ⟦t⟧ is non-empty and not realisable. Take X = {the closed points outside ⟦t⟧} ∪ {a generic w}. Every realisable transversal contains V ∖ ⟦t⟧, so it meets ⟦t⟧. Then t ∈ X^⊥⊥, though no ⟦x⟧ ⊆ ⟦t⟧.
- **(iii) ⇒ (ii).**
  - The complement of a linear term is a finite disjoint union of linear patterns: induct on the first position of difference, using finitely many constructors per sort.
  - Sharing of finite-sort variables expands into finitely many linear terms.
  - Intersections of linear patterns are linear patterns.
- **(ii) ⇒ (iii), by Ramsey.**
  - Let x : σ, with V_σ infinite, occur at positions p₁ ≠ p₂ of t. Suppose V ∖ ⟦t⟧ = ⋃_{m≤k} ⟦u_m⟧.
  - Ground t's other variables, and rename the occurrence at p₂ to x′. The instances w(c, d) with c ≠ d avoid ⟦t⟧, and the w(c, c) lie in it.
  - Each ⟦u_m⟧ meets this plane in the instance set of one pair term (a₁, a₂), its mgu. That set avoids the diagonal. So V_σ² minus the diagonal would be a finite union of such sets.
  - Colour the pairs i < j of a sequence of distinct values c₁, c₂, … by a covering m. Ramsey's theorem gives an infinite homogeneous set H.
  - Matching determines the substitution on vars(a₁) from c_i alone, and on vars(a₂) from c_j alone. On the shared variables these agree for all i < j in H, so they are constant on H.
  - Hence (c_h, c_h) ∈ ⟦(a₁, a₂)⟧ for every h in H after its least element. Contradiction. ∎

**Classification.**
- Exact: N, N + N, 1 + N, 2 × N, L2, and every finite sort.
- Not exact: N × N (pair(x, x)), lists over N (cons(x, cons(x, w))) and binary trees (node(w, w)).
- IK's Lemma L is a corollary. If a pattern P of an exhaustive disjoint family repeated an infinite-sort variable, the other patterns would realise V ∖ ⟦P⟧.

### 1.4 F1–F2: the carrier, φ and Kleene [hand: IF; computed: c2]
**Fold.** fold = [z, s] : T_{1+N} → T_N sends inl ⋆ and inl(x : 1) to z, inr(t) to s(t), and w to y.
- It is a bijection on closed values that maps instance sets to instance sets, and realisable sets onto realisable sets (the finite and cofinite sets on both sides).
- By Theorem 1 at both sorts, verdicts depend only on these. So fold transports point behaviours: φ(X) = fold((inl T_1 ∪ inr X)^⊥⊥), up to ≃_c.
- IK proved the arrow-level counterpart, 1 + N ≅ N in M_c^N [hand: IK; not re-derived].

**The formula.** For every W ⊆ T_N: ({z} ∪ s(W))^⊥⊥ = {z} ∪ s(W^⊥⊥) ∪ (Var iff U_W = ℕ).

*Proof,* by Theorem 2_N:
- y is in iff ℕ ⊆ {0} ∪ (U_W + 1);
- s(t′) is in iff t′ ∈ W^⊥⊥, because z never lies inside ⟦s(t′)⟧.

This re-derives TFa's (+) formula with one infinite component.

**Continuity.** φ(⊔D) = ⊔φ(D) for every non-empty family D in 𝔅_N. Both sides are {z} ∪ s((⋃D)^⊥⊥) ∪ (Var iff U_{⋃D} = ℕ), using U_{X^⊥⊥} = U_X.

**Theorem K.**
- φⁿ(∅) = {sᵏ(z) : k < n}, so ⋃φⁿ(∅) = Bas_N.
- (⋃φⁿ(∅))^⊥⊥ = T_N = lfp φ. The closure adds exactly {sⁿ(y) : n ≥ 0}.
- If φ(X) ⊆ X, then Bas_N ⊆ X, so T_N ⊆ X. Hence T_N is the only pre-fixed point and the only fixed point.

[computed: c2, on A and B]
- The test family is every realisable guard set of depth ≤ 6: 509 tests.
- Checked: φⁿ(∅) for n ≤ 5, φⁿ({v}) for n ≤ 3, the formula on 25 random W, and a sparse operator ψ. All as predicted, with 0 overflow.
- *A first version* used at most 3 guards per test. It gave extra members, a bound artefact in the expected direction: excluding closed 3 from φ³({v}) needs {0, 1, 2, 4}. It is kept as out/c2_kleene_v1_3guards.*.

### 1.5 F3: Theorem 30 and Proposition 34
[published: Pavaux, arXiv:1707.08925v1]
- Thm 8 (p. 5); Def 16 (p. 8); Def 22 (p. 9).
- Thm 24, Prop 25, Cor 26, Def 27, and "B⁺ … is a CPO, with least element ✠" (p. 10).
- Def 29, Thm 30, Lemma 32 and Prop 33 (p. 11); Props 34 and 38 (p. 12).
- The proof of Theorem 30, pp. 39–41.

**(a) The hypotheses, mapped and checked on both chains** [hand: IF]
- **|A_n| ⊆ |A_{n+1}|.** Incarnation is |𝔈|_G = ⋂{𝔈′ ⊆ 𝔈 : 𝔈′ ∈ G} [published: LS p. 31, (35)].
  - It is the identity on points: a point's only proper sub-constellation, the empty one, fails the empty test.
  - So the condition is plain inclusion, and it holds.
- **Simple (Def 29).** A point is one star with one ray, so it has no additive branching and one maximal slice. Clause 2 is vacuous. It holds.
  - If one instead reads a point's closed instances as its slices, the chain from ∅ is simple and the chain from {v} is not. Simplicity would then predict the opposite of what happens.
- **Regular (Def 16).** It holds, so SC's "Theorem 1 stands in for regularity" is right.
  - Clause 1: every closed instance c of a member is visited in a passing union with the co-point D_{c+1}.
  - Clause 2: vacuous, because the incarnation of every test in X^⊥ is the empty test, itself a co-point.
  - Shuffle: trivial for one-ray stars.
  - *Remark:* a blank-star test ({c}, 1) passes by non-interaction. Its consumer is never visited, and its visited part [] is not a test. Ludics has no such test.

**(b) SC's findings, proved** [hand: IF; computed: c2]
- **From ∅:** Bas_N^⊥⊥ = T_N ≠ Bas_N.
- **From {v}:**
  - {v}^⊥⊥ = {t : ⟦t⟧ = ℕ} = {v};
  - φⁿ({v}) = {sᵏ(z) : k < n} ∪ {sᵏ(y) : k ≤ n}, and each iterate is exhaustive;
  - the union is T_N, the top.
- **The ludics side.** By Thm 8 and the ⊕⁺ clause, Pavaux's φ(P) = ι₁⟨↑C_n⟩ ∪ ι₂⟨↑P⟩ ∪ {✠}. Under v ↦ ✠, φⁿ({v}) ↔ φⁿ(✠), up to ≃_c-invisible partial variants: ι₁⟨↑✠⟩ ↔ inl(x : 1) ≃_c z.
- **Prop 38** (p. 12) iterates from a basis B with ✠ ⊆ B ⊆ φ(✠), and sandwiches φⁿ(✠) ⊆ φⁿ(B) ⊆ φⁿ⁺¹(✠).
  - {v} is not such a seed: v ∉ φ(∅) = {z}, and φⁿ({v}) ⊄ φⁿ⁺¹(∅).
  - So "v in ✠'s place" builds the closure in; it is not an instance of Pavaux's seeds.

**(c) The exact replacement** [hand: IF]
- For any increasing chain (A_n) in 𝔅_N, with A = ⋃A_n: A ∈ 𝔅_N iff, for every m with ↑m ⊆ U_A and some member's instance set inside ↑m, ↑m ⊆ U_{A_n} for some n.
- At an exact sort, the same holds with "every t such that ⟦x⟧ ⊆ ⟦t⟧ ⊆ U_A" in place of tails.
- The chain from ∅ fails at m = 0. The chain from {v} passes, since U_{A_0} = ℕ.
- ψ(X) = ({z} ∪ s²(X))^⊥⊥ needs no closure from ∅, because the evens contain no tail [computed: c2(e)].

**(d) Pavaux's proof, step by step** [hand: IF, on pp. 39–41]

| Step | Role | R_c⁺ counterpart | Status |
|---|---|---|---|
| L90(1): V_{A_n} ⊆ V_{A_{n+1}} | paths grow along the chain | U_{A_n} ⊆ U_{A_{n+1}} | holds |
| L90(2): V_A = ⋃V_{A_n}, via ⌜⌜s̃⌝⌝^c | the union's paths | U_A = ⋃U_{A_n} | holds, trivially |
| L90(3): \|A\| = ⋃\|A_n\| | incarnation of the union | incarnation is the identity on points | holds, trivially |
| L91: V_A = V_{A^⊥⊥} | the closure adds no paths | U_{X^⊥⊥} = U_X, through ({c}, 1) | holds at every sort |
| L92: A^⊥⊥ is regular | | (a) | holds |
| Opening: ≼-upward closure; reduce to \|A^⊥⊥\| | | ≼ on points is ≃_c; the reduction is vacuous | not available, and not needed |
| I(a): infinite branching gives a member with infinitely many slices (via Lemma 72, which I did not read) | | a point does not branch | vacuous |
| I(b) and II(b): an infinite path in no member; ⌜⌜ṽ⌝⌝^c ∈ A^⊥ refutes d by infinite chattering | excludes limit designs | no infinite terms, and no divergence at L | no counterpart at L; matched at L′, (f) |
| II(a): each slice inside some d_i ∈ A_{n_i} after ✠-padding (d_i ≼ d′_i), N = max n_i | finite covering by members | "⟦t⟧ ⊆ U_{A_N} for one N ⇒ t ∈ A_N" holds (Thm 2_N). For sᵐ(y) from ∅, no stage covers ↑m, and padding s^{m+k}(z) ↦ sᵐ(y) leaves the behaviour | **breaks** |

So sᵐ(y) ∈ A^⊥⊥ ∖ A from ∅ falls between the cases:
- II(a) needs the padded numeral;
- II(b) and Case I need chattering.

Under either reading of slices, the break is at the same two devices.

**(e) The two facts that locate the break** [hand: IF]
- **There is no ≼-top.**
  - Ludics: 𝔇^⊥⊥ = {𝔇′ : 𝔇 ≼ 𝔇′} [published: LS p. 31, Ex 16, (34)], and Thm 7 gives upward closure under ≼.
  - Pavaux p. 8: "if sκ⁺ ∈ V_B then s✠ ∈ V_B". The proof's padding step uses this.
  - R_c⁺: {t}^⊥⊥ = [t]_{≃c}. So (34) holds, but only trivially: there is no top, and no closure under truncation. sⁿ(y) is not in {sⁿ⁺ᵏ(z)}^⊥⊥.
- **Nothing diverges at the interface.** A point–test union at L has at most 1 + k classes. So every test that all numerals pass is passed by every sⁿ(y): this is G1.

**(f) Chattering, matched outside the interface** [hand: IF; computed: c4, c4b, c4c]
The location is L′ = {ℓ : N, q : 2, q′ : 2}, and the test is

T_m = [+ℓ(sᵐ z), −q(a), −q′(b)] + [+ℓ(s^{m+1} y), −q(b), −q′(a)] + [+q(x), +q′(x)] + [].

It is typed, it satisfies H3_c, and its split is even.
- **A closed n passes.** Every copy of the split is forced onto the alternative that n matches. Around the q–q′ cycle the equations x = a and x = b clash, so the cycle gives 0 classes and the blank star 1.
- **sʲ(y) with j ≤ m fails.** Its renamed-apart copies can alternate between the two alternatives. Every even cover is correct, so there are infinitely many classes (P1).
- **sʲ(y) with j > m passes.** Only the second alternative matches.
- **Computed:**
  - 44 pairs (n ≤ 5, j ≤ 4, m ≤ 3) on A, B and C, and 24 far pairs (n ≤ 50, j ≤ 26, m ≤ 25) on B and C: 0 mismatches.
  - Controls: without the blank star the numerals fail; with a tree in place of the cycle, v and the matching numerals get the same verdict.
- **Consequence.** At L′, among the points [−ℓ(t)], Bas_N^⊥⊥ = Bas_N. So the chain from ∅ needs no closure there.
  - The price is the generic and partial points, so G1 fails at L′, and the interface convention.
  - The cycle does the chattering design's job: endless interaction is failure, and finite objects are accepted. It refutes non-closed points, where Pavaux's design refutes limit designs, as SA's "v acts like d_ω against recursion" suggests.
  - Multi-site members at L′ are not classified.

**(g) v and ✠** [hand: IF]
- **What v shares with ✠:**
  - in sums, Var plays Pavaux's "∪ {✠}" (Thm 8, p. 5), but only for exhaustive components;
  - the Kleene seed: {v} ⊆ φ({v}), and the two chains correspond;
  - partial data: sⁿ(y) ↔ succⁿ(✠), with the closed points as the pure ones, as in Terui's ‖·‖.
- **What it does not share:**
  - ✠ is the least element of B⁺ (p. 10) and lies in every behaviour (LS p. 31). R_c⁺'s bottom is ∅, and v ∈ X^⊥⊥ only when U_X = V.
  - ✠ is the ≼-top. R_c⁺'s order on points is discrete.
  - ✠ passes every test. v fails every (G, 1) with G ≠ ∅ (SB).
  - ✠ ends the interaction. v is the identity's variable under composition (the fax), and cycles reject it.
- **So:** SC's "v in ✠'s place" is right exactly where an argument uses the membership combinatorics of data. SB's "not a daimon" is right exactly where it uses ✠'s order, and that is where Theorem 30's proof breaks.

### 1.6 F4: fixed points and degenerate patterns [hand: IF]
- **lfp = gfp = T_N in 𝔅_N** (§1.4).
  - *Precision:* in the lattice of all behaviours at L, with φ extended by substitution, the top ∅^⊥ is also fixed. [] and the empty constellation have no ℓ-ray, and no test passes both.
  - So SC's row I1 holds among point sets, as SC wrote.
- **ν, with finite terms.**
  - For N, gfp = lfp. Pavaux's Nat_ω adds d_ω = succ(d_ω) [published: p. 15], and R_c⁺ has no infinite term.
  - νX. 2 × X and μX. 2 × X (Pavaux's List′, p. 10) have no closed value. Under Z2 their term language is empty and their behaviour is ∅.
- **μX.X.**
  - As a sort it has no constructor, so it is ET's sort 0, with T = ∅ = Bas^⊥⊥.
  - As lfp(id) it is the bottom, ∅^⊥⊥, in both theories:
    - ludics: ⟦Nat′⟧ = ✠ = ⟦0⟧ [published: Pavaux p. 10; BDS Def 19, p. 557];
    - BDS call μX.X degenerate [published: BDS p. 551];
    - R_c⁺: ∅, the empty type.
  - In ET's R_c⁰ it is the strict initial object of M⁰ [hand: ET; its verification is still running], as an initial algebra of the identity functor should be. Without ET's supplied items it is not an object (TFa G7).

### 1.7 F5: lists over 2, and N + N [hand: IF; computed: c1, c3, c6]
**L2.** Its terms are spines cons(t₁, …, cons(t_k, e)), with t_i ∈ T_2 (sharing allowed) and e = nil or w : L2.
- It is exact: each term has one L2-position, and only variables of sort 2 are shared. So Theorem 2 holds for all sets, G1 holds, and the co-points are ∅ and the exhaustive splits.
- **Kleene from ∅.** φ_L(X) = ({nil} ∪ cons(T_2, X))^⊥⊥, and φ_Lⁿ(∅) is the closed-spine terms of length < n, correlated ones included: x:x:[] enters at n = 3.
  - The union is the closed-spine terms.
  - Its closure is T_{L2}: it adds exactly the open-ended spines.
- **From {w}.** φ_L({w}) = {w, [], a:w, b:w, x:w}, and the union is T_{L2} with no closure needed.
- [computed: c6]
  - Everything is as predicted, except one bound artefact at n = 2 from {w}: four closed lists of length 2 survive the ≤ 3-guard family.
  - The separations that Theorem 2 predicts exclude each of them on A and B. These are the tests of 13–14 closed guards, of length ≤ 3, outside ⟦t⟧ (c6 (d)).

**N + N.**
- It is exact.
- G1 holds: (inl Bas_N ∪ inr Bas_N)^⊥⊥ = T_{N+N}.
- TFa's sum formula holds for all G, H ∈ 𝔅_N: (inl G ∪ inr H)^⊥⊥ = inl G ∪ inr H ∪ (Var iff U_G = U_H = ℕ).
- From the finite stages, the closure adds inl sᵐ(y), inr sᵐ(y) and w. Seeded with {inl v, inr v}, no closure is needed.
- *Remark:* IK has N × 2 ≅ N + N in M_c^N, but their points differ.
  - pair(s(v), x) at N × 2 has instance set ↑1 × 2, which no point of N + N has. The test families do correspond.
  - So generic and partial points depend on the presentation, not only on the isomorphism class. This is consistent with TFb's finding that absolute points do not form a product.

### 1.8 IC4: N × N [hand: IF; computed: c1, c3, c5]
**The shapes.** Instance sets of points are:
- closed points;
- rays H(p, c) = {p} × ↑c and V(c, q) = ↑c × {q};
- quadrants Q(a, b) (w ≃_c pair(x, y));
- diagonal rays D(i, j) = {(i+k, j+k) : k ≥ 0}, from the correlated points pair(sⁱx, sʲx), with offset δ = j − i.

Realisable sets are the finite unions of shapes; disjoint unions can be obtained by taking quadrants first. Complements of points, rays and quadrants are realisable. Complements of D-rays are not.

**(a) SC's counterexample.** Take X = {closed (p, q) : p ≠ q} ∪ {pair(x, y)} and t = pair(v, v).
- U = ℕ², and no ⟦x⟧ lies inside D(0, 0).
- X^⊥ = {∅} ∪ {(Y, 0) : Y ⊇ ℕ² ∖ D(0, 0)}.
- A D-avoiding shape is a point, a row tail, a column tail, or a D-ray on another diagonal. On a diagonal of offset c outside the finitely many diagonals used, only finitely many points are covered. So ℕ² ∖ D(0, 0) is not realisable.
- Hence every realisable Y ⊇ ℕ² ∖ D(0, 0) meets D(0, 0), so t ∈ X^⊥⊥. ∎ This confirms SC.
- **Compactness** [computed: c5]. Let X_M be the off-diagonal points < M, plus pair(x, y). pair(v, v) fails (Y_M, 0), where Y_M is the M² − M closed off-diagonal points < M, and every member of X_M passes it (M = 2, 3, 4, on A and B). The separating test grows with M; in the limit there is none.

**(b) The exact biorthogonal** (SC's open problem 2). Let 𝒳 = {⟦x⟧ : x ∈ X} and U = ⋃𝒳.
- **If t is not correlated,** Theorem 2's formula holds.
- **If t = pair(sⁱx, sʲx),** with D = D(i, j) and δ = j − i: t ∈ X^⊥⊥ iff ⟦t⟧ ⊆ U and one of these holds:
  - some ⟦x⟧ ⊆ D;
  - for all finite R, C ⊆ ℕ and Δ ⊆ ℤ ∖ {δ}, infinitely many members of 𝒳 miss W(R, C, Δ) = ⋃_{r∈R} R_r ∪ ⋃_{s∈C} C_s ∪ ⋃_{δ′∈Δ} Δ_{δ′}.
- Here:
  - R_r is row r to the right of D: {r} × ↑(r+δ+1) if r ≥ i, and the whole row if r < i;
  - C_s is column s below D: ↑(s−δ+1) × {s} if s ≥ j, and the whole column if s < j;
  - Δ_{δ′} is the full diagonal line of offset δ′.
- *Proof.*
  - A realisable set avoiding D is a finite union of D-avoiding shapes.
  - Each infinite such shape lies in some R_r, C_s or Δ_{δ′}, and each of these avoids D.
  - A point lies in only finitely many distinct shapes.
  - Conversely, W together with one point outside D for each of the finitely many members it misses is realisable and avoids D. ∎
- Quadrants never obstruct: one other diagonal enters them all.
- For finite X the formula holds [computed: c3, 12 random X, 1,409 tests, A and B, 0 mismatches].

**(c) Internal completeness for the type survives:**
- G1, including pair(Bas_N, Bas_N)^⊥⊥ = pair(T_N, T_N) ∪ Var with the correlated points;
- IC5, and equality of points as instance sets;
- IC3 and Terui's form;
- the co-points, ∅ and the exhaustive splits, whose guards are all linear: no exhaustive split contains a D-ray guard;
- "member iff exhaustive", since TFa's proof uses only Lemmas A and B and the co-points (IK A1).

**What fails:**
1. The instance-set description of the sub-behaviours generated by infinite sets.
2. TFa's general (×) formula with infinite components.
   - Take G = (evens ∪ {s(v)})^⊥⊥, which is the evens with every sⁿ(y), and H = (odds ∪ {s(v)})^⊥⊥, which is the odds with every sⁿ(y), n ≥ 1.
   - Then pair(s(x), s(x)) ∈ pair(G, H)^⊥⊥, though no rectangle ⟦g⟧ × ⟦h⟧ lies inside D(1, 1).
3. The closure-free union, even from the generic seed.
   - A_n = X_n^⊥⊥ is an increasing chain of exhaustive, simple and regular behaviours, with pair(v, v) ∉ A_n.
   - Yet pair(v, v) ∈ (⋃A_n)^⊥⊥.
   - Correlated points have no counterpart in ludics designs (TFa), so Pavaux's theorem says nothing about them.

### 1.9 IC5: Terui's form [hand: IF]
- [published: Terui preprint 2008]
  - p. 42, Lemma 4.17: ‖D^⊥⊥‖ = D.
  - p. 43: M* = (⋃Mⁿ)^⊥⊥ with ‖M*‖ = ⋃‖M‖ⁿ, which "only work for behaviours arising from data designs, since the latter rely on the strong separation property (Theorem 3.20)".
- **For every set X of numerals, finite or infinite, ClosedPts(X^⊥⊥) = X.** No separation theorem is needed: the counter-tests ({c}, 1) suffice.
- **More generally, ClosedPts(X^⊥⊥) = ClosedPts(X), up to ≃_c, for every set of points of every sort,** N × N included. Closed terms are linear, so the complement of {c} is realisable.
- **The iteration form:** ClosedPts((⋃φⁿ(∅))^⊥⊥) = Bas_N = ⋃_n ClosedPts(φⁿ(∅)).

### 1.10 IC6: infinite sums [hand: IF]
- **The source** [published: LS]:
  - p. 40, Thm 11: "If the index set is non-empty, then ⊕_k G_k = ⋃_k G_k";
  - its proof: "The case of a binary ⊕ is enough". A non-member is refuted by the union 𝔈 ∪ 𝔉 of disjoint material counter-designs;
  - p. 8, Def 3: a directory is "perhaps infinite", so infinitely many such counter-designs also unite into a design.
- **R_c⁺.** The binary case is TFa's superposition of two tests into one split. An infinite union would be an infinite split.
  - Base constellations are countable families [Lean: TranscendentalSyntax/Syntax.lean l. 323].
  - But R00's universe requires finite support [Lean: TranscendentalSyntax/LinearLocated.lean l. 420, `LinearConstellations`; Experiments/LocalisedStellar/Core.lean ll. 605–606, `Universe`].
  - The signature is finite.
  - So there is no analogue: confirmed.
- **What it costs:**
  1. N is not the sum of its points. (⋃_n {sⁿ z})^⊥⊥ = T_N adds, beyond Var, the generic points sᵐ(y) of every cofinite sub-sum. So even the "∪ Var" form of the binary formula fails for infinite families.
  2. Infinite interface tests would not help. Lemma B's count does not depend on |G|, so v ∈ Bas_N^⊥⊥ persists.
  3. Internal completeness for N cannot be proved summand by summand. It rests on Theorem 2, through finite and cofinite realisability, and that is exactly what fails at N × N.
  4. There is no Σ_n A(n) for a varying family A. IK shows that display maps over N have eventually constant fibres [hand: IK; not re-derived]. This is SC's open problem 8.
  5. Infinitary case analysis is not a constellation, so arrows out of N are finitely patterned (J1.6; IK).

### 1.11 Conservativity [hand: IF; computed: c7]
- **By hand.** With sorted constructors, a typed constellation at finite-type or R00 sites contains no N- or L2-position. So it has none of z, s, nil or cons, and no N- or L2-sorted variable. Its tests and unions are what they were.
  - So verdicts and ≃_c on the finite types are unchanged.
  - M_c^gen's objects and hom-sets are unchanged, and M_c^gen ≃ FinSet_{≠∅} still holds. IK: it is the full subcategory of M_c^N on the finite types.
- **Computed: 440 cases,** on A, B and C, before and after loading the extension in one process:
  - 240 point–test pairs at 2, 3, 2×2 and 1+(1×1);
  - 120 arrow–sequent pairs, for 2 → 2 and 2×2 → 2;
  - 80 R00 unions.
  - 0 differences.
  - Across executors, 438 of 440 agree. The other two are R00 open chains that never saturate: A and B report overflow, and C's cover counter returns a bounded 0, as VTb documented.
- **Every change to the regime is supplied:**
  - the sort N, with z, s and N-sorted variables;
  - the type grammar extended by N;
  - L2, with nil and cons;
  - the presentations fold and fold_L, used only to identify φ and φ_L with TFa's sum and product.

  Nothing changes in the pole, the duality, the universe or the conventions. L′ is a calibration outside the interface convention, not a change.

### 1.12 IK's relay: what I used and confirmed
1. **Base lemmas: confirmed independently.**
   - By my Lemma A proof, and by c1: 30,146 pairs per executor on A and B, and 2,010 on C, with 0 mismatches.
   - Also by §1.2, and by G1 at N × N (§1.8c).
   - I did not use IK's computation. I add C3, which supersedes the earlier claims: Theorem 2 is exact at N, and N × N is solved exactly.
2. **The split lemma: confirmed.** It is my Lemma R_N.
3. **Lemma L: confirmed, by a different proof.** It is a corollary of my exactness theorem (Ramsey). That theorem is stronger: no finite union, disjoint or not, covers the complement. It also covers lists over N and trees. My N × N results rest on my own proof.
4. **T_fix: it does not affect my verdicts** [computed: c4c].
   - Every cyclic verdict is decided on A and B. A fail is decided by a correct cyclic diagram (P1); a pass by a search exhausted without overflow.
   - C's passes are bounded zeros, with K = 3. The forcing argument covers every number of sheets.
5. **Separation at N, for arrows: not used.** My equality of points is its point-level counterpart.
- **Used as context, not re-derived:** 1 + N ≅ N, N × 2 ≅ N + N, the eventually constant fibres, and IK's proof of SC's R8.

### 1.13 What this implies for recursion (P4, not attempted)
1. **Induction for behaviours.** φ has exactly one pre-fixed point in 𝔅_N, so every φ-closed point behaviour is all of N. This is about sub-behaviours, not arrows. Review 32's warning stands: IK shows initiality fails, with parity as the witness.
2. **The generic point is forced by finite tests.** v ∈ Bas_N^⊥⊥ at the interface, even with infinite interface tests.
   - Any recursion judged against all of N meets v: this is SC's R4.
   - The only mechanism found that removes v and the partial points is divergence through cycles at case-typed extra sites. That is the mechanism recursion itself needs (SC's R1).
   - A regime admitting such tests trades G1 and the interface convention for a closed-numeral N [hypothesis].
3. **What one test can see.** A single interface test or split sees only a finite or cofinite subset of N (Lemma R_N). Recursion must produce other sets, such as the evens.
4. **Ranks.** Seeded with {v}, every member has a finite stage, with v at stage 0 like ✠. But v is not inert under execution: it is the fax, which is R4 again.
5. **N × N.** Graphs of recursive relations acquire correlated points by compactness. No finite test decides inequality, since the diagonal has no realisable complement.

## 2. What is generated and what is supplied

| Item | Generated (given the supplied regime) | Supplied |
|---|---|---|
| N, z, s, N-sorted variables, sorted constructors, Z2 (automatic), N in the type grammar, L2 with nil and cons | — | yes |
| The presentations fold and fold_L, which make φ "1 + X" | — | yes |
| The regime R_c⁺: pole, duality, 𝒰_c, H3_c, the interface convention (which keeps v in), blank stars (which make ≼ discrete) | — | yes |
| The lattice 𝔅_N, in which lfp = gfp is read; the seeds of chains, such as {v} | — | choices |
| T_N = Bas_N^⊥⊥, generic and partial points included, by compactness | yes | — |
| Every biorthogonal at N (Theorem 2_N), the exactness criterion, the exact N × N biorthogonal, the co-points | yes | — |
| φ's values and continuity, Kleene's closed form, the unique fixed point, the tail criterion | yes | — |
| ClosedPts(X^⊥⊥) = ClosedPts(X) | yes | — |
| The discrete observational order; the cyclic tests' verdicts at L′ | yes | L′ itself (a calibration) |
| The failure of Locus Solum's union form for infinite families | yes | — |

## 3. Open problems
1. **L′.** Multi-site members are not classified. It is open whether divergence-capable tests can be adopted as a convention, and at what further cost: the closure principle, η-ref, TS's pullbacks.
2. **Other non-exact sorts,** such as lists over N and trees. The general criterion is "no realisable transversal avoiding ⟦t⟧". An explicit asymptotic form like N × N's is not worked out.
3. **ν-types** need infinite or cyclic terms, or infinite constellations. Not attempted.
4. **Infinite sums.** P_sh with infinite splits keeps v. Whether another pole restores LS Thm 11 is open.
5. **Correlated points in ludics.** A counterpart for them, for instance Basaldella–Faggian with repetitions, would be needed to compare N × N's failure of Theorem 30.
6. **Pavaux's Lemma 72** (appendix) is unread. No result above depends on its exact statement.
7. **Lean:** nothing is formalised.

## 4. Files, and how to rerun them
**Folder** (scratchpad, not durable; nothing is on a branch, in a PR or on #58): /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/IF

**Executors in exec/** (copies, unchanged):

| File | sha256 prefix | Origin |
|---|---|---|
| vh.py | 1ff310dea0aa | VH, executor A |
| tfsorts.py | 717d3cd6e3c8 | TFa, executor A |
| vta.py | b321a9d428e9 | VTa, executor B |
| vtb.py | f4bcf9136291 | VTb, executor C |
| sc_n_check.py | c83a04464663 | SC |

**My modules in exec/:**
- nx.py (02dfdd925811): a neutral term language over A, B and C, adding N, nested N-sorts and L2 by wrapping, never by editing the copies.
- ifsem.py (b803160427d2): instance sets by matching closed values in a window.

**Scripts and outputs** (sha256 prefixes, .py / .out):

| Script | Hashes | Content |
|---|---|---|
| c0_smoke | 844cd84d1f3f / 0e0668d0b95c | smoke test |
| c1_theorem1 | 910b7f419355 / f58c97f3232e | Theorem 1 at four sorts |
| c2_kleene | 22236ae8b960 / e7d3a375cddf | Kleene; v1 kept: c2_kleene_v1_3guards.* |
| c3_theorem2 | 7b53c07ff2e1 / 9df8f982273b | Theorem 2 on random finite sets |
| c4_chatter | 52ace9d58025 / 03863678e50c | cyclic tests |
| c4b_far | fb1b430a2b23 / cfa5432d5eb1 | cyclic tests, far range |
| c4c_decided | 9b0ae51bc606 / a13b7a4d768d | decided or bounded |
| c5_nxn | c7d22e4bc957 / 97a0a6a0d0db | N × N approximants |
| c6_lists | 126b7e8634ed / 14c0412de496 | lists; v1 kept: c6_lists_v1.out |
| c7_conserv | 12d63aa451d2 / 4f84ebec3be2 | conservativity |
| c7b_disagree | dc90e1c8fe9d / 3cf3437a99dc | the two executor disagreements |
| sc_n_check.rerun | — / 0f7b57300190 | SC's run |

**Also in the folder:**
- records/: 16 #58 comments, including IK's;
- src/: the five PDFs (Pavaux 25eab55b, Terui b2c6ccbf, Locus Solum 625db358, BDS d1f60d88, BF f99ffeb5);
- renders/: Pavaux pp. 5, 8–12, 15, 39–41; Terui pp. 42–43; LS pp. 8, 31, 40; BDS pp. 551, 557;
- text/: pdftotext extractions.

**Rerun:** `cd <folder> || exit 1`, then `sh run_all.sh` (run_all.sh 3d3e94fc43b7, about 2 minutes).
- A full rerun reproduced every output, apart from timing lines and one appended exit line.
- **Bounds:** VB = 10 on A and B (8 and 10 in c4); K = 3 on C; windows of 10–20; the families are as printed in each output.
- **Overflow:** 0 in every decisive check. The only overflow-related entries are the two R00 open chains in c7.

## 5. Slips
- Nothing ran in /root/synthetic/transcendental-syntax. Every Bash command began with `cd <my folder> || exit 1`.
- There were no GitHub writes. There were 16 read-only `gh api` calls.
- No `python3 -`, `-c` or `-m`; no downloads; no agents launched, and no contact with other agents.
- **Listings outside my folder:**
  - target-P1/, which showed other agents' folder and report names;
  - the evidence worktree's judgment-TF, judgment-P1 and judgment-B4;
  - IK's folder, after the relay.
- **Read-only access outside my folder:**
  - evidence reports, briefs and executors (Read, sed, grep; cp of five files);
  - d2-reading: grep and sed of three Lean files, run from my folder;
  - the scratchpad's source PDFs, copied;
  - IK's report (grep and sed).
- **Background runs.** Two (c3, and run_all, which the harness moved to the background when the relay arrived). The harness wrote their exit logs outside my folder, and I did not read them.
- **Edits of my own files:** one `sed -i` on c4b_far.py, a heredoc append to c6_lists.py, and heredoc creation of two scripts.
- **Bytecode caches** in my folder.
- **Failed runs:** one c4b run failed at import, and one buggy c6 block was fixed. Neither had any effect.
