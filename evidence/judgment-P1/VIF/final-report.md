# Verifier VIF: agent IF's infinite formation and internal completeness (review 32, P3)

**Setting of every verdict, unless stated otherwise**
- **Regime:** R_c⁺ as fixed in TFa's brief, with IF's supplied sort N (z, s, N-sorted variables, sorted constructors, Z2) and its other supplied sorts. That is: typed duality D_c, 𝒰_c with nested sorts, H3_c with bundles, P_sh (one class up to shadows, finitely many classes), VH's repairs, interface tests with blank stars.
- **Location:** L = {ℓ}; points are P_t = [−ℓ(t)]. L′ = {ℓ : N, q : 2, q′ : 2} only where stated.
- **Equality:** members up to ~E (pads) and renaming; equality is ≃_c (TFa's). On points ≃_c is equality of instance sets.
- **Labels:** [verified: VIF] re-derived by me; [refuted: VIF]; [gap: VIF]; [computed: vN] my scripts, with bounds and overflow in §4; [source: …] read on my own renders.

## 0. Verdicts in brief

| # | Claim (IF §) | Verdict | One-line reason |
|---|---|---|---|
| 1 | Exactness theorem: (i) formula for all sets ⇔ (ii) complements empty or realisable ⇔ (iii) no repeated infinite-sort variable (§1.3) | **confirmed** | All four implications re-derived. |
| 2 | (ii) ⇒ (iii), by Ramsey | **confirmed** | Each step re-derived, including the shared-variable step and the case with no shared variables. Disjointness is not needed. |
| 3 | The complement of a linear term is a finite disjoint union of linear patterns | **confirmed** | Construction by first position of difference; mgus of linear terms renamed apart are linear. [v5: 925 terms at 8 sorts, exact on windows] |
| 4 | Classification of exact and non-exact sorts; my counterexample hunt | **confirmed; no counterexample** | Nested sums and products, lists over 2 and over N, trees, finite-sort sharing and mixed sorts all agree with (iii). |
| 5 | §0's wording "iff every V ∖ ⟦t⟧ is realisable" | **refuted as worded (trivial)** | For ⟦t⟧ = V the complement is ∅, which is not realisable. §1.3's "empty or realisable" is right. |
| 6 | F1: φ's formula; transport along fold = [z, s] | **confirmed** | Derived from Theorem 2_N. Fold preserves instance sets and realisable sets. [v2(d)] |
| 7 | F2: φ preserves all non-empty joins | **confirmed** | Both sides equal {z} ∪ s((⋃D)^⊥⊥) ∪ (y iff U = ℕ). It fails for the empty family, as IF implies. |
| 8 | Theorem K: φⁿ(∅) = {0..n−1}; closure = T_N; T_N is the only pre-fixed point | **confirmed** | [v2(a)(b)] |
| 9 | Theorem 2_N for infinite sets | **confirmed** | Every complement is [0, m) or ℕ ∖ {m}. [v2(f)(g): 60 finite and 4 infinite X] |
| 10 | F3(a): Pavaux's hypotheses mapped and holding on both chains | **confirmed as a mapping, with precisions** | Regularity's test clause is vacuous only because the empty test lies in every X^⊥. Theorem 30's \|·\| is Pavaux's Def 6, not LS (35). The theorem's falsity does not depend on the reading. |
| 11 | F3(b): fails from ∅, holds from {v}; {v} is not a Prop 38 seed | **confirmed** | [v2(c)] Checked on p. 12. |
| 12 | F3(c): the tail criterion | **confirmed, both directions** | A corollary of Theorem 2_N for A and for each A_n. |
| 13 | F3(d): step table of Pavaux's proof; the break "exactly" at ✠-padding and chattering | **confirmed for the one-slice reading; gap** for "under either reading of slices" | Under the instance reading, sᵐ(y) falls in Case I(a), which goes through Lemma 72 (p. 28; IF did not read it), not through padding or chattering. |
| 14 | F3(g): the v/✠ account | **confirmed against the sources, with precisions** | "Bottom of B⁺" is the behaviour {✠} (Pavaux's abuse of notation, p. 9). "In every behaviour" and "≼-top" are properties of the design ✠; the ≼-top is derived from LS (34), not stated there. |
| 15 | T_m at L′: typed, H3_c, even split; verdicts on n and sʲ(y) | **confirmed** | Exact necklace analysis by hand. A 4th executor (mine) agrees on 80 + 42 pairs. |
| 16 | At L′, among points [−ℓ(t)], Bas_N^⊥⊥ = Bas_N | **confirmed (single-ray points only)** | Lemma C fails at L′, so multi-site members are open, as IF says. |
| 17 | What else changes at L′ (asked of me) | **new findings** | G1 fails at every sort with two closed values; v ∉ φ(X) for every X, so the {v}-chain is not increasing and T_N is not a fixed point; infinitely many co-point classes. η-ref and IC5 survive. (§1.4) |
| 18 | "Chattering is matched outside the interface" | **precision** | Matched in mechanism only. T_m rejects the analogues of Pavaux's partial designs succⁿ(✠), which ludics keeps. |
| 19 | IC4(a): SC's counterexample and compactness | **confirmed** | [v3(a)] |
| 20 | IC4(b): the escape criterion for pair(sⁱx, sʲx) | **confirmed** | Re-derived. [v3(b): 10 infinite families decided exactly, and 4 separating tests run] |
| 21 | IC4: the three failures | **confirmed; wording precision on failure 1** | X^⊥⊥ is still a function of the instance sets; what fails is Theorem 2's containment formula. |
| 22 | IC4(c): internal completeness for the type N × N survives | **confirmed** | G1 [v3(c)], linear co-points (Lemma L), Terui's form and equality of points. For "member iff exhaustive" I re-read TFa's proof; it uses only Lemma A and the co-points. |
| 23 | IC1: members of N | **confirmed** | Lemma C re-derived. [v2(b)] |
| 24 | IC2: co-points ∅ and D_m; up to ≃_c, ∅ and ε | **confirmed** | Lemma R_N; VH's η-ref; [] separates ∅ from ε. |
| 25 | IC5: ClosedPts(X^⊥⊥) = ClosedPts(X), up to ≃_c, at every sort | **confirmed** | The complement of a closed value is realisable at every sort. |
| 26 | IC6: no infinite LS Thm 11; its Lean citations | **confirmed; gap in cost item 2** | The citations hold. "Infinite interface tests would not help" depends on reading P_sh's finiteness clause up to shadows. |
| 27 | F4: lfp = gfp; ν with finite terms; μX.X | **confirmed; gap** on the "precision" | The top being a fixed point depends on IF's chosen extension of φ to non-points. Pavaux p. 15's d_ω is an expectation ("we should have"). |
| 28 | F5: lists over 2 | **confirmed** | [v5(b): all stages from ∅ and from {w}] |
| 29 | F5: N + N sum formula for all G, H ∈ 𝔅_N | **confirmed** | [v5(c): 30 random pairs] |
| 30 | Conservativity | **confirmed (by hand)** | IF's c7 is a code-level check. My executor agrees with A on c7's 360 typed cases. |
| 31 | IF's sources | **confirmed, with precisions** | Every quote checked on my renders (§1.9). |
| 32 | IF's executions | **reproduced** | c4, c4c, c7 and SC's n_check rerun from my copy are identical (c5 differs only in its timing line); IF's families agree on my executor. |
| 33 | Generated vs supplied (§2) | **gap (presentation)** | Finite support of R00's universe carries "by compactness", the exactness criterion, the N × N biorthogonal and the failure of LS Thm 11, but is not named in the table. |

## 1. Details

### 1.1 The exactness theorem (IC3, §1.3)
Hypotheses: a sort τ with a finite signature, every sort inhabited, Z2. Location L. Equality ≃_c on points.

**(ii) ⇒ (i)** [verified: VIF]
- Let X be a non-empty set of points. By Lemmas B and C, X^⊥ up to pads is {∅} ∪ {(G,0) : ⟦G⟧ meets every ⟦x⟧} ∪ {(G,1) : G ≠ ∅, ⟦G⟧ ∩ U_X = ∅}, and every member of X^⊥⊥ is a point.
- t passes every (G,1) in X^⊥ iff ⟦t⟧ ⊆ U_X. For "only if", use ({c},1) with c ∈ ⟦t⟧ ∖ U_X; a closed term is a guard.
- t passes every (G,0) in X^⊥ iff some ⟦x⟧ ⊆ ⟦t⟧. Otherwise V ∖ ⟦t⟧ is non-empty, realisable by (ii), meets every ⟦x⟧, and t fails it.
- X = ∅ gives ∅ on both sides.

**(i) ⇒ (ii)** [verified: VIF]
- Take X = {closed points outside ⟦t⟧} ∪ {w}. Then U_X = V and X^⊥ = {∅} ∪ {(G,0) : ⟦G⟧ ⊇ V ∖ ⟦t⟧}.
- If V ∖ ⟦t⟧ is not realisable, each such ⟦G⟧ strictly contains it, so it meets ⟦t⟧. Hence t ∈ X^⊥⊥, while the formula excludes t.

**(iii) ⇒ (ii)** [verified: VIF]
- *Complement of a linear term c(p₁,…,p_k):* the other constructors with fresh arguments, together with, for each i, c(p₁,…,p_{i−1}, q, fresh…) for q in the complement of p_i.
  - The pieces are linear, disjoint and finitely many.
  - Inhabitation makes every piece non-empty.
- *Shared finite-sort variables* expand over finitely many closed values.
- *Intersections:* the mgu of two linear terms renamed apart binds each variable to a subterm of the other term, whose variables occur once, so the result is linear. Distributing intersections over disjoint unions preserves disjointness.
- *Realisable:* disjoint pieces are pairwise non-unifiable, by Lemma A(ii).
- [computed: v5(a)] 925 random terms at N, N × N (linear), N + N, 2 × N, (2 × N) × 2, L2, LN (linear) and TR (linear).
  - Every computed complement is pairwise non-unifiable, disjoint, and covers exactly window ∖ ⟦t⟧.
  - On my executor, t fails (pieces, 0) while outside points pass it: 120 of 120.

**(ii) ⇒ (iii), Ramsey** [verified: VIF]
- Let x : σ (V_σ infinite) occur at p₁ ≠ p₂. Ground the other variables, keep x at its other occurrences, and put x′ at p₂: this gives w(x, x′).
  - w(c,d) ∉ ⟦t⟧ when c ≠ d, and w(c,c) ∈ ⟦t⟧.
- ⟦u_m⟧ ∩ ⟦w⟧ = ⟦w(a₁,a₂)⟧, by Lemma A(iii). So the off-diagonal of V_σ² would be a finite union of sets ⟦(a₁,a₂)⟧, each avoiding the diagonal.
- Colour the pairs i < j of distinct c₁, c₂, … by a covering m, and take an infinite homogeneous H.
  - On vars(a₁), the matching substitution is a function f₁ of c_i alone; on vars(a₂) it is a function f₂ of c_j alone.
  - For a shared variable, f₁(c_i) = f₂(c_j) whenever i < j in H. So f₁ is constant on H and f₂ is constant on H ∖ {min H}, with the same value.
  - For h ∈ H, h > min H, the two matchings glue to a θ with (a₁θ, a₂θ) = (c_h, c_h). This contradicts avoiding the diagonal.
- With no shared variable, ⟦(a₁,a₂)⟧ is a rectangle and the same conclusion is immediate.
- The argument never uses disjointness, so IF's "no finite union, disjoint or not" holds.

**Classification and hunt** [verified: VIF]
- Not exact, as (iii) predicts: N + (N × N) (inr(pair(x,x))), (N + 2) × (N + 2) (pair(inl x, inl x)), LN (cons(x, cons(x, w))), TR (node(w, w)).
- Exact: 2 × N, (2 × N) × 2 (pair(pair(x, n), x) with x : 2 expands), 1 + (N × 2) and L2 (x:x:w with x : 2).
- IK's Lemma L follows as IF says.
- [computed: v1 Part B] Lemma A(ii), "unify iff instance sets meet", holds at N, N × N, N + N, 2 × N, L2, LN and TR: 2,583 pairs, 0 disagreements.

### 1.2 Formation, F1 and F2 (§§1.4, 1.3) [verified: VIF]
- **φ's formula.** By Theorem 2_N with Y = {z} ∪ s(W):
  - y ∈ Y^⊥⊥ iff U_W = ℕ;
  - s(t′) ∈ Y^⊥⊥ iff some ⟦w⟧ ⊆ ⟦t′⟧ ⊆ U_W, i.e. t′ ∈ W^⊥⊥, because 0 ∉ ⟦s(t′)⟧;
  - z ∈ Y^⊥⊥ always.
- **Fold.** It is a bijection on closed values: inl ⋆ ↦ 0 and inr(c) ↦ c + 1. Patterns map to patterns, and ⟦inl(x:1)⟧ = ⟦inl ⋆⟧. Realisable sets correspond (finite or cofinite on both sides), and by Theorem 1 verdicts depend only on these. So φ is TFa's 1 + X up to ≃_c.
- **Continuity.** Let D be non-empty and W = ⋃D.
  - If some X ∈ D has U_X = ℕ, the union contains y and ⊔φ(D) = {z, y} ∪ s(W^⊥⊥).
  - Otherwise ⊔φ(D) = {z} ∪ s(W^⊥⊥) ∪ (y iff U_W = ℕ).
  - Both equal φ(⊔D), using U_{W^⊥⊥} = U_W. The equality fails for D = ∅, since φ(∅) = {z} while ⊔∅ = ∅.
- **Theorem K.** It follows by induction, and every pre-fixed X ∈ 𝔅_N contains Bas_N, hence T_N.
- **[computed: v2]**, family F of 1,021 tests (all realisable guard sets of depth ≤ 7, k ≤ 1, and ∅), candidates of depth ≤ 6 plus 8 non-points, VB = 10, 0 overflow:
  - φⁿ(∅) for n ≤ 6, Bas^⊥⊥ (all 14 points, no non-point) and φⁿ({v}) for n ≤ 5: all as IF states;
  - the φ formula on 40 random W, ψ from ∅, and Theorem 2_N on 60 random finite X: 0 mismatches;
  - four infinite X (the evens; the odds ∪ {s³y}; ℕ ∖ {2,5}; {s^{2k}y}): all agree with the formula.
  - A first run had one bound artefact: a candidate of depth D needs a guard of depth D + 1. I kept it as `v2_kleene_edge-artefact.out` and reran with candidates of depth ≤ D − 1.

### 1.3 Theorem 30 and Proposition 34 (F3, §1.5)
**(a) The mapping**, confirmed as a mapping with these precisions [verified: VIF; source: Pavaux v1 pp. 5, 8, 11]:
- Theorem 30's incarnation is Pavaux's Def 6 (p. 5: the least ⊑-smaller design in B), not LS (35). Both are the identity on points.
- Regularity clause 2 is vacuous because the empty test lies in every X^⊥ (my check), so every test's incarnation is ∅. Ludics has no such degeneration.
- IF reads paths as instances (for regularity) and slices as one per point (for simplicity). These two readings are not consistent with each other: in ludics, alternatives would be slices.
- Still, the conclusion fails from ∅ under any reading, because the chain from ∅ consists of closed numerals: one instance, one slice. So "the analogue of Theorem 30 is false" is robust.
- Pavaux's data designs are slices: their negative subdesigns have a single name. So the one-slice reading is the faithful one.

**(b)** I re-derived φⁿ({v}) = {sᵏz : k < n} ∪ {sᵏy : k ≤ n}. Each stage is closed (Xₙ^⊥⊥ = Xₙ) and has U = ℕ.
- The ludics side matches: Thm 8's ⊕ clause, p. 5, with ⟦A ⊕⁺ B⌋ = ↑ ⊕ ↑, p. 9.
- Prop 38 (p. 12) needs ✠ ⊆ B ⊆ φ(✠). Its analogue ∅ ⊆ B ⊆ {z} excludes {v}, as IF says.

**(c) The tail criterion**, both directions [verified: VIF].
- Closed members of A^⊥⊥ lie in A.
- sᵐ(y) ∈ A iff some member has ⟦x⟧ ⊆ ↑m and ↑m ⊆ U_{A_n} for some n; take the maximum of the two stages.
- The general exact-sort form follows in the same way.

**(d) Pavaux's proof, pp. 39–41** [source: my renders; gap: VIF]
- Rows L90(1)–(3), L91 and L92 are correct as counterparts. L91 uses ({c},1), a device that ludics lacks.
- The table's II(a) row and its "breaks" diagnosis are right under the one-slice reading. The padding step (p. 41: "replace … by ✠ … 𝔡_i ≼ 𝔡′_i") has no R_c⁺ counterpart: sᵐ(y) ∉ {s^{m+k}z}^⊥⊥.
- **Gap.** "Under either reading of slices, the break is at the same two devices" is not established.
  - Under the instance reading, sᵐ(y) has infinitely many slices, at one branching point. So it falls under Case I(a), whose contradiction uses Lemma 72 together with simplicity.
  - Lemma 72 (p. 28, which I read): "Let s ∈ V_B. For every prefix s′κ⁻ of s and every 𝔡 ∈ B such that s′ is a path of 𝔡, s′κ⁻ is a prefix of a path of 𝔡."
  - Its R_c⁺ counterpart fails: a numeral c ≥ m containing the prefix sᵐ does not branch. That is a third device, not padding or chattering.
- Minor wording points:
  - §0 calls ✠-padding a "refutation device", but in II(a) it is a covering device; the table describes it correctly.
  - The "Opening" row's "not available": ≼-upward closure holds trivially in R_c⁺.

**(g) v and ✠** [source: Pavaux pp. 5, 8, 9, 10; LS p. 31]
- Every property IF attributes to ✠ is supported:
  - "least element ✠" of B⁺ (p. 10), where ✠ denotes the behaviour {✠} (p. 9);
  - daimons lie in every behaviour (p. 8 and LS p. 31);
  - orthogonal to all designs (LS p. 31);
  - ≼-top: derived from LS (34) together with "every behaviour contains the daimon", and used as ≼-monotone padding on pp. 28 and 41.
- IF's "✠ is the bottom …, belongs to every behaviour, and is the ≼-top" names two objects: the behaviour {✠} and the design ✠. The R_c⁺ counterpart of the first is ∅; v is compared with the second.
- "v is the fax" is an analogy, not a result.

### 1.4 T_m at L′ (F3(f)) [verified: VIF; computed: v4]
**Shape**
- Typed: x : 2 is used at q and q′ in one star.
- Split {A1, A2}: both alternatives have the profile (ℓ,+), (q,−), (q′,−), so it is even; the guards sᵐz and s^{m+1}y do not unify.
- Skeleton: P–(S,ℓ,+), (S,q,−)–C.q and (S,q′,−)–C.q′. Each skeleton ray has one partner and no ray meets an alternative twice, so H3_c holds. The skeleton has a cycle (the double edge S–C).

**Verdicts**
- Every finite saturated diagram other than [] is a necklace of k alternative copies and k copies of C. C_i joins A_i's q′-ray to A_{i+1}'s q-ray, and each A_i has its own copy of P.
- The C-equations force A1 and A2 to alternate (q′(A1) = b = q(A2), and symmetrically), so k is even; k = 1 clashes (a = b).
- A closed n meets at most one guard, so there is no correct necklace: 0 + 1 = 1 class, pass.
- sʲ(y) meets both guards iff j ≤ m. Then every even necklace is correct and (P1) gives infinitely many classes; otherwise it passes.
- [computed: v4(a)] On my executor, closed n ≤ 8 and sʲ(v) with j ≤ 6, for m ≤ 4 at VB 8 and 10, plus 42 far pairs (m ∈ {7, 15, 30}, n ≤ 60, j ≤ 31): 0 mismatches, 0 undecided. The controls reproduce IF's.

**Consequence.** Among single-ray points at L′, Bas_N^⊥⊥ = Bas_N: sʲ(y) fails T_j. This is confirmed only for single-ray points. [−ℓ(v), −q(a)] passes ∅ and ε at L′ [v4(f)], so Lemma C, and with it IC1's "members are points", fails at L′.

**What else changes at L′** (my findings)
- **G1 fails at every sort with two closed values** [verified: VIF; computed: v4(b)].
  - The test C(c₁, c₂) = [+ℓ(c₁), −q(a), −q′(b)] + [+ℓ(c₂), −q(b), −q′(a)] + [+q(x), +q′(x)] + [] passes every closed point and rejects every point that meets both c₁ and c₂.
  - Checked at N, N × N and 2 × N: 18 points, 0 mismatches.
  - So among points, Bas_τ^⊥⊥ = Bas_τ for every such τ. This generalises TFa's G0 finding at sort 2.
- **Theorem 1 no longer describes verdicts.** A point's verdict at L′ depends on which guards it meets: s(v) passes T_0 and v fails it, though both meet ⟦G⟧.
  - The verdict depends only on that set of guards: guard variables are N-sorted, occur only in the guard, and each P copy is renamed apart [hand: VIF].
  - So ≃_c on points is still instance-set equality, and the observational order is still discrete.
- **φ loses its Var summand** [verified: VIF; computed: v4(c)].
  - z and every s(t) pass T_0, and v fails T_0. So v ∉ φ(X) for every set X of points.
  - Hence the chain from {v} is not increasing ({v} ⊄ φ({v})), so IF's "from {v} it holds" fails at L′.
  - T_N is a pre-fixed point but not a fixed point.
  - Bas_N is a fixed point and the least pre-fixed point. Theorem K's "only pre-fixed point" fails at L′.
- **IC2 changes** [computed: v4(d)]. T_m is a co-point of Bas_N. v separates it from ε, [] separates it from ∅, and s^{m′}(v) separates T_m from T_{m′}. So there are infinitely many ≃_c classes of co-points, not two.
- **η-ref survives.**
  - VH's proof is location-free.
  - [computed: v4(e)] ε, D_1 and D_2 against 1,500 random typed member-side observers at L′ (154 pass at least one): 0 separations, 0 overflow.
  - This settles the η-ref part of IF's open problem 1, at least as evidence plus VH's proof.
- **IC5 survives.** Among points, X^⊥⊥ at L′ ⊆ X^⊥⊥ at L, and both contain X, so ClosedPts is unchanged.
- **Precision on "chattering is matched".** At L′ the closure-free N is the analogue of the pure incarnation ‖⟦Nat⟧‖, not of ⟦Nat⟧.
  - Under IF's own correspondence sⁿ(y) ↔ succⁿ(✠), T_m removes points whose ludics analogues are members of ⟦Nat⟧ (p. 12, Prop 34).
  - Pavaux's chattering designs exclude only limit designs (pp. 40–41).

### 1.5 N × N (IC4, §1.8) [verified: VIF]
**(a) SC's counterexample**
- Shapes: points, row and column tails, quadrants, and D-rays.
- A D-avoiding shape covers at most one point of any diagonal other than its own. So ℕ² ∖ D(0,0) is not a finite union of shapes, and every realisable Y ⊇ ℕ² ∖ D meets D.
- [computed: v3(a)] Compactness for M = 2–5.

**(b) The escape criterion**, re-derived:
- A realisable set avoiding D is a finite union of D-avoiding shapes. Disjointness can be had by placing quadrants first, since differences of one-dimensional shapes are finite unions of shapes.
- Every infinite D-avoiding shape lies in some R_r, C_s or Δ_{δ′}. A point lies in finitely many shapes. Conversely, W ∪ F is realisable.
- Quadrants never obstruct.
- [computed: v3(b), exact] The criterion is equivalent to: for every Q, infinitely many members miss W_Q = ⋃_{r≤Q} R_r ∪ ⋃_{s≤Q} C_s ∪ ⋃_{|δ′|≤Q, δ′≠δ} Δ_{δ′}.
  - I counted the misses for 10 infinite families at M = 6, 12, 24 and Q = 1, 3, 6, decided on boxes.
  - Member families (SC's; rows {p} × ↑(2p+1); points (p, 2p+1); TFa's (even, odd); columns; D-rays D(p, 2p+1)): unbounded for every Q.
  - Non-member families: 0 misses. Their explicit tests ((x, s x) and (s x, x)) separate pair(v,v) on my executor.
  - My first proxy, the least cover size per truncation, was not faithful: for rows {p} × ↑(2p+1) one diagonal covers each truncation, but its offset grows with M. The output is kept as `v3_nxn_mincover-proxy.out`.

**The three failures**
- TFa's (×) formula: G = E ∪ {sⁿy} and H = O ∪ {sⁿy : n ≥ 1}; pair(sx, sx) is a member because the (even, odd) points escape. No rectangle lies inside D(1,1).
- The chain A_n = X_n^⊥⊥ is exhaustive, increasing and point-only, but not closure-free in the limit.
- Precision on failure 1: X^⊥⊥ remains a function of {⟦x⟧} (Theorem 1). Only the containment formula fails.

**(c) Internal completeness for the type survives**
- G1: Bas^⊥ = {∅} ∪ exhaustive splits [v3(c): 9 such tests in a 1,384-test family; 8 of 8 candidates, correlated ones included, are members].
- Lemma L gives linear co-points.
- Equality of points is instance-set equality.
- Terui's form holds.
- TFa's proof of "member iff exhaustive" (§1.5) uses only Lemma A, grounding and the co-points, all of which hold at N × N.
- [computed: v3(d)] Theorem 2 for 25 random finite X at N × N: 1,000 checks, 0 mismatches.

### 1.6 IC1, IC2, IC5 and IC6 [verified: VIF]
**IC1–IC2.** Lemmas B and C and Lemma R_N re-derived: a set of pairwise non-unifiable N-patterns has at most one tail, so the exhaustive ones are exactly the D_m. η-ref applies to D_m vs ε.

**IC5.** Holds at every sort with a finite signature, up to ≃_c (e.g. inl(x:1) ≃_c inl ⋆).

**IC6** [source: LS p. 40; Lean, d2-reading at c00059e]
- Syntax.lean l. 323: `Constellation σ := Nat → Option (IndexedAlphaStar σ)`, countable.
- LinearLocated.lean ll. 420–421: `LinearConstellations S := (∃ N, Φ.SupportBelow N) ∧ …`.
- Core.lean ll. 605–606: `Universe L := linearBase Φ ∧ Located L Φ`.
- The link IF omits: LinearAssociativity.lean l. 1067, `linearBase := LinearConstellations selectStable`.
- PartialExecutionNormalisation.lean l. 81: `SupportBelow N` means every star index is below N.

**Gap in cost item 2** ("infinite interface tests would not help", repeated in §1.13 item 2)
- It holds if P_sh's "finitely many classes" is counted up to shadows, as H words it.
- For finite constellations that is equivalent to finitely many correct saturated diagrams (VH). Extended to infinite tests, the two readings differ.
- Under the diagram-count reading (R00's FiniteClasses, the thesis's |Ex| < ∞), the infinite split {sⁿz : n ∈ ℕ} lies in Bas_N^⊥: each numeral has exactly 1 diagram. It rejects v and every sᵐ(y), which have infinitely many diagrams. So Bas_N^⊥⊥ = Bas_N.
- Infinite tests are outside the regime anyway, so this is an unstated choice in a counterfactual.

### 1.7 F4 and F5 [verified: VIF]
**F4**
- lfp = gfp = T_N in 𝔅_N.
- **Gap on the "precision".** "The top ∅^⊥ is also fixed" holds for IF's extension of φ by substitution, since no test passes both [] and the empty constellation. If s is applied to point members only, φ(∅^⊥) = T_N, and T_N is the only fixed point in the larger lattice too.
- ν = μ for N and μX.X = ∅^⊥⊥: confirmed [source: Pavaux p. 10 (⟦Nat′⟧ = ✠; List′_A = μX.(A ⊗⁺ X)); BDS p. 551 (degenerate formulas); BDS p. 557 (Def 19: ⟦0⟧ = ∅^⊥⊥, ⟦μX.P⟧ = lfp)].
- Pavaux p. 15 states d_ω as an expectation ("we should have"), not a proof.
- "ET's verification is still running" is outdated: VET has reported.

**F5**
- L2 [computed: v5(b)]: φ_L stages from ∅ (n ≤ 3) and from {w} (n ≤ 2), each prediction checked by explicit separations and a 75-test family. They match IF exactly, including x:x:[] entering at n = 3.
- N + N [computed: v5(c)]: 30 random (G, H) against a 627-test family, 0 mismatches.

### 1.8 Conservativity [verified: VIF]
- With sorted constructors, no typed constellation at finite-type or R00 sites contains z, s, nil, cons or an N- or L2-sorted variable, pads included. So the tests and unions there are unchanged, and so are M_c^gen and ≃_c.
- IF's c7 compares its executors before and after importing nx.py in one process, which only shows that the wrapper is harmless.
- [computed: v6] My executor, which always contains N, agrees with executor A on all 360 typed c7 cases.

### 1.9 Sources (my renders)
- **Pavaux, arXiv v1 (sha256 25eab55b):** pp. 5, 8, 9, 10, 11, 12, 15, 39, 40, 41 and also 27–28. Every quote IF gives is accurate.
- **Terui, preprint 2008 (b2c6ccbf):** pp. 42–43. Lemma 4.17 and the iteration passage, including the "strong separation property (Theorem 3.20)" sentence, are as quoted.
- **Locus Solum preprint (625db358):** PDF page = printed page.
  - p. 8: Def 3, "perhaps infinite, one premise for each I ∈ 𝒩".
  - p. 31: Ex 15–16, (34), (35), Thm 7.
  - p. 40: Thm 11 (56) and its binary proof.
  - IF's extension of that proof to infinitely many counter-designs via Def 3 is a reasonable reading, not a quote.
- **BDS CSL 2015 (d1f60d88):** p. 551 = PDF p. 3, p. 557 = PDF p. 9. As quoted.

### 1.10 IF's executions; generated vs supplied
**Reruns from my copy (ifcopy/)**
- c4, c4c, c7: byte-identical to IF's outputs.
- c5: identical apart from its timing line.
- SC's n_check: identical apart from timing lines.

**IF's families on my executor**
- c1 counts identical: N 2,010; N × N 24,180; N + N 3,036; L2 920 pairs; 0 mismatches.
- I added 2 × N (288 pairs) and LN (280 pairs).
- c4 (T_m), c5, c6 and c7's typed cases also reproduce.

**Unlisted supplied items**
- Finite support (R00's linear base). It is named only in IC6, yet "T_N … by compactness", the exactness criterion, the N × N biorthogonal and the failure of LS Thm 11 all rest on it.
- The up-to-shadows reading of P_sh for infinite tests (§1.6).
- The extension of φ to non-points (§1.7).
- The mapping of Pavaux's hypotheses, which IF does label as a choice.

**Label drift**
- §1.2 uses TFa's IC5 ("members are points"), while §0 uses IC5 for Terui's form.
- §1.8(c)'s "IC3 and Terui's form" is TFa's IC3.
- IF's c2 comment "Bas = 0..6, as deep as every guard" is off by one: ({0..6}, 0) passes the truncation but not 7. It is harmless there.

## 2. Repairs
1. **§0 general criterion.** "… iff every V ∖ ⟦t⟧ is empty or realisable." Nothing depends on the slip.
2. **§1.5(d).** "Under the one-slice reading (faithful: Pavaux's data designs are slices), the proof breaks exactly at II(a)'s ✠-padding and at the chattering counter-designs of I(b) and II(b). Under the instance reading, sᵐ(y) falls under Case I(a), whose step via Lemma 72 (p. 28) has no R_c⁺ counterpart." All of F3's results survive.
3. **§1.10 item 2 and §1.13 item 2.** Add "if P_sh's finiteness is counted up to shadows; counted by diagrams, the infinite split {sⁿz} gives Bas_N^⊥⊥ = Bas_N." The other cost items survive.
4. **§1.8, failure 1.** "Theorem 2's containment formula fails for infinite X; X^⊥⊥ remains determined by {⟦x⟧}, exactly by the escape criterion."
5. **§1.6 "precision".** Make it conditional on extending φ by substitution. Under the point-only extension, lfp = gfp = T_N in the larger lattice as well.
6. **§1.5(f).** "Matched in mechanism (divergence as failure). At L′ the result corresponds to ‖⟦Nat⟧‖, since T_m removes the analogues of succⁿ(✠)." Add the changes at L′ from §1.4. "From {v} it holds" and Theorem K's uniqueness do not hold at L′.
7. **§1.5(g).** Separate the behaviour {✠} (bottom) from the design ✠ (member of every behaviour; ≼-top, derived from LS (34)).
8. **§2.** Name finite support (R00's `SupportBelow`) as the supplied item behind the compactness results.
9. **Citations.**
   - Incarnation in Theorem 30 is Pavaux's Def 6.
   - d_ω (p. 15) is an expectation.
   - Unify the IC labels.

Every theorem of IF survives these repairs unchanged.

## 3. My independent code
**vif.py** is written from H §1.2 and VH's repairs and shares no code with vh, vta, vtb, tfsorts, nx or ifsem.
- **Unification:** worklist unification with triangular bindings and occurs check.
- **Typing and H3_c:** typed universe with a one-sort-per-name check; per-side splits with the shape conditions; H3_c on bundles.
- **Diagram search:**
  - breadth-first growth, branching on the first open ray over every partner (an existing free ray or a new copy);
  - partial diagrams with unsolvable equations pruned;
  - dedup by a breadth-first canonical form, minimised over roots;
  - shadows with (site, sign, rank) ports.
- **Verdicts:** a correct saturated cyclic diagram gives 'inf' by (P1). Two shadows are a decided fail. Overflow means undecided.
- **Scope:** no pads and no R00 sites. Sorts N, 1, +, ×, L2, LN and TR.
- **Semantics:** exact symbolic instance sets at N, windowed elsewhere; my own complement construction.
- **How it differs from IF's executors:**
  - A searches by DFS canonical forms with Robinson recursion;
  - B applies (P1) by DFS;
  - C counts covers.
- **What it shares with them:** the (P1) theorem, and "saturated = no free ray with a dual".
- **Corrections of my own errors:**
  - an ill-sorted random-term generator in v1 Part B, fixed by filtering;
  - the flawed N × N proxy in v3, replaced and kept on file.

## 4. Files, and how to rerun them
**Folder** (scratchpad, not durable; nothing is on a branch, in a PR or on #58): /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/VIF

| File | sha256 prefix (.py / .out) | Content |
|---|---|---|
| vif.py | 1db253295705 | executor |
| v0_smoke | 4cbdb1b96bb1 / ff130adc941a | hand cases, including T_m and TFa's cyclic test |
| v1_theorem1 | bdec1a34bfb9 / dab920f0b7d3 | Theorem 1 at 6 sorts (VB 10); Lemma A(ii) at 7 sorts |
| v2_kleene | f20f9dd54ed1 / 3c774b308aba | F1–F2 and Theorem 2_N; D = 7, \|F\| = 1,021. Earlier run: v2_kleene_edge-artefact.out (5ed5d4ac44ae) |
| v3_nxn | 96ffe74225e4 / 411f00dfa753 | N × N. Flawed first proxy: v3_nxn_mincover-proxy.out (daebb67bf313) |
| v4_chatter | d69be22037a7 / c4c6bc809aff | T_m (VB 8 and 10), C(c₁, c₂), what changes at L′, η-ref |
| v5_exact_lists_sums | ae02e7801d9d / 2b40569b8118 | complements, L2, N + N |
| v6_conserv_cmp | 040e29f46953 / 7231f49c31f5 | c7's typed cases on my executor |
| run_all.sh | ba88035c4f05 | reruns all seven scripts |

- **IF reruns:** ifcopy/rerun_*.out.
- **Also in the folder:** renders/ (19 pages), src/ (4 PDFs), text/, records/ (4 #58 comments).
- **Rerun:** `cd <folder> || exit 1`, then `sh run_all.sh` (about 2 minutes).
- **Overflow:** 0 in every decisive check.

## 5. Slips
1. **One command contained a forbidden line**, `python3 - </dev/null 2>/dev/null; true`, typed by mistake. Stdin was empty, so no code ran. The same command ran a no-op `sed` on my own file.
2. **Two commands began `cd <my folder>/ifcopy/exec || exit 1`** (or cd'd there later), a subfolder of my folder rather than the folder itself.
3. **Background runs.** Four runs went to the background (one moved there by the harness after the timeout). The harness wrote their exit logs under …/scratchpad/tasks/, outside my folder; I did not read them.
4. **Read-only access outside my folder:**
   - the evidence worktree (Read, cat, grep, ls, sha256sum, and `cp -r` of IF's folder into my folder);
   - d2-reading (the Read tool on four Lean files, and two read-only `grep -rn` runs from my folder);
   - the source PDFs, copied into src/;
   - 4 read-only `gh api` calls.

   Listings of the evidence worktree showed other agents' file names.
5. **Edits of my own files:** `sed -i` and Edit-tool changes to my scripts, and heredoc creation of run_all.sh and pagefind.awk.
6. **Generated files:** bytecode caches in my folder and in ifcopy/exec.

Nothing ran in /root/synthetic/transcendental-syntax. There were no GitHub writes, no downloads, no `-c` or `-m`, no agents launched, and no contact with other agents.
