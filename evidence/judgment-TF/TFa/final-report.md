# Agent TFa: generated one-leaf types in R_c⁺. Formation and internal completeness, for points and for tests

**Labels**
- [hand: me]: my argument.
- [hand: H], [verified: VH] and the like: another agent's result. I say where I re-derived it.
- [computed: tfN]: my scripts. Their bounds and overflow counts are in §4 and in each output. Overflow is counted separately, and no conclusion rests on it unless I say so.
- [source: …]: read on my own renders of the papers, or in the Lean source (read-only).
- [hypothesis]: a conjecture.

**The setting of every result, unless stated otherwise**
- **The regime** is R_c⁺ as the brief fixes it: H's R_c with VH's repairs, extended by generated types with nested sorts.
- **Two conventions I make explicit** (justified in §1.2 and §1.6):
  - *sorted constructors*: ⋆, inl, inr and pair occur only at positions of a generated sort;
  - *Z2*: no variable has an uninhabited sort. This matters only for 0.
- **Types:** τ ::= 1 | τ+τ | τ×τ.
  - V_τ is the finite, non-empty set of closed values.
  - T_τ is the set of typed terms, with sharing allowed.
  - ⟦t⟧ ⊆ V_τ is the set of closed instances of t.
- **Location.** L = {ℓ} is the type's own site. Members and tests are located at L in R00's sense: every ray is at a site of L or is a pad.
  - They are typed.
  - Blank stars and pads are allowed.
  - A sequent's location is its own sites, for example {i, o}.
- **Notation.** (G, k) denotes a test made of consumers [+ℓ(p)] for p ∈ G, with pairwise non-unifiable guards, plus k blank stars.
- **Equalities:**
  - ≃_c: pass/fail under P_sh against every typed test at the location;
  - ~E: pads erased, up to renaming;
  - ~ps: up to renaming.

## 0. Answers in brief

### G2′: theorem. Membership is exactly S^⊥ (the priority you set)
[hand: me; computed: tf1 (2), tf2, tf7, tf9]

**1. The co-points.**
- At its own site o, in 𝒰_c with nested sorts, a co-point of a generated type B is a typed, interface-located test that every point of B passes. Equivalently, every closed point passes it.
- I searched for co-points among blank stars, pads, − rays, stars with two rays at o and unifiable guards. Up to pads and renaming, the co-points are exactly:
  - the empty test ∅;
  - single consumers [+o(p)] with p ∈ T_B and ⟦p⟧ = V_B: ε, and its η-expansions such as [+o(pair(x, y))];
  - exhaustive disjoint typed splits, non-linear guards included. An example at 2×2 is {pair(x, x), pair(â, b̂), pair(b̂, â)}.
- No test with a blank star, a − ray, two rays at o in one star, or unifiable guards is a co-point.

**2. Up to ≃_c there are exactly two co-points, ∅ and ε.**
- Every other co-point is ≃_c ε, by VH's repaired η-ref. Its step 4 only matches closed values, so it covers non-linear refinements too.
- ∅ ≄_c ε: the observer [] passes ∅ and fails ε.

**3. Your dichotomy: the first branch, in its strong form.**
- R00 defines ⟦⊢ Γ⟧ as the orthogonal, at the placement's sites, of the pre-tensor of its formulas' tests: `placed`, `placedTests`, `tests` [source: Lean, d2-reading]. This is ludics's A ⊸ B = (A ⊗ B^⊥)^⊥.
- So ⊢ A^⊥, B = (A ⊙ B^⊥)^⊥ at {i, o}, where:
  - A is every single-star point [−i(t)] with t ∈ T_A: closed, partial, correlated and generic (G1, IC5);
  - B^⊥ is the set of co-points above.
- So the sequent's test family *is* S, VH's and TS's family, with the total single consumers added; they are ≃_c ε. Membership = S^⊥, by definition and literally.
- No interface-located typed test outside S changes a membership verdict.
  - The tests that every member passes form S^⊥⊥, which has the same orthogonal.
  - The other typed tests at {i, o} are observers for ≃_c, not tests of the sequent. Examples are the graph probes [−i(c)] ⊎ [+o(d)] and [−i(a)] ⊎ []. The latter fails every member, so "all typed tests at {i, o}" cannot be the sequent's tests.

**4. (TS-H4) = (J-H6), for single-leaf generated types: theorem.**
- An R_c-admissible arrow A → B is a member iff it is exhaustive.
- [computed: tf2 (B)] 280 random arrows over 7 type pairs, 216 of them exhaustive: 0 exceptions, 0 overflow.

**5. It extends to C_c's case-typed ⅋-stages, at the root placement.**
- **Domains.** The members of A₁ ⅋ A₂ at {i₁, i₂} are exactly the typed ⅋-points: one star, one − ray per leaf, correlated ones included [tf7 (a)]. So H's ⅋-point tests are the domain side.
- **Codomains.** The tests of B₁ ⅋ B₂ form a biorthogonal. At the interface they are:
  - the pairs C₁ ⊎ C₂ of co-points;
  - when one of C₁, C₂ is ∅, variants whose consumer stars also carry rays of the members' sign at the empty site.
- These extra rays never link with an admissible arrow, because R00's `rightSigns` forbids test-sign rays at its leaves. They change no verdict [tf9 (d): 578 such tests, 0 differences].
- So member ⟺ exhaustive for ⅋-domains and ⅋-codomains [tf7 (b), tf9 (d): 140 arrows, 0 exceptions].
- The hand argument uses only Lemma A (§1.1), so it covers B4's B, E and N as well.

**6. Two precisions for TS.**
- **(a) Non-determinate members.** The sequent also has non-determinate members: the generic output [+i(w), −o(v)], and arrows with one generic alternative.
  - They are ≃_c to no admissible arrow: graph probes separate them from all 216 determinate members [tf2 (C)].
  - So "member of ⊢ Δ^⊥, E" is not the same as "arrow of M_c^gen".
  - Determinacy stays supplied, and every universal property must quantify over admissible arrows.
- **(b) The untyped universe.** There, VH's junk co-points exclude these non-determinate members [tf8]. But the generic and partial points are lost.

### The other gates
- **G0, location: calibrated** [hand: me; computed: tf4].

  | Test | Under the interface convention |
  |---|---|
  | VH's [+ℓ(l)] ⊎ [] | at the interface; excluded by typing, not by location |
  | SB's [+ℓ(â)] ⊎ [] | typed and at the interface: remains. Never a co-point of a full type; it is what cuts X^⊥⊥ to {⟦t⟧ ⊆ X} |
  | SB's extra-site test (internal link at an R00 site) | excluded. At L ∪ {q} its generalisation rejects every point with ≥ 2 closed instances, for every τ |
  | **New:** a cyclic test with *case-typed* extra sites | excluded. At L ∪ {q, q′} it rejects the generic point with no untyped site at all |
  | blank-star tests S ⊎ [] | remain. They are the anti-monotone tests |

  - At the interface, in the typed universe, nothing is location-dependent.
  - Keep both conventions.
- **G1, formation: theorem.**
  - At L, Bas_τ^⊥⊥ = {[−ℓ(t)] : t ∈ T_τ}, up to pads and renaming, for every τ.
  - Induction on τ is needed only for Lemma A.
  - [computed: tf1] 8 sorts, 127,446 point–test pairs, 0 mismatches.
- **G2, points: theorem.**
  - (+): (inl Bas_A ∪ inr Bas_B)^⊥⊥ = inl T_A ∪ inr T_B ∪ Var_{A+B}.
  - (×): pair(Bas_A, Bas_B)^⊥⊥ = pair(T_A, T_B) ∪ Var_{A×B}, correlated pairs included.
  - General forms for arbitrary behaviours:
    - the LS analogue: Var is a member iff both components are exhaustive;
    - the BF analogue: unshared pairs are members componentwise, correlated pairs by a rectangle condition.
  - LS's superposition route works under a shape condition (§1.4).
  - BF's (⋆) holds for every test, beyond one-ray tests and beyond the interface.
  - The BF route cannot decide the correlated points.
- **IC3: theorem.** For X ⊆ Bas_τ, X^⊥⊥ = {[−ℓ(t)] : ⟦t⟧ ⊆ X}. So ClosedPts(X^⊥⊥) = X.
- **IC5: theorem, literally.**
  - Every member of every X^⊥⊥ is a single-star point, up to ~E.
  - On points, ≃_c is equality of instance sets.
- **G7, the empty type.**
  - ∅^⊥⊥ = ∅ at L: theorem.
  - A typed 0 exists under Z2, with T_0 = ∅ = Bas_0^⊥⊥, and A + 0 ≅ A.
  - **Obstruction:** 0 is not initial in M_c^gen up to ≃_c, under either convention (§1.6).
- **Conservativity: theorem.**
  - No verdict changes on R00 constellations, or on B, E and N.
  - B ↦ 1+1 and E ↦ (1+1)+1 preserve every verdict.
  - On the common fragment, R00's D2 and H's D2 analogue coincide. Off it, ≃_c is strictly coarser than ~E, even without alternatives.

## 1. Results

### 1.1 The two lemmas behind everything [hand: me]
**Lemma A (inhabitation and unification).** By induction on τ, under Z2:
- (i) every t ∈ T_τ has a closed instance;
- (ii) t, p ∈ T_τ, renamed apart, unify iff ⟦t⟧ ∩ ⟦p⟧ ≠ ∅;
- (iii) T_τ is closed under mgus.

*Proof.*
- (iii): each equation in Robinson's algorithm relates terms at one sort position. For example, inl(s) = inl(s′) at A+B decomposes to s = s′ at A. So a variable is bound only to a term of its own sort.
- (ii): a common instance gives a unifier. Conversely, ground tθ = pθ, using (i) and (iii).
- Under Z1, (i) and (ii) fail at sorts containing 0 (§1.6).

**Lemma B (tests and counts at L = {ℓ}).** Let P = [−ℓ(t)] with t ∈ T_τ, and let T be typed and located at L.
- If T has a − ray at ℓ, P fails T. Either some + ray or bundle of T has two skeleton partners, which breaks H3_c, or P and the − star form two components.
- A star of T with two + rays at ℓ breaks H3_c.
- So, up to pads, T = (G, k). Two or more consumers form a split, which needs pairwise non-unifiable guards.
- **The count.** The saturated diagrams are:
  - {P, A_g} for each g ∈ G, or {P} if G = ∅;
  - one diagram for each blank or pad-only star.

  All the {P, A_g} share one shadow. So #classes = [G = ∅, or t unifies with some g ∈ G] + k.

### 1.2 G0: location [hand: me; computed: tf4; tests from VH and SB]
**Theorem 1 (instance-set semantics).**
- *Location and equality:* L = {ℓ}, 𝒰_c with nested sorts, under P_sh.
- *Statement:* P_t ⊥_c (G, k) iff one of:
  - G = ∅ and k = 0;
  - G ≠ ∅, k = 0 and ⟦t⟧ ∩ ⟦G⟧ ≠ ∅;
  - G ≠ ∅, k = 1 and ⟦t⟧ ∩ ⟦G⟧ = ∅.
- Every other typed test at L is passed by no point.
- So verdicts depend on t only through ⟦t⟧. *Proof:* Lemmas A and B.
- [computed: tf1 (1)] 0 mismatches in 127,446 pairs, over 8 sorts (1, 2, 3, 1×1, 2×1, 1+(1×1), 2+2, 2×2) and 5,751 tests, malformed and pad variants included.
- **Consequence:** at the interface, the only tests are typed consumer splits and blank stars. No test there depends on the location.

**The calibrations.**
- **VH's untyped test.** At ℓ, but untyped, so the typed universe excludes it.
  - Generalised: in the untyped universe, [+ℓ(t[x := l])] ⊎ [] lies in Bas^⊥ and rejects t, for every non-closed t.
  - [tf4 (U)] 58 points, 0 failures. Typed: no closed point passes it.
  - So untyped, Bas^⊥⊥ is the closed points only (VH, generalised).
- **SB's non-exhaustive-basis test [+ℓ(c)] ⊎ [].** Typed and at the interface, so it remains.
  - It lies in X^⊥ iff c ∉ X.
  - It rejects exactly the points with c ∈ ⟦t⟧.
  - [tf4 (N)] 0 failures.
- **SB's extra-site test.** It has the site q ∉ L and an internal link, so the convention excludes it. Generalised at L′ = {ℓ, q}, with q an R00 site:
  - T_t = Σ_{c ∈ V_τ} [+ℓ(c), −q(r_c)] + [+q(l)], with r_{c₁} = l for one c₁ ∈ ⟦t⟧ and r_c = r otherwise.
  - T_t is typed, an even split, satisfies H3_c, and every closed point passes it.
  - t fails it with 2 shadows whenever |⟦t⟧| ≥ 2.
  - Points with |⟦t⟧| = 1 are ≃_c their instance at every location. Their variables all have singleton sorts, so solvability is the same.
  - So at L′ the single-star members are exactly the points with one closed instance.
  - [tf4 (Q)] 18 points rejected; 54 single-instance points agree with their instance on 300 random L′-tests each.
- **New: a cyclic test with case-typed extra sites** q, q′ of sort 2. Its location is L ∪ {q, q′}, with internal links:
  - the test: T = [+ℓ(a), −q(a), −q′(b)] + [+ℓ(b), −q(b), −q′(a)] + [+q(x), +q′(x)] + [];
  - the skeleton has a cycle, and covers of the cycle replicate the point;
  - a closed point forces every copy of the split onto one alternative, which [+q(x), +q′(x)] forbids, so closed points get 0 + 1 = 1 class;
  - the copies of the generic point are renamed apart and may alternate, so every even cover is correct: infinitely many classes [hand: me];
  - [tf4 (C)] at VB = 6, 8, 10 and 12, a and b pass with 1 class, and inl(x) (x : 1) passes; v has 2, 2, 2 and 3 correct classes. So v fails within the bound even without counting overflow as failure.
  - SB's typed-q control passed v because its skeleton was a tree.
  - So location dependence needs internal links at extra sites, through one of two mechanisms:
    - a payload-dependent link at an untyped site (SB);
    - or a cycle that replicates the point (new).
  - With typed extra sites and forest skeletons, I find no rejection [tf4 (T): 107 tests in Bas^⊥, 0 rejections; hand sketch in §3].
- **Blank-star tests** are the (G, 1) tests. They pass exactly the points that S faces but does not match.
  - For a full type none is a co-point, because every typed pattern has a closed instance.
  - They give IC3's upper bound and ∅^⊥⊥ = ∅.

**Changing the conventions, both ways.**
- **Dropping the interface convention:**
  - the generic and partial points leave the type, so G1 fails and G2 loses its Var summand;
  - tests with internal sites are not closed under execution (SB2).
  - (TS-H4) itself survives, since closed points remain.
- **Dropping blank stars:**
  - X^⊥⊥ becomes upward-closed: {t : ∃x ∈ X, ⟦x⟧ ⊆ ⟦t⟧};
  - the generic point becomes a member of every non-empty sub-basis biorthogonal, daimon-like;
  - IC3's ClosedPts(X^⊥⊥) = X survives, but its exact description is lost;
  - ∅^⊥⊥ = ∅ survives, through the tests ∅, [+ℓ(x)] and [−ℓ(y)];
  - G1, G2′ and (TS-H4) are unchanged;
  - but VH's T₁ form of the D2 analogue loses its probe ⊎ [], and R00's D2 proof uses blank stars (SB's record).
- **So keep both conventions.**
- **Sorted constructors:** without them, R00 positions gain new function symbols, which is a signature extension. With them, the R00 fragment is literally unchanged [tf6 (C1)].

### 1.3 G1, the biorthogonal of any set of points, IC3, IC5 [hand: me; computed: tf1]
*Location and equality throughout:* L = {ℓ}, 𝒰_c with nested sorts, under P_sh.

**Lemma C (root forcing).** If Φ passes ∅ and ε, then Φ ~E [−ℓ(t)] with t ∈ T_τ: one star with one ray, of sign −.
- *Proof.*
  - Against ε, every −ℓ ray needs exactly ε's ray as its partner, so Φ has no + ray at ℓ.
  - ε's ray has at most one partner, so Φ has at most one − ray at ℓ.
  - With no − ray, ε forms its own class.
  - Against ∅, every other star is an isolated class.
- Since ∅ and ε lie in X^⊥ for every set X of points, **every member of every X^⊥⊥ is a single-star point (IC5, literally).**

**Theorem 2.** For any set X of typed points:

X^⊥⊥ = {[−ℓ(t)] : t ∈ T_τ, ∃x ∈ X with ⟦x⟧ ⊆ ⟦t⟧, and ⟦t⟧ ⊆ ⋃_{x∈X} ⟦x⟧}.

- *Proof.*
  - Every non-empty Y ⊆ V_τ is realised as ⟦G⟧ by G = Y.
  - t passes every (G, 0) in X^⊥ iff t meets every transversal of {⟦x⟧}. That holds iff some ⟦x⟧ ⊆ ⟦t⟧: otherwise, pick y_x ∈ ⟦x⟧ ∖ ⟦t⟧.
  - t passes every (G, 1) in X^⊥ iff ⟦t⟧ ⊆ ⋃⟦x⟧.

**Corollaries.**
- **G1:** Bas_τ^⊥⊥ = T_τ.
- **IC3:** X^⊥⊥ = {t : ⟦t⟧ ⊆ X} for X ⊆ Bas_τ. This is Terui's Lemma 4.17 analogue [source: Terui preprint 2008, p. 42: ‖D^⊥⊥‖ = D].
- **SA's IC4:** v ∈ X^⊥⊥ iff ⋃⟦X⟧ = V_τ.
- **Terui 4.18's analogue:** C[X]^⊥⊥ = C[X^⊥⊥]^⊥⊥ for C = inl, inr, pair, with components renamed apart.
- [computed: tf1] Bas^⊥ matched the prediction, with 0 mismatches.
  - IC3 holds for all 56 subsets X ⊆ Bas_τ.
  - Theorem 2 holds for 480 random sets.
  - Among 1,401 candidates, only single-star points (and their pad variants) are members.
  - 959 overflow pairs, all on non-point candidates. Every rejection has an overflow-free witness.

**Equality of points.**
- [−ℓ(t)] ≃_c [−ℓ(t′)] iff ⟦t⟧ = ⟦t′⟧, iff their value-side expansions agree up to renaming.
  - The expansion turns each product variable into pair(x, y) and each unit variable into ⋆.
  - [hand: me, a sketch for the expansion; computed: tf1 (6): 688 pairs, and tf6 (C5): 588 ≃_c-pairs, none of them ~E, all with equal expansions]
- So v ≃_c pair(x, y) as absolute points at L.
- Value-side η exists only for products and units. A value cannot be split at a sum: [−ℓ(inl x)] + [−ℓ(inr y)] fails ∅. The sum's η lives on the test side, as splits.

**Correlated points.** These are the terms with a variable shared across positions, such as pair(v, v), pair(v, inl(v)) and inl(pair(v, v)).
- When the shared variable's sort has two or more closed values, the point is separated from its decorrelation in both directions. At 2×2, [+ℓ(pair(a, b))] passes pair(v, w) and fails pair(v, v), while [+ℓ(pair(a, b))] ⊎ [] does the opposite [tf3 (R)].
- Neither separating test is a co-point. Both points are members.
- At singleton sorts the sharing is invisible: pair(x, x) ≃_c pair(x, y) for x, y : 1 [tf3 (R)].

### 1.4 G2: the ludics routes [hand: me; computed: tf3]
*Location and equality:* L = {ℓ}, 𝒰_c with nested sorts, under P_sh.

**(+), Locus Solum's route** [source: LS preprint, Thm 11, p. 40; Def 29 and Prop 8, p. 38]
- **The superposition lemma.** Let S = (Q, k) be a test of A with Q ≠ ∅ and k ∈ {0, 1}. S⁺ consists of the consumers [+ℓ(inl q)] for q ∈ Q, completed:
  - by [+ℓ(inr y)] if k = 0;
  - by one blank star if k = 1.

  Then inl(s) passes S⁺ iff s passes S, and every inr(u) passes S⁺.
- **The shape condition.** The superposed split has one blank-star count, so the two components must agree:
  - a test without a blank star is completed by ε on the other side;
  - a test with a blank star is completed by nothing.

  Superposing components with different blank counts never restricts correctly [tf3 (P): 0 of 1,222].
- Evenness is automatic at L, since every alternative is a one-ray consumer. At larger locations it is a real condition: profiles that differ give an uneven split, outside 𝒰_c.
- **The general formula.** For behaviours G of A and H of B:

  (inl G ∪ inr H)^⊥⊥ = inl G ∪ inr H ∪ (Var_{A+B} if ⟦G⟧ = V_A and ⟦H⟧ = V_B; nothing otherwise).

  This is the analogue of Pavaux's Thm 8 and Terui's result [source: Pavaux, arXiv v1, p. 5], with the daimon ✠ replaced by Var only for exhaustive components.
- [computed: tf3 (P)] 1,222 cases (behaviour pair, test), 0 failures.

**(×), Basaldella–Faggian's route** [source: BF, LMCS 2011, Prop 5.1, p. 25; (⋆) and Remark 5.2, p. 26]
- **Root forcing.** In 𝒰_c, typing forces the head of the point. In the untyped universe, [+ℓ(pair(x, y))] does it.
- **(⋆), for every test S** (any location; only the guards at ℓ are lifted):

  [−ℓ(pair(s, u))] ⊥_c S↑ ⇔ [−ℓ_A(s)] ⊥_c S, for every s and u, correlated pairs included.
  - *Proof:* the graphs, diagrams, H3_c, split shapes and shadows coincide, diagram by diagram.
    - The equation systems differ only in pair(s, u) = pair(p, y_p).
    - Each y_p is fresh and occurs once, so solutions extend and restrict.
  - [tf3 (X)] 0 mismatches in 48,395 interface pairs and in 4,800 extra-site pairs.
- **The route proves the componentwise half**, s ∈ G and u ∈ H. **It cannot decide correlated points.**
  - With G = H = {v}^⊥⊥ = Var₂, pair(v, v) passes all 38 lifted tests.
  - Yet pair(v, v) ∉ pair(G, H)^⊥⊥: the anti-diagonal split {pair(a, b), pair(b, a)} rejects it. That test is not rectangular.
- **The general formula.** pair(G, H)^⊥⊥ consists of:
  - the unshared pairs pair(s, u) with s ∈ G and u ∈ H;
  - the correlated pairs whose ⟦·⟧ contains some ⟦g⟧ × ⟦h⟧ and lies in ⟦G⟧ × ⟦H⟧;
  - Var_{A×B}, iff both components are exhaustive.

  [tf3 (R)] 30 random pairs of behaviours, 0 mismatches.
- For full types, every correlated typed point is a member.
- Variable sharing is where R_c goes beyond ludics designs.

### 1.5 G2′ and the sequent [hand: me; computed: tf2, tf7, tf8, tf9; source: Lean]
**Theorem (co-points).** At {o}, in 𝒰_c with nested sorts, B^⊥ is exactly as in §0, item 1.
- *Proof:* Lemma B.
  - ∅ is the only test without consumers that passes.
  - With consumers, a closed point that a guard matches forces k = 0.
  - Then every closed point must be matched.
  - Conversely, each listed test is passed by every typed point, by Lemma A.
- **Up to ≃_c (all typed observers at L)** there are two classes, [∅] and [ε].
  - η-ref (VH's hypotheses: ε has exactly one + ray at a case-typed site; the refinement {w ↦ p_i} is fresh, exhaustive and disjoint).
  - [tf2 (A)] 365 non-empty co-points, 119 of them with a non-linear guard, against tf1's 1,195 observers: 0 differences from ε, 0 overflow.

**Theorem (sequent).** By R00's convention [source: Lean, d2-reading]:
- `Interpretation.lean`: `tests` (l. 437), `placedTests` (l. 552), `placed` (l. 558);
- `BehaviourConnectives.lean`: `pretensor` (l. 81).

Membership in ⊢ A^⊥, B is orthogonality to S = {[−i(a)] ⊎ C : a ∈ T_A, C ∈ B^⊥}.

**(TS-H4) = (J-H6).** f is R_c-admissible: typed, determinate, and made of stars [+i(π_k), −o(t_k)] whose guards are pairwise non-unifiable. Then f is a member iff it is exhaustive.
- *Proof (⇐).* The skeleton is the path P – S_f – C, so there is one shadow.
  - Ground a ∈ T_A, match the result by some π_k, ground t_kρ, and match that by C.
  - This gives a correct diagram, so 1 class.
- *Proof (⇒).* Let P present an uncovered closed value and take C = ∅. Then there are 0 classes.
- (⇐) does not need determinacy, which is why non-determinate members exist.
- [tf2 (B)] 280 arrows, 0 exceptions.

**Non-determinate members** [tf2 (C)]
- The generic output passes every graph probe [−i(c)] ⊎ [+o(d)]. A determinate member passes exactly one d for each c.
- So it is separated from all 216 determinate members, in all 7 type pairs.
- Arrows with one generic alternative behave likewise.

**The untyped universe** [tf8, 3 type pairs]
- With VH's junk co-points, such as [+o(l)] ⊎ [] and splits with a junk alternative:
  - 76 determinate exhaustive arrows are members in both universes;
  - 14 determinate non-exhaustive arrows are members in neither;
  - the 6 non-determinate arrows are members only in the typed universe.
- So the untyped universe forces closed outputs on closed inputs, at the price of the generic points.

**⅋-stages.**
- **Domains.**
  - The tests of the domain formula (A₁ ⅋ A₂)^⊥ are the members of A₁ ⅋ A₂ = (A₁^⊥ ⊙ A₂^⊥)^⊥, which are exactly the typed ⅋-points. *Proof:* root forcing with ε₁ ⊎ ε₂ and ∅ ⊎ ∅, then grounding.
  - [tf7 (a)] all 206 ⅋-points are members, 46 of them correlated; none of 800 other candidates is.
- **Codomains.**
  - The tests of B₁ ⅋ B₂ are (B₁^⊥ ⊙ B₂^⊥)^⊥⊥. At the interface, they are the pairs of co-points, plus the decorated variants of §0, item 5.
  - Stars or splits that reach both sites make a double link with the generic ⅋-point, hence infinitely many classes (P1).
  - [tf9 (c)] 396 pairs and 160 decorated tests pass every ⅋-point.
    - 832 other candidates fail: two-site stars, blank-star variants, − rays, and decorations beside a non-empty side.
    - 2,700 overflow pairs, all on two-site stars. Every rejection has an overflow-free witness.
    - The sample contained no two-site star whose two guards are total and independent. Those rest on (P1) [verified: VH; Lean `not_finiteClasses_of_onCycle`].
  - [tf7 (b), tf9 (d)] member ⟺ exhaustive, 0 exceptions in 140 arrows; 0 differences between decorated tests and their bases.

### 1.6 G7: the empty type [hand: me; computed: tf5; source: Lean `AdmissibleAt`]
**∅^⊥⊥ = ∅, at every location.**
- Φ ⊎ [] has one more class than Φ, so no Φ passes both [] and ∅.
- Without blank stars the same holds: ∅, [+ℓ(x)] and [−ℓ(y)] cannot all pass, by H3_c.
- [tf5 (E)] 0 of 144 candidates pass.
- Ludics differs: there 0 = {Dai}. Terui's empty connective has an empty incarnation [source: Terui, p. 42].

**Z1 (variables of sort 0 allowed).**
- **G1 fails at 1+0.** [+ℓ(inr z)] ⊎ [] is in Bas^⊥ and rejects the generic point w.
- **η-ref fails.** id_{1+0} and [+i(inl x), −o(inl x)], which is exhaustive over the closed values, are separated by [−i(inr z)] ⊎ [+o(w′)].
- **0 is not initial.** The arrows 0 → B, namely [+i(z), −o(c)] for each c and ∅, are pairwise separated [tf5 (Z1)].

**Z2 (no variable at an uninhabited sort).**
- T_0 = ∅ = Bas_0^⊥⊥, and G1 holds for every type built from 0, 1, + and ×.
- **A + 0 ≅ A.** inl∘out ≃_c id_{A+0} by η-ref. [tf5] 0 differences on 1,326 tests.
- A × 0 has no terms.
- **But 0 is not an object of M_c^gen.**
  - No ray is typed at a 0-leaf, so R00's leaf coverage (`AdmissibleAt.complete`) fails, and 0 has not even an identity.
  - Admitting the empty constellation, which is a vacuous member of ⊢ 0^⊥, B, does not help, because composition is not closed:
    - h∘∅ is h fed B's absolute generic point, with frozen cut rays;
    - it is untyped under VH's sorting of pads, and ≄_c ∅ either way: the tests [+o(w)] and [+o(⋆)] separate them [tf5 (Z2)].
- **So 0 is initial only relative to its sequent's empty set of tests, not up to ≃_c.**

### 1.7 Conservativity and D2 [hand: me; computed: tf6]
- **The R00 fragment, and B4's B, E and N.**
  - With sorted constructors, typed constellations at R00 or B/E/N placements have exactly the tests they had before.
  - [tf6 (C1, C2)] 9,000 random pairs, 1,116 of them passing: 0 differences.
- **The translation φ: B ↦ 1+1, E ↦ (1+1)+1.** It preserves the graph, the splits, the unification problems and the shadows.
  - [tf6 (C3)] 6,000 pairs, 762 of them passing: 0 differences. Overflow pairs are counted, and are identical on both sides.
- **H §1.7, as corrected by VH** (typed universe, own location):
  - B's members are â, b̂ and v.
  - 1+1 has 5 members in 3 ≃_c-classes: {inl ⋆, inl x}, {inr ⋆, inr x} and {w} [tf6 (C4)].
- **D2.** On the common fragment (R00 placements, no case-typed site), P_sh is R00's pole and ~Eη = ~E. So R00's D2 and H's D2 analogue coincide, and nested sorts add nothing.
  - At case-typed sites, ≃_c is strictly coarser than ~E, even without alternatives. Examples: [−ℓ(w)] ≃_c [−ℓ(pair(x, y))], [−ℓ(x : 1)] ≃_c [−ℓ(⋆)], and id_1 ≃_c const ⋆.

## 2. What is generated and what is supplied
| Item | Generated by interaction | Supplied |
|---|---|---|
| ⋆, inl, inr, pair; the types; nested sorts; sorted variables and constructors; Z2 | — | yes |
| Typed duality, H3_c with bundles, shadows, the one-class pole | — | yes (R_c) |
| The interface convention, blank stars, R00's sequent convention | — | yes (R00) |
| Each type's members, T_τ = Bas_τ^⊥⊥ (generic, partial and correlated points included) | yes, given the above | — |
| The members' shape: one star, one − ray | yes (forced by ∅ and ε) | — |
| The biorthogonal of every set of points (Theorem 2); equality of points | yes | — |
| The co-points (G2′); the tests of the ⅋ of case types | yes | — |
| Exhaustive ⟺ member, for admissible arrows | yes | — |
| Determinacy | no, in 𝒰_c. Yes in the untyped universe, but at the cost of the generic points | yes (admissibility) |
| The generic point's membership | only at the own location, in 𝒰_c, for exhaustive bases | the location and the typing |
| The empty type | ∅^⊥⊥ = ∅ | the sort 0 and Z2; initiality fails |

## 3. Open problems
1. Multi-site members at larger locations. At L ∪ {q}, I classified only the single-star points.
2. Typed extra sites. My sketch says that forest skeletons reject no typed point, since shadows there do not depend on payloads; cyclic skeletons can (§1.2). An exact criterion is not written.
3. **The arrow side (TFb's gate):** the classification of all members of ⊢ A^⊥, B up to ≃_c.
   - [hypothesis] They are the exhaustive "relational" splits.
   - Their ≃_c-classes would be the total maps from V_A to the non-empty realisable subsets of V_B. Determinacy would select the functions.
4. ⅋-stages with n > 2 (a hand sketch only), and with R00 literals Y_i (not done).
5. A full proof of the value-side expansion normal form (a sketch only).
6. Whether another notion of arrow out of an uninhabited leaf could make 0 initial. This would need relaxed leaf coverage, and a wiring that keeps h∘∅ empty.
7. Infinite types. G1, G2′ and (J-H6) hold for N by the same lemmas [hand: me; not computed]. Theorem 2's exact formula needs finite V_τ.

## 4. Files, and how to rerun them
**Folder** (scratchpad, not durable; nothing is on a branch, in a PR or on #58): /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-TF/TFa

| File | sha256 (.py / .out) | Content |
|---|---|---|
| vh.py, vharrows.py | 1ff310dea0aa, 034563caff61 | VH's code, copied unchanged |
| tfsorts.py | 717d3cd6e3c8 | Nested sorts; Z1/Z2; sorted constructors. It also patches VH's `skel`, which crashes on a pad inside a split alternative (a crash fix only) |
| tf0_smoke | ae9b200ec36f / c985b56bbe29 | Smoke test |
| tf1_points | eefdde72b36e / 0fde27f5cb47 | Theorem 1, G1, IC3, IC5, Theorem 2, co-points |
| tf2_sequent | a592b353a9d2 / a0ed639b685a | G2′, (TS-H4), non-determinate members |
| tf3_routes | 9624998d088a / 662bf863f752 | LS and BF routes, (⋆), the rectangle condition |
| tf3b_star_debug | 1f7db2445d16 / ca3d163bab05 | Diagnoses a harness bug of mine: tf3's first lift rewrote +q rays. Fixed; now 0 mismatches |
| tf4_location | f7b27b6ccf41 / ebbd50966098 | G0 |
| tf5_empty | aa251e410f23 / 6f98352257ad | G7 |
| tf6_conservativity | 6411e47b7bfa / 5e574512240a | Conservativity, φ, D2 |
| tf7_par | ede9339e1121 / 4f093ce29d2c | ⅋-domains |
| tf8_untyped_sequent | d05fe27d4a36 / 817b6c53291f | The untyped comparison |
| tf9_parcodomain | 8aa4a8759381 / 4a3253b94697 | ⅋-codomains, decorated tests |

- **Rerun:** `cd <folder> || exit 1`, then `python3 -I tfN_….py > tfN_….out` for each script.
  - Running times: tf1 about 140 s, tf3 about 90 s, tf7 about 150 s, tf9 about 480 s; the others under a minute.
  - Every script was rerun in order after the final version of tfsorts.py. The outputs are identical apart from timing lines.
- **Bounds:** VB = 10 throughout (6–12 in tf4 (C)).
  - Test families: closed guard sets of every size, pattern sets of at most 3, and k ≤ 2.
  - Random case trees use at most 4 refinement steps.
- **Also in the folder:**
  - records/: the seven #58 comments, fetched read-only;
  - src/: copies of the four PDFs;
  - renders/: LS pp. 38, 40; BF pp. 25–26; Terui pp. 41–43; Pavaux p. 5.

## 5. Slips
1. **Listings outside my folder.**
   - I listed target-TF/ and briefs/, which showed the TFb and TS folder names and the other agents' brief names. I read only final-TFa.md.
   - I listed the scratchpad's top-level folders and target-B4/sourceSB/.
   - I never opened TS's or TFb's folders.
2. **One command ran with its working directory in the evidence worktree:** `cd <EV> || exit 1`, then `ls`. It was a read-only listing; nothing was written or executed there.
3. **Read-only access outside my folder:**
   - the evidence worktree (Read, cat, sed, grep, ls; cp of vh.py and vharrows.py);
   - d2-reading (ls, find, grep, sed; one sed call failed on a malformed option, and nothing ran);
   - the source PDFs (cp into src/, rendered with pdftoppm);
   - seven read-only `gh api` calls.
4. Python wrote bytecode caches (`__pycache__/`) in my folder.
5. A no-op `cat > /dev/null <<'EOF'` heredoc in one command.
6. I stopped one of my own background runs (tf9) with TaskStop to add test families, and reran it.

Nothing ran in /root/synthetic/transcendental-syntax: every Bash command began with `cd <folder> || exit 1`. There were no GitHub writes, no Lean, no use of `python3 -`, `-c` or `-m`, and no contact with other agents.