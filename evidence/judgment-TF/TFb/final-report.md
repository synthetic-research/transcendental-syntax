# Agent TFb: generated one-leaf types in R_c⁺. Arrows, elimination, equations, the closure principle and reuse

**Conventions.**
- **Regime.** R_c⁺ is as in the brief: H's R_c with VH's repairs and nested sorts. I made no regime change; two clarifications and one code fix:
  - **Interface-located tests:** every ray of a test sits at a site of the location and carries the sign opposite to the member's there, so a test has no internal links. Blank stars are allowed.
  - **Members of a type at its own location {ℓ}:** they carry the member sign (−).
  - **Code fix:** VH's `typed` kept one sort per name per payload, so `pair(v:A, v:B)` slipped through. My `gvh.py` checks every occurrence.
- **Locations.** Arrow sequent: {p (input, member +), q (output, member −)}. Type: {ℓ}. ⅋-context: {p0, p1}.
- **Equalities.**
  - ~ps: equal presentations.
  - ≃_c: same pass/fail under P_sh against all typed interface tests at the stated location.
  - **verdict equality:** the same pass/fail for each given test.
- **Labels.** [hand: me]; [computed: script]. Overflowing tests are counted separately everywhere: about 15–25% of the random interface tests, essentially those containing a double-link star (a cycle). Verdicts use VB = 8; execution uses 10–12.
- **TFa hypotheses.** I re-derive both for single leaves (§1.7). TFa's results govern.
  - **(TFb-H1)** The members of a generated τ at {ℓ} are exactly the single-star points [−ℓ(s)], s ∈ T_τ, plus plain rays.
  - **(TFb-H2)** τ^⊥ at {ℓ} = {∅, universal single consumers [+ℓ(g)] (every closed value an instance of g), exhaustive typed splits}, plus plain rays.
- **Arrows of M_c^gen, A → B.** Single-leaf stars [+p(π_k), −q(t_k)] with π_k ∈ T_A and t_k ∈ T_B, satisfying:
  - determinate: vars(t_k) ⊆ vars(π_k);
  - pairwise non-unifiable guards;
  - exhaustive on CP(A) (closed values);
  - taken up to ≃_c at {p, q}.
  - f̄ is the (partial) function on closed points.
- **Composition** is VH's wired cut, Ex(f ⊎ K ⊎ g).

## 0. Answers in brief

**G3, elimination (arrow side): theorem.**
- **Sums.** M_c^gen(A+B, C) ≅ M_c^gen(A, C) × M_c^gen(B, C), by h ↦ (h∘inl, h∘inr), with inverse the copairing split. Unique up to ≃_c.
- **Products.** Every arrow out of A×B is ≃_c a split whose guards are pair patterns, and every function CP(A)×CP(B) → CP(C) is realised. These are the joint pair-pattern splits.
- **Calibration** [computed]:
  - XOR is realised in three presentations: ground, non-linear `pair(x,x)`, and case on the first component. All are members and pairwise ≃_c.
  - All 16 ground splits 2×2 → 2 are members, and all 240 ordered pairs are separated by closed probes. So |M_c^gen(2×2, 2)| = 16.
- **Contrast: C_c(2⅋2, 2) has 8 arrows and 6 functions, all separable.** In SA's MALL terms:
  - maps out of 2⅋2 live in ⊢ 2^⊥ ⊗ 2^⊥, 2;
  - the ⊗ rule splits the context {2}, so the output goes with one input;
  - the other premise is ⊢ 2^⊥ alone. In R_c it is inhabited by the counit ε. In ludics it is inhabited by the negative daimon. In plain MALL it is unprovable, so plain MALL has no such maps at all [hand: me].
  - The stellar form of the split: the ⅋-point is one star holding both inputs. A star reading both inputs either closes a solvable cycle, which has infinitely many classes (P1), or is an alternative of two splits, which H3_c's shape clause forbids.

**The universal properties in M_c^gen: theorem.** A×B is a product, A+B a coproduct, and 1 is terminal. In review 30's sense, existence is by membership (exhaustive ⇒ member) and uniqueness is by separation.

**The pairing obstruction: theorem.**
- **Behavioural form, for any constellation, internal sites allowed.** Suppose some P passes [−p0(s), −p1(t)] ⊎ [+o(d)] exactly when d = c(s,t). Then c depends on one argument only. So for |CP(A)|, |CP(B)| ≥ 2 no constellation computes pairing from ⅋-pairs.
- **Execution form.** It follows for constellations without internal links, via G4. For constellations with internal typed sites it is supported by computation: 526 functional members, none jointly dependent, no pairing.
- **pack** is not a member: it has cyclic covers against every ⅋-point test.

**G4, the closure principle: theorem, with precise obstructions.** This answers H's open problem 1 in this fragment.
- **Arrows.** f ⊥_c (K⊎g⊎T) ⇔ g ⊥_c (f⊎K⊎T) ⇔ (g∘f) ⊥_c T. This holds for exhaustive admissible f, g with f determinate, and for every typed interface test T of g∘f. Computed: 790/790 decided tests agree.
- **Absolute points.** f ⊥_c (a⊎K⊎T) ⇔ Ex(a⊎K⊎f) ⊥_c T holds for all T **iff the point's payload unifies with exactly one guard of f**:
  - it always holds at closed points of an exhaustive f;
  - it never holds at the generic point of a proper split.
- **Corollary.** For R_c-shaped f: f ∈ ⊢A^⊥,B ⇔ Ex(a⊎K⊎f) ∈ B for every **closed** point a ⇔ f is exhaustive. The literal "every point" version is **refuted** by the generic point.
- **SB2, calibrated:**
  - with an untyped internal site, the principle fails even at a closed point;
  - with a typed site, it holds at closed points and fails at the generic point;
  - executing the test side without wiring leaves 𝒰_c.

**G5, equational adequacy: theorem.**
- **β by execution:**
  - [f,g]∘inl ~ps f;
  - π_i∘⟨f₁,f₂⟩ ≃_c f_i. It is ~ps only when f_i's guards are already the common refinement.
- **η by the repaired η-ref:** id_{A×B} ≃_c ⟨π₁,π₂⟩ (a one-element refinement), id_{A+B} ≃_c [inl,inr], and h ≃_c [h∘inl,h∘inr]. The hypotheses hold.
- **Necessity, reproduced with nested sorts.** Each of these, when dropped, gives a separating test:
  - the typed universe;
  - nested sorting, from depth 2;
  - the rejection of two-sort names;
  - typed duality;
  - counting up to alternatives;
  - the H3_c bundle clause.
- **Separation:** ≃_c = equality of partial functions on closed points. The T₁ form needs three probe shapes:
  - the probe [−p(a)] ⊎ [+q(d)];
  - the probe ⊎ [];
  - [] alone, for the empty arrow.

**G6, reusability: theorem, plus precise answers.**
- **Copying.** δ_τ ≃_c the case copiers, for every finite generated τ (η-ref). The comonoid laws hold on the nose.
- **Naturality.** Every determinate arrow is δ-natural on the nose, for C_c's δ and for M_c^gen's diagonal. ε-naturality holds only up to ≃_c.
- **Correlated points: theorem.** ≃_c on absolute points equals equality of closed-instance sets.
  - pair(v,v) is the image of the generic point under the one-leaf diagonal ⟨id,id⟩. It is not the image under a δ-composite, by the pairing obstruction. C_c's δ yields correlated ⅋-points instead.
  - They affect neither pairing uniqueness nor the D2 analogue, which concern generalised points.
  - But absolute points are not a product: pair(v,v) and pair(v,w) are separated while their projections are ≃_c.
- **Boundary.** H3_c ⇒ no reuse of arrows. A replicating extension costs:
  - η, if only the bundle clause is dropped (the copycat);
  - with no partner condition, point-side internal completeness, shape-by-membership and T2. η survived 1,950 decided tests in that case.

**Conservativity: theorem (definitional), and computed.**
- R00's verdicts are unchanged.
- B4's case types are unchanged.
- B ≅ 2, E ≅ 1+2 and U ≅ 1, so B4's finite types are now generated rather than supplied.

**TS's Lemmas A–D (§1.10).**
- **A:** confirmed.
- **B:** confirmed, with the nested-sort conditions made explicit and shown necessary.
- **C:** confirmed only for determinate arrows. It is false otherwise: 115 counterexamples.
- **D:** confirmed in T₁ form. "Hence δ-natural on the nose" does not follow from D; it is a separate execution fact, which does hold. ε-naturality holds only up to ≃_c.

## 1. Results

### 1.1 Normal form and separation (G5; used by G3 and the universal properties)
**R1, normal form** [hand: me, re-deriving VH's repaired η-ref with nested sorts]. Location {p, q}; equality ≃_c.
- **Statement.** Every admissible f, total or partial, is ≃_c its ground split {[+p(a), −q(f̄(a))] : a ∈ dom f̄}.
- **Proof.** Refine each guard variable into the closed values of its sort: finite and inhabited. η-ref's repaired hypotheses hold:
  - one + case ray, and rays at distinct sites;
  - a valid alternative, or a single star;
  - Φ typed;
  - an exhaustive and disjoint refinement over the ground values.
- Determinacy makes the outputs closed, and the process terminates.
- **The facts η-ref uses beyond VH's proof:**
  - (i) a case-sorted variable occurs only at positions of its sort (full nested sorting);
  - (ii) T_τ is closed under mgus, including shared variables;
  - (iii) every sort is inhabited;
  - (iv) no name carries two sorts.
- (i) and (iv) are necessary (R16).

**R2, separation (the D2 analogue, T₁ form)** [hand: me; computed: tf5, tf1]. Location {p, q}; equality ≃_c.
- **Statement.** For determinate admissible f, g: A → B, possibly partial: f ≃_c g ⇔ f̄ = ḡ as partial functions.
- **(⇒).** Take a where the two differ:
  - if f̄(a) = d ≠ ḡ(a), or ḡ is undefined at a: the probe [−p(a)] ⊎ [+q(d)] passes f and fails g. Typed duality forces the consumer into a diagram with g that is incorrect;
  - if ḡ is undefined at a and g is non-empty: probe ⊎ [] passes g (0+1 classes) and fails f (1+1);
  - if g is the empty arrow: [] alone passes g and fails f.
- **(⇐)** by R1.
- **Computed (tf5):**
  - 70 same-function pairs: 1,848 decided tests, 252 overflow, 0 separations;
  - 70 pairs with different functions: all separated both ways. One pair needed the third form; there g was empty (diagnosed).
- **Computed (tf1):** 240/240 ordered pairs of the 16 functions 2×2 → 2.
- **Consequences:**
  - ≃_c is a congruence for composition, since T3 computes the composite function;
  - M_c^gen ≃ FinSet_{≠∅}: the comparison is full (every function is a ground split), faithful (R2), and essentially surjective (every size n ≥ 1 is a generated type). FinSet is used as an oracle only.

### 1.2 G3: elimination
**R3, copairing** [hand: me; computed: tf1 B]. Location {p, q}; equalities ~ps (β) and ≃_c (η).
- **Statement.** For f: A → C and g: B → C, [f,g] := {[+p(inl φ), −q(t)] : f's stars} ∪ {[+p(inr γ), −q(u)] : g's stars}. It is typed, disjoint (inl/inr clash), exhaustive and determinate, hence a member (R12).
  - β: [f,g]∘inl ~ps f and [f,g]∘inr ~ps g, by T3 (inl(x) against inr(γ) never unifies).
  - η: h ≃_c [h∘inl, h∘inr]. The η-ref of h's variable guards x ↦ {inl(x₁), inr(x₂)}, or R2.
  - So h ↦ (h∘inl, h∘inr) is a bijection on ≃_c-classes, unique by R2.
- **Computed:**
  - 18 copairings (ground and generic presentations): β ~ps in 18/18, giving the 8 functions 1+2 → 2;
  - 25 random h against [h∘inl, h∘inr]: 1,292 decided tests, 208 overflow, 0 separations.

**R4, arrows out of A×B** [hand: me].
- **Statement.** Refining a variable guard x: A×B by x ↦ pair(x₁,x₂) is a one-element η-ref. So every arrow out of A×B is ≃_c a split all of whose guards are pair patterns, possibly nested or non-linear.
- With R1 and R2: M_c^gen(A×B, C) ≅ CP(C)^{CP(A)×CP(B)}, |·| = |C|^{|A||B|}. For 2×2 → 2 this is 16; 10 of the functions are not separable.

**R5, XOR and the 16** [computed: tf1 A]. Location {p: 2×2, q: 2}.
- **Membership:** the 16 ground splits are typed, disjoint and determinate. All 16 pass all 48 sequent tests:
  - 8 points: closed, generic, partial and correlated;
  - 6 co-points at q: ∅, ε, the ground split and 3 random exhaustive splits.
- **XOR:**
  - presentations: ground (4 alternatives); non-linear [pair(x,x) ↦ a] + [pair(a,b) ↦ b] + [pair(b,a) ↦ b]; and case-first [pair(a,y) ↦ y] + [pair(b,a) ↦ b] + [pair(b,b) ↦ a];
  - all are members with XOR's table;
  - ground against each other presentation: 1,500 random tests, 1,245 decided, 255 overflow, 0 separations.
- **60 random nested presentations** against their own ground splits: 3,065 decided, 535 overflow, 0 separations.

**R6, the ⅋ contrast** [computed: tf1 C; hand: me for MALL]. Location ⅋-point tests at {p0: 2, p1: 2, q0: 2}.
- **Two-input stars:**
  - XOR as two-input stars is not a member: each star is an alternative of two splits, which H3_c's shape clause forbids;
  - as single stars, they produce cyclic covers. Against the ⅋-point (a, b) ⊎ ε there are 2, 2 and 3 correct saturated diagrams at VB 6, 8 and 10, with overflow.
- **Separable arrows:** the output is attached to one leaf, and the other leaf is ε. 8/8 are members, 28/28 pairs are separated, and they give 6 functions.
- **MALL** [hand: me]:
  - a sequent made only of negative data formulas (⊥, &, ⅋) is unprovable in MALL;
  - so ⊢ A^⊥⊗B^⊥, C is unprovable for data A, B, C;
  - with ⊢ 2^⊥ admitted, as R_c's ε does [hypothesis: like MIX0], the ⊗-split gives exactly the 2 × 4 attached separable proofs;
  - ⊢ A^⊥⅋B^⊥, C ⇐ ⊢ A^⊥, B^⊥, C gives all 16 [SA, SB].

### 1.3 The universal properties, and the pairing obstruction
**R7, product, coproduct, terminal** [hand: me; computed: tf2]. Location {p, q}; equality ≃_c.
- **Product.**
  - π₁ = [+p(pair(x,y)), −q(x)], and π₂ likewise.
  - ⟨f,g⟩ := the joint refinement {[+p(φθ), −q(pair(tθ, uθ)))] : θ = mgu(φ, γ)}. It is determinate, disjoint (by the disjointness of f and g) and exhaustive.
  - β by T3 and R1.
  - Uniqueness: for any h, h̄(c) = pair(π̄₁h̄(c), π̄₂h̄(c)) (no junk in typed values), so h ≃_c ⟨π₁h, π₂h⟩ by R2.
- **Coproduct:** R3.
- **Terminal.** !_A = [+p(x), −q(⋆)]. Any arrow into 1 has the constant function, hence is ≃_c !_A.
- **Computed:**
  - 24 random pairings over the stages 2×2 and 1+2, into 2×(1+2): all admissible, exhaustive and members;
  - β: functions 48/48; 1,028 decided tests, 172 overflow, 0 separations;
  - uniqueness against random h: 24/24 functions; 526 decided, 74 overflow, 0 separations;
  - terminal, 12 random arrows: 397 decided, 83 overflow, 0 separations;
  - ⟨π₁,π₂⟩ computes to the single star [+p(pair(w₀,w₁)), −q(pair(w₀,w₁))].
- **"Derived through interaction" here means:**
  - the constructions are written down from their data (supplied as syntax);
  - that they are arrows is membership;
  - their equations are execution plus η-ref;
  - their uniqueness is separation.

**R8, the pairing obstruction** [hand: me; computed: tf2b]. Location ⅋-point tests at {p0: A, p1: B, o: A×B}.
- **Theorem (behavioural form).** Let P be any typed constellation, with internal R00 or typed sites allowed. Suppose that for all closed s, t, d: P ⊥_c [−p0(s), −p1(t)] ⊎ [+o(d)] ⇔ d = c(s,t). Then c depends on one argument. Hence, if |CP(A)|, |CP(B)| ≥ 2, no P computes pairing.
- **Proof.**
  1. The D_c skeleton Σ of P ⊎ π ⊎ [+o(d)] does not depend on s, t, d.
  2. A component's class count is in {0, 1} if it is a tree, by T2, and in {0, ∞} if it is cyclic, by covers and (P1).
  3. **If the consumer lies outside π's component,** its count κ_c(d) takes at most 2 values. Pigeonhole on |CP(A×B)| ≥ 4 then gives two values of d that pass for the same (s,t).
  4. **Otherwise π's component must be a tree.** Removing π splits it into an a-side and a b-side, whose equation systems share only the closed terms s and t. The consumer lies on one side, say the a-side. Then "d passes at (s,t)" ⇔ E_a(s,d) ∧ E_b(t), so c(s,t) is independent of t. ∎
- **Execution form, Ex(P⊎K⊎π) ≃_c [−o(c(s,t))].** It follows for P without internal links, via G4 (R10). Otherwise it is only computed.
- **pack** = [+p0(x), +p1(y), −o(pair(x,y))]: H3_c holds, and its solvable double link gives covers (2, 2, 3 at VB 6, 8, 10), so it fails [computed: tf1].
- **Computed (tf2b):** 30,000 random P, with an internal typed site k: 2 and stars of every shape.
  - 2,229 are members of the four closed ⅋-point tests with ε. 1,335 membership tests overflowed; such P were counted as non-members.
  - Behavioural form: 526 compute a function. 226 are constant, 141 depend on p0 only, 159 on p1 only, **0 on both; 0 pairings**.
  - Execution form: 526 have closed-point executions everywhere. **0 jointly dependent, 0 pairings**; 6 executions exceeded the bound.
  - tf2's cruder detector found 6 "jointly dependent" members whose executions are junk, not points. They exploit **D (execution) against D_c (pole) at an internal typed site**: the pole sees an always-incorrect cycle and takes its one class from ε or a blank star, while execution sees a tree.

### 1.4 G4: the closure principle
**R9, arrows (Theorem G4.1)** [hand: me; computed: tf3 §1].
- **Hypotheses and location:**
  - f: A → B and g: B → C admissible and exhaustive, with f determinate;
  - K = [+c(z), −d(z)] wires f's output to g's input;
  - T is any typed interface test at {p (−), q′ (+)}.
- **Statement:** f ⊥_c (K⊎g⊎T) ⇔ g ⊥_c (f⊎K⊎T) ⇔ (g∘f) ⊥_c T, as verdict equality.
- **Proof:**
  1. Saturation forces every f, K or g occurrence into exactly one chain f_k–K–g_j. T has no rays at c or d, and ray-injectivity makes the chains disjoint.
  2. Contracting each chain to its actualisation, the composite star (k,j), is a bijection between correct saturated diagrams.
     - The mgu factors through the chains.
     - Saturation is preserved, because D_c depends only on site and sign at case-typed sites.
     - On the cut D = D_c, since K's payloads are variables.
  3. All chains at the input leaf carry one shadow label, and the composite stars there form one split. So shadow equality is preserved and reflected, and the class counts agree.
  4. Universe:
     - typing agrees, since T_τ is closed under mgu;
     - g∘f's split is valid because f is determinate (T3(b));
     - in H3_c, T's rays face f's or g's bundles on the left and g∘f's on the right.
  5. **Support:** T's stars facing f or g are forced into chains on the left, but on the right only if g∘f has stars there. Exhaustiveness guarantees this.
  6. The two side assignments give the same splits. ∎
- The argument works leafwise for C_c, but I computed only single leaves.
- **Computed:**
  - exhaustive and determinate: 790 decided (110 overflow), all three agree;
  - fresh outputs in f: 771 decided, 247 disagreements, because g∘f's guards overlap and the right side leaves 𝒰_c;
  - partial g with an empty composite: 802 decided, 29 disagreements, from lost forced links;
  - (a) = (b) always.

**R10, absolute points (Theorem G4.2)** [hand: me; computed: tf3 §2–3].
- **Hypotheses and location.** f is R_c-shaped: typed; one + ray at p and one − ray at q per star; a valid split or a single star; outputs need not be determinate. The point is a = [−c(s)], s ∈ T_A, with K; T is at {q}.
- **Statement:** f ⊥_c (a⊎K⊎T) ⇔ Ex(a⊎K⊎f) ⊥_c T for every T **iff s unifies with exactly one guard**.
- **Proof of (⇐):** only that alternative occurs in correct diagrams, so the correspondence is shadow-exact.
- **Proof of (⇒):**
  - no guard: Ex = ∅, and ε separates (0 classes against 1);
  - two or more guards: Ex has one star per matching guard, which are not alternatives, and ∅ separates (1 class against ≥2).
- **Computed** (disagreeing T exists in that cell / points tested):
  - closed, 1 guard: 0/178;
  - closed, 0 guards: 19/19;
  - non-closed, 1 guard: 0/139;
  - non-closed, 0 guards: 12/12;
  - non-closed, ≥2 guards: 50/50;
  - a point directly at p against the same point relayed by K: 4,961/4,961 identical.

**R11, the corollary** [hand: me, using (TFb-H1) and (TFb-H2); computed: tf3 §5].
- **Statement.** For R_c-shaped f, these are equivalent:
  - (i) f ∈ ⊢A^⊥,B := {[−p(s)] ⊎ T : s ∈ T_A, T ∈ B^⊥}^⊥;
  - (ii) Ex(a⊎K⊎f) ∈ B (at {q}) for every closed a;
  - (iii) f is exhaustive.
- **Proof:**
  - (i) ⇒ (iii): the ∅ consumer kills undefined points.
  - (iii) ⇒ (ii): by R10.
  - (ii) ⇒ (iii): an undefined a gives Ex = ∅, which fails the empty test.
  - (iii) ⇒ (i): directly. For s ∈ T_A and T ∈ B^⊥, all correct diagrams share one shadow.
- **Computed:** 60 arrows (39 exhaustive), all three agree. These test families are acyclic, so they cannot overflow.
- **Refuted literally:** in 16 exhaustive arrows with a proper split, Ex at the **generic** point is not in B.
- Among exhaustive members, the determinate ones are exactly M_c^gen's arrows (R2), and fresh outputs are excluded by δ-naturality, which is supplied.

**R12, existence by membership** = R11 (iii) ⇒ (i).

**R13, SB2 calibration** [computed: tf3 §4]. Points a, b and v at l: 2.
- **SB2 as printed** (q an untyped R00 site; test-side execution): T passes a and b; Ex(T) = [+l(b), −q(c2)] + [+l(a)] is an uneven split and fails everything (H3_c).
- **Adjunction form, q untyped, wired:**
  - a: pass and pass;
  - **b: left pass, right fail** (2 classes): static saturation at the payload-dual site;
  - v: fail and fail.
- **Adjunction form, q typed 2, wired:**
  - a: pass and pass;
  - b: fail and fail;
  - **v: left pass, right fail** (H3_c on [−q(a)] + [−q(b)]).
- **Test-side execution without wiring, q typed:** Ex(Ψ + [+q(a)]) is an uneven split and fails all three. Ex uses D.
- So my hypotheses are exactly what SB2 shows to be needed: case-typed sites, wiring, and unique matching.

### 1.5 G5: β and η with nested sorts [computed: tf4]
**R14, β** (location {p, q}):
- π₁∘⟨f₁,f₂⟩ ~ps f₁. Here f₁'s guards were the common refinement.
- π₂∘⟨f₁,f₂⟩ is not ~ps f₂, but has the same function and is ≃_c f₂.
- [f,g]∘inl ~ps f, with 1 of 2 saturated diagrams correct and 0 frozen rays; the same for inr.

**R15, η campaigns** (random interface tests; pass / with a test split / overflow; all with 0 separations):

| Pair | Decided | Pass | With a test split | Overflow |
|---|---|---|---|---|
| id_{2×(1+2)} vs ⟨π₁,π₂⟩ | 2,105 | 1,572 | 529 | 395 |
| id_{1+2} vs [inl,inr] | 2,151 | 1,552 | 666 | 349 |
| h vs [h∘inl,h∘inr], h = [+p(x), −q(pair(x,a))] on (2×2)+1 | 1,303 | 915 | 311 | 197 |
| id_{2×2} vs its ground split (depth 2) | 2,115 | 1,569 | 574 | 385 |
| π₁ vs a non-linear presentation | 1,663 | 1,249 | 508 | 337 |
| ε_{2×(1+2)} vs [+p(pair(x,y))] | 1,500 | — | — | 0 |
| ε_{2×(1+2)} vs its ground split | 1,500 | — | — | 0 |

- **Hypotheses checked:** single-leaf stars have one + case ray and distinct sites. The refinements are exhaustive and disjoint, with fresh variables or none.

**R16, necessity**: P_sh with one ingredient changed; each line gives the two verdicts of the pair.
- **No typed universe:** [−p(l)] ⊎ ε: id passes, ⟨π₁,π₂⟩ fails.
- **No nested sorting ('outer'):**
  - depth 2, [−p(pair(l,w))] ⊎ ε: id passes, the ground split fails;
  - depth 1: no separation, as predicted.
- **Two-sort names:** [−p(pair(v:2, v:1×1))] ⊎ ε: id passes, the ground split fails.
- **ES2022 duality:** [−p(a)] ⊎ ε: id passes, [inl,inr] fails (2 classes).
- **Exact counting:** [−p(u)] ⊎ ε: id passes, [inl,inr] fails (2 classes).
- **No partner condition:**
  - copycat [−p(a), −p(inr a)] ⊎ ε: both pass;
  - 2,500 random tests (40% with a double query): 1,950 decided, 550 overflow, 0 separations.
- **VH's reading (b)** (H3 kept on plain stars, no bundle clause): copycat: **id fails, [inl,inr] passes**.

### 1.6 G6: reuse [hand: me; computed: tf5 N, tf6]
**R17, δ_τ** = [+p(x), −q0(x), −q1(x)], against the one-level copier and against the ground copier (η-ref). Tested for τ ∈ {2, 1+2, 2×2, (2×1)+1}: 800 tests each, about 600 decided and 200 overflow, 0 separations.

**R18, comonoid laws on the nose (~ps)** for τ = 2 and 2×(1+2):
- (δ⅋id)∘δ = (id⅋δ)∘δ = the triple copier;
- (ε⅋id)∘δ = id = (id⅋ε)∘δ;
- swap∘δ = δ.
- The ground copier satisfies coassociativity ~ps, but the counit only up to ≃_c.
- **Naturality.** Over 80 random determinate arrows, including non-linear guards:
  - (f⅋f)∘δ ~ps δ∘f: 80/80;
  - (f×f)∘Diag ~ps Diag∘f: 80/80;
  - !∘f ~ps !: 0/80, but ≃_c (981 decided, 219 overflow, 0 separations);
  - fresh outputs are not δ-natural: 80/80.

**R19, correlated points** [hand: me].
- **Theorem.** At {ℓ}, [−ℓ(s)] ≃_c [−ℓ(s′)] ⇔ inst(s) = inst(s′) (closed instances).
- **Proof:**
  - a valid interface test at {ℓ} is a consumer part C, which H3_c forces to be ∅, one star with one +ℓ ray, or a valid split, plus inert stars, each adding one class;
  - against C the point contributes 1 if C = ∅ or if s unifies with a guard, else 0;
  - s unifies with g iff inst(s) ∩ inst(g) ≠ ∅, by inhabitation and closure;
  - conversely, [+ℓ(c)] separates sets that differ at c.
- **Computed:**
  - 2×2: 18 points; 9 equal-set pairs (0 separated) and 144 others (all separated);
  - 2×(1+2): 20 points; 8 equal-set pairs and 182 others, with the same pattern.
- **Images:**
  - Ex(⟨id,id⟩ ⊎ v) = pair(w₀,w₀), and ⟨id,id⟩ is the joint refinement of id with id;
  - Ex(⟨π₁,π₂⟩ ⊎ u) = pair(w₀,w₁);
  - Ex(δ ⊎ v) = [−q0(w₀), −q1(w₀)], a correlated ⅋-point.
  - So one-leaf correlation comes from the diagonal: exactly the arrows with non-linear output terms, which factor through ⟨id,id⟩. It cannot come from δ through a fixed constellation (R8).
- **Effects:**
  - pair(v,v) and pair(v,w) are separated by [+ℓ(pair(a,b))], yet their projections agree (0 of 150 tests separate them). So absolute points are not a product;
  - π₁ and its ground split are ≃_c, but on pair(v,v) they give [−q(w₀)] and [−q(a)] + [−q(b)], which ∅ separates;
  - pairing uniqueness and the D2 analogue are unaffected: they are statements about arrows, settled by closed probes.

**R20, the replication boundary** [computed: tf6 §4].
- **With P_sh:**
  - multi-ray points [−l(a), −l(b)] fail ε and the split;
  - the arrow [+p(x), −q(x), −q(x)] passes 3 of 9 sequent tests.
- **With no partner condition:**
  - those points pass ∅, ε and the split, so they become members of 2 and point-side internal completeness is lost;
  - the double-output arrow passes 9 of 9, so shape is no longer derivable from membership;
  - η₂ against the copycat has 1 correct saturated diagram with 5 vertices, a replicating diagram, so T2 is lost.
- **SB's prediction, refined:**
  - with the bundle clause dropped, η is the cost;
  - with every partner condition dropped, η survives on samples, but internal completeness, shape and T2 are the cost;
  - ludics instead loses separation.

### 1.7 Test-side internal completeness at the type's own location [hand: me; TFa's gate, used in R11]
Let T be typed and interface-located at {ℓ}, and decompose it as above.
- **Inert stars.** Against the closed points, the class count is κ(point, C) + |inert stars|, with κ ∈ {0, 1}. Every typed guard has a closed instance, so some closed point matches C. Hence |inert stars| = 0.
- **The consumer part.** T ∈ basis^⊥ ⇔ C ∈ {∅, a universal single consumer, an exhaustive split}, plus plain rays. These pass every s ∈ T_τ. That is (TFb-H2).
- **Members.** A member must be one star with exactly one −ℓ ray and a typed payload:
  - extra or blank stars fail ∅;
  - two −ℓ rays meet ε twice;
  - two −ℓ stars give ε two partners.
  That is (TFb-H1), for members without internal sites.

### 1.8 Conservativity [computed: tf7; definitional]
- **R00.** gvh's P_sh with no case-typed site equals VH's R00 pole on 1,500 random pairs, and on 1,500 more with the new constructors occurring as R00 terms.
- **B4's case types.** id_B against η_B on gvh: 1,500 tests, 0 separations. The regression in t0 gives 70 of 70 identical verdicts.
- **Isomorphisms.** j∘i and i∘j against the identities, for B ≅ 2, E ≅ 1+2 and U ≅ 1: 0 separations (325–400 decided per check, up to 75 overflow).
- **Mixed placement.** id₂⅋id_Y against η₂⅋id_Y: 1,309 decided, 191 overflow, 0 separations.
- **Encoding** [hand: me]. ⋆ := h⋆(l), inl := h_inl, inr := h_inr and pair(x,y) := h_p(x·y) is faithful in R00's Lean signature, since the h's are fresh and · is free.

### 1.9 Location and equality summary
- R1–R7, R9 and R11–R16 concern arrows at {p, q}.
- R8 concerns ⅋-points at {p0, p1, o}.
- R10 is at {c, p, q} with K. R13's sites are named in its rows.
- R17–R18 are at {p, q0, q1}.
- R19–R20 and §1.7 are at {ℓ}.

### 1.10 TS's Lemmas A–D, checked independently (TS's folder not read)
- **A, execution: confirmed** [tf5].
  - 150 random triples over nested types: associativity ~ps 150/150; id∘f and f∘id ~ps f; 0 frozen rays.
  - The composites are disjoint, exhaustive and typed, and compute the composite function.
  - **Precision:** disjointness needs a determinate first factor; 26 counterexamples otherwise. The units are ~ps for the single-star identity only; the η-split identity is only ≃_c.
- **B, η-ref with nested sorts: confirmed.** A1 and A2 cannot arise for single-leaf stars. **Refined:** the nested-sort facts used are (i)–(iv) of R1, and (i) and (iv) are necessary (R16).
- **C, the probe: confirmed for determinate f only.** Over 1,022 closed probes there are 0 mismatches on determinate arrows and **115 on non-determinate ones**, where a fresh output passes every d. Read f̄(c) = d as "f is defined at c with closed output d".
- **D, separation: confirmed**, in T₁ form with the three probe shapes of R2, partial arrows included. "1 terminal" follows from it.
  - **"Hence δ-natural on the nose" does not follow from D.** D gives naturality up to ≃_c only. On the nose it is a T3 fact that needs determinacy and disjoint guards. That fact holds: 80/80, for C_c's δ and for M_c^gen's diagonal.
  - **ε-naturality holds only up to ≃_c**, never on the nose for a proper split.
- **Pairing as the joint refinement:** confirmed (R7).
- **Test-side internal completeness**, on which TS also relies: my single-leaf derivation (§1.7) agrees with it.

## 2. What is generated and what is supplied

| Item | Generated by interaction | Supplied |
|---|---|---|
| Constructors, nested sorts, typed universe, P_sh (typed duality, H3_c, shadows, one class) | — | yes |
| Test class | — | interface-located tests, with blank stars allowed; the location convention |
| Wiring K, and arrow shape (single input leaf, determinacy) | — | yes; determinacy stands in for comonoid morphisms |
| Constructions: π_i, ι_i, !, ⟨f,g⟩, [f,g], δ, Diag | — | written down as syntax |
| Their membership, and existence | yes (R11, R12) | — |
| β | execution (T3) | — |
| η | theorem (η-ref) | — |
| Uniqueness, terminality, M ≃ FinSet_{≠∅} | separation (R2) | FinSet as oracle only |
| Finite types of every size | as type expressions from the formers; no longer one supplied type per size | the formers |
| The closure principle and its boundary | theorem (R9–R11) | — |
| Comonoid laws and δ-naturality | on the nose | δ, ε themselves |
| ε-naturality | up to ≃_c | — |
| Absolute-point equality as instance sets | theorem (R19) | — |

## 3. Open problems
1. **The closure principle at non-closed absolute points.** Execution forgets alternatives. A "sliced" execution that keeps shadows, as in Seiller's additives, might restore it [hypothesis].
2. **D against D_c for constellations with internal typed sites.** The pole and execution see different graphs (R8, R13). Is there a typed execution that keeps T3? A proof of R8's execution form in general is [to do].
3. **G4.1 for ⅋-products in C_c:** argued leafwise by hand, computed only for single leaves.
4. **Members with internal sites (IC5 for points and arrows).** That they are ≃_c single-star points (TFa) is needed to extend R11 beyond single-star points.
5. **Which logic R_c's ⅋-stages realise** (⊢ 2^⊥ inhabited by ε: MIX0-like?) [hypothesis].
6. **A replicating extension that keeps internal completeness**, the analogue of BF's τ-sums.
7. Empty type (TFa); infinite types and recursion (out of scope).

## 4. Files, and how to rerun them
**Folder** (scratchpad, not durable; nothing is on a branch, in a PR or on #58): `/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-TF/TFb`

| File (sha256 prefix: .py / .out) | Content |
|---|---|
| gvh.py 51d3e8794a30 | VH's vh.py plus nested sorts; all changes are marked "TFb" |
| garrows.py 9e9f97362f86 | arrows, constructions, test generators |
| t0_sanity c32adab60d8a / 11db2582d07f | regression against VH; typing; points |
| tf1_arrows bc191dcd0bcc / 3f3a0116dcbc | G3 (R3–R6) |
| tf2_universal b5a587b86a58 / 491faa563021 | R7; first pairing search |
| tf2b_pairing fceec2bd4f64 / 35f91a5ff183 | R8 |
| tf3_closure de4098fc340c / 82e911e4d842 | G4 (R9–R13) |
| tf4_eta ba031ecce11c / 7e50dd08704c | R14–R16 |
| tf5_sep_lemmas d9fd310e7e73 / da3f99f31e1f | R2, R18; TS's Lemmas A–D |
| tf6_reuse 056dc227df80 / 43f72da5264b | R17–R20 |
| tf7_conserv 9598533f7b13 / c9d5c9c55363 | §1.8 |

- `ref/`: unmodified copies of VH's scripts. `ref/vh.py` is 1ff310dea0aa, identical to VH's.
- `records/`: the seven #58 comments.
- **Rerun:** `cd <folder> || exit 1`, then `python3 -I <script>.py > <script>.out`. Times: tf6 about 150 s; the others 10–55 s.

## 5. Slips
1. **Listings.** My first command listed `target-TF/` and `briefs/`, which showed the other agents' brief and folder names. I read only `final-TFb.md`.
2. **A `-c` invocation.** One command that appended to my own `garrows.py` ended with a no-op `python3 -I -c 'pass'`. It breaks rule 4: the `-c` form, and Python named in a command that needed none. It ran in my folder and had no effect.
3. **A stray file.** A heredoc wrote a placeholder `edit1.txt` in my folder, which the same command removed.
4. **Shell edits of my own files:** a `cat >>` append to `garrows.py`, and `cp` copies into `ref/` (including a duplicate, `vharrows_orig.py`).
5. **Bytecode.** Python wrote `__pycache__/` in my folder and in `ref/`.
6. **Reads outside my folder, all read-only:**
   - the evidence worktree (Read, `ls`, and `cp` of VH's scripts);
   - SB's scratchpad folder (Read and `cat` of SB's report and its SB1/SB2 files);
   - seven `gh api` calls.

   VH's unmodified `vh.py` ran only as an imported module, from my copy.

Nothing ran in `/root/synthetic/transcendental-syntax`: every Bash command began with `cd <my folder> || exit 1`. There were no downloads, no GitHub writes and no Lean. I had no contact with other agents and did not read TS's folder.