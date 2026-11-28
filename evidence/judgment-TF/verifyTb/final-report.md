# Verifier VTb: report on agent TFb (arrows, equations, the closure principle, reuse)

**Conventions.**
- **Regime:** R_c⁺ as the briefs fix it: H's R_c with VH's repairs and nested sorts; P_sh in 𝒰_c.
- **Naming:** "3" is 1+2, as in TFb. A_ and B_ are a = inl(⋆) and b = inr(⋆). π_{s,t} = [−p0(s), −p1(t)].
- **"My executor"** is vtb.py, written from the definitions (§3).
- **Bounds:**
  - The cover counter is exact on tree components. On cyclic components it searches covers with K = 2–4 sheets. A component with no solvable cover within K is counted as "bounded" and kept out of agreement counts.
  - The brute enumerator uses VB = 8–12, with overflow counted as failure.

## 0. Verdicts in brief

| # | Claim | Verdict | Reason |
|---|---|---|---|
| 1.1 | R8, behavioural form as stated (internal R00 or typed sites allowed) | **refuted** | The coordinator's P is re-derived by hand and run on both my counters. It is typed, satisfies H3_c, has a valid partial split at k and a legitimate blank star. It passes exactly at d = pair(s,t), and fails ε and ∅. |
| 1.2 | **Coordinator's corrected form** (add: P passes π_{s,t} ⊎ ε), over TFb's universe | **refuted (new)** | My P_u has two internal *untyped* sites and one typed split. It passes every ε test and all 50 sequent tests tried, and passes the probe exactly at d = pair(s,t). Confirmed on my executor, gvh.py and tfsorts.py, with no overflow. |
| 1.3 | Corrected form, when every bundle is uniform (no split alternative carries an untyped ray; e.g. all internal sites typed) | **confirmed** | The coordinator's argument plus a covering lemma that TFb omits. Computed: 188 ε-passing functional P, 0 jointly dependent. |
| 1.4 | TFb's step 2 (tree component ∈ {0,1} classes, cyclic ∈ {0,∞}) | **gap** | Needs "diagrams are covers of the skeleton", which holds only for uniform bundles. Fails at untyped sites: SB2's tree component has 2 classes, and P_u's cyclic component has exactly 1. |
| 1.5 | TFb's other cases: consumer outside π's component; tree case, including another component supplying the class | **confirmed, two precisions** | Outside: the conclusion is "c is constant"; the pigeonhole sentence is imprecise. Tree: step 4 states only κ_rest = 0. With κ_rest = 1 the passing set is the complement, and c still depends on one argument. |
| 1.6 | R00's located universe, without ε: does the behavioural form hold? | **yes: theorem (mine)** | For any finite generated A, B and P located at {p0, p1, o}, c depends on one argument, so pairing is impossible at 2×2. Rests on a rectangle lemma. Computed: 1,677 single-star triples; 6,000 random located P (0 jointly dependent). |
| 1.7 | "No member computes pairing on closed ⅋-points" | **confirmed** for members in R00's sense | Lean: a sequent's members lie in `Universe L` = linearBase ∧ Located L, so they have no internal sites. Then 1.6 applies, and the ε hypothesis is not even needed. |
| 1.8 | Execution form "follows for P without internal links, via G4 (R10)" | **gap in the route; statement confirmed** | R10 is proved only for single-input R_c-shaped f, not for ⅋-points. A direct proof works (§1.1). Computed: 4,000 random P, 0 jointly dependent. |
| 1.9 | pack is not a member | **confirmed** | Double link; fails all 27 sequent tests; its execution overflows. |
| 2.1 | R9 (G4.1) | **confirmed; hypotheses weaker than stated** | Steps 1–6 re-derived. f need not be exhaustive. What is used: g∘f non-empty and g∘f a valid split; f determinate is sufficient for the latter. |
| 2.2 | R9's two disagreement families | **confirmed** | Fresh outputs give overlapping composite guards, so the right side leaves 𝒰_c. Partial g disagrees only when g∘f is empty. |
| 2.3 | R10 | **confirmed** | By hand. Computed: 0 disagreements at 1 unifying guard; disagreements at every point with 0 or ≥2. |
| 2.4 | R11 (hypotheses TFa's G1/IC5, G2′), and its refutation at the generic point | **confirmed** | 60 of 60 agree; the literal version fails in 27 exhaustive proper splits. |
| 2.5 | R13, the SB2 calibration | **confirmed** | Every row reproduced on my executor. |
| 3.1 | R1, facts (i)–(iv), necessity of (i) and (iv) | **confirmed, one precision** | TFb's witness for (i) shows the junk half. The variable half needs a name used at two positional sorts (my witness). A mis-sorted variable used once never separates (0 of 1,360). |
| 3.2 | R2, T₁ form with three probe shapes; partial and empty arrows | **confirmed** | 50 of 50 different-function pairs are separated both ways; 0 separations in 948 same-function tests. |
| 3.3 | ≃_c is a congruence for composition | **confirmed** | From T3 and R2; 873 tests, 0 separations. |
| 4.1–4.3 | R3 copairing; R4 arrows out of products; R5 XOR and \|M(2×2,2)\| = 16 | **confirmed** | 16 of 16 members; 240 of 240 ordered pairs separated; XOR presentations ≃_c. |
| 4.4 | R6: 8 arrows, 6 functions, pairwise separated | **confirmed** | 28 of 28 pairs separated. MALL argument true, but "so" skips an induction on C. "Like MIX0" sharpened: in MALL with cut, ⊢ 2^⊥ ⟺ MIX0. |
| 4.5 | R7: product, coproduct, terminal | **confirmed** | Existence by membership, uniqueness by R2; computed, 0 separations. |
| 5 | R14–R16, every separating test in R16 | **confirmed** | Each witness reproduced in my own modified regimes. |
| 6.1 | R17: δ_τ ≃_c the copiers | **confirmed** | 4 types, 0 separations. |
| 6.2 | R18: comonoid laws on the nose; naturality | **confirmed, one precision** | "Fresh outputs are not δ-natural" holds only for fresh variables of sorts with ≥2 values. A singleton-sorted fresh output is ≃_c determinate and δ-natural up to ≃_c. |
| 6.3 | R19: absolute points up to ≃_c are instance sets; they do not form a product | **confirmed** | 113 equal-set pairs never separated; 1,480 others all separated. |
| 6.4 | R19: "pair(v,v) is not the image under a δ-composite … cannot come from δ through a fixed constellation" | **refuted as stated** | The separable member X = [+p0(x), −o(pair(x,x))] + [+p1(y)] has X∘δ = Diag, whose image of v is pair(w0,w0). |
| 6.5 | R20, the replication boundary | **confirmed** | 3/9 and 9/9 sequent tests; one replicating diagram with 5 vertices. |
| 7 | TFb's precisions on TS's Lemmas A–D | **confirmed, one misattribution** | TS does not derive on-the-nose δ-naturality from Lemma D: it cites its own §1.1(d), an execution argument. TS's arrows are determinate by definition. |
| 8 | Conservativity (§1.8) | **confirmed** | R00 fragment, B4's types, B ≅ 2, E ≅ 1+2, U ≅ 1, mixed placement. One R00 pair disagrees: an overflow artefact; the exact answer is pass. |
| D1 | gvh checks every variable occurrence | **intended rule; no earlier verdict changes** | It is VH's stated rule. TFa's tfsorts still has the per-payload slip (it accepts the R16 witness), but TFa's generators never produce such names. |
| D2 | Members versus admissible arrows | **stated over the right classes** | One precision: determinacy is not ≃_c-invariant (6.2). |

## 1. Details

### 1.1 The pairing obstruction (R8)
**Setting.**
- Location: probes π_{s,t} ⊎ [+o(d)] at {p0: A, p1: B, o: A×B}, interface-located.
- Universe: 𝒰_c. Equality: verdict equality under P_sh.

**(a) The coordinator's counterexample** [refuted: you; computed: c01, c00].
- **Shape.** Y = [+p0(x), +p1(y), −o(pair(u,v)), −k(pair(pair(x,u), pair(y,v)))]. Z is six one-ray stars [+k(g)] at the internal typed site k: (2×2)×(2×2). P also has a blank star.
- **By hand.**
  - The guards are pairwise non-unifiable, all alternatives have profile {+k}, and they accept exactly the 12 tuples with pair(d1,d2) ≠ pair(s,t) (checked exhaustively).
  - H3_c holds: Y's −k meets the bundle (Z, k, +) once per alternative, and Y is the only member holder at p0 and at p1. P is typed. The blank star is a star of P, and TFb's statement allows internal sites. So P lies in TFb's universe.
  - π and Y form a double link. Every saturated diagram of that component is a k-sheeted cover. Each Y copy sees the closed tuple (s, d1, t, d2), and its −k ray must link to some alternative.
  - So the cover is correct iff d ≠ pair(s,t), which gives ∞ classes. At d = pair(s,t) there are 0 classes, and the blank star supplies the one.
- **Computed.**
  - Cover counter (K = 3) and brute enumerator (VB 8, 10): P passes exactly at d = pair(s,t), at all 16 (s,t,d). Failing cases are exact 'inf' (a correct 1-sheet cover exists).
  - At d = pair(s,t), no cover up to 4 sheets is solvable.
  - P fails ε and ∅ at all four closed ⅋-points. Without the blank star it passes 0 of 16.
  - The coordinator's two scripts, rerun from copies, are identical to the recorded outputs.

**(b) TFb's proof, step by step.**
- **Step 1** (the skeleton does not depend on s,t,d) [verified: you]. Tests touch only case-typed interface sites, and D_c reads only site and sign there. P's internal links are fixed.
- **Step 2** [gap: you].
  - **Covering lemma (mine).** Suppose X ∈ 𝒰_c and every bundle is uniform: for each split and each (site, sign), either all alternatives' rays have D_c-partners or none does. This always holds at case-typed sites. Then every connected saturated diagram is a finite covering of its skeleton component, with an alternative chosen per copy over a split, and conversely.
    - Proof: saturation, ray-injectivity, one skeleton partner per port, each alternative met once, and uniformity give a local bijection on edges; connectedness gives surjectivity.
    - So a tree component has only the 1-sheet cover: 0 or 1 classes (T2).
    - A finite cover of a cyclic graph has a cycle, since χ(cover) = k·χ(base) ≤ 0. Then (P1) gives 0 or ∞.
  - TFb asserts the dichotomy without this lemma. It fails at untyped internal sites, which TFb's statement allows:
    - SB2's test against the generic point has a tree skeleton component with 2 classes (c04 §4);
    - P_u (1.1(e)) has a cyclic component with exactly 1 class.
- **Step 3, consumer outside π's component** [verified: you, with precision].
  - total = κ_π(s,t) + κ_c(d) + κ_rest, and κ_c takes ≤ 2 values (uniform case).
  - Each d* = c(s,t) must be the only d with its κ_c-value. With |CP(A×B)| ≥ 3 at most one d is so isolated, so **c is constant**.
  - TFb's "gives two values of d that pass for the same (s,t)" is not literally implied. The case is possible, with c constant.
- **Step 4, tree case** [verified: you, with gap]. Removing π splits the tree into independent sides, because π's payloads are closed. Let κ_rest be the class count of the components other than π's.
  - κ_rest = 0: pass ⟺ E_a(s,d) ∧ E_b(t).
  - κ_rest = 1 (another component supplies the class, omitted by TFb): pass ⟺ ¬(E_a(s,d) ∧ E_b(t)). Then E_b ≡ true, and exactly one d fails E_a(s,·).
  - Either way c depends only on the consumer's side.
- **The cyclic case with the consumer inside** is the coordinator's gap, and it is fatal to the stated form.

**(c) The corrected form** [verified: you, under uniform bundles; computed: c03].
- **Proof.**
  - A correct d-diagram becomes a correct ε-diagram by putting w := d in each consumer copy; the graph is the same, by D_c at o.
  - So if π's component is cyclic, the ε hypothesis forces 0 correct diagrams against every d. The verdict is then independent of d, which contradicts "exactly one d".
  - The tree case and the outside case are as in (b).
- **Computed.** Random P with internal typed sites, cover counter K = 2:
  - functional, jointly dependent, failing ε: 5;
  - functional, jointly dependent, passing ε: 0;
  - ε-passing functional: 188, all depending on s only.
- TFb's six "jointly dependent members" (tf2) pass every probe at every ⅋-point (c14). So they are not functional and are no counterexample.

**(d) R00's located universe, without ε: theorem** [verified: you; computed: c02].
- **Setting.** P typed and located at {p0, p1, o}: every ray at one of these sites, or a pad.
- **Claim.** If P passes π_{s,t} ⊎ [+o(d)] ⟺ d = c(s,t), then c factors through one projection. So no located P computes pairing when |CP(A)|, |CP(B)| ≥ 2.
- **Proof.**
  1. **No internal links.** Suppose P had rays of both signs at one interface site. The member-sign skeleton ray would have two skeleton partners (the test's ray and P's own), against H3_c. So the skeleton edges are only π–V0, π–V1 and consumer–W, where V0 and V1 hold P's +p0 and +p1 rays and W holds the −o rays.
  2. **If V0 = V1, it is a single star Y.** A split holding +p0 and +p1 would make each alternative an alternative of two splits.
  3. **All sites are typed,** so the covering lemma applies.
  4. **Cases.**
     - V0 ≠ V1: tree case.
     - W ∉ {V0, V1}: consumer outside, so c is constant.
     - V0 = V1 = W = Y: the count is ∞·[(s,t,d) ∈ inst(φ,ψ,χ)]. A pass needs κ_rest = 1 and the fibre inst(χθ₀) = CP(A×B) ∖ {c(s,t)}.
  5. **Rectangle lemma.** No r ∈ T_{A×B} has an instance set equal to a complement of one point.
     - r must be pair(p,q). Split it along the shared variables w: inst(r) = ⋃_w P_w × Q_w, with the P_w pairwise disjoint and the Q_w pairwise disjoint (pattern injectivity).
     - The missing point (a0, b0) forces a single w (any second w gives a row with no partner), so the set is a rectangle missing exactly one point, which is impossible for |A|, |B| ≥ 2. ∎
- **Computed.**
  - The rectangle lemma holds on all terms of six product sorts (31–215 terms each, sharing included; 0 complements of a point).
  - Of all 1,677 single-star triples at 2,2,2×2, none is functional.
  - The executor agrees with "Y + [] passes iff not an instance" on 960 probes.
  - 6,000 random located P: 52 functional (37 constant, 7 on s, 8 on t), 0 jointly dependent.
- **Other reading.** In R00's own untyped pole, duality reads payloads, so step 1 fails, and junk-tagged payloads give internal links. I did not decide that variant. Weak evidence: 2,500 random located R00 P, 8 functional, 0 jointly dependent (c15).

**(e) A counterexample to the corrected form: P_u** [refuted: you; computed: c16].
- **Sites.** {p0: 2, p1: 2, o: 2×2}, plus internal m: (2×2)×2 (case-typed) and k, k2 (untyped R00). ca, cb and j are R00 constants; h is a unary R00 symbol.
- **P_u has 13 stars:**
  - S_A, a split at p0: [+p0(a), +k(h(ca))] and [+p0(b), +k(h(cb))];
  - S_B, a split at p1: [+p1(a), +k2(h(ca))] and [+p1(b), +k2(h(cb))];
  - W, a split at m, with for each closed e = pair(e1,e2):
    - yA_e = [+m(pair(e,a)), −o(e), −k(h(c_{e1})), −k2(j)];
    - yB_e = [+m(pair(e,b)), −o(e), −k(j), −k2(h(c_{e2}))];
  - M = [−m(z)].
- **By hand.**
  - At the untyped sites duality reads payloads. A_x's +k ray is dual exactly to the yA_e with e1 = x, and all the j-rays are partnerless. So the bundle (W, k, −) is non-uniform. H3_c holds, and P_u is typed.
  - Every saturated diagram contains π, and there is one shape: a 9-vertex tree. It has π; A_x, then yA_e, then a consumer copy and an M copy; and B_y, then yB_{e′}, then a consumer copy and an M copy.
  - It is correct iff x = s, y = t, e = e′ = d, e1 = s and e′2 = t, that is iff d = pair(s,t). So there is 1 class there and 0 elsewhere.
  - Against ε, ∅ or an exhaustive split, all choices share one shadow: 1 class.
  - The cycle π–S_A–W–S_B–π is unfolded into a tree that meets W twice. Uniform bundles forbid this.
- **Computed.**
  - My brute enumerator (VB 10, 12), gvh (VB 10, 12) and tfsorts (VB 12) all agree: P_u passes exactly the 4 probes with d = pair(s,t).
  - At a passing probe there is 1 correct saturated diagram, with 9 vertices, 1 ⅋-point copy and 2 consumer copies, and no overflow.
  - P_u passes all 50 sequent tests tried: 10 typed ⅋-points (closed, generic, correlated) × {∅, ε, ε-expanded, ground split, diagonal split}.
  - Its execution against a closed ⅋-point is 4 stars with two −o rays each, so not a point.
- **Not a member in R00's sense.** `neg L` takes orthogonals inside `Universe L` = linearBase ∧ Located L, and `sequent` is `placed (rootPlacement Γ 0)` = neg at the placement's sites. H keeps locatedness in R_c (H §1.1). [source: Lean main at c00059e, read in d2-reading: Experiments/LocalisedStellar/Core.lean `Universe` l. 605, `neg` l. 615; Interpretation.lean `placedTests` l. 552, `placed` l. 558, `sequent` l. 562.]

**(f) The execution form** [gap: you in the route; verified: you for the statement; computed: c09].
- **Route.** R10 covers single-input R_c-shaped f with an absolute point, not a two-input P against a ⅋-point.
- **Direct proof for P without internal links.**
  - If Ex(π⊎K⊎P) ≃_c [−o(e)], it passes ∅ and ε. Ex's stars have no mutual links, so Ex is one star with one −o ray (root forcing), from a unique correct saturated diagram δ.
  - If δ has a cycle, (P1) gives infinitely many diagrams. So δ is a tree.
  - If δ has two or more π copies, cut δ at its π copies into tiles. Each tile's equations see only closed s or t at its ports. Reassembling leaf tiles gives another correct saturated diagram: either π with a c0-leaf and a c1-leaf, or a sink tile with its leaves. That contradicts uniqueness.
  - So δ has one π, and the −o ray lies on one side. O0(s) + O1(t) = 1 forces a fixed side, so c depends on one argument.
- **Computed.**
  - 4,000 random P without internal links: 55 point-valued (44 constant, 7 on s, 4 on t), 0 jointly dependent.
  - pack fails all 27 sequent tests with 'inf' classes.
  - The executions of pack and of the coordinator's P overflow.

### 1.2 G4, the closure principle
**R9 (Theorem G4.1).**
- Location {p: A, c: B, d: B, q: C}; for g∘f, {p, q}. Equality: verdict equality per typed interface test T.
- [verified: you] for steps 1–6:
  1. f's −c bundle has one partner (K), and K's −d has one (g's bundle). So every f, K and g copy lies in exactly one chain, and the chains are disjoint.
  2. On the cut D = D_c, since K's payloads are variables. Chain systems are solvable iff t_k ⊔ γ_j, with the mgu factoring.
  3. Contracting chains maps covers to covers. Contracting the path S_f–K–S_g in the skeleton gives g∘f's skeleton. So shadows, saturation (D_c) and classes correspond.
  4. Typing holds (closure under mgu). g∘f's split is valid when f is determinate (T3(b)). T's partners are preserved.
  5. Support needs g∘f ≠ ∅.
  6. The splits are the same under both side assignments, so (a) = (b) always.
- **What is actually used** [computed: c11]. TFb's hypotheses are sufficient, but not all are needed:
  - f partial, g exhaustive: 952 decided, 0 disagreements;
  - fresh outputs with g a single star: 960, 0;
  - fresh outputs with g a split: 977 decided, 551 disagreements;
  - partial g: 0 disagreements in 803 tests with non-empty composites; 52 of 146 with empty composites.
- **Computed** [c04]:
  - determinate, exhaustive: 965 decided (35 bounded), (a) = (b) = (c) in all;
  - fresh outputs: 976 decided, (a) = (c) in 623, with the composites' guards unifiable;
  - g partial: 958 decided, 921 agree.

**R10.** Location {c, p, q} with K; T at {q}. [verified: you]
- (⇐) Only the unique matching alternative occurs in correct diagrams.
- (⇒) With 0 guards, ε separates (0 against 1). With ≥ 2 guards, ∅ separates (1 against ≥ 2).
- **Computed** (disagreeing T exists / points):
  - closed: 0 guards 15/15, 1 guard 0/163;
  - non-closed: 0 guards 3/3, 1 guard 0/130, ≥2 guards 42/42;
  - the point relayed by K and the point directly at p: 6,714 of 6,714 identical.

**R11.** Location {p, q}; membership; Ex into B at {q}. [verified: you]
- (i) ⇒ (iii): an uncovered closed value with ∅ gives 0 classes.
- (iii) ⇒ (ii): needs G1 for B. A closed a meets exactly one guard, and the result is a typed point.
- (ii) ⇒ (iii): Ex = ∅ fails ∅.
- (iii) ⇒ (i): needs G2′ for B^⊥ and IC5 for A. The skeleton is a path, grounding gives a correct diagram, and there is one shadow.
- Non-determinate R_c-shaped f are covered, consistent with TFa.
- **Computed:** 60 arrows (45 exhaustive), (i) = (ii) = (iii) in 60, with 17 non-determinate members. The literal "every point" version fails in 27 exhaustive proper splits, at the generic point.

**R13.** [computed: c04 §4] All of TFb's rows are reproduced:
- SB2 as printed: T passes a and b and fails v. Ex(T) is an uneven split, which fails everything.
- q untyped, wired: b passes on the left and fails on the right (2 classes).
- q typed: v passes on the left and fails on the right (H3_c).
- Test-side execution without wiring: uneven, fails all.

### 1.3 Normal form and separation (location {p, q}, ≃_c)
**R1** [verified: you; computed: c08, 40 arrows, 966 tests, 0 separations].
- (i)–(iv) are what step 4 of η-ref uses, besides pattern injectivity.
- **Necessity of (iv)** [computed: c05, c06]. [−p(pair(v:2, v:1×1))] ⊎ ε passes id and fails the ground split, once two-sort names are allowed.
- **Necessity of (i), with precision.** TFb's witness under 'outer', [−p(pair(l,w))] ⊎ ε, uses junk. The variable half is witnessed by u:1 used at a 2-position and at a 1-position under 'nosort': [−p(pair(u,u))] ⊎ ε passes id_{2×1} and fails its ground split. A mis-sorted variable used once never separates: 0 of 1,360 random tests.
- **So the necessary content is twofold:** each name sits at positions of one sort, and nested positions carry constructor-correct terms.

**R2, T₁ form** [verified: you; computed: c08].
- (⇒) by case analysis: the probe; probe ⊎ [] when g is undefined at a and non-empty; [] alone when g is empty.
- 50 of 50 different-function pairs are separated both ways. Probe shapes needed: probe with probe+[] in 42, [] with probe+[] in 6, [] with probe in 2.
- Same function: 0 separations in 948 tests.

**Congruence.** (g∘f)‾ = ḡ∘f̄ for partial determinate arrows, and R2 applies [verified: you]. 873 tests, 0 separations.

### 1.4 Elimination and the universal properties ({p, q}, ≃_c; β where stated ~ps)
**R3** [computed: c08]. β ~ps on both sides in 18 of 18. h against [h∘inl, h∘inr]: 0 separations.

**R4.** One-element η-ref (x ↦ pair(x1,x2)); |·| = |C|^{|A||B|}. 6 of the 16 functions 2×2 → 2 are separable.

**R5.**
- All 16 ground splits are members (31 typed points × 4 co-points).
- 240 of 240 ordered pairs are separated by closed probes.
- The XOR presentations (non-linear, case-first) are members with the same table; against the ground split, 398 and 395 decided, 0 separations.

**R6** ({p0: 2, p1: 2, q: 2}).
- The 8 separable arrows are members (30 sequent tests). They are pairwise separated by probes plus D2 hub tests (28 of 28), and give 6 functions.
- The two-input XOR stars violate the split shape twice: unifiable guards at p0, and two splits per star. They pass 0 tests.
- **MALL** [verified: you].
  - A cut-free proof of a negative-only data sequent must end in ⊥, & or ⅋, down to the empty sequent, which has no proof.
  - ⊢ A^⊥⊗B^⊥, C needs an induction on C, which TFb's "so" skips. The ⊗ rule on A^⊥⊗B^⊥ leaves ⊢ A^⊥ or ⊢ B^⊥ alone; ⊕ and ⊗ on C keep the form; the 1 rule needs an empty context.
  - With ⊢ 2^⊥ admitted there are 2 × 4 = 8 proofs.
  - **MIX0** [verified: you]. In MALL with cut, ⊢ ⊥&⊥ together with ⊢ 1⊕1 yields the empty sequent by cut; conversely MIX0 with the ⊥ and & rules gives ⊢ ⊥&⊥. So admitting ⊢ 2^⊥ is equivalent to MIX0.
  - In R_c the empty sequent is inhabited by [], which passes placedTests [] = {∅} with 1 class [source: Lean, placedTests]. Binary MIX not checked.

**R7** [verified: you; computed: c08].
- 24 pairings: all admissible, exhaustive and members.
- β: same function in 48 of 48; 467 tests, 0 separations.
- Uniqueness: 230 tests, 0. Terminal: 240 tests, 0.
- ⟨π1,π2⟩ = [+p(pair(w0,w1)), −q(pair(w0,w1))].

### 1.5 β, η, necessity (R14–R16) [computed: c05]
- **R14.** π1∘⟨f1,f2⟩ ~ps f1. π2∘⟨f1,f2⟩ is not ~ps f2, but has the same function. [f,g]∘inl and [f,g]∘inr are ~ps f and g, with 0 frozen rays.
- **R15.** Five η pairs, 961–1,482 decided each, 0 separations.
- **R16.** Every witness is re-run in my own implementation of each modified regime, with the same outcomes as TFb:
  - no typed universe: true/false;
  - outer, depth 2: true/false; outer, depth 1: no separation;
  - two-sort names: true/false;
  - ES2022 duality: true/false (2 classes);
  - exact counting: true/false;
  - no partner condition: true/true, and 1,344 random tests with 0 separations;
  - H3 on plain stars only: false/true.

### 1.6 Reuse
**R17** (location {p, q0, q1}). 4 types, 455–470 decided each, 0 separations against both copiers.

**R18** [computed: c07].
- (δ⅋id)∘δ ~ps (id⅋δ)∘δ ~ps the triple copier; (ε⅋id)∘δ ~ps id; swap∘δ ~ps δ. True for τ = 2 and 2×(1+2), and by hand for every τ.
- The ground copier is coassociative ~ps, and its counit is ≃_c id but not ~ps.
- **Naturality.**
  - (f⅋f)∘δ ~ps δ∘f in 60 of 60, and (f×f)∘Diag ~ps Diag∘f in 60 of 60. This uses determinacy and disjoint guards, and TFb's arrows are pad-free by definition.
  - !∘f ~ps ! in 15 of 60 (single-star f), and ≃_c always (900 tests).
  - Fresh outputs: not ~ps in 60 of 60, and separated in 60 of 60.
- **Precision** [computed: c13]. f = [+p(x:2), −q(inl(w:1))] is not determinate, yet f ≃_c const_a (1,424 tests, 0 separations) and f is δ-natural up to ≃_c (1,347, 0).
  - By hand: a singleton-sorted variable can be replaced by ⋆, because typed solvable systems have ground solutions.

**R19** (location {ℓ}).
- **Theorem** [verified: you]. Equal instance sets give equal verdicts; [+ℓ(c)] separates otherwise.
  - 2×2: 45 equal-set pairs, 0 separated; 420 others, all separated.
  - 2×(1+2): 68 equal-set pairs, 0 separated; 1,060 others, all separated.
- **The images are confirmed:** Ex(Diag ⊎ v) = pair(w0,w0); Ex(⟨π1,π2⟩ ⊎ u) = pair(w0,w1); Ex(δ ⊎ v) = [−q0(w0), −q1(w0)].
- **"Not a product" is confirmed.** pair(v,v) and pair(v,w) are separated by [+ℓ(pair(a,b))], while their projections execute to ~ps-equal stars.
- **The remark "cannot come from δ through a fixed constellation (R8)" is refuted** [c12]. X = [+p0(x), −o(pair(x,x))] + [+p1(y)] is a member of ⊢ (2⅋2)^⊥, 2×2, and X∘δ = [+p(w0), −o(pair(w0,w0))] = Diag.
- "Exactly the arrows with non-linear outputs, which factor through ⟨id,id⟩" does not characterise anything, since every arrow factors as (f∘π1)∘Diag. It is informal.

**R20** [computed: c07].
- Under P_sh, the multi-ray point passes ∅ and fails ε and the split; under no partner condition it passes all three.
- The double-output arrow passes 3 of 9 sequent tests, and 9 of 9 without a partner condition.
- η₂ against the copycat has 1 correct saturated diagram: 5 vertices, with both alternatives present.

### 1.7 TS's Lemmas A–D (TS's L(Θ,Δ) = {p, q})
- **Disjointness.** TS already states that Lemma A uses vars(t_α) ⊆ vars(π_α). TFb's precision is consistent.
- **Units.** "Unital up to ~ps" holds for TS's single-star identity. TFb's remark that an η-split identity is only ≃_c is correct, and no error in TS.
- **Determinacy.** TS's arrows are determinate by definition (TS §0), so Lemma C is stated over the right class. TFb's 115 counterexamples concern arrows outside it.
- **Naturality.** TS's Lemma D lists "every M_c^gen arrow is a comonoid morphism (§1.1)". TS §1.1(d) proves on-the-nose δ-naturality by J1.2's execution argument [hand: TS], and ε-naturality up to ≃_c by η-ref.
  - So TFb's "does not follow from D" is true, but it corrects a derivation TS does not make. TFb worked from a relay, not TS's report.

### 1.8 Conservativity [computed: c10]
- **R00 fragment.** In 1,500 random R00 pairs (13 passing), P_sh equals the R00 pole in 1,499. My R00 pole equals gvh's `r00` in 1,500.
  - The one disagreement is an **overflow artefact** (c10a). The member star [−k(h(Y)), +i(…), +k(Y)] has a self-loop whose every finite cycle fails the occurs check. Its exact count is 0, so the pair passes; VB-bounded enumerators report overflow, hence failure, at VB 8–14.
  - This affects TFb only where overflow was counted as failure, in tf2b's membership filter (1,335 tests). No TFb theorem rests on it.
- **B4's case types.** id_B against η_B: 780 decided, 0 separations. My verdicts equal gvh's and tfsorts' in 800 of 800.
- **Isomorphisms.** For B ≅ 2, E ≅ 1+2 and U ≅ 1, j∘i and i∘j compute the identity function, with 0 separations (289–300 decided per check).
- **Mixed placement.** id₂⅋id_Y against η₂⅋id_Y: 680 decided, 0 separations.

### 1.9 The definitions
- **D1.** "Rejects a variable name used with two sorts" (VH) is a per-name rule, so checking every occurrence is the intended reading.
  - No earlier verdict changes. B4 payloads at case sites contain at most one variable, VH's pools use per-sort names (u/v+suffix per sort, g%d+sort), and a per-payload clash needs one name twice in one payload.
  - TFa's tfsorts keeps VH's per-payload check. It accepts the R16 witness: id passes, the ground split fails (c06). TFa's generators tie names to sorts (per-sort pools, fresh names), so I see no affected TFa verdict [not exhaustively checked].
- **D2. Over admissible arrows:** R1–R5, R7, R9, R14–R15, R17–R18 and the conservativity isomorphisms. The uniqueness halves would fail over non-determinate members, so this is the right class.
- **D2. Over R_c-shaped f, non-determinate included:** R10 and R11, which is right, and consistent with TFa.
- **D2. Over arbitrary typed P:** R8. Over typed points: R19.
- **D2. Precision (6.2).** TFa's "non-determinate members are ≃_c to no admissible arrow" and TFb's "fresh outputs are excluded by δ-naturality" need fresh variables of sorts with ≥ 2 values.

## 2. Repairs
- **R8, the behavioural form.** Each version below is at {p0: A, p1: B, o: A×B}, with verdict equality.
  - (a) **Located P** (no internal sites): the form holds as TFb stated it, without ε (1.1(d)). This covers every member in R00's sense.
  - (b) **Internal sites allowed with uniform bundles** (e.g. all internal sites case-typed), plus P ⊥_c π_{s,t} ⊎ ε for all closed s, t: c factors through one projection, and is constant if the consumer is outside π's component.
  - (c) **With untyped internal sites the statement is false** even with the ε hypothesis (P_u).
  - **What survives.** "No member computes pairing on closed ⅋-points", via (a); pack is not a member; tf2b's evidence (typed k) supports (b).
- **R8, the execution form.** Cite the direct proof of 1.1(f), not R10.
- **TFb's proof.** Add the covering lemma to step 2; replace step 3's conclusion by "c is constant"; add the κ_rest = 1 case to step 4.
- **R9.** Replace "f, g exhaustive" by "g∘f non-empty, and g∘f a valid split (e.g. f determinate)".
- **R19.** "δ's correlated ⅋-point cannot be packed into one leaf by a located member (R8(a)); one-leaf correlation comes from non-linear outputs, and Diag = X∘δ is an example."
- **R1 (i).** "Each variable name sits at positions of one sort, and nested positions are constructor-correct." Both halves are necessary.
- **R18 / D2.** "Fresh outputs (of sorts with ≥ 2 closed values) are not δ-natural." Determinacy is supplied only up to replacing singleton-sorted variables by ⋆.
- **R6.** Add the induction on C. "Like MIX0" becomes "equivalent to MIX0 in MALL with cut".

## 3. My independent code
**What it is.**
- vtb.py is written from the definitions. Terms are ('V', name, sort) and ('F', …). Unification is Robinson with eager walking.
- Typing checks every occurrence. Modes: full, outer, nosort, none; the two-sort check can be switched off; TFa's sorted-constructor convention is optional; B4's enumerated sorts are supported.
- Splits are per side, H3_c works with bundles, and the partner condition has the modes h3c, r00 (raw AtMostOnePartner), plain (VH's reading (b)) and none.

**Two class counters.**
- **cover:** builds the skeleton. It is exact on tree components (backtracking over alternatives). On cyclic components it searches k-sheeted covers (spanning tree, permutations on the other edges). It falls back to brute when a bundle is non-uniform. This fallback was found and added during this work, after SB2's untyped q exposed the case.
- **brute:** a DFS enumerator of connected, ray-injective, saturated diagrams, with breadth-first canonical forms, the shadow label (site, sign, rank) and a vertex bound.

**Execution.** By the brute enumerator under ES2022 duality, with branching rays.

**Other files.**
- varrows.py: my own constructions (joint refinement, copairing, my own wired cut) and my own generators.
- vterms.py: the term enumerator.
- bridge.py: converters only, running copies of gvh.py and tfsorts.py unchanged.

**Differences from the agents'.**
- VH, gvh and tfsorts use a BFS enumerator only, with overflow counted as failure. My cover counter decides tree components exactly, and decides 'inf' exactly through a solvable cover. This is what exposed the overflow artefact (1.8).
- gvh checks every occurrence. tfsorts does not (D1).

**Cross-validation** (c00). Four deciders (cover, brute, gvh, tfsorts) on 1,450 pairs: arrows, an untyped output, ⅋-points, internal k.
- Strictly decided pairs (no overflow, exact): 1,052. All four deciders agree on every one.
- Leniently (overflow counted as failure): 1,450 of 1,450 agree.

**What I ran on the agents' executors.** My own families on gvh and tfsorts (c00, c06, c10, c16), and the coordinator's two scripts from copies. I did not run TFb's own scripts.

## 4. Files, and how to rerun them
**Folder** (scratchpad, not durable; nothing is on a branch, in a PR or on #58): /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-TF/verifyTb

| File (sha256 prefix .py / .out) | Content |
|---|---|
| vtb.py f4bcf9136291; varrows.py ddc2f0402ff0; vterms.py 5987d685f4f8; bridge.py fd84c411b278 | Executor; arrows; terms; converters |
| c00_crosscheck 63869e88fd52 / d0948ff1b67a | Four-decider cross-validation |
| c01_r8_counterexample 3027e65752c3 / 2cafd6b1aae2 | Coordinator's P |
| c02_located 2d281d063b49 / 378282bb64f4 | Rectangle lemma, single-star case, random located P |
| c03_r8_corrected 28dfb4cc9fd6 / fd6da117fb36 | Corrected form, typed internal sites |
| c04_g4 9cd0751b5771 / 26aee3ba7928 | R9, R10, R11, R13 |
| c05_eta_nec 00aa5b622163 / 6ef8de63e8c5 | R14–R16 |
| c06_sorting a8d7c1b8e00c / 0f1c37f3f6d0 | Facts (i)/(iv); the two-sort slip in tfsorts |
| c07_reuse ef0975bc8353 / d14a3fc278a7 | R17–R20 |
| c08_g3 735285a9cab8 / 8f83ce7d57b3 | R1–R7, congruence |
| c09_exec_form e482f3d9327c / 224e26ef304d | Execution form, pack |
| c10_conserv 1e3f754d47d8 / feafffab4711; c10a_diag 463cda63126d / cddcc4d98cf2 | Conservativity; the overflow artefact |
| c11_r9_hyp f2d9983a9891 / 934dbc695d34 | R9's hypotheses |
| c12_delta_composite 53649cbcf440 / 7b8a7e30635d | X∘δ = Diag |
| c13_singleton_fresh c2d9282b8c32 / 12a38660b7cd | Singleton-sorted fresh outputs |
| c14_tf2_six e1f83c8e2f96 / df0194738ff9 | TFb's six tf2 constellations |
| c15_r00_untyped 9aa19d17da3f / 335eb512be4d | R00-pole search |
| c16_untyped_pairing 58ff9105be8f / 19f4bd36b186 | **P_u**, the counterexample to the corrected form |

**Also in the folder:**
- agentcopies/: unmodified copies of gvh.py and garrows.py (TFb), tfsorts.py, vh.py and vharrows.py (TFa), and the coordinator's scripts, with their rerun outputs, identical to the recorded ones;
- records/: the ten #58 comments;
- prev/: earlier outputs.

**Rerun:** `cd <folder> || exit 1`, then `python3 -I <script>.py > <script>.out`.
- c00, c06, c10 and c16 need agentcopies/.
- Each script takes 1–30 s.
- All outputs were reproduced on the final vtb.py. c07's first runs drew R17's random sample from Python's per-process string hash; that seed is now fixed (verdicts unchanged, 0 separations).

## 5. Slips
1. **A `python3 -` invocation.** One command began with `python3 - 2>/dev/null`, by mistake, before a heredoc append to my own c00_crosscheck.py. It ran in my folder, waited on stdin, read nothing and ran no code; I stopped it with TaskStop. The append never ran, and I redid it with the Edit tool.
2. **Commands with their working directory in d2-reading.** Two commands began with `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1`, then ran read-only grep and sed there. Nothing was written or executed there.
3. **Shell edits of my own files:**
   - `sed -i` on c01 (a no-op) and on c07 (twice);
   - a `cat >>` heredoc append to c16;
   - `cp` into prev/ and agentcopies/ (copies of the agents' scripts);
   - `cp` and then `rm` of my own backup vtb_before_enum.py.bak;
   - `mkdir` of records/, agentcopies/ and prev/ inside my folder.
4. **Bytecode.** Python wrote `__pycache__/` in my folder, and in agentcopies/TFa and agentcopies/TFb when the coordinator's scripts ran from my copies.
5. **Listing.** My first listing of EVT and EVT/briefs showed the other verifiers' brief names. I read only my brief and final-TFb.md.
6. **Reads outside my folder, all read-only:**
   - the evidence worktree: Read, cat, sed, grep, ls, diff and sha256sum, and cp of scripts into agentcopies/;
   - d2-reading: as in slip 2;
   - ten `gh api` calls.

   I rendered no PDFs and made no [source: paper] claims.

Nothing ran in /root/synthetic/transcendental-syntax: every command began with `cd` into my folder (or, twice, d2-reading). There were no GitHub writes, no downloads and no agents.