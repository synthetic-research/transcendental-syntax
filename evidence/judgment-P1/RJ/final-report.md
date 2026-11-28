**Agent RJ: which tests judge a recursive arrow (review 32, P4)**

**Scope.** R_c⁺ as fixed in TFa's brief, with IK's (S-N1) N. R00's sequent convention: the sequent's tests are T_A-points ⊙ co-points of B. Tests sit at the interface. Members may have private internal sites, case-typed or untyped, that tests never use.

**RE's change to H3_c was not available to me.** Where a result needs H3_c relaxed, I state it for every partner condition that depends only on the skeleton and admits the unions in question. I label that condition "U^rec", supplied. I read RE's brief only to learn what RE studies.

**Executors.** All are unchanged copies in my folder:
- E1: VH's vh.py, with TFa's tfsorts.py;
- E2: VTb's vtb.py, through its brute enumerator;
- both patched for N by IK's iklib.py.

Two loops are mine (rjlib.py): an anchored search and an all-splits shadow map.

## 0. Answers in brief

**J1. Theorem.**
- Under P_sh with v among the sequent's tests, no finite constellation at {i : N, o : 2} computes parity on closed inputs and is a member of ⊢ N^⊥, 2. This holds with or without internal sites, with any cycles, and in any skeleton-determined universe, RE's change included. "Computes" may be read through the closed graph probes or through execution as in thesis §61.3.
- More generally, every member's closed-point relation is a finite union of instance sets of term pairs. Every function a member computes is in PM.
- The proof needs a single sequent test, [−i(v)] ⊎ ε, or [−i(v)] ⊎ ∅ for the execution reading.

**J2. Under each convention, is-even is a member, conditionally.** Each admits it, provided U^rec admits its unions with the closed sequent tests.
- **(a) and (b)** give the same membership.
- **H's is-even needs three relaxations of H3_c, not one:**
  - the even-split clause;
  - a + bundle with two partners at k;
  - the interface consumer at o facing two − bundles. An entry-star variant removes this one.
- **What each convention costs:**
  - (a) keeps G1, η-ref, (TS-H4) and the D2 analogue. It loses Result S on the broader class, and it changes verdicts on finite types and on M_c^N.
  - (b) changes no verdict and no ≃_c. It loses Result S on the broader class if ≃_c is kept, and keeps it under ET's input-anchored ≃_in.
  - (c) loses G1. Determinacy becomes an orthogonality condition.
  - (d) loses G1, η-ref and Result S.

**J3. Theorem, with an exact boundary.** Generic test points and non-PM folds as members cannot coexist when three conditions hold:
- the pole bounds the correct saturated diagrams (visible normalisation, thesis §62.2);
- duality at the interface is typed;
- the universe is skeleton-determined.

Read as "finitely many shadow classes", which is P_sh, the theorem also needs finite support. The infinite parity split is a member without it.

**J4.** The thesis judges by execution on closed inputs (§61.3), under a pole that leaves variables free. Convention (b) matches it; (a) grounds the tests, which no thesis operation does.

**Conservativity.**
- (a) changes verdicts on finite types and on PM arrows, though not ≃ between admissible arrows.
- (b) changes nothing in the pole.
- (c) and (d) change the types.

## 1. Results

### 1.1 Lemma G and Theorem J1 [hand: me]
**Lemma G (generic domination).**
- *Setting:* location {i : A, o : B} plus private sites; f finite; A and B types of M_c^N.
- *Statement:* let T be an interface test and θ a sort-respecting substitution of T's variables. Then:
  - D_c[f ⊎ Tθ] = D_c[f ⊎ T], so the diagrams, saturated diagrams and shadows are the same;
  - every diagram correct for f ⊎ Tθ is correct for f ⊎ T;
  - membership of the universe is unchanged, up to its finite-class clause.
- *Proof:*
  - Every edge touching T lies at i or o, which are case-typed, so the edge does not depend on payloads.
  - Edges inside f do not involve T.
  - Saturation is static.
  - A solution ξ′ for Tθ gives ξ(x) = ξ′(xθ) on each copy.

[computed: j1_generic] 600 random constellations at {p : N, o : 2}, each with an internal site k : N and cycles allowed, partner conditions off, at VB 8. Tested against the closed instances (c ≤ 5, d ∈ {a, b}) of [−p(v)] ⊎ [+o(w)] and of [−p(v)]:
- E1: 8,052 instances checked with 0 mismatches, and 305 generic searches overflowed (skipped, counted);
- E2, on every third constellation: 2,754 checked with 0 mismatches, and 94 overflowed.

**Theorem J1.** Suppose f ⊥_{P_sh} [−i(v)] ⊎ ε. Let δ₁, …, δ_r be its correct saturated diagrams: one shadow class, so finitely many.
- For closed (c, d): f ⊥ [−i(c)] ⊎ [+o(d)] iff (c, d) lies in some piece ⟦(t_j, u_j)⟧. The piece is the solution set of δ_j, restricted so that all point copies carry c and all consumer copies carry d.
- The analogous statement for [−i(v)] ⊎ ∅ gives Ex(f ⊎ [−i(c)]) = {(⇓δ_j)σ_c : c ∈ ⟦t_j⟧}.

**Claim P** [hand: me]. A total function V_A → V_B whose graph is a finite union of instance sets ⟦(t_j, u_j)⟧ is in PM. The pieces may overlap and may be non-linear.
- Expand the variables of finite and compound sort.
- Take C beyond every s-depth, and the depth-C grid. Its cells are linear patterns ≅ ℕ^d.
- In a cell, each piece is either the whole cell or lies in a hyperplane y_ℓ = y_ℓ′ + e or y_ℓ = e.
- Finitely many hyperplanes do not cover ℕ^d, so some piece covers the cell and gives its output term. Its fresh variables can only be of one-value sorts.

**Corollary.** Every member computes, in either reading, only PM functions: at N → 2, eventually constant ones. So parity is excluded.

**Shapes covered:**
- every finite constellation, of any star or ray count, with splits, pads, cycles and internal sites of either kind;
- every partner condition that depends only on the skeleton.

**Not covered:**
- infinite constellations (§1.6);
- payload-dependent duality at the interface;
- tests with extra sites.

**VIK's R1 sketch, now proved** [hand: me]. Assume an H3_c-type universe, so that diagrams are covers of the skeleton. If f ⊎ [−i(v)] ⊎ [+o(w)] has an acyclic skeleton, it has finitely many diagrams. Lemma G then makes the probe pass set a Boolean combination of finitely many pieces, so it is eventually constant.

The interface part, point – split – consumer, is a tree, so a cycle has to go through an internal site. J1 adds that under the interface convention such a cycle does not help.

### 1.2 What is-even needs from the universe [computed: j2_iseven (1), E1 and E2]
Against [−p(2)] ⊎ ε, with the even-split clause removed:
- **H's is-even** still breaks H3_c in two places:
  - the k-split's + bundle has two partners (A3's −k and K3's −k);
  - the consumer's +o ray faces the p-split's and the k-split's −o bundles.
- **is-even_E** = [+p(x), −k(x)] + the k-split breaks only the first.
- **The first breach is inherent to any recursion,** which enters a split both from outside and from its own loop.

### 1.3 CIR, the closed-input reduction [hand: me]
**Hypotheses.**
- (R1) Every star of f has exactly one + ray, at i or at an internal site. f has no −i ray and no +o ray.
- (R2) Every closed walk of f's internal links is unsolvable.
- (R3) For each closed c, f ⊎ [−i(c)] has exactly one correct saturated diagram δ_c, and its actualisation is [−o(e_c)].
- (R0) U^rec treats f's interface as it treats a single star.

**Statement.** Let T be an interface test with exactly one −i ray, whose payload c is closed. Then f ⊥_{P_sh} T ⟺ [+i(c), −o(e_c)] ⊥_{P_sh} T.

**Proof.**
- Each f-tree in a correct saturated diagram hangs from a copy of T's point, by (R1) and (R2).
- With its −o rays cut, it is a saturated diagram of f ⊎ [−i(c)], so it is δ_c, by (R3).
- Collapsing every such tree is a bijection on correct saturated diagrams that preserves shadows: all trees in all diagrams are the same δ_c.

**Satisfied by** is-even, is-even_E, rec-const-a and every admissible arrow.

**Consequences:**
- such f is a member under (b), (a), (c) and (d): it behaves at each c as the point e_c, which passes every co-point;
- ET's ≃_in is equality of the closed function on such f, since its probes give the converse.

[computed: j2_iseven (2)] Every closed sequent test [−p(c)] ⊎ C with c ≤ 8 and C ∈ {∅, ε, [+o(a)] + [+o(b)]}, for is-even, is-even_E and rec-const-a, gives exactly one class with no overflow, on both executors: 81 tests, 0 exceptions. The search is anchored at the point, which is exact by (R1) and (R2).

### 1.4 Two observations that break separation [hand: me; computed]
- **The generic point.** rec-const-a = [+p(0), −o(a)] + [+p(sy), −k(y)] + [+k(0), −o(a)] + [+k(sy), −k(y)] and const-a = [+p(x), −o(a)] compute the same function. [−p(v)] ⊎ ε separates them: 4, 6, 8, 10 classes against 1, at VB 6 to 12 on both executors [computed: j2_iseven (3)].
- **Point-free tests unfold a recursion backwards** (a new finding). [+o(a)] alone gives 5+, 7+, 9+ classes for rec-const-a and for is-even (counts grow with VB and overflow), against 1 for const-a, on both executors [computed: j2b_extra (1)]. The test has no producer variable, so inst does not help. The closed probes do not separate the two [computed: j2b_extra (2), 0 disagreements].
- **For non-PM functions the identification still holds.**
  - Every test with a non-closed input point or with no input point fails each presentation, because the unfolding is unbounded.
  - Every other test reduces by CIR.
  - So presentations of the same non-PM function are ≃_c-equal [hand sketch].
  - Only PM functions split into recursive and non-recursive classes.

### 1.5 The conventions

**(a) Per closed instance.**
- **Definition (supplied), H's definition verbatim:**
  - Φ ⊥_inst T iff Φ ⊥_{P_sh} Tθ for every closed θ of the variables in T's − rays at case-typed sites, θ applied to the whole of T;
  - behaviours and ≃^inst are taken with ⊥_inst;
  - ≃^inst is P_sh agreement on producer-closed tests.
- **G1 survives** [hand]. Every instance must have Lemma B's shape, so tests against points carry no producers, and X^⊥_inst = X^⊥ for every non-empty set of points. So every point biorthogonal is unchanged, v included: T_N, IC2, IC5, Theorem 2, and N × N's exact biorthogonal.
- **(TS-H4) survives** [hand]. Membership in (a) is orthogonality to closed points ⊙ co-points, which is TFa's proof.
- **η-ref survives:** VH's proof applies at each instance.
- **H's η-id evidence is non-vacuous but thin.** id_B and η_B each pass 56 of the 9,877 tests (id_B passes 60 under P_sh), with 0 separations. E1 with my own grounding agrees with 0 differences [computed: j2a_inst (1)].
- **The D2 analogue survives** [hand sketch]:
  - (⇐) at each instance;
  - case β by the closed probes;
  - case α: the hub's double link stays solvable at every instance.
- **D4, GC's composition and congruence** are unchanged on R_c-shaped candidates, because the P_sh verdicts there are determined by R_f [hand]. For recursive candidates they are RE's.
- **Result S fails on the broader class:** the [+o(a)] test of §1.4.
- **P2 is unchanged** [hand]. An uninhabited domain has no sequent tests, and ET's obstruction uses the empty test.
- **PM on admissible arrows:**
  - ≃, composition and the universal properties are unchanged;
  - verdicts change: T_fix against g = [0↦1 | 1↦0 | ssx↦sssx] fails under P_sh and passes under inst at every c ≤ 7, on both executors [computed: j2a_inst (2)];
  - Theorem U's reduction collapses, because every sheet of T_M carries the same configuration [hand];
  - on finite types, id_B's verdict changes on 4 tests.

**(b) Closed tests only.**
- **Definition (supplied):** ⟦⊢A^⊥, B⟧ := (Bas_A ⊙ B^⊥)^⊥. P_sh and the types are unchanged. Equality is either (b1) ≃_c or (b2) ≃_in.
- **Membership equals (a)'s.** This settles SC's open problem 4: v stays in N and is no test.
- **Survives:** G1, η-ref, D4, GC's results and P2. All verdicts and ≃_c are unchanged.
- **Result S:** fails under (b1), by §1.4; holds under (b2) on the CIR class.
- **Cost of dropping the even-split clause (not caught under (a) or (b)).** f₀ = [+i(a), −o(a)] + [+i(b)] at 2 → 2 passes every closed sequent test and fails the generic one [computed: j2b_extra (4), both executors]. Its execution at b is empty, yet it passes both probes. So U^rec must require outputs in every alternative.

**(c) Extra-site cyclic tests.**
- **Definition (supplied), the mixed reading:** members sit at the interface plus private sites. Tests may add extra case-typed sites.
- **Consequences:**
  - N = Bas_N [verified: VIF, for single-ray points];
  - is-even is a member, by CIR [hand]. Computed: C(a,b) at {o, q, q2} passes a and b and fails w. is-even against [−p(c)] ⊎ C(a,b), for c ≤ 6, finds 1 class, with overflow from unsaturated backward chains; this is consistent but not decisive.
- **Losses** [VIF; VDT]:
  - G1 fails, and the co-points fall into infinitely many classes;
  - η-ref survives;
  - members are exactly the functions;
  - Result S as in (b1).
- **The enlarged reading,** with members at L′ too, depends on VIF's open multi-site members.

**(d) The untyped universe.**
- **Definition (supplied):** H's §1.7 universe, with typed duality kept.
- **Types:** the closed points only [verified: VH].
- **is-even** is a member, by CIR [hand sketch].
- **Losses:**
  - η-ref fails: [−i(l)] + [+o(w)] separates id_B from η_B [H];
  - so Result S fails, and PM's hom-sets split;
  - verdicts change on finite types.

### 1.6 J3 [hand: me]
**Theorem.** Assume:
- (G) [−i(v)] ⊎ C₀, with C₀ ∈ {∅, ε}, is a sequent test;
- (P-fin) passing implies finitely many correct saturated diagrams;
- (D) duality at the interface is typed;
- (U) the universe is skeleton-determined.

Then members compute only PM functions, by Lemma G and Claim P, for finite and for infinite constellations. PM is attained.

**Boundary:**
- Dropping (G) admits is-even, via (a)–(d) and U^rec.
- Under P_sh's shadow-count reading, infinite support admits Π = {[+i(sⁿ0), −o(parity n)]}: one shadow class against v, and every test passed. R00's finite support excludes it [Lean: d2-reading LinearLocated.lean ll. 418–421, `∃ N, Φ.SupportBelow N`; Core.lean l. 605].
- Open: coarser class identifications, and payload-dependent duality.

**Structural form.** (T_A ⊙ C)^⊥ = (Bas_A ⊙ C)^⊥ holds on R_c-shaped candidates in the baseline [hand], and fails exactly for non-PM members.

### 1.7 J4
[published: thesis v2, read on my renders]
- p. 293 (§61.2): "we are usually interested in finite constellations and finite normal forms".
- p. 294 (§61.3): Φ computes f when Ex(Φ + [+i(n̄₁, …, n̄_k)]) = [f(n₁, …, f_k)] (sic).
- p. 294 (§62.2): visible normalisation is |CSatDiags| < ∞.
- p. 295 (§62.6): termination occurs in cycles "consuming terms".
- p. 383: "there is no termination analysis for constellations".

**Comparison.**
- (b) keeps the free-variable pole and restricts the judging inputs to closed ones. With the copy law, its arrows are the thesis's "Φ computes f" (CIR).
- (a) grounds the tests, which no thesis operation does.
- J3 reads §62.2 at the generic input: visible normalisation there forces PM.

[published: BDS p. 555, Defs 9 and 13]: ⫫ = {d : d →* ✠}. Divergence is failure there, and the daimon ends interaction, so no partial input drives a recursion.

### 1.8 For RE
- Uniqueness of folds by separation needs an equality that identifies presentations of the same closed function, such as ≃_in. Under ≃_c or ≃^inst, a fold that equals a PM map, such as the fold of [a, id], gives non-equal mediators, recursive against admissible [hand].
- U^rec must also require outputs in every alternative.

## 2. What is generated and what is supplied
**Generated:**
- the verdicts;
- J1's pieces, by Lemma G;
- the PM bound;
- CIR's reduction;
- the separations in §1.4.

**Supplied:**
- conventions (a)–(d) and ≃_in;
- U^rec;
- private internal sites;
- R_c⁺, (S-N1), interface tests and R00's pre-tensor (or its (b) variant);
- PM as an oracle.

## 3. Open problems
1. RE's U^rec, and whether CIR's (R0) holds for it.
2. D4 and the closure principle for recursive members under inst.
3. Multi-site members of N at L′, for (c)'s enlarged reading.
4. P2 under (d).
5. Coarser class counts, and payload-dependent interface duality (the J3 boundary).
6. Whether non-R_c-shaped (b)-members exist in the baseline universe.
7. Decidability of inst verdicts on PM arrows [hypothesis: decidable].
8. Nothing is formalised in Lean.

## 4. Files, and how to rerun them
**Folder** (scratchpad; nothing is on a branch, in a PR or on #58): /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/RJ

**Code (sha256 prefixes):**
- rjlib.py 33fad4e0bf15;
- iklib.py ff27882aa92a, IK's, unchanged;
- ex/: vh.py 1ff310dea0aa, tfsorts.py 717d3cd6e3c8, vtb.py f4bcf9136291, rc_H.py b82165e503f2 (H's rc.py), and vikx.py c19e8f71f853 (copied, never run).

**Scripts and outputs:**

| Script | .py | .out |
|---|---|---|
| j1_generic | 466bf45ab1d2 | 44d86515b57a |
| j2_iseven | 4776be022fa5 | b73392a003b2 |
| j2_diag | 1e27f7c16458 | e56c42f0026a |
| j2a_inst | 1cecaa610568 | 41f6a05ac875 |
| j2b_extra | baebbce877fd | ddf3fe598fcb |

**Also in the folder:** records/ (18 comments), src/ (thesis v2 dee1bd3c, BDS d1f60d88) and renders/ (thesis pp. 231, 293–295 and 383; BDS p. 555).

**Rerun:** `cd <folder> || exit 1`, then `sh run_all.sh` (178aa4bb89e2). It takes about 1 minute, and the outputs reproduced identically.

## 5. Slips
- **The usage-limit stop and restart.** On resuming I re-read the brief.
- **Read-only access outside my folder:**
  - 18 `gh api` reads;
  - the evidence worktree: ls, cat, sed, grep, wc, and cp of executors and iklib. Listings showed other agents' folder and brief names;
  - d2-reading: grep and sed;
  - a filtered listing of the target-P1 briefs folder, and RE's brief (final-RE.md), read once;
  - the source PDFs, copied;
  - the thesis text, with grep.
- **My own folder:**
  - sed -i and a heredoc append to my own scripts;
  - two failed runs, an import error and a syntax error, with no effect;
  - one sed called with an empty file argument, which only printed its usage;
  - `timeout` wrappers;
  - bytecode caches.
- **PDF tools** ran on my own copies only.

Nothing ran in your checkout. There were no GitHub writes or downloads, no `python3 -`, `-c` or `-m`, no agents launched, and no contact with other agents.
