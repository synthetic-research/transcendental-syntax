# Verifier VIK: IK's arrows with N and infinite categorical structure (review 32, P3)

**Overall.** IK's decisive results stand: K2 (M_c^N ≅ PM, with Lemma L), Result S, A1–A4, K3, K4.1 and K5.
- I found no false theorem.
- There are four gaps, all small:
  - the (J-H1)–(J-H6) accounting;
  - Proposition K4.4's decomposition when one part is empty;
  - the R1 and R2 claims about SC's table;
  - minor omissions from the supplied list.
- There is one page error: Seiller's Prop 93 is on p. 35.
- **New result (Theorem U):** I settle IK's open problem 2 negatively. Cyclic verdicts are undecidable at types with three N components (at τ = Q̂ × (N × (N × N))), by a reduction from 2-counter machines.
- IK's 12 scripts rerun identically. IK's own test families give identical counts on my independent engine.

## 0. Verdicts in brief

| # | Claim (IK's label) | Verdict | One-line reason |
|---|---|---|---|
| 1 | K2: M_c^N ≅ PM | **confirmed** | Φ is a functor (A4), faithful (S) and injective on objects. Its image ⊆ PM by Lemma L, and PM ⊆ image by A1 |
| 1a | Lemma L | **confirmed** | I re-derived all five steps. An exact cover search over 9 pattern pools finds 0 exhaustive disjoint families containing a repeat of an infinite-sort variable |
| 1b | PM on N^k → N: boxes, with constants or translations | **confirmed** (precision) | Linear-pattern instance sets are exactly boxes. A translation x_i + d on a cell [a, ∞) needs a + d ≥ 0, which is automatic |
| 2 | Result S: ≃_c is equality of computed functions | **confirmed** | (⇒) by graph probes. (⇐) by η-ref, expansion and the term lemma. η-ref holds for every test, so no interface test, cyclic or not, separates equal functions |
| 2a | VH's η-ref at infinite sorts | **confirmed** | It uses Z2 and a finite refinement only |
| 3a | A1: member ⟺ exhaustive, at every type pair with N | **confirmed** | TFa's proof is structural. 84 of 84 exhaustive arrows pass, and 116 of 116 variants fail their exact witness |
| 3b | Lemma N1 and the A2 shape and hom-sets | **confirmed** | IK's 112 sets and 4 exhaustive ones reproduced exactly. The full exact cover search gives only split_k |
| 3c | B4's J1.6 holds in R_c⁺ | **confirmed** | For the types of M_c^N; B4's Y_i are not objects |
| 3d | "(J-H1)–(J-H6) are now theorems of R_c⁺" | **gap** | (J-H3c) holds only in H's weak form; its literal form was refuted by VJ. (J-H4) rests on the supplied δ and ε. IK's list omits both. J1.6 survives |
| 4a | A3: DT's D4 and the K3 analogue at N, up to ≃_c | **confirmed** | Re-derived step by step. The copy law holds on the nose iff determinate in 32 of 32 cases on my execution |
| 4b | Finiteness entered DT's work in four places | **confirmed, strengthened** | The fourth place holds in strong form: no algorithm decides cyclic verdicts (Theorem U) |
| 4c | D1-c's realisation clause is false at N (parity) | **confirmed** | The tail output of a member of ⊢ N^⊥, 2 cannot mention x |
| 4d | T_fix is passed exactly by arrows with no periodic orbit; D1-b's cyclic clause at N | **confirmed** | Re-derived by hand. My exact oracle agrees, and all 288 endomaps of 1, 2, 3 and 2×2 fail |
| 5 | K3: universal properties, [z, s] and u, no initial object, N+N ≇ N, N×N ≇ N, 1+N ≅ N, N×2 ≅ N+N, pairing | **confirmed** | All re-derived. The isomorphisms and distributivity were executed both ways and checked exactly |
| 6a | K4.1: TS's Theorem 3 with N | **confirmed** | Re-derived. On 7 cospans, every mediator is total exactly on cones and satisfies β |
| 6b | B4's "pullback along σ iff σ eventually b" is superseded | **confirmed** | N × 2 is now an object, and (O4) is resolved |
| 6c | K4.3: comprehension for surjective p, and (S-N2) | **confirmed** (precision) | (S-N2) depends only on the function: 75 of 75 checked |
| 6d | Prop K4.4 | **gap** | Eventually constant fibre sizes: confirmed. "E ≅ E_{<K} + N × F" fails when F or E_{<K} is empty (const 0; n ↦ n+5) |
| 6e | Fin(n+1) and Fin(2ⁿ) have no display map | **confirmed** | Their fibre sizes are not eventually constant |
| 7a | K5: SC's R8, by parity | **confirmed** | S forces h̄ = parity, and A2 forces h̄ eventually constant |
| 7b | Recursion needs exactly the folds | **confirmed** | As stated, for the folds of algebras in M_c^N |
| 7c | Rows R1–R7 | R3–R7 **confirmed**; R1 **gap**; R2 **gap** | R1's "needs a cycle" is unproved. R2 labels a transfer from ludics as published |
| 8 | Conservativity on finite types | **confirmed** | Definitional (sorted constructors); IK's k6 reproduced |
| 9 | IK's sources | **confirmed**, one page error | Seiller's Prop 93 is on p. 35 (v5), not p. 34 |
| E | IK's executions | **confirmed** | 12 scripts rerun identically. 8 scripts' families give identical counts on my engine |
| G | Generated vs supplied | **gap** (minor) | Unlisted supplied items: the wiring K with execution under D, the identity, and the isomorphisms written as syntax |
| U | New: cyclic verdicts are undecidable | **new theorem** | Reduction from 2-counter machine halting. This answers IK's open problem 2 negatively in general |

## 1. Details

**Scope throughout.**
- The regime is R_c⁺ as fixed in TFa's brief, with VH's repairs, plus IK's (S-N1).
- Tests are the typed interface tests (blank stars allowed).
- f̄ is the function on closed values.

### 1.1 K2 and Lemma L
**Lemma L** [verified: you]. Hypotheses: τ a type of M_c^N, and a finite, pairwise non-unifiable family exhaustive over V_τ. Equality: instance sets.
1. Expansion keeps the family exhaustive and disjoint.
   - Some shape of an infinite sort contains an N position.
   - So a repeated infinite-sort variable leaves an N-variable at two N-coordinates of some descendant P.
2. Restrict to P's shape, which is ℕ^d.
3. Pick q with P's ground values and the other coordinates ≥ 3C, with pairwise gaps > C. Then q ∉ P.
4. The pattern Q ∋ q has a private s^b(y), b < C, at each variable coordinate of P.
   - Sharing with another variable coordinate would bound a gap by C.
   - Sharing with a ground coordinate would bound a difference by C, though it exceeds 2C.
5. Q's constraints split into two kinds:
   - those on P's ground coordinates, which q satisfies;
   - the independent bounds y_i ≥ b_i.

   So any r ∈ P with q's ground values and large variables lies in Q, and P ∩ Q ≠ ∅.

Every step holds. The corollary (linear, N-sorted guards up to ≃_c by η-ref) holds too.

**Exact hunt** [computed: v1_lemmaL].
- **Exactness rests on my compression lemma.** If all constants and offsets are < C, then membership depends only on the atomic facts x_i = c, x_i ≥ a and x_i − x_j = e, with all magnitudes < C.
  - Shrinking every gap ≥ C between sorted coordinates (anchor 0) to exactly C keeps all of them.
  - So coverage and disjointness are decided on numerals ≤ d·C.
  - Re-checked on 400 random families against a larger window: 400 of 400 agree, and unifiable ⟺ common instance in the window, with 0 disagreements.
- **The pools:**
  - N×N, constants ≤ 2 and ≤ 3;
  - N×(N×N);
  - (N+N)×N;
  - N×(2×N) and (N×2)×N;
  - (N+1)×(N+1), with repeated compound variables;
  - N+(N×N);
  - (N×N)×2.

  They hold 46–141 patterns each, 9–56 of them with an infinite-sort repeat. Result: **0** exhaustive disjoint families contain one, and every pool has a linear control family.
- **Control:** at (2×2)×N, finite-sort repeats do occur in exhaustive families (3 of 4).
- IK's k2 windows were in fact exact by this lemma (pool constants ≤ 1, exact window 4 ≤ 9).

**K2** [verified: you].
- Image ⊆ PM: Lemma L, plus η-ref for finite-sort repeats.
- PM ⊆ image: A1.
- Φ is injective on objects: V_{A+B} and V_{A×B} determine their factors, since every type is inhabited.
- N+N ≇ N: an injective PM map N → N is eventually a translation, so its image is cofinite.
- N×N ≇ N: a PM map N → N×N reaches O(M) points of size ≤ M.
- Precision: in the generation sketch the diagonal is redundant, since it is ⟨id, id⟩.

### 1.2 Result S (location {i: A, o: B}; equality ≃_c; f, g determinate admissible, possibly partial) [verified: you]
**(⇒).** [−i(c)] ⊎ [+o(f̄(c))] passes f (1 class) and fails g (0 classes).

**(⇐).**
- Step 1: since dom f̄ = dom ḡ, the mgus of each guard with the other arrow's guards form an exhaustive, disjoint, fresh refinement over that guard's instances. VH's hypotheses hold: one +i ray, distinct sites, typed.
- After step 1, both arrows have the same guards, the most general common instances.
- Step 2: the expansions are one-element or exhaustive η-steps.
- Step 4, the term lemma: a guard's instances are arbitrary ground substitutions of its variables, so repeated variables do no harm.

**η-ref at N.** Step 4 grounds ψ(π) using Z2 only, and picks the unique refined guard per occurrence. Step 5's finiteness transfer needs only finitely many alternatives.

**Cyclic tests.** η-ref is a statement about every T: collapse and lift go diagram by diagram, including every finite cover of a cycle. So no interface test separates equal functions. Bounded search is irrelevant to this direction.

[computed: v3_separation]
- Same-function pairs (η-refinements):
  - 2,560 tests: random tests with two-ray stars, and test splits with two-ray alternatives plus blank stars;
  - 2,360 decided exactly, **0 separations**, 180 of them cyclic;
  - 200 inexact.
- 62 of 62 different-function pairs are separated by the probe.
- Exact oracle against the cover counter on 720 cyclic tests at {i: N, o: N}: 0 contradictions.

### 1.3 A1, A2, J1.6 and (J-H1)–(J-H6)
**A1** [verified: you].
- Proof (⇐): the skeleton is the path point – f – C. Ground the point, match it, then match the output.
- Proof (⇒): the witness [−i(c)] ⊎ ∅. ∅ itself fails [−i(a)] ⊎ ε.

[computed: v2_membership] 14 type pairs, exact verdicts:
- 84 of 84 exhaustive arrows pass all 11,320 sequent tests;
- 116 of 116 non-exhaustive variants fail the witness at an uncovered value found exactly;
- 17 variants pass every test in the bounded points window, as IK reported.

**N1 and A2** [verified: you]. Exhaustive disjoint families from {sⁿ(0), sⁿ(y) : n ≤ 4} are exactly split_0 to split_4.

**(J-H1)–(J-H6)** [gap: you]. IK's list skips two hypotheses and leans on others' results for a third:
- (J-H3c): VJ refuted its literal form, which contradicts (J-H2) at U. Only H's weak form holds.
- (J-H4): reusable objects with the generic δ and ε. These are supplied in R_c⁺.
  - Their comonoid laws do hold at N on the nose. I executed them at N, 1+N and N×2 [computed: v5_compose (e)].
- (J-H3a) also asks for ⅋-congruence and ~E-containment. These are VH's results, not re-derived by IK, whose A4 covers ∘ only.
- J1.6 itself needs none of these in M_c^N, since determinacy is part of admissibility. It holds for the types of M_c^N.

### 1.4 A3 (location {i: A, o: B}; ≃_c)
**D1-a, D1-b and D1-d, D2 and D3, D4, the K3 analogue** [verified: you]. None uses the size of a sort.
- D1-e at N: the cyclic and tree arguments use constant arrows [x ↦ d], as IK says.
- Parity: the members of ⊢ N^⊥, 2 have split_k guards, and a tail output of sort 2 cannot mention x, so their relations are eventually constant.

[computed: v5_compose (d); and IK's a3 families on my engine, identical counts]
- Copy on the nose ⟺ determinate: 32 of 32.
- 15 of 15 predicted differences are witnessed by the shared/independent test.
- 0 separations on the 17 predicted equalities.
- Discard: 24 of 24.

**T_fix** [verified: you]. Location {i: N, o: N}, f an arrow.
- f ⊎ T_fix ∈ 𝒰_c: one partner per port.
- The f–X component is a 2-cycle, so its saturated diagrams are the n-sheet covers, and the blank star gives 1 class.
- An n-sheet cover is correct iff c_{j+1} = f̄(c_j) closes, that is, iff f̄ has a periodic orbit. A correct cover gives ∞ classes.
- So f passes iff f̄ has no periodic orbit. This is D1-b's cyclic clause at N.

[computed: v4_tfix]
- Named cases: as IK's (succ, n+2 and 0→5|n+1→n+2 pass; id, pred, const 3, swap01, a 3-cycle and n−2 fail).
- 300 random endomaps:
  - oracle fail and cover fail: 273;
  - oracle pass and inexact pass: 21;
  - **6 cases with oracle fail and inexact pass.** Their periodic orbits are longer than K = 3, so bounded search errs towards "pass" too.
- Finite types: all 1, 4, 27 and 256 endomaps fail.

**Theorem U (new, VIK)** [verified: you; computed: v4_tfix (c), v4b_notime].
- **Setting.** Location {i: τ, o: τ}, τ = Q̂ × (N × (N × N)) with Q̂ a finite sum of copies of 1. Verdicts under P_sh. M is a deterministic 2-counter machine.
- **The arrow.** f_M performs M's step and increments a time counter t. It is exhaustive, disjoint, linear and determinate, so it is an arrow of M_c^N.
- **The test.** T_M = X_M ⊎ [], where X_M is a test split at o:
  - the identity alternative [+o(pair(q̂, w)), −i(pair(q̂, w))] for each non-halting q;
  - the reset alternative [+o(pair(ĥ, w′)), −i(c₀)], with c₀ = (q₀, 0, 0, 0).
- **Statement.** f_M ⊥_c T_M ⟺ M does not halt from (q₀, 0, 0).
- **Proof.**
  - One partner per port, so the union is in 𝒰_c.
  - The f–X component is cyclic, and the blank star gives 1 class.
  - A closed walk of g = R_X ∘ f̄ must reset, because t rises at every other step.
  - So any closed walk passes through c₀, and from c₀, g follows M's run until M halts.
- **Corollary.** The verdict relation is undecidable, so IK's open problem 2 has no general solution.
  - ≃_c remains decidable by S, and membership remains decidable by the compression lemma.
  - At {i: N, o: N}, single two-ray star tests are decided exactly by my oracle. That every test there is decidable is a [hypothesis].
- **Computed.**
  - The halting machines (3 and 5 steps) fail.
  - The non-halting ones, one of them with a periodic configuration, give inexact pass.
  - Without t, that periodic machine fails, which is why t is needed.

### 1.5 K3 (≃_c, locations {i, o}) [verified: you]
- **Product, coproduct, terminal:** existence by A1, β by execution, uniqueness by S.
- **Distributivity:** the inverse map is PM.
- **No initial object:** const a ≠ const b out of any inhabited I.
- **Pairing:** VTb's (d) uses |V_{A×B}| ≥ 3 and the rectangle lemma.
  - The disjoint P_w and Q_w force a single w, and a rectangle cannot miss exactly one point. This holds for any sizes ≥ 2.

[computed: v5_compose, v7_misc]
- [z, s]∘u ~ps η_N, and u∘[z, s] = [inl w ↦ a | inr y ↦ inr y].
- 1+N ≅ N, 3+N ≅ N, N×2 ≅ N+N and N×(2+N) ≅ N×2+N×N: both composites equal the identity exactly, with 0 separations.
- Rectangle lemma: 136 terms, 0 miss exactly one value.

### 1.6 K4
**K4.1** [verified: you]. The key lemma, the legs, the square ~ps, and "total ⟺ cone".

[computed: v6_k4k5]
- IK's 5 cospans give IK's objects P: N×2, 1+(2+(N×2)), 2+(N×1), N×1 and N+N.
- I added two cospans: the kernel pair of pred (1+(1+(1+N))), and π₁ along succ (N×N).
- On all 7:
  - the pieces from the executed D∘(σ×q) equal the pieces by unification;
  - the mediators are total and satisfy β on all 512 cones;
  - the mediators are non-total on all 1,168 non-cones.

**K4.3 and (S-N2)** [verified: you].
- The least good depth is upward closed, and at depth ≥ C every cell lies in one guard. So (S-N2) is well defined and depends only on f̄.
- [computed: v7_misc (d)] 75 of 75 pairs (f, η-refinement) give ~ps-equal canonical forms, at depths 0 to 5.

**K4.4** [gap: you].
- The fibre sizes are eventually constant [verified; computed: 400 of 400 random display maps, symbolic count checked on windows].
- But p = const 0 has eventual fibre 0, and n ↦ n+5 has an empty head. Neither ∅ nor an empty sum is a type of M_c^N.
- See the repair in §2.

### 1.7 K5 and rows R1–R7
**R8** [verified: you].

[computed: v6_k4k5 (c)]
- 0 of the 2,046 presentations of depth ≤ 9 satisfy the parity equations.
- 20 of 20 random h are separated by an executed probe.
- The folds (triangular root, ⌊log₂(n+1)⌋ with my own PM step, doubling, halving) are not PM. Their fibres are 1, 2, 3, … and 1, 2, 4, ….

**Rows.**
- **R3–R5** [computed: IK's k5 family on my brute engine]:
  - with the partner conditions off: 4, 6, 8 and 10 classes at VB 6–12, and 1 class per closed input, with overflow;
  - with them on, rejection, which my engine attributes to the uneven split.
- **R6 and R7** match the renders: thesis §62.6, p. 295, and p. 383.
- **R1** [gap: you]. "Needs a cycle through an internal site" is asserted, not proved. My sketch: for a finite constellation whose union with every probe is acyclic, the pass set is a finite Boolean combination of term-instance sets, so it is eventually constant in n.
- **R2** [gap: you]. Terui's Remark 2.20 is about ludics designs. That cuts are essential for non-finite-state folds of constellations is a transfer, so a [hypothesis].

### 1.8 Conservativity [verified: you]
Sorted constructors keep 0, s and N-sorted variables out of every constellation at finite locations. IK's k6 reproduced: 540 records, 0 differences.

### 1.9 Sources (my renders)
All read on my own renders:
- Terui (b2c6ccbf):
  - p. 14 quote exact;
  - p. 17–18: Prop 2.19 and Remark 2.20 exact;
  - p. 18: "very weak due to the absence of cuts";
  - p. 19: Thm 2.23, stated for language acceptance (DFAs);
  - pp. 40–41: Thm 4.14 and the "mystery of incarnation", with no universal property stated there.
- Pavaux v1 (25eab55b), p. 13: N ⊸ P := (N ⊗ P^⊥)^⊥ and Props 42–43. A text search finds no recursion or initial-algebra statement.
- BDS (d1f60d88): p. 559, Def 24 and Prop 28; p. 565, Santocanale and Fortier.
- Thesis v2:
  - p. 231 (§48.14): "a countable indexed family of stars";
  - p. 295: §§62.6–62.8;
  - p. 383: "size-decreasing cycles";
  - pp. 293–294: §61.3, judged on closed inputs.
- Seiller, arXiv:1205.6557v5, downloaded: Props 85–86 on p. 34, and **Prop 93 on p. 35**.

## 2. Repairs
1. **(J-H*).** The accurate statement:
   - (J-H1), (J-H2), (J-H3b), (J-H5) and (J-H6) are theorems of R_c⁺ with N.
   - (J-H3a) holds for ∘ (A4, S), and for ⅋ and ~E by VH.
   - (J-H3c) holds only as ≃_c ⊇ ~Eη, with attachments and fresh-name sharing observable.
   - (J-H4) rests on the supplied δ and ε; their comonoid laws hold by execution.

   J1.6 survives.
2. **K4.4.** For every display map p : E → N there are K and a set-level decomposition E = p⁻¹([0, K)) ⊔ (ℕ_{≥K} × F) over N.
   - When both parts are non-empty, this is an isomorphism in M_c^N, E ≅ E_{<K} + N × F.
   - If F = ∅, then E ≅ E_{<K}.
   - If E_{<K} = ∅, then E ≅ N × F, with projection (n, f) ↦ n + K.

   The stable-comprehension corollary and the Fin results survive.
3. **R1** is a [hand sketch] as above. **R2:** "[published: Terui, ludics] cuts are essential for finite generation; [theorem, R_c⁺] no finite interface-located constellation realises a non-PM map; [hypothesis] the analogue for regular infinite constellations."
4. **Seiller's Prop 93** is on p. 35.
5. **Supplied list.** Add:
   - R00's wiring K and execution under D;
   - the identity;
   - the isomorphisms written as syntax: the inverse of distributivity, N×2 ≅ N+N, F+N ≅ N, and K4.4's maps.

   Nothing that IK calls generated depends on any other unlisted item.
6. **Open problem 2** is replaced by Theorem U. Keep "is every verdict at {i: N, o: N} decidable?" as an open question [hypothesis: yes].

## 3. My independent code
vikx.py is written from H's §1.2, VH's repairs and TFa's and TFb's conventions. It has:
- its own Robinson unifier and its own typing;
- per-side splits with the shape clauses, and the H3_c skeleton;
- **two pole engines:**
  - a cover counter: exact on tree components, K-sheet search on cyclic ones, where the only inexact outcome is "pass?";
  - a brute-force enumerator of ray-injective connected saturated diagrams under typed duality, with iso classes and bundle shadows.

  They agree on every exact verdict: 1,474 random cases plus 700 cases with test splits (v0, v0b). This checks VTb's covering lemma, which I also re-derived.
- ES2022 execution by direct diagram enumeration (duality D);
- the compression lemma, which decides exhaustiveness exactly;
- an exact closed-walk oracle at {i: N, o: N};
- exact function equality, by the term lemma.

How it differs from the agents' executors:
- E1 is VH's breadth-first search plus TFa's patches. E2 is VTb's cover counter.
- IK used both, and checked exhaustiveness on windows.
- I share no code with them.

Cross-runs:
- IK's 8 scripts (k1, a1, a2, a3, a4, k3, k4, k5) ran through an adapter (ikcopy/iklib_vik.py) that sends every verdict, execution, unification and canonical form to my engine.
- All counts are identical. a2's one undecided verdict became decided.

## 4. Files, and how to rerun them
**Folder** (scratchpad; nothing is on a branch, in a PR or posted): /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/VIK

**Library** (sha256 prefixes): vikx.py c19e8f71f853, vikgen.py 0b2c30d02b1b, vikorac.py eff400d23aab, v6_helpers.py 01ac40e40f00.

**Scripts (.py / .out):**

| Script | .py / .out |
|---|---|
| v0_selftest | 37aa349817e1 / 3949c99f584e |
| v0b_splits | d8adaf87c3f3 / a228cec3a2f6 |
| v1_lemmaL | 7d9dd7ca0b8c / b53f3f308e9f |
| v2_membership | 622b3746d117 / ce46a646b321 |
| v3_separation | 239dfaf0380f / 7bcca4a90418 |
| v4_tfix | ed65aa4a3d60 / ac26b3441566 |
| v4b_notime | 0154338eef9c / 2f0037aa149e |
| v5_compose | 767dbb58b175 / 4344513200cb |
| v6_k4k5 | f15d4a226c3a / 47f966055f9b |
| v7_misc | 2a220132bdfd / 1cf03e940c3f |

**IK's scripts on my engine:** ikcopy/iklib_vik.py e1eefc608a0e and ikcopy/*_vik.py, with outputs *_vik.out. IK's unmodified copies are in ikcopy/, all hashes matching IK's report.

**Rerun:** `cd <folder> || exit 1`, then `sh run_all.sh` (bcc42cf44be0). That is `python3 -I <script>.py > <script>.out` for each script, then the *_vik copies and IK's own run_all.sh in ikcopy/.
- Seeds are fixed.
- A full rerun on the final library gave outputs identical apart from timing lines (rerun/).
- **Bounds:** cover K = 2–5 sheets; brute VB = 8–10 (2n+6 for is-even's closed inputs). Windows are exact (numerals ≤ d·C), except the bounded sequent-test windows in v2.

**Also in the folder:** records/ (14 #58 comments), src/, renders/ (the 14 pages cited), text/, and dl-seiller/ (the download).

## 5. Slips
1. Every Bash command began with `cd <my folder> || exit 1`. Some then ran `cd ikcopy`, a subfolder of my folder. Nothing ran in /root/synthetic/transcendental-syntax, and I ran no git.
2. **Read-only access outside my folder:**
   - the evidence worktree: Read, cat, sed, grep, ls, diff, and cp of IK's folder;
   - the scratchpad sources: ls, cp and sha256sum;
   - 14 `gh api` reads.

   A listing of judgment-P1/briefs showed other agents' brief names. I opened only final-IK.md and final-TFa.md there, as instructed.
3. **Download.** arXiv:1205.6557v5 went into the new dl-seiller/ with a generic user agent. One command also called `file`, which does not exist here. I read its first bytes with od, copied it into src/, and ran pdftoppm and pdftotext on the copy. Nothing from it was executed.
4. **Shell edits of my own files:**
   - an awk insertion misplaced three lines inside vikgen.py, which I removed with `sed -i`;
   - `sed -i` on a3_determinacy_vik.py and run_all.sh;
   - heredocs, including a no-op placeholder file created and removed in one command, and a temporary pathfix.txt, removed.
5. Bytecode caches in my folder, ikcopy/ and ikcopy/ex/. I also used `timeout` and `time` wrappers.
6. Background runs wrote their logs to the session's tasks/ folder, outside my folder.
7. **None of these:** no `python3 -`, `-c` or `-m`, no GitHub writes, no agents launched, and no contact with other agents.
