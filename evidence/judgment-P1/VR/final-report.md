**Verifier VR on RJ and RE (P4, recursion)**

I found three refutations that matter, two gaps, and one omission in the coordinator's table. Everything else stands.

- **Refuted: RJ's "presentations of the same non-PM function are ≃_c-equal; only PM functions split".** Under trace shadows (i), two presentations of doubling are separated by an interface test, and so are two presentations of a non-PM map N → 3.
- **Refuted: RE's partial execution g⋄f stays in B_rec.** When an internal site loses its only caller, the leftover star becomes a saturated orphan. g⋄f then fails closed sequent tests, while the cut-union passes them. RE's own `partial_exec` and pole reproduce this.
- **Refuted, but minor: E4's "the folds with finite carriers are exactly the eventually periodic maps".** That is true only of PM ∘ Fold, which is E2.4's own wording.
- **Gaps:** the block form of the closure principle needs a universe that recognises blocks, under both readings; RE's universe is not literally conservative on padded R_c⁺ arrows.
- **The decision's factual basis survives.** The table leaves out that M^rec is the same category under both options, and that the judgment under (b) depends on the basis, not on the type.

**Scope, unless stated:**
- R_c⁺ as in TFa's brief, with VH's repairs and IK's (S-N1);
- single-leaf locations L = {i : A, o : B; K}, with K private, case-typed internal sites;
- interface tests and P_sh;
- (i) and (ii) are RE's trace and interface shadows;
- equalities: ~ps, ≃_c (all interface tests), ≃_in (ET's S5), and function equality on closed values.

## 0. Verdicts in brief

| # | Claim | Verdict | One-line reason |
|---|---|---|---|
| 1a | RJ Lemma G | **confirmed** [verified: VR] | Typed duality at i and o makes D_c payload-blind there; Tθ-solutions pull back to T |
| 1b | RJ Claim P | **confirmed** [verified: VR] | Depth-C grid. Inside a cell a piece is the whole cell or lies in y_ℓ = y_ℓ′ + e or y_ℓ = e. Finitely many such hyperplanes never cover ℕ^d |
| 1c | J1: members compute only PM functions | **confirmed, under (i)** [verified: VR] | One trace-shadow class has finitely many diagrams, so the closed relation is a finite union of pieces |
| 1d | J1's scope against RE's readings | **confirmed** [verified: VR; computed] | J1 fails under (ii). The failing step is "one class ⇒ finitely many diagrams", which is exactly J3's (P-fin). is-even passes the generic test under (ii) |
| 1e | J3's four conditions and its boundary | **confirmed, with one precision** | "Finitely many classes + finite support ⇒ (P-fin)" needs trace shadows. (ii) is a third exit, and it is RJ's open item "coarser class identifications" |
| 1f | J3's structural form "fails exactly for non-PM members" | **refuted (minor)** [refuted: VR] | rec-const-a computes a PM function and lies in (Bas_N ⊙ 2^⊥)^⊥ but not in (T_N ⊙ 2^⊥)^⊥ |
| 2a | RE Theorem C: under (ii), shadows equal the graph's | **confirmed** [verified: VR] | Hidden hypothesis Φ ∈ B_rec ((S6), (S7)); the orphan in 5b shows that (S6) is needed |
| 2b | Under (i), executing one acyclic internal link changes ≃_c (Φ′ and Ψ) | **confirmed by hand** [verified: VR; computed] | Against [−i(v)] ⊎ ε, Φ′ has 2 classes and Ψ has 1. ∅, [+o(b)], [−i(v)] and [−i(s v)] ⊎ ε also separate them |
| 2c | (ii) well defined; P1 for closed segments | **confirmed in scope; gap beyond it** | Fine for B_rec members against interface tests. P1 survives because closed member cycles keep trace shadows. Composites need a supplied block structure, in the universe too. Safety is shown for two-ray members only |
| 3a | B_rec and the three relaxations of H3_c | **confirmed** | Matches RJ's census |
| 3b | SCT decidable and sound (L1–L4) | **confirmed** | L3 and L4 rest on LJBA's closure theorem, which is standard but which RE did not re-prove |
| 3c | One correct saturated diagram per closed input | **confirmed** | For total, deterministic, SCT members |
| 3d | Two kinds of infinite chain | **confirmed** | |
| 3e | Folds; finite carriers give the eventually periodic maps | **confirmed for PM ∘ Fold (E2.4); refuted for folds themselves (E4.2)** [refuted: VR] | (a, b, a, a, …) is eventually periodic but is no fold |
| 4a | RJ's CIR, with (R0)–(R3) | **confirmed** [verified: VR] | Orphan trees are excluded by (R3)'s actualisation [−o(e_c)] |
| 4b | ≃_in is function equality, and a congruence | **confirmed** for cut-union, copairing and folds; **refuted** for partial execution as defined [refuted: VR] | g₁⋄f ≄_in g₁⋄f′ although f ≃_in f′ |
| 4c | RJ's separations of rec-const-a from const-a | **confirmed, under (i) only** [computed] | Classes 4/6/8/10 and 5/7/9/11 at VB 6–12, against 1. None under (ii) |
| 4d | RJ: "presentations of the same non-PM function are ≃_c-equal; only PM functions split" | **refuted** [refuted: VR; computed on two executors] | Doubling, D1 against D3; and N → 3, P1 against P2 |
| 5a | The cut-union stays in B_rec and preserves SCT | **confirmed** | |
| 5b | The partial execution stays in B_rec | **refuted** [refuted: VR; computed; RE's own code] | Orphan [+k(x), −o(b)]; repaired by pruning |
| 5c | Full execution gives infinite normal forms | **confirmed** | |
| 5d | The closure principle in block form | **gap** [gap: VR] | Under literal 𝒰_c^rec, the test K ⊎ g ⊎ T breaks R_c⁺'s split rules when g is recursive |
| 5e | Initiality of (N, [z, s]) in M^rec under ≃_in; Lambek | **confirmed** [verified: VR] | Existence: fold and fold_rec. Uniqueness: induction plus ≃_in = function equality |
| 5f | Uniqueness holds under ≃_c with (ii), fails with (i) | **confirmed** [verified: VR] | My kernel lemma shows that both id and Fold(N, 0, s) satisfy the fold equation up to ≃_c(i) |
| 6a | (a) changes verdicts: T_fix example; Theorem U collapses | **confirmed** | My own finite-type witness: not_2 against T_fix |
| 6b | (b) changes no verdict and no ≃_c | **confirmed** | Plus my sketch that (b)-membership equals the original at baseline single-leaf locations (RJ's open problem 6) |
| 6c | The costs listed for (c) and (d) | **consistent with VIF, VH and H**; (d)'s η-ref failure re-derived | |
| 7a | E5: conservativity without internal sites | **confirmed for pad-free members; gap for padded ones** | (S2) rejects pads |
| 7b | N + N ≅ N ≅ N × N in M^rec | **confirmed in outline** | Constructions not re-run |
| 7c | ≃_in undecidable, via f_M | **confirmed** [verified: VR] | |
| 8 | Sources | **confirmed on my renders**; analogies listed in §1.8 | |
| 9 | The coordinator's table (issuecomment-7239589034 §2) | **accurate row by row; two omissions and corrections elsewhere in the records** | See §1.9 |
| 10 | Generated items that depend on unlisted supplied items | **four found** | §1.10 |

## 1. Details

### 1.1 RJ's Lemma G and Claim P
**Lemma G** [verified: VR]. Location {i : A, o : B} plus private sites; equality of diagram sets, shadows and verdict ingredients.
- The rays of an interface test T sit only at i and o, which are case-typed. So under typed duality, every edge between f and T, and every edge between T's own stars, does not depend on payloads.
- f's internal edges, at typed or untyped sites, involve only f's payloads. Hence D_c[f ⊎ Tθ] = D_c[f ⊎ T], and static saturation and shadows coincide.
- A solution ξ′ of a diagram's equations under Tθ gives ξ(x_copy) := ξ′((xθ)_copy) under T. So correct for Tθ implies correct for T, and not conversely.
- Typing is kept because θ respects sorts, and the skeleton is unchanged.
- **Hypotheses:** (D) typed duality at the interface; (U) a universe determined by the skeleton.

**Claim P** [verified: VR]. Expand the variables of finite and compound sort. Take C larger than every s-depth.
- In a grid cell, a piece's coordinate s^a(0) misses the cell.
- A coordinate s^a(x) leaves the cell unconstrained when x occurs once.
- A repeated x gives y_ℓ − y_ℓ′ = a − a′, or y_ℓ = e when x is also pinned by a fixed coordinate of the cell.
- Totality covers the cell by the pieces' projections. Finitely many proper hyperplanes do not cover ℕ^d, so some piece covers the cell and gives its output term.
- A fresh output variable of a sort with two values would contradict functionality.
- Hence the map is in PM.

### 1.2 J1, and its scope against (i) and (ii)
**J1 under (i)** [verified: VR].
- Under trace shadows, a class is the set of diagrams with one shadow, all with the same number of vertices. So one class is finite.
- With δ₁, …, δ_r the correct saturated diagrams against [−i(v)] ⊎ ε: P_j = {(c, d) : δ_j is solvable with every point copy carrying c and every consumer copy carrying d} is the instance set of one term pair, or ∅, or everything.
- By Lemma G, f ⊥ [−i(c)] ⊎ [+o(d)] iff (c, d) ∈ ∪P_j, since any non-empty subset of one class is one class.
- Claim P then gives PM. The execution reading, through [−i(v)] ⊎ ∅, is the same.

**Scope** [verified: VR; computed: vr_checks C4].
- Under (ii), H's is-even against [−i(v)] ⊎ ε has infinitely many correct saturated diagrams, point – run – consumer, one per trace, all with the collapsed shadow point – M – consumer. So it passes, and J1's conclusion fails.
- The only failing step is "one class ⇒ finitely many diagrams", which is J3's (P-fin). (G), (D) and (U) all hold under (ii), since 𝒰_c^rec is determined by the skeleton.
- My counts for (i): 2, 4, 6 and 8 classes at VB 4, 6, 8 and 10, matching H's 4–10 at VB 6–12. Under (ii): 1 class. This is exact by L2 and SCT.
- **So RE and the coordinator are right.**

### 1.3 J3
- With (P-fin), Lemma G and Claim P give PM for finite and infinite constellations.

**The boundaries** [verified: VR].
- **Drop (G):** is-even under (b), by CIR.
- **Infinite support:** Π = {[+i(sⁿ0), −o(par n)]}. Its stars form one split at i, so against v there are infinitely many diagrams but one shadow, and every sequent test passes.
  - R00 excludes it: `LinearConstellations` requires `∃ N, Φ.SupportBelow N` (d2-reading LinearLocated.lean, about l. 419, read-only).
- **The precision:** RJ's sentence "read as finitely many shadow classes … needs finite support" holds only for trace shadows. (ii) keeps finite support and still breaks (P-fin).

**Refuted (minor):** "(T_A ⊙ C)^⊥ = (Bas_A ⊙ C)^⊥ … fails exactly for non-PM members".
- rec-const-a computes const a, which is PM.
- It passes every closed sequent test (by CIR) and fails [−i(v)] ⊎ ε under (i).

### 1.4 RE's Theorem C
**Statement checked** [verified: VR].
- **Setting:** Φ ∈ B_rec, deterministic ((S3), (S4)), with no correct member cycle, dom f̄ ≠ ∅, and inhabited sorts.
- **Statement:** for every interface test T, the set of (ii)-shadow classes of Φ ⊎ T equals the set of (i)-shadow classes of Gr(f̄) ⊎ T, and the universe verdicts agree.

**Re-derivation.**
- By L2, every member segment of a saturated diagram is a complete run from i to o.
- Ground a solution; by L1 each run is the run of its closed input. Replace it by [+i(c), −o(f̄(c))], which is an alternative of Gr's single split at i, with the same ports. Conversely, expand.
- Saturation corresponds because both sides have rays at (i,+) and (o,−) iff dom ≠ ∅.
- **Needed and implicit:** (S6) and (S7). Without (S6), the orphan of §1.7 is a counterexample: deterministic, SCT, computing const a, yet failing [−i(c)] ⊎ ε under (ii) while Gr(const a) passes.

**Consequence.** Under (ii), ≃_c is function equality on such members.

### 1.5 Φ′ against Ψ under (i), by hand [verified: VR; computed: vr_checks C1, exact, no overflow]
- **Location:** {i : N, o : 2; k : N}.
- **The pair:**
  - Φ′ = [+i(0), −o(a)] + [+i(1), −k(0)] + [+i(ss y), −o(b)] + [+k(0), −o(b)], which is in B_rec;
  - Ψ = Φ′ with the k-link executed.
- **Against [−i(v)] ⊎ [+o(w)]:**
  - Φ′ has three correct saturated diagrams, through σ1, σ2σ4 and σ3. σ1, σ2 and σ3 form the i-split, and σ4 stands alone.
  - The shadows are point – S_i(i+, o−) – ε, twice, and point – S_i(i+, k−) – σ4 – ε. That is 2 classes, so Φ′ fails. Ψ has 1 class and passes.
- **Also separating:** [−i(v)], [−i(s v)] ⊎ ε, ∅ and [+o(b)]. [+o(a)] does not separate them.
- **Under (ii):** nothing separates them. The closed probes agree (0 disagreements).

### 1.6 Is (ii) well defined? [verified in scope; gap: VR]
- **Against an interface test,** the member/test split is given. B_rec members have two-ray stars, so by L2 their segments are i → o paths or closed cycles, and the collapse is well defined.
- **P1 survives.** Closed member cycles keep trace shadows, so their k-fold covers stay distinct. A cycle through test stars keeps k·(test vertices), so P1 holds there too.
- **What it needs** (supplied):
  - For composites, a block decomposition: in f ⊥ (K ⊎ g ⊎ T), g's segments must be collapsed as a block, or a recursive g makes the test fail.
  - The same block structure in the universe (see §1.7, item 5d).
  - Beyond two-ray members, a segment meeting the interface can contain a cycle, and collapsing it would hide P1. This is RE's open problem 5.

### 1.7 E1–E4 and RJ's CIR
**E1 and E2.**
- (S2), (S4), (S6), (S7) and the three relaxations [verified: VR].
- **L1:** the point is a leaf and member stars have two rays, so diagrams through the point are paths. Each match is closed and unique, by (S3) and (S4).
- **L2:** a free head or tail at k has a dual, by (S6) and (S7).
- **L3 and L4:** a correct cycle, or an infinite run, is an infinite call path realised on closed values; SCT gives an infinitely descending thread.
- **SCT** [verified: VR]: the arcs ↓ and = are sound for term size, and the idempotent closure is finite. Soundness uses LJBA's Ramsey theorem (standard).
- **One diagram per closed input, and the chains (α)/(β):** confirmed.
- **Folds** [verified: VR]:
  - Fold is in B_rec, exhaustive, disjoint and SCT, because the counter strictly descends on every k → k arc.
  - PM ∘ Fold with finite carriers gives exactly the eventually periodic maps: pigeonhole one way, Fin(μ + λ) the other.
  - **E4.2's "the folds are exactly the eventually periodic maps" is false** [refuted: VR]. h = (a, b, a, a, …) : N → 2 is eventually constant, but h(0) = h(2) while h(1) ≠ h(3), so it is no fold. Folds into a finite C are exactly the h with h(n) = h(m) ⇒ h(n+1) = h(m+1).
  - fold_rec: frame extension keeps (S2)–(S7), determinacy and SCT. The outer y descends once per loop, and step's own arcs shift positions uniformly.

**CIR** [verified: VR]. Hypotheses (R0)–(R3); T has exactly one −i ray, with closed payload.
- By (R1), the f-subgraphs are functional graphs.
- By (R2), they are trees, rooted at a +i (linked to T's point copy, since that ray has a dual) or at a free +k. A free +k root would be a correct saturated diagram of f ⊎ [−i(c)] whose actualisation contains a +k ray, which (R3) excludes.
- With −o cut, each tree is δ_c. Collapsing is a bijection on correct saturated diagrams that preserves shadow classes under (i) and under (ii).
- RE's derivation of (R0)–(R3) for total, deterministic, SCT B_rec members is confirmed.

**≃_in** [verified: VR, with one refutation].
- It is function equality on deterministic SCT B_rec members. For a stuck c, both sides keep only T's isolated diagrams.
- It is a congruence for cut-union, copairing and folds.
- **It is refuted for partial execution as defined** (below): f = [+i(x), −o(0)] and f′ = Fold(N, 0, id) both compute const 0.
  - g₁⋄f has an orphan and fails.
  - g₁⋄f′ keeps k's caller [+k(pair(0, s y)), −k_g(y)], is in B_rec, and passes, by CIR.

**RJ's separations** [computed: vr_checks2 C5]. Generic test: 4, 6, 8, 10 classes at VB 6–12. [+o(a)]: 5, 7, 9, 11. const-a has 1. The closed probes for c ≤ 5 give 0 disagreements. Under (ii), rec-const-a passes both tests.

**RJ §1.4, "only PM functions split", refuted** [refuted: VR; computed: vr_checks C2 and vr_checks3, and RE's engine in xre_checks].
- **Doubling, at {i : N, o : N; k : N × N}:**
  - D1 = Fold(N, 0, ss) = [+i(y), −k(pair(y, 0))] + [+k(pair(0, x)), −o(x)] + [+k(pair(s y, x)), −k(pair(y, ss x))];
  - D3 = [+i(0), −o(0)] + [+i(1), −o(2)] + [+i(ss y), −k(pair(y, 4))] + D1's two k-stars.
  - Both are in B_rec, deterministic, exhaustive and SCT, and compute n ↦ 2n.
- **The test:** T = [−i(v)] ⊎ ([+o(0)] + [+o(2)]), which is in the universe.
  - By L2, every correct saturated diagram is point – run – consumer with output in {0, 2}, so the input is 0 or 1: exactly two diagrams.
  - D1's runs have 4 and 5 shadow vertices: 2 classes, fail.
  - D3's two runs are both the i-split with bundles (i+, o−): 1 class, pass. This is exact.
  - Under (ii), both pass. The point-free test [+o(0)] + [+o(2)] also separates them.
- **N → 3:** g(0) = g(1) = c, and g(n) = parity(n) for n ≥ 2, which is not eventually constant.
  - P1 handles 0 and 1 in the i-split. P2 routes 1 through a site m.
  - [−i(v)] ⊎ [+o(c)] passes P1 (1 class) and fails P2 (2 classes).

**The kernel lemma** [hand: VR].
- **Statement:** under (i), deterministic B_rec members without correct member cycles, computing the same function with dom ≠ ∅, are ≃_c if their runs' trace shadows induce the same equivalence on inputs.
- **Proof:** Theorem C's grounding argument, which is well defined on classes by the kernel condition.
- **What it gives:** the parity presentations are not separated (every fibre is infinite, and runs are unbounded on each), while D1/D3 and P1/P2 can be.

### 1.8 E3, E4 and E5
- **Cut-union** [verified: VR]: in B_rec. The wiring is a c-head and a d-tail; c and d each have a caller and a head. No arc leads from g back to f, so SCT holds.
- **Partial execution** [refuted: VR; computed on my executor and on RE's copied engine].
  - **The example:** g₁ = [+i(0), −o(a)] + [+i(s y), −k(y)] + [+k(x), −o(b)] at {i : N, o : 2; k : N}, with every split exhaustive, so g₁ ∈ M^rec; f = const 0.
  - RE's `partial_exec` gives [+i(x), −o(a)] + [+k(x), −o(b)], and RE's `shape_check` reports "S6 no caller".
  - Against [−i(c)] ⊎ ε, [−i(c)], and [−i(c)] ⊎ ([+o(a)] + [+o(b)]), it fails under both readings (2 classes), while the cut-union passes.
  - ES2022's own Ex_{c,d} leaves the same orphan, since it has no ray at c or d. So this is not an artefact of RE's code.
  - SCT is preserved: every cycle lies inside f's part or inside g's part.
- **Full execution** gives infinite normal forms: confirmed.
- **Closure principle, block form** [gap: VR].
  - Under literal 𝒰_c^rec, f ⊥ (K ⊎ g ⊎ T) asks the test to meet R_c⁺'s split rules, which a recursive g (for example is-even) breaks.
  - "The skeletons correspond" needs a universe that collapses each B_rec block on the test side too. This is supplied, and needed under (i) as well as (ii).
  - The closed-point form holds with the cut-union, or with pruned partial execution.
- **Initiality** [verified: VR].
  - M^rec is a faithful copy of a subcategory of Set: ≃_in is function equality, and composites compute composites.
  - Uniqueness is induction on the numerals.
  - Existence is Fold for PM steps and fold_rec for recursive steps.
  - Lambek's composites are already in PM, and the partial execution of [z, s]∘u is η_N, ~ps.
  - **Under ≃_c(i):** both id and Fold(N, 0, s) satisfy the fold equation, by the kernel lemma. id's composite runs all share one shadow on each side; Fold's composites have pairwise distinct run lengths on each side. They are separated, so uniqueness fails, as RE says.
- **E5.**
  - Conservativity is confirmed on pad-free members. R_c⁺ arrows may carry pads (TFa: "every ray is at a site of L or is a pad"), which (S2) rejects. So "𝒰_c^rec is 𝒰_c" needs "(S2) up to pads".
  - N + N ≅ N and N × N ≅ N: confirmed in outline. The inverse Cantor map is a fold with a PM step on N × N. The forward map is a composite of folds. The direct "Cantor predecessor" loop is not SCT.
  - f_M ≃_in s iff M does not halt; f_M passes T_fix iff it has no periodic orbit iff M does not halt. Confirmed.

### 1.9 RJ's conventions table
- **(a)** T_fix = [−i(x), +o(x)] ⊎ [] against g = [0↦1 | 1↦0 | ssx↦sssx]:
  - under P_sh, the 2-cycle {0, 1} gives covers, so it fails;
  - under inst, x ↦ c needs a fixed point, so it passes for every c.
  - Theorem U collapses: grounding makes every sheet carry one configuration.
  - My finite-type witness: not_2 against T_fix at {i : 2, o : 2}.
- **(b)** The pole is unchanged by definition.
  - **My sketch for RJ's open problem 6:** at {i : A, o : B} without internal sites, a candidate passing every closed sequent test is R_c-shaped. Any other shape either breaks H3_c with ε or adds a class. For R_c-shaped candidates, every point-anchored diagram of [−i(t)] ⊎ C has the shadow point – split – C, and Lemma G supplies one from any closed instance. So the generic tests pass, and (b)-membership equals the original. Baseline locations with internal sites are not covered.
- **(c) and (d):**
  - consistent with VIF ("co-points fall into infinitely many ≃_c-classes"; generic points leave at L′; η-ref survives);
  - consistent with VH/H on (d): the types are the closed points only;
  - (d)'s η-ref failure re-derived: [−i(l)] ⊎ [+o(w)] passes id_B and gives η_B 0 classes.

### 1.10 Sources
**On my renders:**
- Terui pp. 14 and 17–19 (viewed);
- thesis v2 PDF p. 295 = printed 294 (viewed);
- BDS p. 555 and thesis printed p. 383 (viewed);
- the other pages read from the text layer of my own copies, with renders generated.

**Confirmed:**
- **Thesis:**
  - §61.2 (printed 293): "usually interested in finite constellations and finite normal forms";
  - §61.3 (printed 294): Φ computes f when Ex(Φ + [+i(n̄)]) = [f(…)], on numerals;
  - §62.2: visible normalisation is |AEx_C(Φ)| < ∞;
  - §62.4: infinite chains, AEx = ∅;
  - §62.6: "converging cycles consuming terms of a star";
  - §62.8: "only cycles make iteration/loops possible";
  - §62.11: Φ^{n+m}_N is "cyclic and branching (non-deterministic)";
  - §62.12–62.13: finite and acyclic ⇒ |CSatDiags| < ∞;
  - printed p. 231, §48.18: Φ^+_N's base star [+add(0, Y, Y)] has no tail;
  - printed p. 383: "no termination analysis … size-decreasing cycles … [LJBA01]".
- **Terui:**
  - p. 14: Σ_N n.f(n) "does not admit a finite generator";
  - p. 17: "cuts are essential; if it is normalized, the normal form may not be finitely generated";
  - p. 18, Remark 2.20: the extension is "hardly representable by finite means";
  - p. 19, Thm 2.23: DFAs correspond to finitely generated standard (cut-free) c-designs.
- **BDS:**
  - p. 555, Defs 9 and 13: the pole is {d : d →* ✠};
  - p. 559: Def 24 (a productive equation) and Thm 30 (invariance under cut elimination);
  - p. 562: Def 39, validity;
  - p. 564: Prop 49, decidability via elementary cycles.

**Citation slips (minor):**
- RE's "p. 297" for §62.13 is the printed page (PDF 298), mixed with PDF numbering elsewhere.
- The thesis's §62.9 "deterministic" (no branching rays) is not RE's (S3)+(S4). In the thesis's sense, every recursive member here is "branching".

**Only analogies:**
- SCT against BDS's validity and Prop 49;
- the finite-carrier folds against Terui's Thm 2.23;
- infinite normal forms against Terui pp. 14, 17 and 18 (a ludics statement, not one about constellations);
- (ii) against "designs judged by their unfolding" and BDS's Thm 30, which proves invariance rather than asking for it;
- RJ's reading of BDS p. 555 ("no partial input drives a recursion");
- J3's reading of §62.2 as a condition on the pole. The thesis defines visible normalisation, not orthogonality.
- "(b) matches §61.3" is more than an analogy on the CIR class: there it is a theorem.

### 1.11 The recommended decision (record 7239589034 §2)
**The table's rows are accurate**, with these qualifications:
- the closure-principle row needs the cut-union or pruned partial execution, and a universe that recognises blocks, in both columns;
- the "≃_c separates presentations" cell is true for non-PM functions too.

**Corrections elsewhere in the records:**
- RJ's record: "Presentations of the same non-PM function are ≃_c-equal. Only PM functions split" is false.
- RE's record §1: "the partial execution … stays in B_rec" needs pruning.
- "Exactly the eventually periodic maps" should read PM ∘ Fold.

**Omissions:**
- (A) M^rec is the same category under both options, since ≃_in and ≃_c(ii) both coincide with function equality there. So initiality, N + N ≅ N ≅ N × N and the undecidability do not depend on the choice.
- (B) Under (b), the judgment depends on the basis, not on the type. X = Bas_N ∪ {v} has X^⊥⊥ = T_N = Bas_N^⊥⊥, yet (X ⊙ 2^⊥)^⊥ excludes is-even under (i). Under (ii), (T_A ⊙ B^⊥)^⊥ = (Bas_A ⊙ B^⊥)^⊥ on deterministic SCT B_rec candidates, by Theorem C.
- (C) "Changes nothing P1–P3 verified" also holds for (ii) on P1–P3's constellations (E5), so it does not tell the two apart.

**My assessment [VR]:**
- I agree with recording **(b) with ≃_in as the baseline**:
  - it leaves the pole and every earlier verdict untouched;
  - it uses only items that already exist (Bas_A, ≃_in);
  - by CIR, it is exactly the thesis's §61.3 notion of computation.
- The record should state (A) and (B) as its cost: two equalities, and a judgment that depends on the presentation of A, with ≃_c separating even non-PM presentations.
- (ii) is the better choice if the programme wants the judgment to depend only on the type and ≃_c to be invariant under internal execution. Its price is a supplied collapse, shown safe only for two-ray members, plus a block structure in both the shadows and the universe.

### 1.12 Generated items that depend on unlisted supplied items
1. RE's closure-principle equivalences depend on a universe that recognises blocks under (i) as well. RE lists the block structure only for (ii).
2. RE's partial-execution claims (B_rec membership, the ≃_in congruence, (g·_K f) ⊥ T ⟺ (g⋄f) ⊥ T) depend on pruning, which is neither listed nor in the code.
3. RJ's J1, PM bound and separations depend on the trace-shadow reading of P_sh. It is implicit in R_c⁺, but after RE it should be listed.
4. E5's "𝒰_c^rec = 𝒰_c" depends on pad-freeness.

## 2. Repairs
- **J1/J3:**
  - J1 statement: "under P_sh with trace shadows (more generally, with classes that are finite for finite constellations)".
  - J3: (P-fin) is the exact condition; "finite support + one class ⇒ (P-fin)" holds under trace shadows only.
  - Survives: all of J1 and J3.
- **Structural form:** (T_A ⊙ C)^⊥ ⊊ (Bas_A ⊙ C)^⊥ on B_rec. The difference contains every presentation that unfolds unboundedly at the generic point, PM functions included.
- **RJ §1.4:** replace the claim with the kernel lemma.
  - "Presentations with equal run-shadow kernels are ≃_c(i)-equal.
  - At A = N, if every fibre is infinite (parity), all presentations are ≃_c(i)-equal [sketch].
  - Otherwise they can be separated."
  - Survives, and is strengthened: under (b), ≃_in is needed for all recursive arrows.
- **Partial execution:** g⋄f := prune(Ex_{c,d}(g·_K f)), removing, until stable, every star whose head sits at an internal site with no caller.
  - Then the result is in B_rec and deterministic, disjoint, exhaustive and SCT, and computes ḡ∘f̄.
  - CIR, Theorem C and the ≃_in congruence apply.
  - Survives: all of E3 and E4. M^rec can compose by cut-union, and Lambek's η_N involves no internal sites.
- **Closure principle:** extend 𝒰_c^rec to unions with a block structure. Collapse each B_rec block in the skeleton, and waive the test-side split rules inside blocks. This is supplied, under both readings.
- **Theorem C:** add "Φ ∈ B_rec ((S2), (S6), (S7))".
- **E4.2:** "PM ∘ Fold with finite carriers computes exactly the eventually periodic maps". Initiality is unaffected.
- **E5:** read (S2) up to pads. Pads never link and are invisible to shadows.

## 3. My independent code
- **`vr_exec.py`:** my own, written from H §1.2, VH's repairs and TFa's brief.
  - typed duality; static saturation; Robinson unification with occurs check;
  - per-side splits; (i) bundle shadows and (ii) segment collapse;
  - an H3_c skeleton check with the member as one vertex;
  - closed runs.
- **How it differs from the agents':**
  - It is specialised to stars with at most two rays, so diagrams are paths and cycles, enumerated as sequences from every star and every ray. RE's engine and VIK's `vikx` are general partial-diagram searches with canonical labellings.
  - Canonical forms are sequences up to reversal and rotation.
  - No anchoring.
  - Overflow is a flag: some solvable diagram could still be extended at VB.
- **Bounds and overflow:**
  - VB 4–12.
  - Every "pass?" overflowed, from generic k-chains that L2 shows never saturate. There are 29 such verdict lines: 18, 8 and 3 across the three outputs.
  - Every "fail" with 2 or more classes is exact.
  - The decisive passes (D3, P1, and is-even under (ii)) are made exact by hand: by L2 plus a bounded output fibre, or plus SCT.
  - C1 and C3 never overflow, since those constellations are acyclic.
- **Cross-check:** I ran my doubling family and my orphan family through RE's own engine and pole (unchanged copies `exRE/rec_engine.py` a58e0794b0dc and `rec_pole.py` a64bf87e5330). The results are identical. I ran no other agent's executor.

## 4. Files, and how to rerun them
**Folder** (scratchpad; nothing is on a branch, in a PR or on #58): /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/VR

**Code (sha256 prefixes):**

| File | sha256 |
|---|---|
| `vr_exec.py` | a59dac5fa973 |
| `vr_checks.py` (C1–C4) | f54c79c5eb40 |
| `vr_checks2.py` (C3b, C5) | 39e1fcd97243 |
| `vr_checks3.py` (C6) | 2450c87313b3 |
| `xre_checks.py` | 866f52fe452f |
| `run_all.sh` | 73a19bbf84e6 |

**Outputs:** `vr_checks.out`, `vr_checks2.out`, `vr_checks3.out` and `xre_checks.out`. `vr_checks.out` ends with a timing line, so its hash varies; a rerun reproduced it apart from that line.

**Also in the folder:** `records/` (13 #58 comments), `src/` (thesis dee1bd3c, BDS d1f60d88, Terui b2c6ccbf), `txt/`, `renders/`, and `exRE/` (RE's code, copied unchanged).

**Rerun:** `cd <folder> || exit 1`, then `sh run_all.sh`. It takes a few seconds.

## 5. Slips
- **Read-only access outside my folder:**
  - 13 `gh api` reads;
  - the evidence worktree: ls, cat, sed, grep, the Read tool, and cp of RE's `rec_engine.py`, `rec_pole.py` and `zoo.py`. Its listings showed other agents' folder names and the names of the briefs; I opened only my brief and TFa's;
  - d2-reading: find, sed, grep;
  - listings of the scratchpad's source folders (ET's `src/`, SA's `src-terui/`, `thesis-check/`), which showed other agents' file names;
  - cp of three PDFs.
- **My own folder:**
  - two failed runs (an import error, and a TypeError after partial output), with no effect;
  - `timeout` wrappers; bytecode caches in my folder and in `exRE/`;
  - a heredoc for `run_all.sh`;
  - temporary comparison files, removed;
  - one `which pdftoppm pdftotext pdfinfo`.
- PDF tools ran on my copies only.

Nothing ran in your checkout; every command began with `cd <my folder> || exit 1`. No git, no GitHub writes, no downloads, no `python3 -`, `-c` or `-m`, no agents, and no contact with other agents.
