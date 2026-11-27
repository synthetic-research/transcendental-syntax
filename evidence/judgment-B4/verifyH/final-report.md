# Verifier VH: agent H's semantics of designated case analysis (B4)

**Labels** are the brief's. "My executor" is `vh.py` (§3). **Bounds** unless stated:
- diagram search to vertex bound VB = 8–10;
- a solvable partial diagram that needs a new vertex beyond VB counts as infinitely many classes, so the test fails;
- N values to depth ≤ 5;
- tests typed (in 𝒰_c) unless a regime says otherwise.

## 0. Verdicts in brief

| # | Claim (H's section) | Verdict | Reason |
|---|---|---|---|
| 1 | η-ref as stated, for **any** star (§1.8) | **refuted** | Step 6 is false. A star with + rays at two case-typed sites (A1), or with two rays at one R00 site and sign (A2), passes a test that its refinement fails |
| 1′ | η-ref for a star with exactly one + case-typed ray and one ray per (site, sign), in a typed Φ | **confirmed** | Steps 1–5 re-derived; step 6 holds under these hypotheses. 0 separations in 50,800 tests over 22 pairs, covering every hunt category |
| 2 | T3 (§1.5): branchwise substitution; disjoint when f is determinate; exhaustive; associative up to ~ps; nothing frozen; the count | **confirmed** | Re-derived. All of H's calibration counts reproduced, plus 250 random pairs and 150 triples |
| 3a | D2 analogue: ≃_c = ~Eη = equal (φ, ground functions) (§1.10) | **confirmed** | (⇐) by the repaired η-ref and ~E. (⇒) my own hub, double-link and probe tests separate 343 different-key pairs both ways; 125 same-key pairs are never separated |
| 3b | … "in T₁ form" | **gap** (true) | §1.2's sector admits non-exhaustive arrows. For them the probe gives only one direction; the other needs probe ⊎ blank star |
| 3c | Congruence of ≃_c for ∘ and ⅋ on that sector | **confirmed** | ~Eη is a congruence by determinacy; combine with D2 |
| 4a | (P1)–(P4) (§1.13) | **confirmed** | (P1) matches Lean `not_finiteClasses_of_onCycle`. (P4) holds against single-component (sequent) tests |
| 4b | (J-H3c): id_U ≃_c const û, which are not ~E | **confirmed**; H's computed evidence is **vacuous** | One-element refinement plus η-ref. H's `rc.py` does not recognise the sort prefix `U_`, so both arrows fail all 3,082 tests |
| 4c | (J-H5) sketch | **completed**, relative to H's sequent tests S | Two-input stars give solvable double links. The disjoint-guard and even-split clauses come partly from H3_c's definition |
| 4d | (J-H6) sketch | **completed** relative to S; **gap**: S is assumed to be the sequent's orthogonal | T2 on a star-shaped skeleton gives one class; an uncovered value gives none |
| 5a | T1, T2 (§1.3) | **confirmed** | T2 needs both halves of H3_c |
| 5b | Finiteness gate (§1.6) | **confirmed** | Is-even is rejected by H3_c (uneven splits), not by its class count |
| 5c | Types are the biorthogonals of their bases, generic point included (§1.7) | **refuted** | In §1.7's untyped universe, [+ℓ(l)] ⊎ [] lies in basis^⊥ and rejects the generic point. So basis^⊥⊥ is the closed points only |
| 5d | "N exact over all depths" | **refuted** | [+ℓ(sᵏ(l))] ⊎ [] rejects sᵏ(v) for every k, leaving only the numerals. H's depth lemma for junk is right |
| 6a | Necessity of the typed universe, of sorted variables, and of counting up to alternatives (§1.8) | **confirmed** | H's tests reproduced, each in a regime that differs from P_sh in exactly that ingredient |
| 6b | Necessity of the typed duality | **confirmed, with a different witness** | [−i(â)] ⊎ [+o(w)] separates under ES2022's duality. H's cited [−i(u), +o(â)] fails both arrows |
| 6c | Necessity of H3_c | **gap** | True only for dropping the bundle half while keeping H3 elsewhere. With no partner condition η-id holds: 0 of 10,317 tests separate, and η-ref's steps 1–5 never use H3_c |
| 7a | Off case-typed sites, P_sh is R00's pole (§1.11) | **confirmed** | Definitional; 3,000 random pairs, 0 disagreements |
| 7b | No test separates ~E-equivalent constellations | **gap** (true for typed constellations) | A plain ray carrying a case-sorted variable makes a ~E-variant untyped |
| 8 | Corrections to J: J1.5's junk clause; J's pole on the indirect test (§1.13) | **confirmed** | J's pole, re-implemented from J's own code, passes pred⅋id and η_N⅋id but fails id⅋id |
| D1 | P_sh is well defined (shadows, finiteness, "one class") | **confirmed, with a precision** | Well defined with the report's bundle-level shadows. H's position-based implementation depends on ray order in an edge case |
| D2 | H's executor is faithful to ES2022 Defs 2.11–2.27 and thesis §§49.16–49.42 | **confirmed**, with deviations (§1.9) | Bounded search; the shadow implementation; the sort-prefix bug |
| — | "No counting rule gets both E1 and E2 right" (§0.1) | **gap** (minor) | Only two counting rules were examined |

## 1. Details

### 1.1 Theorem η-ref (§1.8)
**The proof, step by step** [verified: you, steps 1–5]
1. **Graph.**
   - Under D_c, a ray at a case-typed site is dual to every opposite ray at that site.
   - θ_k substitutes only τ-variables, and sortedness puts them only at τ-positions, so the R00 payloads are unchanged.
   - Hence σθ_k has σ's partners ray for ray, and D_c[Φ′⊎T] is the blow-up of D_c[Φ⊎T] at σ.
   - This assumes, without saying so, that θ_k's new variables are fresh.
   - The coordinator's check is right: steps 1 and 4 are exactly where the typed duality and the sorting are used.
2. **Diagrams.** Collapse and lift preserve connectedness and ray-injectivity.
   - Static saturation is equivalent to "no free ray has a dual" [source: ES2022 Def 2.19, p. 13; thesis §49.23, p. 237].
   - Reason: a free ray with a dual extends by a fresh copy of its partner, and any proper extension must link such a ray.
3. **Correctness, collapse direction.** Take ξ := ξ′∘θ_k at each vertex.
4. **Correctness, lift direction.** Correct, given two facts H uses without stating them; both hold for B, E, U and N:
   - T_τ is closed under mgus of T_τ-equations;
   - every sort has a ground term.

   Disjointness and exhaustiveness then give a unique k at each σ-vertex, and πθ_kρ = γψ(π) determines ρ.
5. **Count.** Shadows are preserved up to renaming σ's label to the new split (exactly, if σ was already an alternative). The shadow sets therefore correspond, and finiteness transfers.
6. **The universe.** H says "H3_c and typing depend only on the skeleton, which is unchanged". This is false when σ is not already an alternative.

**Counterexamples** [refuted: you; computed: t1_eta.py part A]. d1, d2 and i are B-typed sites; y is an R00 site.
- **A1.** σ = [+d1(u), +d2(u)], T = [−d1(â)] ⊎ [−d2(â)].
  - σ passes T, with 1 class.
  - Its refinement {[+d1(â), +d2(â)], [+d1(b̂), +d2(b̂)]} fails, because each copy is an alternative of two splits.
  - **A1b.** [+d1(u), +d2(v)] refined at u gives a split at d2 with unifiable guards.
- **A2.** σ = [+i(u), −y(l), −y(r)], T = [−i(â)] ⊎ [+y(l)] ⊎ [+y(r)].
  - σ passes T.
  - In the refinement both −y rays fall into one bundle (S, y, −). That bundle has two skeleton partners, so H3_c fails.
- **A3.** This concerns the direction Φ′ ⊥ T ⇒ Φ ⊥ T, which ≃_c needs.
  - The ill-sorted σ = [+i(u), −y(u)] fails every test.
  - Its refinement passes [−i(â)] ⊎ [+y(q)].
  - So ≃_c needs Φ typed; H's hypothesis Φ⊎T ∈ 𝒰_c covers only one direction.

None of H's applications refines such a star. η-id, η-ε, the D2 analogue and J-H3c refine only stars of R_c-admissible arrows, or ε.

**The hunt on admissible stars** [computed: t1_eta.py, t1b_eta.py]: 0 separations in 50,800 typed tests over 22 pairs.
- **Random tests:** 20,800 tests over 12 pairs.
  - Each test has at most 4 stars of at most 3 rays, and 12% of the rays carry the member's sign.
  - Payloads are constants, sorted variables, sⁿ terms and R00 terms.
- **Structured tests:** 30,000 tests over 10 pairs.
  - The shapes:
    - a hub over random leaves, with pendants;
    - consumer splits at case-typed outputs, some with extra R00 rays;
    - double links, which make the skeleton cyclic;
    - blank stars.
  - 8,732 of these tests carry a test-side split, and 2,605 of those pass.
- **The pairs:**
  - id_B/η_B, ε_B and its split, δ_B and its split (several consumers), id_E/split_E;
  - id_N refined to depths 1 and 3, pred refined to depth 2, succ refined, and (iz, pred): N → B⅋N refined;
  - mixed placements:
    - id_B⅋id_Y;
    - an R00 output attached to the B input, carrying either a constant or a fresh R00 variable;
    - ε_B beside a Y block;
  - not⅋id_B and id_B⅋p.

### 1.2 T3, the execution gate (§1.5) [verified: you]
- **(a) The cut union.**
  - Sites are distinct. f's cut outputs are dual only to K's +c_k(z); z is a variable, so D = D_c there, as H says.
  - K's −d_k(z) is dual only to g's guards.
  - A g-star has one linkable ray and a K-star two, so every diagram is a tree with at most one f-star.
  - A saturated diagram has exactly one, because admissible f holds every output.
  - So #saturated = Σ_σ Π_k #(g-alternatives at d_k). "Plus g's bystander stars" arises only for cuts in context.
- **(b) The composite.**
  - Disjointness follows from vars(t_k) ⊆ vars(π) at case-typed outputs. At R00 cut outputs, g has a single star.
  - The composite is again determinate.
- **(c) and (d)** hold as stated.
- **Nothing is frozen.**

[computed: t2_exec.py]
- **Every one of H's calibration counts** is reproduced:

  | Composite | Saturated / correct diagrams |
  |---|---|
  | pred∘pred | 4 / 3 |
  | pred∘s | 2 / 1 |
  | s∘pred | 2 / 2 |
  | pred∘η_N | 4 / 2 |
  | p∘id_E | 3 / 3 |
  | p∘swap | 9 / 3 |
  | p∘σᵢ | 6 / 2 |
  | p∘const x̂ | 3 / 1 |
  | σ₁∘id_B | 2 / 2 |

- **pred∘f_z** is not disjoint.
- **(pred⅋pred)∘δ** has 4 saturated diagrams, 2 of them correct, and equals δ∘pred.
- **250 random pairs** over objects of 1–2 leaves in B, E and N, with N patterns of depth ≤ 2. All of them satisfy:
  - the count formula, with 0 frozen rays;
  - equality up to ~ps with an independent branchwise formula;
  - disjointness, exhaustiveness (to depth 6) and typing;
  - g(f(v)) on ground values.
- **Associativity:** 150 of 150 triples, up to ~ps.
- **δ-naturality:** 120 of 120.

### 1.3 The D2 analogue and congruence (§§1.10, 1.8)
- **(⇐)** [verified: you] By the repaired η-ref, together with ~E between typed arrows.
- **(⇒), case α** [verified: you] Output q_k lies in block j in one arrow and in block j₁ in the other.
  - The test: a hub over p_{j′} for every j′ ≠ j₁, together with +q_k(w), all with fresh variables, plus a pendant at p_{j₁}.
  - It fails the first arrow: a solvable double link.
  - It passes the second: a tree.
  - Swapping j and j₁ gives the other direction.
- **(⇒), case β** [verified: you] When both arrows are defined at (j, v).
- **T₁ for non-exhaustive arrows** [gap: you; computed: t3_d2.py part 1].
  - §1.2's R_c-admissibility does not require exhaustiveness.
  - Suppose g is undefined at (j, v) and f is defined there. The probe passes f only, and no probe with g's values exists.
  - **The missing test:** the probe ⊎ []. g gets 0 + 1 = 1 class and passes; f gets 1 + 1 = 2 and fails.
  - Computed at B → B, comparing η_B with [+i(â), −o(â)]: 15 tests pass η_B only and 60 pass the partial arrow only. One of the latter is [+i(â)] ⊎ [+o(b̂)], in which [+i(â)] acts as the blank star.
  - So T₁ holds on the whole sector, but the sketch needs this case. H's h8_d2 used total keys only.
- **Computed** [t3_d2.py, t9_misc.py]
  - **Over B and E, 6 shapes:** 125 same-key pairs are never separated; 343 different-key pairs are all separated in both directions.
  - **Over N:** 171 pairs of maps N → N, probed with n < 6 and m < 8. They are separated in both directions exactly when their functions on 0..11 differ.
- **Congruence** [verified: you]
  - Refining a star σ of f turns g∘f′ into a family of refinements of g∘f's stars from σ; this needs determinacy. Refining g works the same way.
  - ⅋ acts star by star, and ~E commutes with execution.
  - [computed] 0 separations in 800 tests of g∘f against g∘f′, and in 3,000 structured tests of id_B⅋p against η_B⅋p.

### 1.4 J's requirements and hypotheses (§1.13)
- **(P1)** [verified: you] A correct saturated diagram with an edge on a cycle has k-fold cyclic covers for every k.
  - The covers are correct (copy a ground solution to every sheet) and saturated, and their sizes, hence their shadows, differ.
  - [source: Lean main `RawConstellation.not_finiteClasses_of_onCycle`, TranscendentalSyntax/CyclicCovers.lean] proves this for exact classes.
  - Precision: H's "correct diagram" should read "correct saturated diagram".
  - [computed: t4_j.py]
    - The AND table has 14, 14 and 38 correct diagrams at VB 6, 8 and 10.
    - id_B against [−i(v), +o(â)] has 3, 4 and 5 covers.
- **(P2)** [verified: you; computed: t0_calib.py] J's p example:
  - under ES2022's duality, 3 correct saturated diagrams, with actualisations [], [+i(ŷ)] and [+i(ẑ)];
  - under D_c, 1.
- **(P3)** Definitional.
- **(P4)** [verified: you] Holds for single components.
  - With separate-point tests, a partial two-block arrow passes 27 of the 108 tests that the total arrow fails.
  - As H says, these are not sequent tests.
- **(J-H3c)** [verified: you] Refine both guards by u ↦ û (m = 1). Both arrows become [+i(û), −o(û)], and the repaired η-ref applies.
  - [computed: t4_j.py, correctly sorted] Of 6,082 typed tests, id_U passes 34, and none separates the two.
  - **H's evidence is vacuous** [computed: probe_hbug.py, on an unmodified copy of H's `rc.py`, b82165e503f2].
    - `sort_of('U_x')` is None, so `typed_ok` rejects id_U and const û alike.
    - Both pass 0 of H's 3,082 tests.
  - Reproduced: the attachment separation, and both directions for shared and unshared fresh names.
- **(J-H6), completed** relative to S. A test in S is P = [−p_j(t_j) : j] plus, at each output, a consumer that is ∅, ε or an exhaustive typed split.
  - **The universe.** f ⊎ T ∈ 𝒰_c:
    - P faces each block once;
    - each output is held by one block, whose bundle faces only its consumer.
  - **One class.** The skeleton is a tree. So by T2 every correct saturated diagram covers it with a single shadow.
  - **Exhaustive arrows pass.** A ground instance of P, together with the matching alternatives, gives a correct diagram.
  - **Non-exhaustive arrows fail.** Let P present the uncovered value, with every consumer ∅. There are 0 correct diagrams, because every saturated diagram contains P.
  - [computed] 108 of 108 tests pass for the exhaustive arrows. 81 of 108 pass for the partial one, which fails exactly the 27 with ẑ at p1.
  - **The gap:** that S is the sequent's orthogonal is assumed.
- **(J-H5), completed** relative to S and H3_c's shape clauses.
  - **Two inputs in one star:** a solvable double link against the generic ⅋-point.
  - **An input-free star:** its own component, with consumers ∅, so 2 classes.
  - **An unheld output:** its ε consumer forms its own component.
  - **Two rays at one output:** they meet one consumer twice, which H3_c forbids.
  - **Disjoint guards and even splits:** imposed by H3_c's shape clause.
  - The uneven split still has 2 shadows with that clause off [computed].

### 1.5 T1, T2, finiteness, types (§§1.3, 1.6, 1.7)
- **T1** [verified: you] Trivial.
- **T2** [verified: you] A closed walk in a forest backtracks.
  - At the turning vertex both edges use one skeleton ray.
  - For a single star that is one ray, which ray-injectivity forbids.
  - For an alternative it is one bundle with one partner ray, which the second half of H3_c forbids.
- **Finiteness** [verified: you; computed: t9_misc.py]
  - predⁿ has n+1 alternatives (n ≤ 6).
  - The cyclic cut of the split δ against id⅋id has exactly 2 diagrams.
  - is-even fails H3_c. H's counts of 4, 6 and 8 are the counts without the universe check, which I reproduce.
- **Types** [refuted: you; computed: t5_types.py, t5b_ndepth.py]. This is in §1.7's untyped universe: `check_typed=False`, Robinson unification.
  - **The killing test.** [+ℓ(l)] ⊎ [] passes every basis point: the point's component is unsolvable and the blank star gives 1 class. The generic point fails it, with 2 classes.
  - **basis^⊥ is larger than H says.** It also holds junk-consumer tests with a blank or pad-only star: 14 of the 20 tests found for B.
  - **basis^⊥⊥ is the closed points.**
    - B: {â, b̂}; E: {x̂, ŷ, ẑ}.
    - N: the numerals. [+ℓ(sᵏ(l))] ⊎ [] passes every numeral and rejects sᵏ(v). This is computed for k ≤ 4 against s^{≤8}(0), and holds for all k by hand.
  - **H's depth lemma** is right, counting the root at depth 1: split_k rejects sʲ(junk) iff j < k. It does not handle variables.
  - **Why H missed this:** H's candidate pool had no blank stars.
  - **In the typed universe** the generic point is a member, but there the typing is supplied.

### 1.6 Necessity (§1.8) [computed: t6_nec.py]
Each row is P_sh with one ingredient changed.

| Change | Test | id_B | η_B | Verdict |
|---|---|---|---|---|
| no T_τ restriction | [−i(l)] ⊎ [+o(w)] | pass | fail | confirmed |
| no sorting, at id_B⅋id_Y | [−i(u), −qi(r·u)] ⊎ [+o(w)] ⊎ [+qo(r·l)] | pass | fail | confirmed |
| ES2022 duality | [−i(â)] ⊎ [+o(w)] | pass | fail (2 classes) | confirmed |
| ES2022 duality, H's witness | [−i(u), +o(â)] | fail | fail | no separation (a solvable cycle); it is the bexists counterexample |
| exact counting | [−i(u)] ⊎ [+o(w)] | pass | fail | confirmed |
| no partner condition | copycat [−i(â), −i(b̂)] ⊎ [+o(w)] | pass | pass | no separating test: 0 of 10,317 (VB 7), as η-ref's proof predicts |
| H3 kept for non-alternative rays, no bundle clause | copycat | fail | pass | confirmed |

H's computed check runs η_B without H3_c against id_B under R00's pole, which mixes two regimes. H3_c is still needed for T2 and for the common fragment.

### 1.7 The common fragment (§1.11)
- **Off case-typed sites P_sh is R00's pole** [verified: you] This is definitional:
  - D_c = D;
  - there are no splits;
  - H3_c is AtMostOnePartner;
  - shadows are diagram classes.
- [computed: t7_common.py] 3,000 random R00 pairs: 317 passes, 0 disagreements.
- **~E-equivalent constellations are not separated** [verified: you for typed constellations; computed: 7,500 checks, 0 separations].
- **The plain-ray case** [gap: you] A plain ray carrying a case-sorted variable makes a ~E-variant untyped under H's sorting, so it fails every test (t7 (c1)).

### 1.8 Corrections to J [verified: you; computed: t8_jcorr.py]
- **The junk clause.**
  - In the untyped universe, against [−i(u)] ⊎ [+o(b̂)], the split const â has 0 classes, while const â + [+i(l), −o(b̂)] has 1.
  - The junk arrow is not typed, so in R_c the clause is vacuous.
- **J's pole.** I re-implemented it from J's own `j1_shape.py`:
  - prune member stars whose designated rays have no ES2022 partner;
  - execute under ES2022 duality;
  - relabel every member star 'alt'.
- On the indirect test with s(w), it passes pred⅋id and η_N⅋id and fails id⅋id, while P_sh fails all three. With w, everything passes.
- On J's own five tests, my version agrees with J's.

### 1.9 The definitions, and H's executor
- **Shadows.**
  - The report defines bundles as (split, site, sign), which is invariant under ~ps.
  - H's code (and mine) labels by position after a stable sort by (site, sign).
  - The two agree whenever every alternative holds one ray per (site, sign), which covers all of H's computations.
  - Otherwise the code depends on ray order: two ~E-equal splits get 1 and 2 classes (t7 (c2)).
- **"One class"** means one shadow, with at least one correct saturated diagram. Finitely many classes is equivalent to finitely many diagrams.
- **Splits are per side.** So 𝒰_c is a property of the pair (member, test), not of the union. ⊥_c stays symmetric.
- **The executor.**
  - **Faithful** [source: ES2022 Defs 2.11–2.27, pp. 11–17; thesis §§49.10–49.42, pp. 233–244]: duality; dependency graph; ray-injective connected diagrams with loops; static saturation; correctness; actualisation; classes by diagram equivalence.
  - **Deviations beyond (C1)–(C4):**
    - at the vertex bound, overflow counts as failure;
    - shadows are position-based;
    - a single star with two + rays at one case-typed site is flagged as a malformed split;
    - the rejected candidates branch over test splits as well;
    - the `U_` prefix is not recognised.
- **E1/E2, "no counting rule":** only two rules were tested.

## 2. Repairs
1. **η-ref.**
   - *Hypotheses:*
     - Φ is typed;
     - σ has exactly one + ray at a case-typed site;
     - either σ is already an alternative there, or no two rays of σ share a site and sign;
     - the refinement uses fresh variables, and is exhaustive and disjoint.
   - *Claim:* Φ ⊥_c T ⇔ Φ′ ⊥_c T for every T, so Φ ≃_c Φ′.
   - *What survives:* η-id and η-ε at every depth, (J-H2), D2 (⇐), id_U ≃_c const û, congruence, and ε-naturality.
2. **D2's T₁:** add probe ⊎ [] for arrows undefined at (j, v).
3. **(J-H3c)'s evidence:** replace h10 (7) with a correctly sorted run.
4. **§1.7:** in the untyped universe the biorthogonal is the closed points. The generic point and sⁿ(v) need the typed universe, which is supplied. Change §0.7 and §3's "T_τ generated" row to "closed points generated".
5. **Necessity:**
   - H3_c cannot be weakened to H3 on non-alternative rays, but it is not needed for η-id itself.
   - For the typed duality, use [−i(â)] ⊎ [+o(w)] as the witness.
6. **"≃_c ⊇ ~E":** holds between typed constellations, or with plain rays exempt from sorting.
7. **Shadows:** label edges by bundles, or require one ray per (site, sign) in each alternative.

Everything downstream survives: T3, D2 and congruence, (P1)–(P4), (J-H5) and (J-H6) relative to S, and the corrections to J.

## 3. My independent code
`vh.py` is written from the definitions. It differs from H's `rc.py` in these ways:
- **Sorts** are carried on each variable. H uses name prefixes, which is the source of the U bug.
- **Diagram search** is breadth-first over isomorphism classes of partial diagrams, with dedup at every step and the first open ray taken in canonical order. H recurses over presentations and dedups only saturated diagrams.
- **Canonical forms** use depth-first traversal; H's use breadth-first.
- **Overflow** is flagged only when a new vertex is needed.
- **Shadow ports** are labelled (site, sign, rank).
- **Splits** follow the report's definition.
- **Sorting** also rejects one variable name used with two sorts. I added this after catching that slip in two of my own test families; t3 and t4 were rerun.
- **~E and ~ps forms** are invariant under ray permutation.
- **J's pole** is taken from J's code.
- **Shared with H:** Robinson unification with occurs check; saturation read as "no free ray with a dual"; overflow counted as failure.

## 4. Files and how to rerun them
Folder (scratchpad, not durable; nothing is on a branch, in a PR or on #58): /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-B4/verifyH

| File (sha256 prefix: .py / .out) | Content |
|---|---|
| vh.py 1ff310dea0aa, vharrows.py 034563caff61 | Library; arrow helpers |
| t0_calib 7eefef765162 / 2c544a9bbf0d | §1.4 table, E1/E2, J's p, named cases |
| t1_eta 5f55bafccd14 / be6f1d453b98 | Counterexamples A1–A3; random campaigns |
| t1b_eta e1346c14eb4b / 945356cc22dc | Structured campaigns |
| t2_exec 9c76519fb4bc / 08f3133f78d0 | T3 |
| t3_d2 dbc5825dcacf / 2e7b2f5d74c0 | D2, T₁ on partial arrows, congruence |
| t4_j d2da3cb9ed2b / 6d21c0f14d86 | J-H3c, P1, P4, J-H5, J-H6 |
| t5_types 0833b3ad7925 / d31507f80c74 | Biorthogonals with blank-star tests |
| t5b_ndepth 99ce8cb1ee7f / 20b09c6fc108 | N at depths k ≤ 4 |
| t6_nec f98090b12196 / 437a47de3c81 | Necessity |
| t7_common 9449dc0e0f91 / 77132020aad8 | Common fragment, ~E edge cases |
| t8_jcorr c9a40e26580e / 2f45294259a0 | Corrections to J |
| t9_misc f593e6d03b67 / 479e4dd4bf42 | predⁿ, cyclic cut, is-even, maps N → N |
| probe_hbug 5ea0564e93a9 / 233dcd6fb23d | H's U bug, run on hcopy/rc.py |

Other folders: records/ (the three #58 comments), dl-es2022/ and es2022-text/ (the ES2022 PDF and its text), and prev/ (earlier outputs).

- **Rerun:** `cd <folder> || exit 1`, then `python3 -I <script>.py > <script>.out`.
- **Running times:** t1b about 11 minutes; t3 and t6 about 5 minutes each; the others 1–2 minutes.
- **Reruns with the final `vh.py`:** t0, t1, t1b, t2 and t5 are identical to their earlier runs, apart from timings.

## 5. Slips
1. **Listings outside my folder.** My first command listed target-B4/ and briefs/, which showed the other agents' folder and brief names. I read only my brief and its parts: verifyH.md, verify-common.md and compose-verify.py.
2. **A module invocation.** One `python3 -I -m py_compile vharrows.py`, on my own file, which is not the `python3 -I <script>` form.
3. **H's code.** I ran an unmodified copy of H's `rc.py`, which I had copied into hcopy/, through probe_hbug.py. This was only to diagnose H's evidence.
4. **Shell edits of my own files:** `sed -i`, `sed`/`cat` redirects to build vharrows.py, and `cp` into prev/.
5. **Bytecode.** Python wrote `__pycache__/` in my folder and in hcopy/.
6. **Reads outside my folder,** all read-only and run from my folder:
   - the evidence worktree: Read, cat, sed, grep, ls, and one cp of rc.py into my folder;
   - d2-reading: ls, find, grep, sed;
   - the thesis text: grep, sed;
   - three read-only `gh api` calls.
7. **The download.** ES2022 went into the new subfolder dl-es2022/ and was read only through pdftotext.
8. **A stopped run.** I stopped my own first t6 run with TaskStop and reran it with a smaller bound.

Nothing ran in /root/synthetic/transcendental-syntax: every Bash command began with `cd <my folder> || exit 1`. There were no GitHub writes, no Lean, no writes outside my folder, and no contact with other agents.