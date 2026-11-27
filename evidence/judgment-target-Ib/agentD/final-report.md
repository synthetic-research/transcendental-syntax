# Agent D: Target I(b1). Separation on R00's admissible layer, its congruences, and its reusable objects

**Labels**
- [Lean main]: a statement on main c00059e (the d2-reading worktree) that I read. "#checked" means it also elaborated in my scratch file `CheckD.lean` (33 names, `lake env lean`, exit 0).
- [hand: D]: my argument. Nobody else has checked it. [hand: P] and [hand: N] are theirs.
- [computed]: my scripts. They are evidence only, with the bounds stated.
- [reading]: Locus Solum (LS) pages I read in agent G's renders.

**Scope**
- Everything here is in R00, the localised stellar model of `Experiments/LocalisedStellar` (H1–H4). It is the repository's experimental reconstruction, not ES2022 as printed.
- Placements are nonempty and apart. "Tests of the universe" means `Universe (placedSites Θ)` (𝒰ᵒ_L).
- 𝐀 is the admissible arrows up to ~ps (`PlainSiteEquivalent`): the equality of `admissibleArrows_rightStarUnits`.
- ~E is `ErasedEquivalent`, which is ~ps after erasing plain rays.
- hMGU is needed only where a cut executes (D3, D4). D1 and D2 do not use it.

## 0. Summary
1. **D1 (recording).**
   - P's dispute adequacy applies to every arrow of 𝐀's layer: δ′, ε, the projections, term maps, and all arrows between ⅋-powers of negative literals.
   - On each hom-set the erased-dispute identity is exactly ~E. One generated test suffices. The identity is a congruence for the cut.
   - It is not a verdict-based separation. It is coarser than 𝐀's own equality (~ps).
   - The raw-dispute identity is not invariant under ~ps.
2. **D2 (pass/fail).** **Theorem D2** [hand: D; computed]:
   - On admissible arrows, pass/fail against 𝒰ᵒ_L separates exactly up to ~E. This is M2.9 on the whole admissible sector.
   - A stronger form also holds (T₁): if f ≁E g, one test is passed by f and failed by g, and another the other way round.
   - **Beyond the admissible sector it fails.** Two members of ⊢ X₀^⊥ are not ~E, yet every constellation gives them the same verdict. This answers P's open problem 1 negatively.
   - So the two routes agree exactly on 𝐀 (both give ~E). Off 𝐀, recording sees what no verdict sees.
3. **D3 (congruence).** Composition, ⅋ of arrows, the pairing (f⅋g)∘δ_Γ and the projections id⅋ε all descend to 𝐀/~E. On 𝐀 that quotient is both the dispute quotient and the pass/fail quotient. There is no counterexample. 𝐀/~E is a ∗-polycategory with units, and the comonoid structure descends.
4. **D4 (objects).** **Theorem D4** [hand: D; computed]:
   - A formula carries a commutative ⅋-comonoid in 𝐀 (or in 𝐀/~E) exactly when it is a ⅋ of negative literals, with any bracketing and any atoms.
   - The structure is then unique: δ copies each leaf with one variable, and ε is the generic point at each leaf.
   - One counit law plus cocommutativity already forces this.
   - The class is closed under isomorphism, so "up to isomorphism" adds nothing: the claim is **proved**, on the nose.

## 1. Definitions
- **Setting.** Θ is a nonempty apart placement, L its leaf sites, and s(ℓ) the members' sign at ℓ (+ at Xᵢ, − at Xᵢ^⊥).
- **Admissible-shaped over Θ.** The constellation is located at L. It has exactly one site ray at each leaf, of sign s(ℓ). Every star holds a site ray. Plain rays are allowed.
  - Every admissible member of Θ is admissible-shaped [Lean main, #checked]. The ingredients are: locatedness from `placed`; `AdmissibleAt` (`complete`, `rightSigns`); `placed_atMostOneRayPerSite` (one ray of the members' sign per site); `placed_holdsSite`.
  - D2 uses only this shape, not membership.
- **Partition and tuples.** P(Φ) is the partition of L by the stars of Φ. For a block S, t_S(Φ) is the tuple of its payloads, in a fixed order of leaves. Variables are local to the star.
- **Fact 0** [hand: D]. For admissible-shaped Φ₁ and Φ₂, Φ₁ ~E Φ₂ iff two things hold: P(Φ₁) = P(Φ₂), and for each block S the two tuples are variants under one renaming.
  - Reason: E keeps exactly the site rays. `forgetSite` only touches plain site rays, and none remain. A ray carries its leaf, so matched rays sit at the same leaf.
- **Hub test T(P, H, s).**
  - Shape: one hub star [∓h(s_h) : h ∈ H], plus a pendant star [∓ℓ(s_ℓ)] at every other leaf. All rays have the tests' sign.
  - Payloads: fresh, pairwise distinct variables unless stated.
  - T has no internal links, so T ∈ 𝒰ᵒ_L.
  - If H meets each star of Φ exactly once and every test ray is linked, then Φ ⊎ T is a tree.
  - Each test ray has a single possible partner: Φ's ray at its leaf.
- **Generic ground instance t′θ.** θ sends each variable x to h_x(l). The h_x are distinct unary symbols that occur in neither member. Lean's `signature` gives arity 1 to every symbol outside {1, 2, 3, 5}, so such symbols exist.
- **Lemma G** [hand: D; standard]. If t′θ is an instance of t, then t′ is an instance of t.
  - Proof: let α replace each subterm h_x(l) by x.
  - For any u without the h_x's, α(uσ) = u(α∘σ), by induction on u.
  - If tσ = t′θ, then t(α∘σ) = α(t′θ) = t′. ∎
- **Classes** (N's Lemma CL [hand: N; verified/checked as recorded]). Assume at most one partner per ray.
  - A tree component gives one class if solvable, and none otherwise.
  - A component with a cycle gives infinitely many classes once one cover is correct (`RawConstellation.not_finiteClasses_of_onCycle`, `…_of_closedWalk_of_diagramsCorrect` [Lean main, #checked]).

## 2. D1: what P's dispute adequacy gives on 𝐀's layer
**P's theorem** [hand: P; re-derived by the coordinator; I re-read the proof]. Take members of a nonempty apart Θ, and a test class containing one generated test.
- Erased disputes agree iff the members are ~E. Raw disputes agree iff the members have equivalent presentations (≅).
- (⇐) holds against every test of the universe.
- (⇒) uses one generated test and `placed_test_tree` [Lean main, #checked].

**What it establishes on 𝐀's layer**
- Every arrow of the layer is a member of a nonempty apart placement:
  - δ′ ∈ ⊢ Xᵢ, Xᵢ^⊥, Xᵢ^⊥;
  - ε ∈ ⊢ Xᵢ;
  - πⱼ ∈ ⊢ Xᵢ⊗Xᵢ, Xᵢ^⊥;
  - term maps ∈ ⊢ Xᵢ, Xᵢ^⊥;
  - in general, Y^⅋n → Y^⅋m lives in ⊢ Xᵢ^⊗n, Y^⅋m.
- So on each hom-set the erased-dispute identity is ~E, whether the arrow is sign-tested or not. One generated test per placement separates every pair.
- With `erasedEquivalent_wiredCut` and `wiredCut_mem`, it is a congruence for composition (P's corollary).

**What it does not establish**
- **No verdict.** The dispute is read from outside, as a labelled diagram compared up to isomorphism over T. Every member passes every test of its type, so pass/fail against the type's tests is constant.
- **It is recording.** The unique class holds every star of the member (`placed_test_tree`), and the proof reads the member back from the labels. It does not show that interaction tells arrows apart. D2 shows that separately, and only on 𝐀.
- **It is not 𝐀's equality.**
  - Erased disputes give ~E, which is strictly coarser than ~ps (`clsE_not_injective` [Lean main, #checked]).
  - Raw disputes give ≅, which is finer than ~ps because it sees the sites of plain site rays. So the raw identity is not well defined on 𝐀's hom-sets.
- **No residual route.** Outputs against generated tests miss groupings (P's Proposition O).
- **No naturality.** The isomorphisms are chosen test by test.

**Is it independently motivated?** [reading]
- LS p. 32:
  - Exercise 5: |𝔇|_G = |𝔇′|_G iff the disputes against every 𝔈 ∈ G^⊥ are equal.
  - §3.2.3 calls a play "the sequence of conversions involved in the converging normalisation … a dispute".
- LS p. 59:
  - Def 47: ≡_G, by normal forms against the partial counter-designs G^⊥p.
  - Def 48: incarnation.
  - Exercise 10: distinct material designs are told apart by disputes against a total 𝔈 ∈ G^⊥.
  - Prop 16: ≡_G iff the incarnations are equal.
- So disputes are a native Ludics observation, tied to incarnation. R00's dispute is an analogue, not the same object.
  - It is a static labelled class, not a sequence of actions.
  - Its labels carry whole stars, so one test suffices, whereas LS's Ex. 10 picks a test per pair.
- The pass/fail route has its own LS counterpart:
  - Def 18 (p. 25): the topology generated by the orthogonals, with precedence 𝔇^⊥ ⊂ 𝔇′^⊥.
  - Theorem 2 (p. 26): Separation; the topology is T₀, and the separating counter-design is built where the designs differ.
  - Theorem 5 (p. 29): "unicity is guaranteed by separation".
- Other criteria:
  - Compositional: yes.
  - Invariant under 𝐀's equality: the erased identity yes (`ErasedEquivalent.of_plainSite`); the raw identity no.
  - Compatible with the comonoid operations: yes (D3).

## 3. D2: pass/fail separation
### 3.1 Theorem D2 [hand: D; computed]
Let Θ be nonempty and apart, and let Φ₁, Φ₂ be admissible-shaped over Θ (for example, admissible arrows: `IsAdmissibleArrow`).
- **(a)** Φ₁ ~E Φ₂ iff every T ∈ 𝒰ᵒ_L is orthogonal to both or to neither.
- **(b) (T₁)** Suppose also that Φ₁ and Φ₂ have equally many stars. Members do, by `admissible_starCount`. If Φ₁ ≁E Φ₂, then some test of 𝒰ᵒ_L is passed by Φ₁ and failed by Φ₂, and another the other way round. So on admissible arrows up to ~E, the precedence Φ^⊥ ⊆ Φ′^⊥ is discrete.
- **Not used:** membership beyond the shape, the sign test, hMGU, the basis.
- **Covered:** P's X₀ case is a special case.

### 3.2 Proof of (a)
(⇒) is `orthogonal_erasedEquivalent_iff` [Lean main, #checked]. It holds for every T and every L.

(⇐) Suppose Φ₁ ≁E Φ₂. By Fact 0 there are two cases.

**Case α: P(Φ₁) ≠ P(Φ₂).**
- Rename so that leaves a and b are in one star of Φ₂ and in different stars of Φ₁.
- Take T(P(Φ₁), H, fresh), where H is {a, b} together with one leaf of each other star of Φ₁.
- **Φ₁ ⊎ T.**
  - H meets each star of Φ₁ once, and every ray is linked, so the union is a tree.
  - Each test variable occurs in exactly one equation, so the tree is solvable.
  - One class, inside 𝒰ᵒ_L. So T ⊥ Φ₁.
- **Φ₂ ⊎ T.**
  - The star of Φ₂ holding a and b meets the hub twice: a closed walk of two distinct links.
  - Every ray has exactly one partner.
  - Every diagram is correct. Once the test variables are eliminated, each equation identifies two copies of one payload.
  - So there are infinitely many classes (`not_finiteClasses_of_closedWalk_of_diagramsCorrect`), and T ⊥̸ Φ₂.
- This is M2.9's case 1, with fresh variables instead of its constant.

**Case β/γ: equal partitions, and a block S with tuples t (from Φ₁) and t′ (from Φ₂) that are not variants.**
- Mutual instances are variants, so one tuple is not an instance of the other. Rename so that t′ is not an instance of t.
- Let s = t′θ. By Lemma G, s is not an instance of t.
- Take H to be one leaf per block.
- **β: every sₗ unifies with tₗ.** Put the sₗ on S's leaves, and fresh variables elsewhere.
  - Φ₂ ⊎ T is a tree, and θ solves it: one class.
  - Φ₁ ⊎ T is the same tree. Its equations tₗσ = sₗ have no solution: no class.
- **γ: some s_{ℓ₀} does not unify with t_{ℓ₀}.** Put s_{ℓ₀} at ℓ₀ only, and fresh variables elsewhere.
  - Φ₂ ⊎ T: one class.
  - Φ₁ ⊎ T: the link at ℓ₀ is missing, so the tree splits into two trees. Both are solvable. Two classes. ∎

### 3.3 Proof of (b)
- **Case α.** The two partitions have equally many blocks and differ, so neither refines the other. Use a double-link test in each direction.
- **Neither tuple is an instance of the other.** Run β/γ in both directions.
- **t′ is a strict instance of t.** (a) already gives a test passed by Φ₁. For a test passed by Φ₂ and failed by Φ₁, use one of two tricks.
  - **H3 trick.** It applies when some leaf ℓ has tₗ not an instance of t′ₗ.
    - Start from the joint probe built on s′ = t′θ′.
    - Add to the hub a ray of the members' sign at ℓ, with payload g, a generic ground instance of tₗ. Add a pendant [∓ℓ(g)].
    - Φ₂ ⊎ T is a solvable tree, because g does not unify t′ₗ (Lemma G).
    - In Φ₁ ⊎ T, Φ₁'s ray at ℓ has two partners, so the union is outside 𝒰ᵒ_L.
  - **Cycle trick.** It applies otherwise. Then each tₗ is a variant of t′ₗ.
    - Write t′ = tσ. Then σ identifies some x in t_a with some y in t_b (a ≠ b). So (t_a, t_b) is not an instance of (t′_a, t′_b).
    - The test is q = [∓a(t_aθ), ∓b(t_bθ)], pendants t_ℓθ on S's other leaves, and a fresh hub test on the other blocks (or the blank [X] if there are none).
    - In Φ₁ ⊎ T, θ solves the cycle: infinitely many classes.
    - In Φ₂ ⊎ T, every link of S's component has a ground side. No copy of S is solvable, so that component gives no class. The rest gives exactly one. ∎

### 3.4 The reusable layer: explicit tests (Y = X₀^⊥) [computed, with agent M's evaluator]
In these tests, g, g₁, g₂ are fresh ground terms and w is fresh.
- **id = [+in(x), −o(x)] versus f = [+in(x), −o(r·x)].**
  - [−in(w)] ⊎ [+o(g)] passes id only.
  - [−in(g)] ⊎ [+o(r·g)] passes f only.
- **π₁ versus π₂.** [+o(w₁), −q₂(w₂)] ⊎ [−q₁(w₃)] passes π₁ only. The mirror test passes π₂ only.
- **δ′ versus [+in(x), −a(x), −b(y)].**
  - The probe [+a(g₁)] ⊎ [+b(g₂)] ⊎ [−in(g₁)] passes the second only.
  - The cycle test [+a(g₁), +b(g₂)] ⊎ [−in(g₁)] ⊎ blank passes δ′ only.
- **ε = [+e(u)] versus the typed generator [+e(r·Y)].**
  - [−e(g)] passes ε only.
  - [−e(r·g₁), +e(g₂)] ⊎ [−e(g₂)] (H3 trick) passes the typed generator only.
- **f versus the constant map [+in(x), −o(r·y)].** [−in(g₁), +o(r·g₂)] ⊎ blank passes f only.

All 12 named pairs get tests in both directions, and all the tests are in the universe.

### 3.5 Random evidence [computed]
- `d2_run.py`: 5,000 trials, giving 4,780 pairs that are not ~E.
- Bounds: 1–6 leaves; random signs and partitions; payloads of depth ≤ 2 over variables, l, r, ·, and a unary h; random padding.
- Both directions were verified in every pair.
- Constructions used, over the 9,560 directed cases: probes 5,755; H3 trick 2,671; double link 970; cycle trick 164.
- ~E copies were never separated by any of 23,900 random constellations.

### 3.6 Beyond 𝐀, pass/fail fails [hand: D; computed]
**Shadow lemma** [hand: D].
- **Statement.** Let ρ and ρ′ be site rays of Φ with the same sign and site, where payload(ρ) is an instance of payload(ρ′). Then, in any union T ⊎ Φ with at most one partner per ray, ρ has no partner. A partner of ρ would also be a partner of ρ′.
- **Consequence.** No verdict, for any T and any L, changes when ρ moves to another star or gains more copies.
- **Why.** Partners are decided ray by ray, so H3 holds for both unions or for neither. If it holds, ρ and its copies are partnerless. The graph, the equations and saturation are then unchanged.

**Counterexample.** At ⊢ X₀^⊥ (leaf ℓ, members' sign −), let Φ_k = [−ℓ(r·l), +ℓ(l·l)×k].
- **Members.** The tests of the placement are [+ℓ(t)] + pads, with t ∈ Gen(r·Y) and no negative ray.
  - The shape comes from `member_side_basis` and `tests_dual` [Lean main, #checked].
  - "No negative ray" is P's step 5, which I re-derived.
  - Against such a test, Φ_k has one solvable link, and its l·l rays are partnerless. So Φ_k is a member for every k ≥ 1.
  - Φ_k is not admissible: it carries positive rays at a negative leaf.
- **Not ~E.** E Φ₂ has 3 rays and E Φ₃ has 4.
- **Never separated.** By the lemma, every constellation T gives Φ₂ and Φ₃ the same verdict.
- **Disputes do separate them.** The labels of the class against [+ℓ(X)] are the whole star.
- **Strict precedence.** Φ₂^⊥ ⊊ Φ₁^⊥: the test [+ℓ(r·l)] ⊎ [−ℓ(l·l)] passes Φ₁ only.
- **Grouping version** at ⊢ X₀⊗X₀, X₀^⊥:
  - Ψ_A = [+q₁(x), −o(r·l), +o(l·l), +o(l·l)] ⊎ [+q₂(y)];
  - Ψ_B = [+q₁(x), −o(r·l), +o(l·l)] ⊎ [+q₂(y), +o(l·l)].
  - Both are members, they are not ~E, and they are never separated.
- **Evidence** [computed] (`d2_counter.py`):
  - Membership against 9 and 450 tests of the placements.
  - 20,000 random constellations at ℓ, 10,844 of them in the universe. Φ₂ and Φ₃ always agree; Φ₁ and Φ₂ differ on 453.
  - 20,000 random constellations for Ψ_A and Ψ_B, all agreeing.
  - The disputes differ in both cases.
- **Conclusions.**
  - On all members, pass/fail is strictly coarser than ~E, and the precedence is not discrete.
  - The admissible hulls coincide: id·Φ_k = [−ℓ(r·l)].

### 3.7 The two routes compared
| | Recording: erased disputes (P) | Pass/fail (D2) |
|---|---|---|
| Observation | the class, up to isomorphism over T | the bit T ⊥ Φ |
| Tests | one generated test of the type | a family per pair, outside the type's orthogonal |
| Equals ~E on | all members | admissible members |
| Off 𝐀 | still ~E | strictly coarser (§3.6) |
| Mechanism | the class holds every star | counts of classes (0, 1, 2), cycles, H3; fresh symbols |
| Order | — | discrete on 𝐀 (T₁); LS's precedence is only T₀ |
| LS | Ex. 5, Ex. 10, Prop 16 | Def 18, Thm 2, Thm 5 |

- On 𝐀, what disputes record is exactly what verdicts extract. So there, separation is backed by the model's own orthogonality, not only by recording.
- Off 𝐀, recording keeps information that no verdict reaches.
- Pass/fail tests must leave the type, because every member passes every test of its type.

## 4. D3: congruence
**Proposition D3** [hand: D; Lean inputs #checked]. On admissible arrows, three relations coincide: ~E, erased-dispute identity, and pass/fail against 𝒰ᵒ_L. This relation is a congruence for four operations.
1. **Composition**, the wired cut after naming: `erasedEquivalent_wiredCut`, `erasedEquivalent_repComp`, `erasedEquivalent_named`. Admissible arrows are closed under it (`isAdmissibleArrow_comp_iff`).
2. **⅋ of arrows.** f ⅋ g := ρ_L f ⊎ ρ_R g.
   - It is a member of ⊢ A^⊥⊗C^⊥, B⅋D by `placed_tensor` followed by `placed_par_cons`.
   - It is admissible: each leaf carries only one operand's rays.
   - It respects ~E, through relocation and union with a fixed constellation (`erasedEquivalent_relocate`, `erasedEquivalent_context`).
3. **The pairing** (f⅋g)∘δ_Γ, where Γ is a ⅋ of negative literals: it combines 1 and 2.
4. **The projections** id ⅋ ε, a case of 2: π₁ = ρ_L id ⊎ ρ_R ε.

Consequences:
- 𝐀/~E is a ∗-polycategory with units, transferred along the quotient as in `erasedArrows_rightStarUnits`. The transfer lemmas hold for all constellations. Lean main states the result only for the sign-tested class; for the admissible class it is my transcription [hand: D].
- N9's laws hold up to ~ps, with no frozen ray, so they hold in 𝐀/~E.
- No counterexample is possible on 𝐀.
- **Open:** whether pass/fail on all members is a congruence for the action on realisers. In §3.6 it is: a cut against the wiring never links the inert rays, so they are frozen and erased.

## 5. D4: classifying the reusable objects
**Theorem D4** [hand: D; computed]. Let A be a formula without units, with n leaves, p pars and t tensors. Three statements are equivalent.
- (i) In 𝐀 or in 𝐀/~E there are δ ∈ 𝐀(A; A, A) and ε ∈ 𝐀(A; ) with ε ∘_b δ = id_A and σ·δ = δ (one counit law and cocommutativity).
- (ii) A carries a commutative ⅋-comonoid in 𝐀, with every law up to ~ps.
- (iii) A is a ⅋ of negative literals.

The structure is then unique up to ~ps: δ_A = ⊎ⱼ[+j@in(xⱼ), −j@a(xⱼ), −j@b(xⱼ)] and ε_A = ⊎ⱼ[+j@e(wⱼ)].

**Proof.**
- **(iii) ⇒ (ii).**
  - δ_A is the union, over the leaves, of copies of N's δ′. It is a member by `placed_tensor` and `placed_par_cons`.
  - ε_A is a union of generic points (`generators_mem`).
  - Each cut in the laws splits into one component per leaf, each of which is N9's computation, so the laws hold up to ~ps.
- **(ii) ⇒ (i).** Immediate.
- **(i) ⇒ (iii).** I work up to ~E, which keeps star partitions.
  1. **Counts.** δ has p + 2t + 1 stars (`admissible_starCount`), and each leaf is held once. ε has p + 1 stars.
  2. **Symmetry.** σ·δ ~E δ makes the partition of δ invariant under the swap a ↔ b. So a star holding an input leaf is σ-fixed.
  3. **Counit law.** The stars of ε∘_bδ are the residuals of the tree components of δ ⊎ K ⊎ ε (`exWiredCut_equiv`, Lemma CL; coverage leaves nothing frozen). Each residual holds the in- and a-leaves of its component. id_A is the n wires {j@in, j@a}.
  4. **Triples.** Let Sⱼ be the star holding j@in. If Sⱼ held no b-leaf, then by symmetry it would hold no a-leaf either. Its residual would then be {j@in} alone, which is not a wire. So Sⱼ = {j@in, j@a, j@b}.
  5. **Count.** The n stars Sⱼ hold all 3n leaves, so n = p + 2t + 1 = p + t + 1, which gives t = 0. The same follows from the defect: for admissible members δ(Θ) = Σ(held − 2). That is the arithmetic of `defect_eq_starSum`, whose Lean form assumes a colour test.
  6. **Payloads.** The residual (x, y) of Sⱼ under mgu(z, sⱼ) must be a variant of (x, x).
     - So x and y are variables; by symmetry z is too.
     - Then x = y, and symmetry forces z = x.
     - Finally sⱼ is a variable: the generic point. The typed generator fails here.
  7. **Signs.** At a positive literal, Sⱼ = [−in(x), +a(x), +b(x)] fails a generated test. That test has a generic member at in, and [−a(i·l)] and [−b(i·r)] (`oneRay_test`). The resulting tree is unsolvable.
  8. **Uniqueness in 𝐀.** id has no plain rays, so δ and ε have none. ∎

**Consequences**
- **Closed under isomorphism.** If B ≅ A, then B carries the transported structure (⅋ is functorial by `wiredCut_bystander`). By (i) ⇒ (iii), B is a ⅋ of negative literals. So no formula with a tensor is isomorphic in 𝐀 to a ⅋ of negative literals.
- **The cases asked about.**
  - Tensors: excluded at step 5.
  - Mixed atoms, such as X₀^⊥⅋X₁^⊥: included.
  - Duals of known cases (Xᵢ, Xᵢ⊗Xᵢ): excluded. They carry the dual commutative ⊗-monoid instead.
  - Mixed polarities: excluded at step 7.
- **Cocommutativity is essential.** N's matrix coalgebra on X⊗X^⊥ is counital and coassociative. I did not classify such non-commutative comonoids.
- Comonoid morphisms are agent K's task.

**Evidence** [computed] (`d4_classify.py`).
- **Search.** 18 formulas with 1–3 leaves. δ and ε range over all star partitions satisfying condition (e), with variable patterns, plus typed payloads when there are at most 2 leaves.
- **Formulas with a tensor.** The partition core holds for none of them: X⊗X, X⊗X^⊥, X^⊥⊗X, X^⊥⊗X^⊥, X₀^⊥⊗X₁^⊥, (X^⊥⅋X^⊥)⊗X^⊥, (X^⊥⊗X^⊥)⅋X^⊥, X^⊥⊗(X^⊥⊗X^⊥).
- **⅋s of literals.** Each has exactly one law-level solution.
- **Membership.** Only the ⅋s of negative literals pass the test family: X^⊥, X^⊥⅋X^⊥, X₀^⊥⅋X₁^⊥, (X₀^⊥⅋X₀^⊥)⅋X₁^⊥.
- **N's scripts.** Rerun from my folder, with identical output.

## 6. Structure supplied from outside the interaction
- **D1.**
  - The choice of a generated test.
  - The comparison of labelled diagrams up to isomorphism over T.
  - The decision to erase plain rays in the labels.
- **D2.**
  - Internal: each verdict, and the tests themselves.
  - External: the quantification over tests, the case analysis that picks a test per pair, and fresh symbols.
  - The tests lie outside the type's orthogonal. They are neither arrows of 𝐀 nor tests of the type.
- **D3.** The quotient, Shulman's axioms, the ListIso naming, and Fox's construction.
- **D4.**
  - External: the comonoid equations, the exchange action, and the formula grammar.
  - Internal inputs: the star count, admissibility, and the basis.

## 7. Open problems
1. Characterise pass/fail equivalence and precedence on all members. Is it a congruence for the action of arrows on realisers?
2. Can admissible arrows be separated by tests tied to the type, in the way LS uses partial counter-designs? My double-link hubs may span two formulas.
3. A Lean form of D2: the hub tests, Lemma G, and the H3 and cycle tricks.
4. Counital, non-cocommutative ⅋-comonoids in 𝐀.
5. Fox's cartesian structure in 𝐀/~E (agent K's track; N's transcription is unchecked). The terminal object stays formal.

## 8. Where results live
- **Location.** Everything is in my scratch folder, which is not durable: /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-Ib/agentD.
- **My scripts:** `dlib.py`, `d2_run.py`, `d2_counter.py`, `d4_classify.py`.
- **Outputs:** `d2_run.out`, `d2_counter.out`, `d4_classify.out`.
  - In `d2_run.out` the construction counts are under `H3` and `cycle`. The keys `h3` and `cyc` are unused leftovers.
- **Lean:** `CheckD.lean` and `CheckD.out`.
- **Copies:** of N's scripts and M's evaluator, with reruns `*.rerun` identical to N's outputs.
- **Records:** three #58 comments, fetched read-only as `rec_*.md`.
- Nothing is on a branch, in a PR, or on #58.

## 9. Slips
1. One `python3 -I -` run took its program from a heredoc instead of a script file. It patched my own `dlib.py`, from my folder.
2. **My first T₁ check was incomplete.** For some pairs it checked the same direction twice. I caught it on the named examples, fixed `d2_run.py` and reran. The numbers above come from the corrected run.
3. The first `d4_classify.py` run crashed because I used the wrong canonical form. I fixed it and reran.
4. Reads of the c3-judgment-evidence worktree were `ls` and `cp` run from my own folder with absolute paths. Nothing was run or written there.
5. I made read-only `gh api` calls.
6. Nothing ran in the user's checkout. I made no worktree edits, no posts, and no contact with other agents, and wrote no Lean beyond the #check file.
