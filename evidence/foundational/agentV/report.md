# Final report of verifier V (adc21a4b49c22c82d), relayed from the transcript; model output, not user text

**Verifier V report: Theorem P (H-PI⚓), #58 C3**

## Bottom line
- **I could not refute Theorem P.** It holds as stated in R01. The same proof works in R11 [hand]. Theorem P survives.
- **One step of S's proof is false as worded.** Lemma T, with one constant c at every positive leaf, does not exclude (+,+) pairs of one atom. The theorem is unaffected, because 𝔗 also contains typed tests with distinct constants. Two repairs are below. The second makes typing unnecessary.
- **Scope.** Everything is relative to S's §1 regime: interpretation I, the strict anchored pole, H3 kept in the interpretation, variable payloads, Γ ≠ [], and R's choices 1–6.
- **The strongest statement I can prove [hand]:**
  - Theorem P as stated, in R01 and R11.
  - The pass set does not depend on how atom payloads are typed. Take any atomic superego that contains the generic wire [tλ(Z), ⚓] and lies inside Wu(λ), or Wg(λ) at a negative leaf. The pass set is still exactly the nets V_π, up to padding. This includes the one-element superego {generic wire}, so finite superegos (Girard §2.4.2) give the same theorem.
  - Necessity needs only generic tests: L2, then a local pair-selection lemma (P2, below), then Lemma S, then Lemma D. L3 and the grade count become corollaries.

## Verdicts

| Obligation | Verdict |
|---|---|
| 1. Balance (Lemmas 0, 0′, B, B4, G) | **Verified**, with two wording corrections; nothing is missing |
| 2. Relabelling (L1) | **Verified** |
| 3. Multiple variables (L2) | **Verified** |
| 4. Atomic typing (Lemma T, charge) | **Gap** in Lemma T's wording. Repaired; Verified after the repair |
| 5. Realisability (soundness) | **Verified** [hand + classical DR] |
| 6. The rest | **Verified**, with notes |

## 1. Balance — Verified
- **Lemma B [hand].** It is a syntactic induction.
  - A wire is one star with one test-sign site ray and ⚓.
  - Fusion merges the two root blocks. ⅋ and the sequent are disjoint unions that keep one root. Pruning removes ⚓. Stars are merged or pruned, never split.
  - Consequences:
    - each leaf is held once, with the test sign;
    - no two rays of a test share a site, so there are no internal links;
    - every star holds a site ray, and the petiole is regular;
    - the star count is |Λ| − k⊗;
    - the star partition is the set of components of the switching graph without axioms, and the petiole is the root block.
  - Sequent case: in DR the conclusions are separate nodes, which matches G_k + Σ G_j⁻.
  - The same holds for Γ[v], whose sub-leaves keep their literal's sign.
- **Lemma 0 [hand; computed].**
  - gen^⊥ = Wu and gen^⊥⊥ = Wg hold under R01's Def 8 (dogs), with H3. They also hold in R11, with roles in place of signs.
  - The step: H3 against [sλ(X)] allows at most one test-sign ray. Any unlinkable ray, extra site ray or plain-only star gives a second class, or a site ray in the residual. Def 3 puts the ray in the petiole.
  - **Wording correction:** the base must carry X_i's sign (+) at every leaf, including leaves of X_i^⊥. If "s" is read as the leaf's member sign, Lemma 0 gives Wg with sign − at a negative leaf, which contradicts §1. With X_i's sign, §1's assignment follows.
- **H3 is load-bearing exactly here** [hand; computed, vprobe2.py].
  - Without H3, gen^⊥ contains the one-star guardian [tλ(U₁), tλ(U₂), ⚓].
  - Its only class against [sλ(X)] uses two copies of the design star. That test holds λ twice.
  - So "H3 enters through Lemma 0" is right for balance. H3 is also used in Lemma G (B4), and U′ ∈ 𝒰 holds automatically. S's §1 lists both.
- **Lemma 0′ [hand]:** verified. The (⟹) direction uses the most general common instance i·(Yμ) and a ground c whose head differs.
- **Fidelity note [reading], not a gap.** Girard's Def 1 asks every ray of a star to use exactly the same variables. With choice 1 (ground ⚓), a Def 1 wire would need a ground payload, so no generic wire would exist. The regime therefore uses the library's stars, without Def 1's condition. Theorem P is relative to that.
- **Lemma G [hand + Lean main].**
  - The ⇒ direction is verified:
    - H3 rules out internal links, and allows at most one right-sign ray per leaf;
    - the generic side makes every diagram correct;
    - a cyclic component gives infinitely many classes (not_finiteClasses_of_onCycle);
    - when the graph is acyclic, classes are components: RawConstellation.AtMostOnePartner.classes_components_of_linksSolvedBySubstitutions (ExecutionLinkPaths.lean:297), with one substitution per star built from the private test variables;
    - the strict pole then forces one component, with every site ray linked.
  - The stated "iff" is imprecise in the ⇐ direction. A tree on stars does not give H3: two right-sign rays at one leaf can sit in different stars. S never uses ⇐.
- **B4 [hand]:** verified. V = s + n − k⊗ and E = n give s = k⊗ + 1.
- **Switchings [hand]:** every switching (each ⅋, and the root) is realised by a generic test. That is what Lemma D needs.

## 2. L1 — Verified [hand]
- **Links.** Each Φ-ray has exactly two partners (B at Γ[v], B4). There are no Φ–Φ links (one ray per leaf). There are no G–G links (same sign, or same role). U′ is H3.
- **Sides.** One-variable stars, ground m_l ≠ m_r and an injective dot force each Φ-vertex onto one side.
- **Correctness** transfers both ways: θ(x_v) = dot(m_d, θ′x_v).
- **Saturation.** Every site port is linkable in U and in U′, by B and B4. rayInjectiveSaturated_iff_not_linkable (RayInjectiveSaturation.lean:954) has no H3 hypothesis [Lean main].
- **Isomorphism classes** are preserved: labels and port positions determine sides, automorphisms included.
- **Residuals** are preserved.
- **Nothing falls outside the bijection.**
  - Every star of U and U′ holds a site ray, and every site ray has a partner, so no single-vertex diagram is saturated.
  - No star holds two dual rays, so there are no self-loops.
  - Every vertex of a diagram with an edge has a side.
- **Multiplicity.** Class counts are equal. "Each Φ-star used at most twice" holds only for passing objects, where U′ is one tree. In general it is false: covers of a cyclic component reuse stars. L1 does not need it.
- [computed] vl1.py ran 1,344 exhaustive class comparisons of U and U′ on 7 sequents, cyclic cases included, compared within the vertex bound. There were 0 mismatches.

## 3. L2 — Verified [hand]
- **(a)** Every cyclic component of U′₀ maps under S to a correct, ray-injective, saturated diagram of U with a cycle. not_finiteClasses_of_onCycle (CyclicCovers.lean:711) has no H3 hypothesis, and OnCycle covers parallel edges (:149) [Lean main].
- **(b)** Verified.
- **(c)** Swap all y-ports between v₀ and v₁. Then:
  - every port is still used once, and no pair of ports is joined twice;
  - each generic test variable occurs once, so correctness reduces to "each variable of each Φ-vertex stays on one side", which holds;
  - the component of v₀ is correct and saturated;
  - every label- and port-preserving isomorphism keeps a mixed vertex mixed, automorphisms included, and S(K) has no mixed vertex.

  So there are at least two classes.
- Three or more variables: swap one variable class. A variable repeated at several leaves changes nothing.
- [computed] Every object with a multi-variable star failed in every exhaustive run. For example, [+a(x), −b(y)] at ⊢ X, X^⊥ gets 4 classes in U against 1 in U′, as verifier E found.

## 4. Atomic typing — Gap, repaired
- **What holds [hand].**
  - The typed tests are in 𝔗.
  - They have the generic tests' dependency graph, because variable payloads unify with every test payload.
  - Varying v at one atom i gives the per-atom charge q_i = 0.
- **The gap [hand; computed, vprobe1.py].**
  - With one constant c, the equations x = i·c and x = i·c are solvable, so T does not exclude a (+,+) pair of one atom.
  - The charge count does not exclude it either, if a (−,−) pair of the same atom balances it.
  - Witness:
    - Γ = ⊢ X⊗X^⊥, X, X^⊥ and Φ₀ = [+0l(x), +1(x)] + [−0r(y), −2(y)].
    - Its linking is a DR tree for every switching, and q = 0. So Φ₀ ∈ Des(Γ) against the generic tests and the one-constant typed tests.
    - Φ₀ survives T as worded, and the charge count.
- **Φ₀ does not pass.** It fails the typed test with distinct constants (x = 0·c₁ and x = 0·c₂). It also fails at v(X₀) = ⊗, by a cycle. So the theorem stands.
- **Repair 1.** Use pairwise distinct ground constants c_λ at the positive leaves. These wires are in Wu.
  - T then excludes (+,+) pairs and pairs across two atoms.
  - The per-atom charge excludes (−,−) pairs.
  - Verified.
- **Repair 2: Lemma P2, local pair selection** [hand; computed, vcycle.py: 74 instances on 11 sequents, cyclic against every generic test].
  - Statement: let Φ ∈ Des(Γ) be one-variable. If a star σ holds two leaves λ, λ′ that are not {X_i, X_i^⊥} for one i, then Φ fails some test.
  - Choose v so that both leaves become ⊗:
    - two positive leaves X_i, X_j: v(i) = v(j) = ⊗;
    - two negative leaves: v(i) = v(j) = ⅋;
    - X_i and X_j^⊥ with i ≠ j: v(i) = ⊗ and v(j) = ⅋.
  - In every test of Γ[v], λ·l and λ·r share one star B, and λ′·l and λ′·r share one star B′. Stars are never split.
  - In U′, σ_l and σ_r both link B to B′. That is a 4-cycle if B ≠ B′, and a double edge if B = B′.
  - Against a generic test the cyclic component is a correct saturated diagram, so there are infinitely many classes. By L1, Φ fails.
  - Consequences:
    - every star of a passing object holds at most two leaves, since three literals include two of one polarity;
    - every binary star is a dual pair of one atom;
    - this is local and uses no typed test and no charge count.

## 5. Realisability — Verified [hand + DR]
- The dependency graph of V_π ⊎ G is G(P_π, Q_s), a tree by DR, whatever the payloads.
- Each axiom has two equations: x = u with u ~ i·Y, and x = u′ with u′ generalising i·Y. These have a common instance. The rays of a generated test have disjoint variables. So the system is solvable.
- split_v(V_π) = V_{π[v]}: substitute X_i := X_i∘X_i and η-expand, pairing l with l and r with r. The result is a cut-free MLL proof of ⊢ Γ[v].
- Then soundness at Γ[v], with L1, gives the pass. Typed and odd Wu/Wg payloads are covered.

## 6. The rest — Verified, with notes
- **Lemma S [hand].** {σ, π_v(K⁻)} is a class of U without ⚓, so no L1 is needed. It needs the strict pole.
- **Lemma A [hand + Lean main].** It is an immersion into a tree. The core is backed by classes_components_of_linksSolvedBySubstitutions.
- **Lemma D [hand + classical]:** DR and sequentialisation.
- **"Up to padding."** Implicit assumption: padding never uses ⚓'s reserved head. R's definitions say designs carry no anchor.
- **L3 and t(v) [hand]:** verified.
- **Where Γ ≠ [] is used:** in B4 and the count. At Γ = [] there are no tests, so everything passes vacuously.
- **Where variable payloads are used:** L1 (both partners, sides), L2, T and S.
- **Verifier E's counterexamples** all use tests outside 𝔗: a missing sub-leaf, and no ⚓. My model reproduces E's 0 classes on T′ [computed, vsanity.py].
- **R11:** no step differs. On B4-shaped objects, R01's links are exactly role cross-links.
- I did not check the closed variant I_cl.

## The pole
- S uses the strict pole throughout and needs it. It enters:
  - in Lemma 0, through second classes;
  - in Lemma G, where one class means one component (and hence in B4, L3 and D);
  - in L2 (b) and (c);
  - in Lemma S.
- No step uses the weak reading.
- Under the weak reading the theorem is false [hand]. MIX nets would pass, and so would [+a(x)] + [−b(y)] at ⊢ X, X^⊥.

## Where MIX nets and grouped stars fail
- **MIX nets** (DR-acyclic, c ≥ 2 components) fail at Des(Γ), against every test of Γ.
  - Each union has c acyclic, solvable components, so it has c classes.
  - Only "exactly one class" rejects them: the classes without the petiole are complete.
- **Grouped stars (one star holding several axiom pairs):**
  - **Merging stars of a connected net** (s ≤ k⊗) fails at Des(Γ), by B4: a cycle, or a second component.
  - **Merging the components of a MIX net, with one variable per pair** (s = k⊗ + 1; for example the fused pair at ⊢ X, X^⊥, X, X^⊥):
    - such an object is in Des(Γ);
    - it fails at every v, against every generic test of Γ[v], by L2;
    - at the fused pair the failure is case (a), a 4-cycle.
  - **With one shared variable:** it fails by P2 (two leaves of one polarity, or a pair across two atoms), or at Des(Γ) by distinct-constant typed tests.

## Evidence (finite checks: they can refute, not establish)
My own model, written independently of sat3.py and r0diagrams.py, is in evidence/foundational/agentV/. The files are vmodel.py, vformulas.py, vcheck.py, vl1.py, vprobe1.py, vprobe2.py, vcycle.py, vuntyped.py, vrand.py, vsanity.py and run_*.txt.
- **vcheck.py: the pass set equals the MLL nets on 19 sequents, with no soundness failure.**
  - It enumerates every star partition and variable partition, with member signs and variable payloads.
  - 13 sequents of 2–4 leaves are covered in full. 6 more (5 with 6 leaves, 1 with 4) are covered at star count k⊗ + 1.
  - Tests: every generated switching and root, with four payload families (generic, distinct-constant typed, two random Wu/Wg families).
- **vuntyped.py:** with untyped atomic superegos (generic wires only), the pass set is still the MLL nets on 15 sequents.
- **vrand.py:** random sampling (25 tests per v) on a 6-leaf and an 8-leaf sequent. All 14 nets pass, and the merged objects tried fail.

## Disclosures
- No command ran in the user's checkout.
- I made no worktree edits, no GitHub writes and no Lean runs. I made four read-only gh api calls; their output is in my folder.
- Five read-only commands began `cd S/next-phase || exit 1`: a subfolder of S, not S itself or my folder. They ran only ls, cat, sed -n, grep and wc.
- I edited my own scripts, in my folder, with inline Python (`python3 -` heredocs, one without -I). They touched only my own files.
- One command called /usr/bin/time, which does not exist. Nothing else ran in that command.