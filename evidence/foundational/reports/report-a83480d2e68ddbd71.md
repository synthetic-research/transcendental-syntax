# Final report of agent a83480d2e68ddbd71, relayed from the transcript; model output, not user text

## Verifier E report on H-PI (#58, C3)

**Bottom line.** Realisability is false, and so is the conclusion. The identity at ⊢ X, X^⊥ fails some relocated test under both all-compound assignments. More generally, no object passes H-PI on any nonempty sequent [hand]. So for Γ ≠ [] H-PI's set of inhabited grades is ∅, not {(0, 0)}. If Γ = [] is admitted, the ray-less star passes, and the set is {(−2, 0)}. H-PI is therefore a failed candidate: P_inst stays Open and no switch rule fires (§12.4). The fault is in L1: its bijection does not preserve saturation for every test. Necessity is not affected, because it only uses covering tests.

| Item | Verdict |
|---|---|
| L1 | **Refuted as stated.** It holds only for "balanced" tests (below), which include the covering adapted tests. |
| L2 | **Confirmed**, with one wording gap. |
| L3 | **Confirmed.** |
| Necessity | **Confirmed for Γ ≠ []**, which should be stated as a hypothesis. |
| Realisability | **Refuted.** |
| Conclusion | **Refuted.** |

### 1. Counterexample to Realisability and to L1
**Setup.**
- Γ = ⊢ X₀, X₀^⊥, with sites a = (0,[]) and b = (1,[]). The identity is I = [+a(x), −b(x)].
- Take v′: X₀ ↦ X₀ ⅋ X₀, so X₀^⊥ ↦ X₀^⊥ ⊗ X₀^⊥.
- Take T′ = [−a·r(Y)] ⊎ [+b·l(Z₀), +b·r(Z₁)]. It has no ray at a·l.

**T′ is a test of Γ[v′].** [Lean main, scratch] `VerifierE.T'_placedTests` elaborates with only propext, Classical.choice and Quot.sound. The proof:
- `[−a·r]` is the pretensor of ∅ ∈ tests X₀ (`empty_mem_tests_atom`) with the one-ray test (`oneRay_test`), closed by `mem_neg_neg` twice;
- the second formula's test is its adapted test (`adaptedTest_mem_tests`).

**Relocated, I fails.** π_{v′}(T′) = [−a(m_r·Y)] ⊎ [+b(m_l·Z₀), +b(m_r·Z₁)]. Then I ⊎ π_{v′}(T′) has **no** correct saturated class, so SingleClass fails.
- Saturation means "no linkable free port", over every ray-injective extension, correct or not [Lean main: `rayInjectiveSaturated_iff_not_linkable`, RayInjectiveSaturation.lean:954; the doc of Execution.lean:313].
- [hand] Every copy of I must link both ports. Its a-port forces x = m_r·Y. Its b-port links one ray of the two-ray star, and correctness forces the r-ray.
- Each copy of the two-ray star has its l-port linkable, so that port must link some copy of I. That forces x = m_l·Z₀, which contradicts x = m_r·Y.
- A nonempty diagram contains a copy of I, hence a copy of the two-ray star, hence the contradiction.

[computed] The search finds 0 classes and never reaches its bound, so the count is exhaustive. The other assignment, v: X₀ ↦ ⊗ with T = join star ⊎ [+b·r(Z)], also gives 0 classes. That this T is a test is [hand].

**Why L1 breaks.** split_{v′}(I) ⊎ T′ is the η-expanded identity against T′, and it has exactly 1 class [computed].
- Relabelling copies is a bijection between the *correct* diagrams on both sides, and correctness transfers (x ↦ m_d·x).
- Saturation transfers only one way: saturated after relocation implies saturated after splitting.
- Here the split class has σ_l with a free a·l port. After relocation the same port is linkable to the ray on side r. That extension is incorrect, but it still counts against saturation.
- In general, L1 holds exactly when T is **balanced**: for every leaf ℓ that Φ holds, T has a test-sign ray at ℓ·l iff it has one at ℓ·r. For arbitrary T, L1 only injects the relocated classes into the split classes.
- The caveat "an untouched star gives one class instead of two" must also cover half-touched stars, which only occur when T is unbalanced.

### 2. No object passes on a nonempty sequent [hand]
**Pendant lemma [hand].** Removing a non-root one-ray star τ₀ from a generic adapted test of a formula C gives another test of C.
- Every member of C holds τ₀'s leaf. Otherwise {τ₀} would be a class next to the class through the root star; that second diagram is correct because adapted tests have one variable per ray, and the member has no internal links.
- Adding or deleting τ₀-leaves is then a bijection of classes.

**The argument.**
1. Let Φ be any object, and pick a leaf ℓ held by a star σ.
2. Choose v so that ℓ's node becomes a ⅋, and a switching ϕ that keeps the right premise there. Then τ₀ = [ts ℓ·l(X)] is a separate one-ray star.
3. If Φ fails π_v(T_ϕ), we are done. Otherwise L2 makes Φ one-variable, and L1 (covering case) with L3 makes split ⊎ T_ϕ a connected solved tree. In it, τ₀ is a leaf hanging off σ_l.
4. Let T′ = T_ϕ − τ₀; it is a test by the pendant lemma. split ⊎ T′ is still a connected solved tree, so its unique class contains σ_l with a free ℓ·l port.
5. Every correct saturated diagram of Φ ⊎ π_v(T′) maps to that class. So it contains a copy of σ on side l whose ℓ-port is free but linkable to (ℓ, r). That diagram is not saturated, so Φ ⊎ π_v(T′) has 0 classes.

**Computed instances** (exhaustive, bound never reached):
- the proof net at ⊢ X, Y, X^⊥ ⊗ X₁^⊥ (all 4 assignments) and the identity at ⊢ X ⅋ X^⊥ (both assignments);
- each passes every covering adapted test (1 class, equal to split), and fails every test with a one-ray star removed (0 classes, against 1 for split);
- one of these tests is Lean-checked as a placed test: `VerifierE3.T_placedTests`.

**At ⊢ X, X^⊥ specifically**, the only objects are I and U = [+a(x), −b(y)], up to plain padding. This follows from member_count (s + m = 1) and TestSide.free with variable payloads. Both fail [computed].

**Γ = [].** The ray-less star passes [Lean main: `emptyStar_mem_sequent_nil`; scratch `emptyStar_passes`]. Its grade is listDefect [] = −2, with charge 0.

### 3. Per item
- **L1, premises that do hold** [Lean main]:
  - no internal links: `placed_testSide` gives TestSide.free, which with variable payloads excludes both signs at one site;
  - at most one member-sign ray per leaf: `placed_memberSign_unique`;
  - wrong-sign rays never meet relocated tests: `placedTests_no_negativeRay` on Γ[v] and `placed_no_negativeRay_of_placedSign`.
- **L1, your questions** [hand]:
  - Ground, distinct markers and an injective dot rule out links between test rays from different sides. They also force each copy onto one side in a correct diagram.
  - No depth issue arises: with bare-variable payloads, the top marker of each relocated payload decides the side.
  - Test stars can be reused. U's classes use the one-ray test star [+b(m_l·X)] twice [computed]. The relabelling maps test copies to test copies, so reuse does not break the bijection. When split ⊎ T is a tree, no reuse occurs at all.
- **L2:**
  - The wording gap: "each with a site ray" must read "each with a **member-sign** site ray". A variable used only by wrong-sign rays at a missing negative leaf never links.
  - After relocation the equations are x = m_d·X, not variable = variable. They are still solvable.
  - The two lifts are different classes: the test star at ℓ₁·l occurs once in each, and its partner copy sends its other variable class to ℓ₃·l in one lift and to ℓ₃·r in the other.
  - [computed] For the fused star, the standard and the mixed lift appear for all 4 assignments (bound 9). Both contain a cycle, so `not_finiteClasses_of_onCycle` (CyclicCovers:711, which has no partner hypothesis) applies too. The lone-leaf star gives ≥2 classes (v = ⊗) and 4 (v = ⅋). U gives 4 classes.
- **L3:**
  - The cited lemmas live under `RawConstellation.AtMostOnePartner.*` (ExecutionLinkPaths:336, :1397). They need AtMostOnePartner, SupportBelow and LinksSolvedBySubstitutions. All three hold for split ⊎ adapted test under L1's premises [hand].
  - Vertices are 2s + n′ − k⊗′ and edges are n′ − 2m.
  - L3's s and m match member_count's: s is starCount (members have no ray-less star, by `placed_holdsSite`), and m is missingCount.
- **Necessity:** sound for Γ ≠ []. member_count needs Θ ≠ [], and the "no ray-less star" step fails at Γ = []. The copying star passes v = ⊗ (1 class) and fails v = ⅋: 1 class up to 11 vertices, 2 at 12 (a cyclic cover). That is the FiniteClasses failure the count predicts.

### 4. The script model (simplified)
**Execution model:**
- Terms have constants m_l, m_r and a binary dot. Two rays are dual when their signs are opposite, their sites equal and their payloads unify with variables kept apart.
- A diagram is a connected port graph whose vertices are labelled by stars (copies allowed). It is ray-injective and has no edge from a port to itself.
- Correct means joint unification with one variable scope per vertex. Saturated means no free port with a dual partner anywhere in the constellation, which is the `iff_not_linkable` form.
- Classes are taken up to label- and port-preserving isomorphism, using a BFS canonical form.

**Tests:**
- generic adapted tests for every switching: one fresh variable per ray, joins at ⊗, unions at ⅋;
- the same tests with one one-ray star removed.

**Bound:** a maximum vertex count. When the bound is not reached, the count is exhaustive, because the search links the first open port in every possible way and prunes incorrect partial diagrams, so it would reach any correct saturated diagram. When the bound is reached, counts are lower bounds; I give the bound, and every such case still fails because ≥2 classes, or a growing number, were found.

### 5. Possible repairs (not verified; each is a new candidate)
- **Balanced tests only.** Then L1 holds and I passes through η-expansion membership; necessity is unchanged. But the test family is defined through the relocation's pairing of sub-sites, and the M2 requirement of independently defined tests should be judged.
- **Saturation among correct diagrams only.** This changes the library's execution, which contradicts R₀.

Separately, on "keeps one-class trees": the classes are tree-shaped diagrams, but the dependency multigraph of Φ ⊎ π_v(T) has parallel links. The review should say which of the two the switch rule means.

### Files
- evidence/foundational/agentE/r0diagrams.py
- evidence/foundational/agentE/hpi_check.py (atomic cases; run as `python3 -I hpi_check.py <bound> <cases>`)
- evidence/foundational/agentE/hpi_general.py (compound sequents)
- evidence/foundational/agentE/Checks1.lean (`#check` and `#print` of the cited lemmas)
- evidence/foundational/agentE/Checks2.lean (`T'_placedTests`, `Ta_rays`, `identity_ray_linkable`)
- evidence/foundational/agentE/Checks3.lean (`emptyStar_passes`, `listDefect_nil`, `T_placedTests`)

### Slips
1. One helper run that rewrote my own scratch script (hpi_check.py) used `python3 -` without `-I`. It ran in the scratch directory.
2. The first elaboration of Checks3.lean failed on a wrong named argument, and Lean's error recovery listed sorryAx for that declaration. I fixed it and re-ran with only standard axioms. A grep before every run confirmed the scratch files never contained sorry, native_decide, decide or axiom.
3. I created the scratch directory with a command that started `cd <scratchpad root>`, as the brief instructed.

No command ran in the user's checkout, there were no GitHub writes, and nothing in next-main was built or edited; it was used only for `lake env lean` on the scratch files.
