# Final report of agent D (M4), relayed from the transcript; model output, not user text

M4 final report (agent D): the D2 note covering (a), (b) and (c), the status of P_inst and P_basis, the result lists, and my slips.

Method: by hand and reading only. Lean was used for #check/#print in one scratch file, through lake env lean on next-main (1ac0ee3), with no build.
Sources:
- TS IV, the author PDF dated 24 January 2022 (renders of pp. 10–12 checked);
- TS I, revised 25 June 2016;
- RST, arXiv 2411.17486v1;
- docs/rst-theorem-z.md;
- the phase report, the plan (7194262616) and review 18 (7194465397).
B's and C's relays are folded in with their own labels.

## Summary
1. **Theorem A.** No constellation is orthogonal to itself in 𝒰ᵒ_L. So there is no self-dual located behaviour:
   - literally;
   - up to any equivalence that preserves orthogonality (including ~E and observational equivalence);
   - up to odd-order automorphisms, the global polarity flip, or any sign-preserving involutive relocation.

   These are refuted relative to the class "located pre-behaviours under the one-class pole".
2. **What blocks TS I's mechanism in the model** is H3 together with the location discipline: one stable site per leaf, in formulaSites. H4's link rule is not the obstacle, because it admits payloads such as l·x. This corrects item (b) of B's list.
3. **A reuse regime R₀** keeps the library's execution and drops AtMostOnePartner.
   - Against TS I's ordeals, the one-star identity has exactly one class, whose diagram is the η-expansion [hand].
   - Against unrestricted tests, the one-star identity and the η-expansion are separated in both directions, by explicit tests [hand].
   - What survives: one class and a tree diagram, the count on unfoldings, and F2/F3 on unfoldings. What fails: OneClassTree, and the count on folded objects.
4. **P_inst.**
   - Refuted for the class "H3 kept, members unchanged" (C1).
   - Realised in the hybrid regime H-PI: reuse below leaf sites, payload sub-addressing, and typed self-substitution X_i ↦ X_i∘X_i. Its inhabited grades are exactly {(0,0)}. Necessity and realisability are proved by hand through lemmas L1–L3.
   - **Status: Established [hand] for H-PI, pending your check of L1–L3.** "Keeps one-class trees" holds only on unfoldings. H-PI needs no フ.
5. **P_basis.**
   - Refuted relative to PB-H3: H3 kept, members unchanged, any family of one-site bases under which the binary identity survives, and one-class-tree unions. The lone-leaf star survives whenever the identity does (C2).
   - Open beyond H3. Under reuse, the one-class pole kills multi-variable stars (the L2 mechanism).

## 1. (a) A self-dual located behaviour

### 1.1 The notions
- **N1 (primary): literal.** neg L A = A. This is the notion that matters because the model interprets duality at one address: interp_dual gives ⟦C^⊥⟧_w = ¬_w⟦C⟧_w. So "X := フ, ∼X := フ" is consistent with the model only if ⟦フ⟧_w = ¬_w⟦フ⟧_w.
- **N2: up to an automorphism.** γA = neg L A, where γ is an orthogonality-preserving bijection induced by a colour automorphism of L: a site permutation ρ (a sign-preserving relocation) and/or polarity flips.
- **N3: up to an equivalence.** A and neg L A share a member up to ≈, where ≈ refines "same orthogonal in 𝒰ᵒ_L".
- **N4: up to isomorphism.** Arrows both ways between A and A^⊥ in a reference row.

### 1.2 The source
- p. 10: "the self-dual behaviours フ = ∼フ and ヲ = ∼ヲ are true" [reading, render checked].
- pp. 11–12: "up to linear equivalence, there are only two atoms … Both are provable, self-dual and inequivalent" [reading, renders checked].
- p. 14 (§4.1): Def 6 gives |フ| = 1, and "∼フn ≡ フ2−n", whose case n = 1 is ∼フ ≡ フ [reading]. My check-in said p. 13; that was wrong.
- TS IV gives no design for フ and no concrete orthogonality: §1.5, p. 3, says only "a design of a certain form". Whether its "=" means equality or "≡" is unresolved [reading; B concurs].
- From B [hand, B's]: フ's only design shape is a singleton cell, of degree −1. (S1) excludes singleton cells, and the sign-tested sector has d ≥ 0, so no sign-tested analogue of フ can have Girard's provability profile.

### 1.3 Theorem A [hand; every premise is in Lean main]
**Statement.** For every L and Φ: ¬ Orthogonal L Φ Φ.

**Premises.**
- `Orthogonal L X Y := Universe L (X ⊎ Y) ∧ (X ⊎ Y).SingleClass selectStable` (Core:598).
- `Universe := linearBase ∧ Located` (Core:592), where `linearBase = LinearConstellations selectStable`: bounded support, AtMostOnePartner and FiniteClasses (LinearLocated:420).
- AtMostOnePartner (LinearLocated:115) is stated with `Dual S r.value s.value`, and `Dual` (RayDuality:66) is a relation on two terms. So duality depends only on ray values.
- `RawConstellation.rayRef_disjointUnion` (LinearAssociativity:939): the union's ray at (k, t) is that of the k/2-th star of the left or right operand, by the parity of k, with its value unchanged.
- `dual_located` (Core:449): dual rays have opposite signs, so no ray is dual to itself.

**Proof.** Let U = Φ ⊎ Φ.
- Case 1 uses AtMostOnePartner, the first half of H3's pole. Suppose Φ has dual rays x at (k, p) and y at (k', p'). Then the ray of U at (2k, p) has two partners, at (2k', p') and at (2k'+1, p'). So U is not in the linear base.
- Case 2 uses exactly one class, the second half. Suppose Φ has no dual pair; then neither has U. `singleClass_iff_of_noLink` (ExecutionLinkPaths:403; its bound comes from the linear base) asks U for exactly one occurrence. But every star k of Φ gives two occurrences, 2k ≠ 2k+1, and an empty Φ gives none. ∎

**Corollaries.**
- **A1 (N1).** neg L A ≠ A for every A. If A = ∅, then neg L ∅ = 𝒰ᵒ_L, which contains ∅ (empty_universe). Otherwise any Φ ∈ A would be orthogonal to itself.
- **A2 (N3).** If Φ ∈ A and Φ' ∈ neg L A, then Φ ⊥ Φ'. So {Φ}^⊥ = {Φ'}^⊥ would give Φ' ⊥ Φ'.
  - This covers ~E: orthogonal_erasePlain_iff with Orthogonal.of_equiv.
  - It also covers observational and contextual equivalence.

### 1.4 N2 [hand]
**(i) Odd order.**
- Hypothesis: γ preserves Universe L and Orthogonal L. Site permutations of L do, because relocation transports Dual (dual_siteRay_iff), diagrams, correctness and saturation.
- Then γ(neg L A) = neg L (γA). From γA = neg L A we get A = neg L(γ⁻¹A), so A = A^⊥⊥ by neg_neg_neg. That is a consequence, not an extra hypothesis.
- So γ^(2j)A = A and γ^(2j+1)A = neg L A. If γ^m = id with m odd, then A = neg L A, which A1 excludes.

**(ii) The global polarity flip f.**
- A site ray r at (k, p) is dual to f(r) at (2k+1, p) in U = X ⊎ fX, by dual_siteRay_iff (same payload). By AtMostOnePartner that is r's only partner. So neither half has internal links, and the only cross links are r–f(r).
- A star of X with two site rays gives a diagram on {2k, 2k+1} with two parallel edges. It is correct (one assignment solves both edges, since f keeps payloads), ray-injective and saturated. By RawConstellation.not_finiteClasses_of_onCycle (CyclicCovers:711), FiniteClasses then fails. So such a star is excluded by a cycle, through the linear base's finiteness, not by the class count.
- So U's links form a matching. Ray-injectivity forbids a second copy of any star in a diagram, so the classes are the components. One class means X is one star with exactly one site ray.
- Hence every Φ in A is one-class alone, so ∅ ∈ neg L A = f(A). Then ∅ ∈ A, and ∅ ⊥ ∅ contradicts Theorem A. (A ≠ ∅ as in A1.)

**(iii) A sign-preserving involution ρ: no hypothesis needed.** For every X, ¬Orthogonal L X (ρX).
- The unique class's diagram is connected (PresentedDiagram.connected, Diagrams:354). It has no edge on a cycle (not_finiteClasses_of_onCycle). So it is a finite tree.
- σ, which swaps the two halves and relocates by ρ, maps U onto itself and permutes classes. Uniqueness then gives a tree automorphism φ that covers σ.
- Centre theorem [classical; proof: deleting all leaves commutes with automorphisms, so iterate]: φ fixes a vertex or inverts an edge.
  - A fixed vertex is impossible: σ moves every occurrence.
  - An inverted edge must join (u, p) to (φu, p), so the ray at φu is ρ of the ray at u. It has the same sign, so it is not dual (dual_located).
- This argument fails for f, where an inverted edge does join dual rays; that is why (ii) is separate.

**(iv) Open:** relocations of even order ≥ 4, and mixed automorphisms.

### 1.5 N4 (sign-tested row: sign-tested members of nonempty apart placements, which are G-nets up to ~E by A1)
**Claim.** No formula A has sign-tested members on both ⊢ A, A and ⊢ A^⊥, A^⊥.

**Proof.**
- The two defects are 2(k⅋ − k⊗) and 2(k⊗ − k⅋). signTestedAt_nonneg (DefectGrading:297) [Lean main] makes both ≥ 0, so k⊗ = k⅋ and n is odd.
- Then ‖q(A)‖₁ is odd, so ‖q(A,A)‖₁ ≥ 2 > 0 = δ. This contradicts ‖q‖₁ ≤ δ:
  - chargeNorm_le_defect [Lean research, profiles branch a7993fc, Probe/PolycategoryCharge.lean:313; read, not elaborated];
  - by hand: each block's polar pair cancels, and its other e−2 entries give at most e−2, with δ = Σ(e−2) by defect_eq_starSum.
- Compare not_signTested_both [Lean main]. Girard's フ and ∼フ are both "true".
- **Broad member sector: Open.** ⊢ X, X is inhabited by [+ℓ₁(x), +ℓ₂(y)]. Its composite with the two-negative star is an unshared wire, which is not the identity up to ~ps; up to ~E it is unsettled.

### 1.6 Candidate changes: the obstruction each removes, and what it costs
**C-a1: a permissive pole, with truth moved to a separate criterion.** Examples are IndexedBehaviours' base pole (X ⊎ Y ∈ 𝒰_L) or ⊥^fin; the truth criterion would be TS IV's weight (§3.3, p. 10).
- It removes Theorem A's case 2: self-dual behaviours then exist. 𝒰_∅ is one (negAt_none [Lean main]), and so are the all-positive constellations at a site [hand].
- But these are inert. 𝒰_∅ ⊗ 𝒰_∅ = 𝒰_∅ = 𝒰_∅ ⅋ 𝒰_∅ (tensorAt_unitAt, parAt_unitAt [Lean main]), which collapses フ0 and フ2. Whether a non-inert one exists is Open.

What the one-class pole carries now, and what happens to each item under C-a1:

| Item | Under C-a1 |
|---|---|
| E1, the cell count (member_count via placed_starPartition_orth) | Moves into the truth criterion; it is no longer emergent |
| O1's exclusion of MIX on members (genericPairAt_not_par) | Lost: MIX holds (tensorAt_subset_parAt [Lean main]) unless c = 1 is moved into truth |
| Theorem E's tree hypothesis (T) | Moves: it was supplied by placed_test_oneClassTree. Theorem E survives as an abstract theorem [Lean research] |
| E5's closure argument (exists_good_star; polar_free_pair needs forests) | Lost as proved. Re-proof for the truth criterion is Open; Girard's weight is cut-stable [reading, TS IV pp. 10–11] |
| Theorem A | Removed, which is the point |

**C-a2: a unicyclic pole, (c, β₁) = (1, 1)** [hand, C's].
- Self-orthogonal partitions are then the binary P whose union with φP is one alternating cycle; literally, only {{x, y}}.
- Costs: it is not closed under composition, it has no units, and at δ = 0 it forces E = 2, so nothing accepted is binary.
- Stellar caveat [Lean main]: a cycle in a correct saturated diagram yields infinitely many classes (not_finiteClasses_of_onCycle). So this pole cannot be "exactly one class" of the library's execution; it must be stated on the link graph, or with an execution that does not unfold cycles.
- Weighed against C-a1: C-a1 keeps units and composition but turns E1, O1, (T) and E5 from emergent into selected or lost. C-a2 keeps a pole-level count but loses closure, units and binarity at δ = 0. Neither gives a non-degenerate フ.

**C-a3: self-substitution instead of フ** (§3, H-PI). It removes the need for フ.

## 2. (b) Star reuse and payload addressing

### 2.1 What blocks TS I's mechanism in the model
TS I [reading]: stars may be reused, and diagrams are trees (§2.3, p. 8). The identity vehicle is ⟦p_A(x), p_∼A(x)⟧, relocated by l·x and r·x (§3.2, p. 10). Ordeals react to it as to its η-expansion (§3.3, p. 10). Cancelling ordeals: §4.1, pp. 11–12.

In the model:
- **Reuse** is excluded by H3: TreeComponent.vertex_injective, and FiniteClasses with cyclic covers.
- **Payload sub-addressing** is within H4's letter: LocatedRay (Core:434) allows any plain t, and l·x = dot (branchTerm left) x is plain. It is excluded by formulaSites (LocatedOneClassSoundness:339), which gives leaf sites only. That is P3/H2, not H4.

### 2.2 B1: the model as it stands [hand, from Lean main]
- A star holding all leaves of ⊢ A, A^⊥ is a member iff A is atomic. member_count gives 1 + 0 = k⊗(A) + k⅋(A) + 1 = n.
- A ray at a compound root is not Located, because the root is not among the formula's sites.

### 2.3 The reuse regime R₀
- The library's execution, unchanged.
- X ⊥₀ Y iff X ⊎ Y has bounded support, FiniteClasses and SingleClass. This is H3's pole without AtMostOnePartner.
- Roots are sites, and sub-formulas are payload prefixes.
- TS I's q-colours become extra sites, and uncoloured rays become padding.

### 2.4 B2 [hand]
**Claim.** For compound A and any switching ordeal S, I = [+a(x), +b(x)] has I ⊥₀ S, with one class whose diagram is the η-expansion.

**Proof.**
- Every q-port has exactly one dual ray, and every leaf p-premise has I as its only partner. A fresh copy can always be added, so a saturated diagram links every coloured port.
- By ray-injectivity, copy numbers are constant along q-links and I-links, say N.
- Then V − E = N·(V₁ − E₁) = N, where (V₁, E₁) is the η-world, a tree by correctness. Connectedness forces N = 1, and with N = 1 every link is forced. ∎

### 2.5 B3: unrestricted tests separate I and η [hand]
- **Against I, for η.** Take T_ED = S, with the a-conclusion star extended by +g(x), together with E = [−g(y), −a(c)] and D = [+a(c)], where c is ground and not of the form l·_ or r·_.
  - η ⊎ T_ED has one class.
  - I ⊎ T_ED has two: the world with E–D, and the world with E–I_c, where the ray +b(c) of I_c has no partner.
- **Against η, for I.** Take T'' = [−a(z)] ⊎ [−b(w)], the generic pair of TS IV A.1 (p. 23).
  - I ⊎ T'' is a three-star tree, one class.
  - η ⊎ T'' has two classes, through E_l and through E_r.

### 2.6 B4
- OneClassTree fails for I ⊎ S: there are several partners, and the dependency graph has a cycle.
- What survives is one class with a tree diagram on copies.
- The count fails for the folded I (1 ≠ n) and holds per class, with copies counted [hand].

### 2.7 B5: block fusion (the five entries of row G)
Unfolding into blocks restores "each leaf held once", the premise behind F2 (EndsNodup, from Apart (Below w) (Below v)) and F3. Each copy is sided, and a repeated copy is excluded by vertex_injective. This holds on unfoldings only; on folded objects, Apart fails.

| Entry | Result for a reuse variant |
|---|---|
| 1. Well-definedness (fuse_congr) | Holds for any equality that refines "same unfolding"; Open in general |
| 2. Closure (fuseBlocks_gnet) | The result is an unfolded G-net. Whether G-nets remain members once multi-partner tests exist (B3's T'') is Open |
| 3. Identities (F6) | η stays a unit. The folded I is not one in R₀: I∘I = η ≉ I |
| 4. Associativity | Holds on unfoldings [hand] |
| 5. Agreement (netCompP_eq_netCompE, fuseBlocks_presents_comp) | Needs a new C = E for reuse; isFusion_decode assumes no reuse. Open |

### 2.8 Answer to (b)
Yes: H3 can be relaxed, and payloads used as addresses. The cost:
- trees, the count and F2/F3 survive only on unfoldings;
- the folded and η identities become observationally distinct unless tests are restricted to the formula's own leaves.

## 3. (c) P_inst and P_basis

### 3.1 P_inst
It is posed for instantiation of atoms in nets (TS IV §3.5, p. 12). Grades of k-ary stars are our hypothesis, not Girard's [B, concurred].

**C1 (an impossibility over a stated class)** [hand]. The class:
- members unchanged;
- unions required to lie in 𝒰ᵒ (H3);
- position by position: at each sub-position, the test has a ray dual to the member's ray at the leaf.

Then every member holding a leaf fails, because its ray has two partners. Every member of a (0,0) sequent holds a leaf (s + m = n/2, with m ≤ n). So the inhabited grades are ∅. **Refuted relative to this class.**

**I3 (calibration; static).** Split each star into σ_l and σ_r, and test split_v(Φ) in the model.
- Grades {(0,0)} follow from member_count at Γ and at Γ[v], with realisability by the η-expanded identity [hand].
- The substitution is presupposed. By report §7.2 it is not interaction, so I3 does not count; it shows that the count does all the grade work once the split is given.

**H-PI (the realisation)** [hand]. Definition:
- **Objects:** model members of ⊢ Γ with variable payloads (G-nets qualify: gStar, GeneralisedAxioms:194).
- **Instantiation:** for each all-compound v, X_i ↦ X_i∘X_i, a typed self-substitution with no フ.
- **Tests:** every T ∈ placedTests(Γ[v]), relocated by π_v: a ray ±(ℓ·d)(u) becomes ±ℓ(m_d·u). The side markers m_d are ground, and unify with no indexTerm and not with each other.
- **Pass:** Φ ⊎ π_v(T) has bounded support, FiniteClasses and SingleClass.

The three lemmas:
- **L1.** Assume Φ holds each leaf at most once (every member does: the generic adapted test (Completeness:179) has a ray at every leaf) and has no internal links.
  - A copy of a one-variable star links only π_v(T), and wholly at one side.
  - Relabelling copies as σ_d is a bijection of diagrams preserving ray-injectivity, correctness (dot is injective) and saturation.
  - So the classes are those of split_v(Φ) ⊎ T, except that an untouched star gives one class here instead of two.
- **L2.** A star with two variable classes, each with a site ray, fails against the covering test placedAdaptedTest ϕ (Completeness:260).
  - The standard lift (l,l),(r,r) and the mixed lift (l,r),(r,l) are both correct (all equations are variable = variable), ray-injective and saturated.
  - Their components are non-isomorphic. If either has a cycle, FiniteClasses fails.
- **L3.** Let T be the adapted test: one ray per leaf, payload X, the test sign, and n′ − k⊗′ stars.
  - If split ⊎ T is one class, it is a tree, by dependencyAcyclic_of_singleClass_of_diagramsCorrect and linkReach_of_singleClass_of_linksSolvedBySubstitutions.
  - So 2s + (n′ − k⊗′) − 1 = n′ − 2m.

**Necessity.**
1. A passing Φ is one-variable (L2) and has no ray-less star.
2. L1 and L3 give 2(s + m) = k⊗(Γ[v]) + 1, while member_count gives s + m = k⊗ + 1. So t(v) = k⊗ + 1 for every v, where t(v) = Σ_i (v_i = ⊗ ? p_i : m_i).
3. Flipping one v_i then gives charge 0, and n = 2(k⊗ + 1) gives δ = 0.

**Realisability.**
- At ⊢ X_i, X_i^⊥, take I = [+(0,[])(X), −(1,[])(X)].
- Every test of Γ[v] reaches I's star, since tests of its ⊗-side must link both sub-leaves. So L1 applies.
- split_v(I) is the η-expanded identity, a member.

**Result: the inhabited grades are exactly {(0,0)}.**

Further, as a sketch [hand]:
- Through L1 and treeCondition_iff_correct, §11.3's steps 3–5 transfer: unary and non-dual links die, and L2 kills unshared wires. So H-PI selects shared binary dual links without the sign test.
- Same-atom typing is still presupposed (P2). The untyped variant H-PI⁰ is Open: it needs member_count for untyped bases.

**Classification.** At the grade level, a characterisation over the stated domain. Relative to P1 and P2, (Z) and charge 0 emerge: by inspection, the definitions of H-PI's conditions mention no degree, charge, binarity or duality.

**What H-PI uses, against B's (a)–(d).** It uses (a) reuse and (b) payload sub-addressing. It does not need (c), a second pole. For (d), FiniteClasses with cyclic covers plays the role of the clause against self-chaining.

**Caveats.**
1. Unions are one class with a tree diagram, and their unfoldings are OneClassTrees; the union itself is not, since AtMostOnePartner fails by design.
2. Typed member payloads (i·x) fail. That is a presentation dependence, which markers placed inside the type would remove.
3. H-PI changes the substrate, which the plan allows for M4.

### 3.2 P_basis
**Classes of bases** (per B, checked against rst-theorem-z §2 and §7):
- "exact" is our term (Rem 89–90, pp. 14–15);
- basis 1 is approximable but not exact;
- B_c and B⟨⅋⟩ are exact;
- RST's grade result is for basis 1 together with every orientation basis;
- "every basis" includes the empty basis, which makes it vacuous.

In our model every basis is exact by construction (tests_dual).

**C2 (an impossibility over PB-H3)** [hand]. The class PB-H3:
- H3 kept, members unchanged;
- any family 𝔅 of one-site bases under which the binary identity survives;
- one-class-tree unions.

Claims:
- (i) If the fused star survives 𝔅, so does the identity: remove the y-subtrees.
- (ii) If the identity survives 𝔅, so does the lone-leaf star Λ = [+a(X), −b(X), +c(Y)].
  - Relocate T_c to the site a. The one-class tree I ⊎ T_c′ ⊎ T_b forces two cases.
  - (α) T_c = ∅. Then Λ's extra ray has no partner, and the union has the same diagrams as before.
  - (β) T_c has exactly one negative ray r, with no internal partner, and T_c alone is a one-class tree. Gluing it by the edge +c(Y)–r gives an acyclic, connected, solvable union, one class by singleClass_of_solvedTreeBySubstitutions and finiteClasses_of_linksSolvedBySubstitutions.

So the grade (1,1) is inhabited whenever the identity survives, and the prediction at the two test sequents fails for every 𝔅. **Refuted relative to PB-H3.**

The mechanism: under H3 a link star copies one ray per leaf, and against one-ray bases a lone ray is always satisfiable. RST's B⟨⅋⟩ (Rem 86, p. 14) interprets an atom with two ports.

**Beyond H3** [hypothesis, supported by L2]: reuse with the one-class pole kills multi-variable stars by re-pairing their copies, so the predicted profile is again {(0,0)}. A realisation of P_basis would need:
- copycat;
- a pole that tolerates non-unique success (as in RST's Def 42, footnote 8, p. 10);
- a way for a star to split its ports, as RST's (⅋/✠) rule does (Fig. 4, p. 6).

This is Open.

**§11.7's hypothesis, updated.** B found that RST's existential choice is needed already for ✠2 [computed, B's], so it is not specific to fused daimons. What distinguishes ✠4 is existential success together with splitting and Rem 90's absorption of pairs (p. 15). In stellar terms, the pole's quantifier, exactly one class against some successful class, separates H-PI's outcome from a basis-like one [hypothesis].

### 3.3 Statuses
- **P_inst:** Established [hand] for H-PI, pending your check and your ruling on caveat 1; Refuted relative to C1's class.
- **P_basis:** Refuted relative to PB-H3; Open beyond H3.
- **Switch rules (§12.4):**
  - If H-PI is accepted, exactly one hypothesis is Established: follow P_inst's consequence, under which (Z) becomes derivable.
  - Otherwise the milestone is inconclusive for D2.

## 4. Results by status
**Established** [hand; each premise cited]:
- Theorem A, A1 and A2;
- N2 (i)–(iii);
- N4 for formulas in the sign-tested row;
- B1–B4;
- the B5 analysis;
- C1;
- C2;
- I3;
- H-PI's grade profile, with L1–L3 (pending check).

**Refuted (relative to the classes stated):**
- self-duality N1, N3 and N2 (odd order, global flip, involutions) in 𝒰ᵒ under one-class orthogonality;
- N4 for formulas, sign-tested;
- P_inst for C1's class;
- P_basis for PB-H3.

**Open:**
- N2 for other automorphisms;
- N4 in the broad sector;
- a non-inert self-dual behaviour under the base pole;
- B5's entries 1, 2 and 5;
- H-PI⁰;
- the arrow-level characterisation of H-PI (sketch only);
- P_basis beyond H3.

**Inconclusive:**
- Whether H-PI meets the trigger's "keeps one-class trees": a review decision.
- Whether "Orthogonal ⟹ one-class tree" holds for arbitrary bases. A component with an unsolvable cycle may contribute no class [hypothesis]; this is why C2 assumes the tree.

## 5. Slips
1. I saved the bodies of comments 7194262616 and 7194465397 (fetched with gh api) directly in my scratch directory, not each in its own new empty directory. They were only read.
2. My check-in cited p. 13 for "∼フn ≡ フ2−n"; it is on p. 14.
3. My check-in stated N2 for involutions only under a tree hypothesis. That understated the result, which (iii) now proves in general.

Otherwise:
- Every command began with cd into next-main or my scratch directory, and nothing ran in the user's checkout.
- No GitHub writes and no Python.
- Each download (TS IV, TS I, RST) is in its own directory.
- Lean was used only for #check/#print.
