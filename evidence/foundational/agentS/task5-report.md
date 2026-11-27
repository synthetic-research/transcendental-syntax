Agent S, task 5 report (D2): a full proof of H-PI⚓, with the exact pass set (MLL proofs) in the literal interpretation, and what transfers to agent R's closed variant.

Everything is by hand, and the computations are evidence only. Proofs cite the library's [Lean main] facts and two classical results: the Danos–Regnier criterion and sequentialisation. Interpretation I below is Girard's literal superegos without cerberi. The closed variant I_cl is treated in §6.

## 1. The regime, stated exactly (R01 and R11)
- **Placement.** Γ = ⊢ C₁,…,C_n with n ≥ 1 (Girard Def 12), at its root placement. Each leaf λ = (k, π) carries a literal, X_i or X_i^⊥.
  - The member sign s(λ) is + at X_i and − at X_i^⊥, and the test sign is t(λ) = −s(λ).
  - In R11 the signs are dropped: designs and pruned guardians take role 1, guardians role 2.
- **Objects.** Located constellations: site rays ±λ(u) with u plain, plus padding. The anchor ⚓ is plain and ground (choice 1). A guardian has exactly one ⚓, in its petiole.
  - R01 and R11 adopt Def 3. R01° and R11° drop it.
  - G⁻ deletes ⚓ from a regular petiole.
- **Links and the universe.**
  - Links: R01 uses intrinsic links; R11 uses role cross-links.
  - 𝒰 = bounded support, located, finitely many classes, and AtMostOnePartner on the union (H3).
  - Anc(U) means: U ∈ 𝒰, exactly one correct saturated class, and its residual contains ⚓ and no site ray.
- **Orthogonalities.**
  - D ⊥ G iff Anc(D ⊎ G).
  - G ⊥_g J iff G⁻ ⊥ J and J⁻ ⊥ G (dogs only).
  - 𝒮^⊥ is taken among the regular guardians at the same location.
- **Interpretation I.** "Wire" means one star holding exactly one site ray at λ, plus ⚓ and padding.
  - Literal at λ:
    - 𝔗(λ) = Wu(λ) for X_i: the wires with sign t(λ) and payload u ~ i·Y;
    - 𝔗(λ) = Wg(λ) for X_i^⊥: the wires with sign t(λ) and payload u generalising i·Y.
  - 𝔗(C⊗D) = {G ⊛ J}, the fusion: rename apart, take the union, and merge the two petioles into one star with one ⚓.
  - 𝔗(C⅋D) = {G + J⁻, G⁻ + J}, renamed apart.
  - 𝔗(Γ) = {G_k + Σ_{j≠k} G_j⁻ : G_j ∈ 𝔗(C_j)}.
  - Des(Γ) = the designs D with D ⊥ G for every G ∈ 𝔗(Γ) (Def 11).
- **Instantiation.**
  - An all-compound v maps each atom index i to ∘_i ∈ {⊗, ⅋}.
  - Γ[v] replaces X_i by X_i∘_iX_i and X_i^⊥ by X_i^⊥∘_i^⊥X_i^⊥.
  - Its leaves are λ·d = (k, π++[d]), for d ∈ {l, r}.
- **Markers and relocation.**
  - m_l = dot(r, l) and m_r = dot(r, r): ground, plain, distinct, and unifying with no index term. Only "ground, plain, distinct" is used below.
  - π_v sends ±(λ·d)(u) to ±λ(dot(m_d, u)) and fixes plain rays.
- **Pass condition.** Φ passes iff:
  - Φ ∈ Des(Γ), and every site ray of Φ has a variable payload;
  - for every v and every G ∈ 𝔗(Γ[v]), U = Φ ⊎ π_v(G) has bounded support, finitely many classes, and exactly one class, whose residual contains ⚓ and no site ray. The links are the regime's; H3 is not required.
- **Where H3 holds.** H3 holds in every orthogonality of the interpretation: Lemma 0, Des(Γ), Des(Γ[v]), Def 8. It is dropped only in the unions U.
- **R01° and R11° change nothing.** 𝔗 is generated from wires, which are regular. Singular guardians are never orthogonal to regular ones (task 2 (A)). So the tests, the designs and the pass condition coincide.

## 2. General lemmas [hand]
- **Lemma A** (agent R's Lemma K, with Lean main facts).
  - Under H3, on an acyclic component K, the diagrams are the subtrees embedded once. The only statically saturated one is K itself, so K gives 1 class if it is solvable and 0 if not.
  - A correct saturated diagram with a cycle gives infinitely many classes (not_finiteClasses_of_onCycle).
- **Lemma 0 (atoms).**
  - Statement: {gen}^⊥ = Wu and {gen}^⊥⊥ = Wg, with gen = {[sλ(X), ⚓], [sλ(i·Y), ⚓]}.
  - First equality, from Lemma G with the generic design [sλ(X)]. Then [sλ(i·Y)] gives u ~ i·Y.
  - Second equality: an element K satisfies K ⊥_g [tλ(Z), ⚓], which makes K a wire. Then K ⊥_g [tλ(t), ⚓] iff u ~ t. So u must unify with every t ~ i·Y.
- **Lemma 0′ (generalisation).** u unifies with every t that unifies with i·Y iff u generalises i·Y.
  - (⟸) A common instance of t and i·Y is an instance of u.
  - (⟹) Otherwise the most general common instance is i·(Yμ), with Yμ a non-variable whose head is f. Take t = i·c, with c ground and of a head other than f: l, r and dot supply one. Then t ~ i·Y but t ≁ u.
- **Lemma G (generic side).**
  - Setting: one side of D ⊎ G is generic (each of its site rays has its own variable) and holds each leaf of the location exactly once.
  - Statement: D ⊥ G iff the dependency graph is a single tree with every site ray linked. In that case the other side also holds each leaf exactly once, with the opposite sign or role, and has no internal links and no plain-only stars.
  - Proof:
    - H3 against the generic variable rays forbids internal links.
    - So every equation has the form x_ρ = t_ρ with x_ρ private, which makes every component solvable.
    - A cyclic component is then itself a correct saturated diagram with a cycle, so it gives infinitely many classes, which is excluded.
    - So every component gives exactly one class, and one class means one component. Anc forces every site ray to be linked.
    - In the tree each star occurs once, so each generic ray is linked once, which yields the holding.
- **Generic tests exist.** The generic wires [tλ(Z), ⚓] lie in both Wu and Wg, so 𝔗(E) and 𝔗(Γ) contain a generic test for every switching.

## 3. (B) Balance [hand]
- **Lemma B.** Every G ∈ 𝔗(E), and every G ∈ 𝔗(Γ[v]):
  - holds each leaf exactly once, with the test sign;
  - has no internal links, no plain-only stars, and a regular petiole;
  - has as star partition a switching partition Q_s, with the petiole as root block;
  - has |Λ| − k⊗ stars.
- **Proof, by induction.**
  - Literal: a wire.
  - ⊛: petioles merge, rays stay apart, stars number N_C + N_D − 1.
  - G + J⁻ and G⁻ + J: disjoint unions with stars N_C + N_D, and the petiole is the switched premise's root block.
  - Sequents: unions.
  - H3 enters through Lemma 0.
- **Lemma B4.** Every D ∈ Des(Γ) holds each leaf exactly once, with the member sign, and has no plain-only stars and no internal links. Moreover s = k⊗ + 1, which is member_count with d = 0.
  - Proof: Lemma G with a generic test of Γ gives a tree with V = s + n − k⊗ and E = n.

## 4. (L1) The relabelling, with reuse [hand]
**Statement.**
- Setting: Φ ∈ Des(Γ) with variable payloads and one-variable stars (all site rays of a star carry one variable), and any G ∈ 𝔗(Γ[v]).
- split_v(Φ) = {σ_l, σ_r}, where σ_d moves σ's rays to the leaves λ·d and keeps the padding.
- Claim: relabelling is a bijection between the correct diagrams with at least one edge of U = Φ⊎π_v(G) and of U′ = split_v(Φ)⊎G, up to isomorphism. It preserves the graph, the G-labels, free ports, static saturation and residuals.

**Proof.**
1. **The links.** In U, each Φ-ray φ_λ has exactly the two partners π_v(g_{λ,l}) and π_v(g_{λ,r}) (B and B4). There are no Φ–Φ links (one ray per leaf). There are no G–G links: two rays at λ have the same sign or role, and other pairs sit at different sites. In U′, each sub-leaf carries exactly one link, so U′ is H3.
2. **Sides.** In a correct diagram, a Φ-vertex has all its edges on one side d(v). Edges on two sides would force dot(m_l, ·) = dot(m_r, ·).
3. **The map R.** R relabels σ as σ_{d(v)} and moves port λ to λ·d. Its inverse S relabels back. Both commute with isomorphisms, since sides are read off ports.
4. **Correctness transfers both ways.**
   - Given θ for U, define θ′(x_v) = ν, where θ(x_v) = dot(m_{d(v)}, ν). This is well defined because dot is injective.
   - Given θ′ for U′, define θ(x_v) = dot(m_{d(v)}, θ′x_v).
5. **Saturation.** Every free site port is linkable in both U and U′: Φ's ports by balance, G's ports because Φ holds every leaf. So saturated ⟺ no free site port, on both sides (rayInjectiveSaturated_iff_not_linkable, which needs no H3). Single-vertex diagrams are never saturated.
6. **Residuals.** The residuals are the plain rays, and ⚓ is present iff the petiole is. So Anc transfers.

**Consequence.** Pass(Φ, G) ⟺ split_v(Φ) ⊥ G.

## 5. Necessity [hand]
- **L2.** If some star σ of Φ carries two variables x ≠ y on site rays, then Φ fails at every v, against a generic test G of Γ[v].
  - Let U′₀ = split_v(Φ) ⊎ G, and let K be its component containing σ_l. S maps correct saturated diagrams of U′₀ into U.
  - (a) If K is cyclic, S(K) is a correct saturated diagram with a cycle, so there are infinitely many classes.
  - (b) If σ_r lies in another component K′, then S(K) and S(K′) are distinct classes, because σ's side differs.
  - (c) If σ_r ∈ K, exchange the y-ports of v₀ (σ, side l) and v₁ (σ, side r). The result is correct (sides are consistent per variable class, and the equations are generic) and saturated. Its component containing v₀ is mixed, so it is not isomorphic to S(K). That makes at least two classes.
- **L3.** For a generic test of Γ[v], with n′ − k⊗′ stars, L1 and Lemma G give a tree with V = 2s + n′ − k⊗′ and E = n′. So 2s = k⊗(Γ[v]) + 1.
- **Grade computation.** Let p_i and m_i be the numbers of occurrences of X_i and X_i^⊥, and let k⊗(Γ[v]) = k⊗ + t(v), with t(v) = Σ_i ([∘_i = ⊗]·p_i + [∘_i = ⅋]·m_i).
  - B4 and L3 give 2(k⊗ + 1) = k⊗ + t(v) + 1, so t(v) = k⊗ + 1 for every v.
  - Changing v at i alone changes t by p_i − m_i, so q_i = p_i − m_i = 0.
  - With v all ⊗: Σ p_i = k⊗ + 1, so n = 2(k⊗ + 1) and δ = n − 2(k⊗ + 1) = 0.

## 6. Realisability and the exact pass set
- **Theorem C [hand].** A one-variable variable design Φ passes ⟺ split_v(Φ) ∈ Des(Γ[v]) for every v (L1).
- **Soundness [hand + DR].** For a cut-free MLL proof π of ⊢ Δ with Δ ≠ [], V_π (one star [λ(x_a), λ′(x_a)] per axiom) lies in Des(Δ).
  - Take G ∈ 𝔗(Δ). Its star partition is some Q_s, and the dependency graph of the union is G(P_π, Q_s), a tree by Danos–Regnier.
  - The equations split per axiom into x_a = u_λ (u_λ ~ i·Y) and x_a = u_λ′ (u_λ′ generalising i·Y). These have a common instance, and the rays' variables are kept apart, so they are solvable. That gives one class, complete, with ⚓.
- **Lemma S (singleton stars die) [hand].** Make λ's literal a ⅋, and test it by H + K⁻. Then {σ_r, K⁻} is a closed component: a class without ⚓.
- **Lemma T (typing) [hand].** Typed generated tests (i·c at positive leaves, j·Z at negative ones) have the same dependency graph, a tree. So a variable at two leaves of different atoms, or at two positive leaves, makes the tree unsolvable.
- **Lemma D [hand + DR, sequentialisation].** A linking of dual pairs in Des(Γ) gives trees against every switching, so it is a correct net, and so it is V_π.
- **Theorem P [hand + classical].** For Γ ≠ [] and variable objects, Φ passes ⟺ Φ = V_π, up to padding, for a cut-free MLL proof π of ⊢ Γ.
  - (⇐) Soundness at Γ and at Γ[v]: split_v(V_π) = V_{π[v]}, the η-expansion pairing l with l and r with r.
  - (⇒) In turn: L2; S; necessity gives n = 2s, so all stars are binary; T; charge 0 removes (−,−) pairs; D.
- **Consequences.** The inhabited grades are exactly {(0,0)}. Instantiation selects exactly the binary dual cells of correct nets, which is P_inst's consequence.
- **Variant I_cl** (agent R: atoms and ⊗ closed under biorthogonality, ⅋ := ⊗^⊥).
  - (B) holds: generic guardians (★★) together with Lemma G.
  - All generic generated tests lie in 𝔗_cl. So B4, L1, L2, L3, necessity, S and the DR-correctness of the linkings all hold.
  - The identity family η_B passes: the wire-subdivision lemma together with J ⊥_g G.
  - The typing step and soundness against the closure are Open. **I_cl is a Candidate:** necessity and realisability by the identity are proved; the pass set is not.

## 7. The caveat [hand]
- **The union is not AtMostOnePartner.** Each Φ-ray has exactly two partners; each relocated test ray has exactly one.
- **The unfolding.** D[U] is D[U′] with σ_l and σ_r identified. It often has 2-cycles: a fused test star holding both λ·l and λ·r, as at a tensor on the test side.
- **For a passing object:**
  - U has exactly one class;
  - its diagram is a finite tree, graph-isomorphic to the one-class tree U′ (H3, acyclic, connected, solvable, Anc);
  - each Φ-star occurs twice (once per side) and each test star once;
  - every link of U is used once;
  - the residual is ⚓ plus padding, and there are finitely many classes.
- So "keeps one-class trees" holds for classes and unfoldings, not for the union.

## 8. Against verifier E
Every E counterexample uses a test missing a ray at some sub-leaf, and each such test is excluded by (B):
- **§1, T′** uses ∅ at a·l (empty_mem_tests_atom).
- **The v = ⊗ case** uses ∅ at b·l.
- **§2's pendant lemma** deletes a one-ray star, which amounts to ∅ at that atom. Under Anc the deleted leaf's design ray stays free, so the result is not a test.
- **E's scripts:** the "r-only/l-only" tests (hpi_check) and the "pendant removals" (hpi_general).

∅ appears nowhere else: E's L1 premises, the objects at ⊢ X, X^⊥ (member_count and TestSide.free) and L2–L3 do not use it. E's own runs pass I against every covering test, which agrees with L1 [computed].

## 9. Statuses and evidence
- **Established [hand]** for I, R01 and R11, and the ° variants: Lemmas 0, 0′, A, G, B, B4; L1; L2; L3; necessity; C; S; T.
- **Established [hand + classical DR and sequentialisation]:** soundness, D and Theorem P.
  - So H-PI⚓ in I has necessity and realisability proved, and its pass set is the MLL proofs.
  - **Restrictions:** variable payloads, Γ ≠ [], and the superegos as generated, not biorthogonally closed.
- **Candidate:** I_cl's pass set.
- **Evidence** [computed], in evidence/foundational/agentS/:
  - hpi_anchor.py, hpi_anchor2.py, hpi_anchor3.py: I passes for both v;
  - hpi_anchor4.py: the fused pair gives 2 classes (L2); a singleton gives 3 classes (S).

## Slips
None new. Two reminders:
- The computed bound for the one-variable lone-leaf star was corrected earlier.
- I resumed after my handback, to answer this task.