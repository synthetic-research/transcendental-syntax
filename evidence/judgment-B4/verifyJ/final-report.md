# Verifier VJ: agent J's B4 results (dependency, comprehension, adequacy)

**Labels** are the brief's, with "you" = VJ. [hand: H] marks an answer of H's that I take as given; VH checks those.

**How I read J's results.** I check them in H's regime R_c, through H's §1.13 answers. On ⅋-products of case types those answers give:
- typed guards and outputs (T_τ, sorted variables), determinacy and the shape C4, all imposed by admissibility;
- η-ref and the D2 analogue: ≃_c means same attachment and same function on closed points;
- (J-H6), membership with totality, as a sketch only.

Together these make C_c the free product completion Fam_×(M_c), where M_c(F, A) = ClosedPts(A)^F and M_c(N, A) is the set of finitely patterned maps. My hand arguments work inside this description, and I say where a step needs more. Equality is ≃_c (J's ≈) unless I write ~ps.

## 0. Verdicts in brief

| # | Claim | Verdict | One-line reason |
|---|---|---|---|
| 1a | J3.1: a representing object is a single leaf | **gap** | True over single-leaf stages. False as stated over ⅋-stages: over B⅋U along const a on leaf 0 the pullback is P4⅋U, and no single leaf represents it. Repaired in §2; J3.2 survives |
| 1b | J3.2: finite stages, total space of size Σ_d \|p̄⁻¹(σ̄(d))\| | confirmed | The cone presheaf splits as C(−, Δ₋ℓ) × (cones on leaf ℓ). 38 σ are universal against 8 stages, N included. Under {U, B, E}: 588 commuting candidate squares, none universal (J's count) |
| 1c | J3.3: stages N; pullback iff σ̄ is eventually b; total space N | confirmed | β and the mediator case split re-derived. 6,618 cones, all with exact formula mediators. "Only if" re-derived |
| 1d | J3.4: stability on C_c^fin and 𝒞_fto; squares and mediators in 𝒞_fto; closure | confirmed | Fibres of composites are finite unions of finite fibres. 𝒞_fto contains and excludes what J says. Legs, mediators and sections over fto σ are fto. Needs (J-S∞) |
| 2a | J1.5: arrows out of a finite type = functions on constants | confirmed, conditional on (J-H6) | Follows from H's typing, η-ref and the D2 analogue. Surjectivity needs "exhaustive ⇒ member", which H only sketches. The junk clause is vacuous in R_c |
| 2b | J1.6: arrows out of N = finitely patterned maps | confirmed, conditional on (J-H6) | Typed guards force split_k; the typed outputs give the tails |
| 2c | J1.7: C_c ≃ Fam_×(M_c) | confirmed on case types, conditional on (J-H6) | With Y_i it rests on H's sketched congruence and D2 |
| 2d | J1.8(a)–(c): products, no terminal object, slices | confirmed | \|C_c(U⅋U, U)\| = 2. U is terminal in M_c only because id_U ≃_c const û |
| 2e | J1.8(d): F ⊔ N ≅ N; N ⊔ N does not exist | confirmed | J leaves disjointness of the injections implicit. I add the multi-leaf candidates in C_c |
| 2f | J1.8(e): the pullback criterion in C_c^fin | confirmed | Attachment-graph argument re-derived. 220 random cospans, 0 failures |
| 3a | J2.1: at stage B, 4, 2, 2, 1 sections | confirmed | Also reproduced through my own executed cuts |
| 3b | J2.2: F_{const a} and F_{const b} inequivalent on C_c/B | confirmed, with a precision | 4 against 1 at (B, id). But the literal gate is also passed by the single rule !: E → U at the two-leaf stage U⅋B (3 against 9). So the gate shows real variation only at a single-leaf stage, which is where J applies it |
| 4 | J4: pred's fibres; pullbacks iff finitely many zeros | confirmed | All counts reproduced, including two sections over id_N. 4,859 cones, all with exact mediators |
| 5a | J5: Φ full and faithful on single-leaf domains | confirmed | C_c(F, Δ) = ∏_k M(F, Δ_k) = FinSet(F, ΦΔ) |
| 5b | J5: M_c^fin ≃ FinSet_{≠∅} under (J-S∞) | confirmed | Fullness needs (J-H6) |
| 5c | J5: "neither full nor faithful from ⅋-domains" | **refuted as stated** | Never faithful there, but full from U⅋U and U⅋B, and into one-constant codomains. U⅋B → B has 6 arrows onto all 4 functions (J's own j5 output shows it) |
| 5d | J5: pullbacks preserved | confirmed | Φ(⅋_K L_K) = ∏_K L_K |
| 6 | J6.1: proposition × constant iff equal nonempty fibres | **refuted** (the "if" half) | !: E → U has all fibres of size 3, yet at U⅋B its inhabited fibres have 3 and 9 sections. The iff holds in M_c. The "only if" half, used for p and pred, survives |
| 7 | J7.1: strict reindexing; η-normal forms; natural comprehension bijection | confirmed | Strictness is associativity on classes; naturality by associativity. 3,000 + 1,040 checks |
| 8 | Coordinator's reading (record 7227551312, §2) | confirmed, with precisions | Right inside M_c^fin, and its nonempty pullbacks are C_c-pullbacks. Its one-leaf products and U are not C_c's product and terminal object. Sections coincide. Aside: §3(2)'s "(O4) disappears in M_c" is false |
| G1 | J's claim that the hypotheses are jointly consistent (via msem.py) | **refuted** | (J-H2) at U contradicts the literal (J-H3c). H's form of (J-H3c) removes the clash and is what J1.8(b) needs |
| G2 | J2.1: "over σ eventually a, the count at depth ≤ k is 2^{k+1}" | **refuted** (minor) | It is 2^k over 0 ↦ b, s(x) ↦ a (J's own output). Correct count in §2 |

## 1. Details

### 1.0 J's hypotheses under H's answers, including the two cases the brief flags

| J's hypothesis | H's answer | Enough for the J results that use it? |
|---|---|---|
| (J-H1) | theorem T3, on determinate arrows | **Yes.** My executor agrees: 300 random typed pairs, no cycle, nothing frozen |
| (J-H2) | theorem η-ref, with typed tests | **Yes,** at every depth; J1.4's congruence step is not needed |
| (J-H3a) | theorem on determinate case-typed arrows; sketch with Y_i | **Yes on case types.** **Too weak with Y_i:** C_c with Y_i is a category only modulo the sketch, so J1.7's R00 part and the exclusions of Y_i candidates (J1.8(d), J3.3, J4.2, J3.4's Y_i remarks) are conditional. On case types alone those exclusions are not needed |
| (J-H3b) | theorem: the D2 analogue, with N through a common refinement [hand: H] | **Yes,** on case types |
| (J-H3c) | only up to η at case-typed placements | **Yes.** J uses only two consequences, observable attachments and observable fresh-name sharing (J3.1, J1.8(b), J2.1, J5, J1.5), and H keeps both. The weak form is also **needed**: U is terminal in M_c only because id_U ≃_c const û. The literal form contradicts (J-H2) (G1) |
| (J-H5) | imposed by C4; its derivation from membership is a sketch | **Yes** for C_c as defined, from R_c-admissible arrows. Statements about all members rest on the sketch: "nothing else appears", and (O6) as a property of every member |
| (J-H6) | sketch, computed on unary and ⅋-domains | **Too weak for unconditional existence.** Every positive claim needs "exhaustive ⇒ member": functions realised, sections, legs, mediators, injections, copairings, M_c^fin ≃ FinSet_{≠∅}. The negative results need membership only for one-star constants and identities, where the skeleton union with a sequent test is a path. "Non-exhaustive ⇒ non-member" is witnessed by explicit failing tests |

### 1.1 J3: comprehension for p

**The cone lemma** [verified: VJ]. Let σ: Δ → B have its component σ′ on leaf ℓ, and let Δ₋ℓ be Δ without that leaf. Write Cone(Θ) = {(τ, u) : p∘u ≃_c σ∘τ}. Then, naturally in Θ:
- Cone(Θ) ≅ C_c(Θ, Δ₋ℓ) × ⊔_j ConeM(Θ_j);
- here ConeM(X) = {(t, e) ∈ M(X, Δ_ℓ) × M(X, E) : σ′∘t = p∘e}.

*Proof.* σ∘τ is attached where τ_ℓ is, and p∘u where u is. Attachments are observable, so u and τ_ℓ sit on one leaf j of Θ, with σ′τ_ℓ = p u′. The other components of τ are free. ∎

So a single-leaf T that represents ConeM gives the pullback T⅋Δ₋ℓ.

**J3.1** [gap: VJ].
- **Single-leaf stages: true.** J's argument works but omits two existence steps, both of which hold:
  - a cone from U⅋U on leaf 1 exists, because Δ has a closed point and p is surjective;
  - a mediator's component at another leaf μ can be attached to either leaf of U⅋U, because P_μ has a closed point.

  The two attachments give distinct arrows with the same (a∘m, b∘m), which contradicts uniqueness.
- **⅋-stages: false as stated,** by J's own J3.2 ("Δ with ℓ replaced by T").
  - Counterexample: Δ = B⅋U and σ = const a on leaf 0. The pullback is P4⅋U. No single-leaf object represents it, because the cone τ = (const a on leaf 0, id_U on leaf 1) has its two Δ-components on different leaves.
  - [computed: vj_extra (1)] 5,460 commuting single-leaf candidates F₁…F₆, none universal at U and U⅋U. P4⅋U is universal on 204 cones.
- **The correct statement.** Let P represent Cone, and let λ be the leaf that carries b. Then:
  - λ also carries a_ℓ and no other a_k (use a cone from U⅋U that puts τ_k on the second leaf);
  - every other leaf carries some a_k (otherwise change an attachment);
  - P_λ represents ConeM on M_c. At single-leaf stages the cone map is a product of maps between nonempty sets, so each factor is bijective.

  Hence P ≅ P_λ⅋Δ₋ℓ.

**J3.2** [verified: VJ; computed].
- **If.** Take T⅋Δ₋ℓ, with legs (pr₁β, identities) and pr₂β. ConeM(X) ≅ M(X, T) in each case:
  - X finite: functions;
  - X = N: a map N → P_σ is eventually constant iff both coordinates are;
  - X = Y_i: constants.
- **Only if.** By the corrected J3.1, P_λ has |ConeM(U)| = n_σ closed points. N and Y_i have infinitely many, so P_λ is a finite type of size n_σ = Σ_d |p̄⁻¹(σ̄(d))|. Under (J-S₀), n_σ ≤ 3, and const a: B → B has n_σ = 4.
- [computed: vj_pullbacks (1)] 38 σ out of U, B, E, B⅋B, B⅋U, U⅋B and B⅋N, all commuting and universal.
  - Cones come from U, B, E, U⅋U, U⅋B, B⅋B, N and U⅋N, with N-maps of depth ≤ 2.
  - (2): 588 commuting candidate squares over objects of at most two leaves on {U, B, E}; none is universal at U, B, U⅋U and B⅋B. This is J's count, found independently.

**J3.3** [verified: VJ; computed].
- **If.** Let σ̄(n) = b for n ≥ k, and h = |F₀| with F₀ = {(n, e) : n < k, σ̄(n) = p̄(e)}.
  - β lists F₀, then sends h + m to (k + m, ẑ). Its legs are finitely patterned: pr₁β is eventually n ↦ n + k − h, and pr₂β is eventually ẑ.
  - For a cone on an N-leaf, m = β⁻¹∘(τ, u). If τ is eventually a shift, then eventually u = ẑ and m(q) = τ(q) + h − k. If τ is eventually constant, so are u and m. (J's split by u's tail is equivalent: a tail in {x̂, ŷ} forces τ into the finite set σ̄⁻¹(a).)
  - Uniqueness: β is injective, and ≃_c on maps out of N is equality of functions [hand: H, D2 analogue on N].
- **Only if,** as J; I re-derived each step. The representing object is one leaf, by J3.1 at the single-leaf stage N. It is not finite, not Y_i (its legs into E are constants), and not N (the leg into E is eventually constant).
- [computed: vj_pullbacks (3)] Five σ that are eventually b: iz, const b, J's two, and a,a,a,b,a, s⁵(x) ↦ b.
  - The formula mediator is exact for all 6,618 cones from U, B, E, N, U⅋N and N⅋N (N-maps of depth ≤ 2, values ≤ 3, shifts ≤ 3; mediators unbounded).
  - The bounded counts show "none" exactly where the mediator leaves the pool. This is the same artefact as J's 26.
- [computed: vj_pullbacks (4)] Along const a and along 0 ↦ b, s(x) ↦ a: 24,400 and 15,633 commuting leg pairs of depth ≤ 3. None is injective on [0, 60) and onto P_σ ∩ ({0..3} × E).

**J3.4** [verified: VJ; computed].
- **Closure.** Fam_× composition is componentwise, (g∘h)_l = g_l∘h_{φ_g(l)}, and (g∘h)⁻¹(c) = h⁻¹(g⁻¹(c)) is finite. Identities, projections, δ = ⟨id, id⟩ and pairings of fto arrows are fto.
- **What 𝒞_fto excludes.**
  - Maps N → F and every eventually constant map out of N.
  - Constants out of Y_i, since Y_i has infinitely many closed points [source: record 7224838632, K3: M(i, i′) ∋ (indexTerm i′)·b(x) for every b ∈ T({x})].
  - It keeps the shifts and the injective maps between the Y's.
- **p.** An fto σ into B has a finite leaf. The pullback T⅋Δ₋ℓ exists under (J-S∞), and its legs are fto.
  - A mediator of an fto cone has components τ_k and β⁻¹∘(τ_ℓ, u′), whose fibres lie inside τ_ℓ's.
  - Sections over an fto σ∘τ are fto: u′⁻¹(e) ⊆ (σ′τ_ℓ)⁻¹(p̄(e)). So the terms are those of C_c.
- **pred.** An fto σ into N has one of two kinds of leaf:
  - a finite leaf, with total space of size |D| + #zeros;
  - an N-leaf, on which σ is eventually a shift, so it has finitely many zeros.

  pr₁β has fibres of size at most 2, and pr₂β has the fibres σ⁻¹(pred(n)).
- **Stability** is pullback pasting.
- **Computed** [vj_pullbacks (6), vj_extra (3)]:
  - 14,779 random composable fto pairs over U, B, E, N, U⅋N, N⅋B, N⅋N and B⅋E: 0 failures;
  - p along fto σ out of B, E, B⅋N and N⅋B: 1,346 fto cones, every section and mediator fto;
  - pred along six fto σ: legs fto, and 3,902 fto cones with fto sections and mediators.

### 1.2 J1.5–J1.8: the classification

**J1.5 and J1.6** [verified: VJ; conditional on (J-H6)].
- **Out of a finite type.** A guard is a constant or one sorted variable. A variable unifies with everything, so a disjoint family is a single rule or the full split.
  - Determinacy and sorting make the outputs closed points, except the identity's variable.
  - η-ref identifies every presentation with its full split, and the D2 analogue separates distinct functions.
  - Surjectivity needs every full split to be a member: that is (J-H6).
- **Out of N.** Guards lie in {sⁿ(0), sⁿ(v)}. There is at most one variable guard, and exhaustiveness forces split_k. On sᵏ(v) the output is a constant, or sʲ(v) or sʲ(0) into N.
- **J1.5's junk clause** is false under unsorted unification (H's counterexample) and vacuous in R_c. The theorem stands in R_c.

**J1.7** [verified: VJ, on case types; conditional].
- The attachments and the functions determine an arrow's class (the D2 analogue).
- Composition is branchwise substitution, which on closed points is Fam_× composition.
- [computed: vj_stellar (1b)] 300 random typed pairs over objects of 1–2 leaves in {U, B, E, N}. The executed cut equals branchwise substitution every time: 1,545 saturated and 759 correct diagrams, 0 cyclic, 0 frozen, 0 over the 10-vertex bound.
- [computed: vj_stellar (1a)] H's calibration counts reproduced: pred∘pred 4/3, pred∘s 2/1 (~ps id_N), s∘pred 2/2, p∘id_E 3/3, p∘swap 9/3, p∘σ₁ 6/2, p∘const x̂ 3/1.

**J1.8** [verified: VJ; computed].
- **(a) Products.** They are concatenation in Fam_×, so Fox's theorem is not needed once J1.7 holds. P4 is a product in M_c (596 cones) but not in C_c.
- **(b) No terminal object.** From U⅋U each component has two distinct attachments, and |C_c(U⅋U, U)| = 2. In M_c, U is terminal because id_U ≃_c const û.
- **(c) Slices:** standard.
- **(d) Sums.**
  - F ⊔ N ≅ N: [computed: vj_sums (1)] the copairing by formula is exact and unique on 12,211 pairs into U, B and N.
  - N ⊔ N does not exist in M_c. J's argument is right but needs one step it leaves implicit: copairing const a with const b makes the injections' images disjoint. ⟨id, id⟩ makes the injections injective, and an injective finitely patterned map has cofinite image.
  - In C_c, a multi-leaf candidate Q also fails: C_c(Q, U) has one arrow per leaf, while C_c(N, U)² has one element.
  - ⅋_{(i,j)}(Γ_i ⊔ Δ_j) [computed: vj_sums (3)]: 2,404 pairs, 0 failures.
- **(e) The criterion in C_c^fin.** A cone attaches each connected component K of the attachment graph to one leaf of the stage, and is then a function into L_K. So Cone ≅ ∏_K C(−, L_K). If some L_K is empty there is no cone at all, hence no representing object, since C(P, P) ∋ id.
  - [computed: vj_pullbacks (7)] 220 random cospans over U, B, E, U⅋B, B⅋B and B⅋E.
  - 186 have every L_K nonempty. Each is universal against U, B, U⅋U, U⅋B, B⅋B and N, and Φ maps it to the FinSet pullback.
  - 34 have an empty L_K and no cone. 0 failures.

### 1.3 J2

**J2.1** [verified: VJ; computed].
- Tm_Δ(σ) ≅ ∏_{d∈Δ_ℓ} p̄⁻¹(σ̄(d)), by the attachment step of the cone lemma.
- [computed: vj_fibres (1)] Every σ at U, B, E, U⅋U, B⅋B, U⅋B and B⅋E satisfies the formula. At B the counts are 4, 2, 2, 1.
- [computed: vj_stellar (2)] Through executed cuts p∘u over all typed presentations (6, 12 and 31 at U, B, E): a 2, b 1; aa 4, ab 2, ba 2, bb 1; and 8 … 1 at E. No p∘u is ~ps the single rule id_B.
- [computed: vj_fibres (2)] At stage N, counting u by normal-form depth ≤ 0..6, J's five rows are reproduced.

**J2.2** [verified: VJ; computed: vj_fibres (3)].
- F_{const b} is terminal, and F_{const a}(Θ, τ) is the set of maps Θ_{ℓ(τ)} → {x̂, ŷ}. They differ at (B, id): 4 against 1.
- F_id and F_swap differ at (U, const a): 2 against 1.
- On the 30 objects of C_c/B, J's four size lists are reproduced exactly.
- **Precision** [verified: VJ; computed: vj_extra (2)]. The literal gate is "two substitutions at one stage with inhabited, inequivalent fibres". The single rule !: E → U passes it, with no case analysis:
  - its pullbacks exist along all 9 σ out of U, B, E, U⅋B, B⅋B and B⅋U;
  - at the stage U⅋B, its two substitutions (on the U leaf and on the B leaf) have 3 and 9 sections at the terminal object of C_c/(U⅋B), because a section must sit on σ's leaf.

  So the gate shows genuine variation only at a single-leaf stage. J's passage is at stage B and stands.

### 1.4 J4 [verified: VJ; computed]
- **Fibres.**
  - Over id_N there are two sections: s, and [0 ↦ 0 | s(x) ↦ s²(x)]. pred∘s = id_N on the nose; pred composed with the second is split₁, equal to id_N only by η.
  - Over s: one; over pred: 4; over s∘pred: 1; over const 1: 1.
  - Over const 0: 2^{k+1} at depth ≤ k.
  - With finitely many zeros: 2^{#zeros}.
- [computed: vj_fibres (4)] 38,759 maps of depth ≤ 4, values ≤ 6, shifts ≤ 4: all of J's rows reproduced. [vj_stellar (3)] The two functions over id_N are confirmed through executed cuts.
- **J4.2.**
  - The lexicographic β has legs pr₁β, eventually n ↦ n − #zeros, and pr₂β, eventually σ + 1.
  - Mediators follow the case split of J3.3.
  - If σ is eventually 0, no finitely patterned leg into N takes both values 0 and 1 infinitely often, so there is no pullback.
  - [computed: vj_pullbacks (5)] Seven σ, J's five included: 4,859 cones, all with exact formula mediators.

### 1.5 J5
- Functoriality, ⅋ ↦ ×, full and faithful from single-leaf domains, and M_c^fin ≃ FinSet_{≠∅} under (J-S∞) [verified: VJ; computed: vj_fibres (5)]. Fullness needs (J-H6).
- **"Neither full nor faithful from ⅋-domains"** [refuted: VJ].
  - Not faithful from every domain of ≥ 2 leaves: true.
  - Not full: false in general. Φ is full from U⅋U and U⅋B into every codomain, and into codomains whose leaves all have one constant.
  - Counterexample: U⅋B → B has 6 arrows onto all 4 functions. J's own j5_adequacy (1) prints "B:6/4/4" without the "notfull" tag.
  - The exact condition: Φ fails to be full on C_c(Γ, Δ) iff two leaves of Γ, and one of Δ, have ≥ 2 constants. J's example, B⅋B → B with 8 arrows, 6 images and 16 functions, is right.
- **Pullbacks are preserved,** isomorphisms are not reflected (P4 → B⅋B), and the calibrations (4 against 16; ℵ₀ against 2^ℵ₀) hold [verified: VJ].

### 1.6 J6.1 [refuted: VJ; computed: vj_fibres (6), vj_extra (2)]
- **Counterexample to "if": p = !: E → U.** Its only nonempty fibre has size 3.
  - In C_c and C_c^fin, its sections over σ on leaf ℓ are the maps Δ_ℓ → E on that leaf: 3 and 9 at the stage U⅋B.
  - A proposition times a constant gives all inhabited σ at one stage the same size, whatever the constant factor.
  - Also, at U⅋U each fibre has 3 elements, while |Hom(U⅋U, K)| is even for every K.
- **Where J's proof breaks.** "Tm(σ) ≅ C(Δ, K)" holds only at single-leaf stages. At a ⅋-stage, Tm(σ) ≅ M(Δ_{ℓ(σ)}, K), while C(Δ, K) = ⊔_j M(Δ_j, K).
- **What holds.**
  - In M_c, with a type of size k supplied, the iff is true.
  - In C_c, "only if" is true: at stage U, every inhabited fibre has size |K|.
  - The "only if" half is the one applied to p (2, 1) and pred (2, 1, 1, …), so their non-constancy survives.
- **Consequence for J6.** In C_c, failing to be a proposition times a constant does not need (U4) to fail: ! is a single rule. In M_c it does, since a single-rule unary map between finite types is an identity or a constant.
- **Missing hypothesis:** a type of size k must be supplied.

### 1.7 J7.1 [verified: VJ; computed: vj_extra (4)]
- Strict reindexing is associativity and unitality on ≃_c-classes, which needs the congruence (H's theorem on case types).
- With unique η-normal forms, σ ↦ nf(σ∘τ) is strict because nf is constant on classes. This is true, but adds nothing beyond strictness on classes.
- m ↦ (a∘m, b∘m) is natural by associativity, and bijective by the universal property.
- Computed: 3,000 random triples associative and unital; 1,040 naturality checks; 0 failures.
- Precision: C_c^fin and 𝒞_fto have no terminal object, so the natural model there has no empty context. The slices and M_c^fin do have one.

### 1.8 The coordinator's reading [verified: VJ, with precisions; computed: vj_pullbacks (8)]
- **Inside M_c^fin it is right.**
  - M_c^fin ≃ FinSet_{≠∅}, which has a terminal object and binary products.
  - FinSet_{≠∅} has a pullback exactly when the FinSet pullback is nonempty; an empty one has no cone at all.
  - p is surjective, so all of p's pullbacks exist, and they are stable by pasting. The terminal context is U.
- **In M_c, with N added,** the same limits hold: P4 is a product (596 cones, N included), U is terminal, and the nonempty pullbacks are pullbacks against N-stages too.
- **In C_c and C_c^fin:**
  - The nonempty pullbacks of M_c^fin remain pullbacks: both legs of a cone from a ⅋-stage, and its mediator, sit on one leaf. 142 sampled single-leaf pullbacks are universal against U, B, U⅋U, U⅋B, N and U⅋N.
  - The one-leaf products are not products. 56 of 116 cones from B⅋B, U⅋U and U⅋B have no unique mediator into P4, and (π₁, π₂) from B⅋B has none.
  - U is not terminal: |C_c(U⅋U, U)| = 2.
- **Sections are the same.** M_c^fin is full in C_c, so the sections over single-leaf stages coincide in M_c^fin, M_c and C_c.
- **What it rests on:**
  - (J-S∞): the total spaces are supplied (O5);
  - (J-H6);
  - id_U ≃_c const û, which holds only up to η (G1).
- **It is the right setting** for the variation claim: there the attachment artefact of §1.3 vanishes, while p keeps fibres 2 and 1 over the closed points of U.
- **Aside, on §3(2) of the same record.** "In the single-leaf category M_c they disappear" is wrong for (O4). N ⊔ N does not exist in M_c (J1.8(d) is stated in M_c), and the pullback along σ: N → B eventually a fails there too.

### 1.9 G1 and G2
- **G1** [refuted: VJ]. (J-H2) on U says id_U ≈ [+p(û), −q(û)]. Both sides are alternative-free and not ~E, so the literal (J-H3c) says they differ.
  - A model of the consequences does not show the hypotheses consistent.
  - J1.8(b)'s "U is terminal in M_c" itself contradicts the literal (J-H3c).
  - H's form removes the clash.
- **G2** [refuted: VJ, minor]. "2^{k+1} at depth ≤ k" holds only for const a. Over 0 ↦ b, s(x) ↦ a the count is 2^k: J's own j2_fibres (4) shows [0, 2, 4, 8, 16, 32].

## 2. Repairs, and what survives
1. **J3.1.**
   - Over a single-leaf stage, a representing object is a single leaf.
   - Over Δ with σ on leaf ℓ, it is P_λ⅋Δ₋ℓ, where P_λ represents ConeM on M_c.

   Survives: J3.2–J3.4 and J4.2, unchanged.
2. **J5.1.** Φ is faithful on C_c(Γ, Δ) iff Γ has one leaf. It is not full iff two leaves of Γ, and one of Δ, have ≥ 2 constants. The rest of J5 survives.
3. **J6.1.**
   - In M_c, with K supplied: the iff holds.
   - In C_c: only "only if" holds, and Tm_Δ(σ) ≅ [σ̄ lands in im p̄] × M(Δ_{ℓ(σ)}, K).
   - The invariant is the fibre sizes over closed points (stage U).

   Survives: p and pred are not propositions times constants. J6's attribution of the variation to (U4) holds in M_c only.
4. **The dependency gate.** Evaluate it at a single-leaf stage, or in M_c. J2.2 survives.
5. **(J-H3c).** Replace it by H's form: ~E at R00 placements, ~Eη at case-typed ones, with attachments and fresh-name sharing observable. All of J's results survive, and U being terminal in M_c needs this form.
6. **J2.1's depth count.** For k ≥ depth σ it is 2·2^{#{n<k : σ̄(n) = a}}. The ℵ₀ entries stand.
7. **Scope.** State C_c on ⅋-products of case types. The Y_i parts are conditional on H's sketches.
8. **Conditionality.** All positive results depend on (J-H6)'s "exhaustive ⇒ member" (H's open problem 2). The negative results depend only on one-star memberships. These are: no terminal object, no N ⊔ N, no pullback along σ eventually a or eventually 0, and no size-4 total space under {U, B, E}.
9. **J1.8(d).** Add the disjointness of the injections, and the multi-leaf candidates in C_c.
10. **Record 7227551312, §3(2).** (O4) persists in M_c.

## 3. My independent code, and how it differs from the agents'
- **What it is.** Written from the definitions: H's R_c, J's statements, and thesis v2 §§49.16–49.42 [source: §49.16 pp. 235–236, §49.23 p. 237, §49.34 p. 242, §§49.41–49.42 p. 244, read in thesis.txt].
- **What I did not open.** J's msem.py, rclib.py, rcexec.py, pbcheck.py and rcgen.py, H's rc.py, and every other agent script. I read only J's and H's .out files, to compare counts.
- **vjlib.py.** The model of M_c and Fam_×(M_c) on case types.
  - Finitely patterned maps are kept in a unique normal form: minimal depth, head, and a constant or shift tail.
  - Composition is exact, by tails, with no evaluation windows. The file also implements attachments and Φ.
  - It does not model Y_i; my Y_i statements are by hand.
- **vj_pullbacks_lib.py.** The universal-property checker.
  - It enumerates every cone from the given stages, within bounds, and counts mediators among all arrows into the candidate.
  - It also builds the mediator by formula, unbounded, and checks a∘m = τ and b∘m = u exactly. J's pool-bounded check produced 26 artefacts; mine separates artefacts from failures.
- **vjstellar.py.** My executor.
  - It enumerates general saturated diagrams, links to existing occurrences (cycles) included, with canonical forms over ordered rays. J's executor enumerates trees and flags cycles.
  - It uses Robinson unification with the occurs check, actualisation, the R00 wired cut, and a separately coded branchwise substitution.
- **Bounds** are stated in each output line.

## 4. Files and how to rerun them
Folder: /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-B4/verifyJ. It is in the scratchpad and not durable; nothing is on a branch, in a PR or on #58.

| File | sha256 prefix | Content |
|---|---|---|
| vjlib.py | 940ef956a4d5 | semantic model |
| vj_pullbacks_lib.py | cff03f7d0c25 | universal-property checker; β for p and pred |
| vjstellar.py | bb7386127dce | executor |
| vj_fibres.py / .out | 8388a749672e / 643d1d560045 | J2.1, J2.2, J4.1, J5.1 table, J6.1 |
| vj_pullbacks.py / .out | c3f554df9cea / 06c91024f369 | J3.2–J3.4, J4.2, J1.8(e), the coordinator's reading |
| vj_stellar.py / .out | 12f2f7992ba1 / d6ea6828907a | calibrations, J1.1, stellar fibres |
| vj_extra.py / .out | 297f1a110acd / 9e6cf97a2f69 | J3.1 counterexample, !: E → U, pred in 𝒞_fto, J7.1 |
| vj_sums.py / .out | ef7adb32498d / 8235ebc5da81 | J1.8(d) |
| records/ | — | six #58 comments, fetched read-only |

Rerun: `cd <folder> || exit 1`, then `python3 -I <script>.py > <script>.out`. This uses Python 3.14.0, standard library only, and each script takes under 10 s. The scripts put their own folder on sys.path, because -I does not.

## 5. Slips
1. Every Bash command began with `cd <my folder> || exit 1`. Nothing ran in /root/synthetic/transcendental-syntax.
2. **Listings of the parent folder target-B4 and its briefs/ folder.** They showed the other agents' folder and brief names. I read only final-verifyJ.md.
3. **Read-only access outside my folder**, always from my folder:
   - the evidence worktree, with Read, `ls`, `cat` and `grep`: the two reports, J's brief, the README, J's .out files, H's h10_jcheck.out, and a `grep` of K's report;
   - the thesis text, with `grep`, `sed` and `awk`;
   - six read-only `gh api` calls for #58 comments. Three were named in the brief; I added 7224838632, 7225524588 and 7225925637 for the B1–B3 definitions.
4. **A pointless command.** `python3 -I vjpath_fix_dummy.py` named a script that does not exist, so nothing ran.
5. **Bytecode.** Python wrote `__pycache__/` in my folder.
6. **Two script errors,** fixed before any result was taken: the import path, and a parameter-name clash in `homs`.
7. **Nothing else:** no downloads, no Lean, no GitHub writes, no edits outside my folder, no subagents, and no contact with other agents.