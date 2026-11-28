# Verifier VTs: TS's Theorems 3 and 4, gates 1–6, the table, and (TS-H4)

**Conventions.**
- **Locations** follow TS:
  - an arrow Θ → Δ sits at L(Θ, Δ) = {i : Θ, o : Δ};
  - a type sits at its own site {o}.
- **Equalities:**
  - ~ps: star by star, with one renaming per star;
  - ≃_c: P_sh verdicts against every typed interface test at the location;
  - "same function": equal functions on closed points.
- **Regime:** R_c⁺, that is, H's R_c with VH's repairs and nested sorts, the typed universe, and interface tests with blank stars allowed.
- **"Arrow"** means an R_c⁺-admissible arrow (typed, determinate, one input leaf, pairwise non-unifiable guards) that is also exhaustive.
- **"Member"** means a member of ⊢ Θ^⊥, Δ under R00's sequent convention.
- **My executor** is `vts.py` (§3).
- **Bounds:**
  - verdicts at VB 8; an overflow is counted separately and never counts as a pass;
  - executions at VB 14, with an assertion that nothing overflows.

## 0. Verdicts in brief

| # | Claim | Verdict | One-line reason |
|---|---|---|---|
| 1a | Thm 3: P is a generated type; legs typed, determinate, disjoint, exhaustive | **confirmed** | Re-derived. 280 pullbacks (TS's 40 presentations twice, 6 hand cases, 194 random general cospans), 0 failures |
| 1b | The square commutes on the nose | **confirmed** (~ps) | Both composites execute to ⊎[ι(ρ) ↦ t_kθ]. 280/280 executed, 0 frozen rays |
| 1c | Mediator r°∘⟨τ,u⟩ is total exactly on cones; β | **confirmed** | Re-derived; it needs determinacy of ⟨τ,u⟩. 13,112 mediators executed by the wired cut (TS executed only 908+640 and used a branchwise formula for the rest) |
| 1d | Uniqueness | **confirmed** (≃_c) | Follows from Lemma D and the key lemma. At every tested stage, m′ ↦ (π̄₁m̄′, π̄₂m̄′) is a bijection onto the cones |
| 1e | Key lemma, with non-linear guards and nested sorts | **confirmed** | Re-derived. Checked by direct matching on every closed pair, with non-linear guards on both sides, correlated outputs and E×B |
| 1f | "Uniformly in σ" | **confirmed, with a precision** | It is one deterministic rule on presentations, with no per-σ choice. Only the pieces come from execution. The order, region types, nesting, legs and r° come from a written-down rule. The canonical order is load-bearing: without it, shuffling a presentation changes P in 103/200 cases |
| 1g | Instances (full splits, id_B, kernel pair, the 16 σ on 2×2, EQ) | **confirmed** | TS's table reproduced literally. The cone total of 43,594 is recounted exactly |
| 1h | ts3's "400 non-cones … every one fails the point test at an uncovered c" | **refuted** (minor) | On TS's own script and executor, 81 of the 400 have an *empty* mediator. The script recorded them as failing without running the test; the test passes all 81. They fail [−i(c)] ⊎ ε instead |
| 2 | Theorem 4 | **confirmed** | Representability natural in Δ; stability by pasting; functoriality; strict reindexing; every needed square checked. TS's own "on the nose" check was vacuous; I tested the statement directly (200/200) |
| 3 | Family, sections 2^{#σ̄⁻¹(a)}, VJ's artefact | **confirmed, with a precision** | 272 executed cuts match the counts. Determinacy is load-bearing: a non-determinate *member* u : 1 → E has p∘u ~ps const a and is ≃_c to no arrow, so over members Tm_1(a) has at least 3 elements |
| 4 | Lemmas A–D against TFb's precisions | **confirmed as TS states them** (TS's "admissible" includes determinacy); **gap (wording)** in two places | Disjointness: TS already uses vars(t) ⊆ vars(π). Lemma C: correct as stated. "Comonoid morphism" listed under Lemma D: true only up to ≃_c and only in one-leaf form. All universal properties quantify over determinate arrows, but two sentences drop the qualifier |
| 5 | Adequacy: M_c^gen ≃ FinSet_{≠∅}, P_σ ↦ the FinSet pullback | **confirmed** | FinSet enters the proofs of Thms 3–4 only through separation (Lemma D), never as an equivalence. Precision: TS's universality *computations* are function-level |
| 6 | Mystery of incarnation | **confirmed** | Terui preprint pp. 40–41 read on my renders; the quote is accurate. D1 re-derived and computed; the analogy is labelled as such |
| 7 | Lemma U | **confirmed** | (U4) fails necessarily, and every single rule is a proposition times a constant. Precision: §1.6's presentation counts are lower bounds from a sample |
| 8 | Generated-or-supplied table | **gap** | D, σ×q, the wiring K and determinacy are supplied but not listed. P, the legs and r° are produced by a supplied syntactic rule from executed pieces |
| 9 | Dependence on (TS-H4) | **(TS-H4) holds in TS's generality; TS is no longer conditional on it** | TFa's theorem re-derived. 115,528 S-tests at E, 2×2 and pullback objects, over all typed points: 0 mismatches. Every written (⇒) proof (TS, TFa, VH) has a gap at the empty arrow, repaired with ε |

## 1. Details

### Claim 1: Theorem 3 (TS §1.3)

**Setting.**
- σ = ⊎_k[π_k ↦ t_k] : Δ → Γ and q = ⊎_l[χ_l ↦ s_l] : X → Γ are arrows.
- Locations: legs at L(P, Δ) and L(P, X); r° at L(Δ×X, P); mediators at L(Θ, P).
- Equalities: ~ps for the square and for β on full splits; ≃_c for β in general and for uniqueness.

**(a) P and the legs [verified: you].**
- **Typing.** Robinson unification of two terms of one sort decomposes position by position. So the mgu binds every variable to a term of its own sort.
  - It cannot fail by the occurs check: that would need a finite sort to contain itself.
  - Hence π_kθ ∈ T_Δ, χ_lθ ∈ T_X and ρ ∈ T_R. R is a right-nested product of variable sorts (1 if there are none), and P is a right-nested sum of the R's: a generated type.
- **Determinacy.** vars(π_kθ) and vars(χ_lθ) are both contained in vars(J) = vars(ρ).
- **Disjointness and exhaustiveness.** Different pieces have different injection paths. Each ρ is linear in variables of inhabited sorts.
- **Pieces pairwise non-unifiable.** A common closed instance would give one to π_k and π_k′, or to χ_l and χ_l′. In the typed universe, unifiable means having a common closed instance.
- **Membership.** The legs are members by (TS-H4), now a theorem (claim 9).
- [computed: v3]
  - 560 legs, all admissible and exhaustive.
  - P exists iff the FinSet pullback is nonempty: 26 random cospans have no pieces, and all 26 have an empty FinSet pullback.

**(b) The square [verified: you].**
- π₁'s output at a piece is π_kθ, an instance of π_k. By disjointness it unifies with no other σ-guard.
- So σ∘π₁ is ⊎[ι(ρ) ↦ t_kθ], up to the renaming of ρ that a var–var binding of the mgu can produce.
- Likewise q∘π₂ is ⊎[ι(ρ) ↦ s_lθ], and s_lθ = t_kθ. The two are ~ps.
- [computed: v3] 280/280 executed, 0 frozen rays.

**(c) Key lemma [verified: you].**
- **Matching.** For closed d and x: d = π_kψ and x = χ_lψ′ for unique k and l, since σ and q are exhaustive and disjoint.
- **(⇒)** If σ̄(d) = q̄(x), then ψ ∪ ψ′ (variables renamed apart) unifies t_k and s_l. With an idempotent mgu, ψ ∪ ψ′ = θ;(ψ ∪ ψ′), so J(ψ ∪ ψ′) = pair(d, x).
- **(⇐)** If pair(d, x) = Jγ, then d matches π_k with θγ. Then σ̄(d) = t_kθγ, which **uses determinacy** (vars(t_k) ⊆ vars(π_k)). This equals s_lθγ = q̄(x).
- **One piece.** The pieces are disjoint.
- **One instance.** ρ lists every variable of J exactly once, and a match fixes all of J's variables.
- **Non-linear guards** change nothing: ψ is still a function on vars(π_k), and matching a non-linear pattern is still unique.
- **Nested sorts** enter only through typed mgus.
- [computed: v3] For every closed (d, x) of every pullback: (d, x) is in the FinSet pullback iff pair(d, x) is an instance of exactly one piece. The closed points of P biject with the FinSet pullback via (π̄₁, π̄₂). 0 failures, including:
  - σ = [pair(e,e) ↦ e] + …;
  - non-linear guards on both σ and q;
  - the diagonal against swap (correlated outputs);
  - E×B → E against id_E and against a collapsing map.

**(d) Existence, totality and β [verified: you].**
- **Pointwise cone.** The probe [−i(c)] ⊎ [+o(σ̄τ̄(c))] passes σ∘τ, hence passes q∘u (Lemma C).
- **Totality.**
  - Let γ be the alternative of ⟨τ,u⟩ that covers c. Its output, instantiated at c, is an instance of a piece.
  - By the mgu's factorisation, c is an instance of γθ′.
  - Disjointness of m needs ⟨τ,u⟩ to be determinate, which it is, by T3(b).
- **β.**
  - π₁∘m = ⊎[αθ″θ′ ↦ aθ″θ′]: this is τ refined twice. Both refinement families are exhaustive and disjoint; the second only on cones.
  - So π₁∘m ≃_c τ by Lemma B, or directly by Lemma D.
- [computed: v3] 13,112 mediators executed by the wired cut:
  - all admissible and exhaustive;
  - π_i∘m, executed, computes τ̄ and ū;
  - β ~ps for every full-split cone.
- [computed: v11] 12 random cones with non-full-split presentations:
  - β holds only ≃_c in general (both legs ~ps in 3 of 12);
  - 2,604 battery tests, 0 separating.
- TS's correlated mediator m = [x ↦ pair(x,x)] (for const a, cone (id_B, inl_E)) reproduced by execution: 680 tests, 0 separating.

**(e) Uniqueness [verified: you].**
- m̄′(c) is fixed by (τ̄(c), ū(c)) through the key lemma; then Lemma D gives m′ ≃_c m.
- [computed: v3] At every stage tested:
  - m′ ↦ (π̄₁m̄′, π̄₂m̄′) is injective on all functions Θ → P;
  - its image is exactly the set of cones;
  - #cones = |P|^|Θ|.

**(f) "Uniformly in σ" [verified: you, with a precision].**
- **The rule.** PB is one deterministic algorithm on presentations:
  1. write down σ×q;
  2. execute D∘(σ×q);
  3. read off the guards;
  4. sort them by a fixed total order on renaming-classes of terms;
  5. take region types in order of first occurrence (renaming-invariant);
  6. build a right-nested sum;
  7. read off the legs and r°.
- **No per-σ choice.** The canonical order is a global order, supplied. It is not chosen per σ.
- **What execution does.** Only step 2 is interaction. Steps 1 and 3–7 are a written-down rule.
- **The rule reads presentations.** P_σ depends on σ's presentation: const a gives (1+1)×(1+1) from one rule and (1+1)+(1+1) from the full split. So Theorem 4 needs the canonical presentation (the full ground split), a further supplied normalisation.
- [computed: v4]
  - Shuffling and renaming a presentation: P unchanged in 200/200 cases, with the sort.
  - Without the sort, P changes in 103/200.

**(g) Instances [computed: v3].** TS's table reproduced literally:
- id_B gives E, with π₁ ~ps p and π₂ ~ps η_E;
- const a gives Δ×(1+1), and const b gives Δ×1, at Δ = 1, B, E and B×B;
- swap gives 1+(1+1);
- the kernel pair gives ((1+1)×(1+1))+(1×1);
- π₁ gives (B×(1+1))+(B×1);
- EQ gives (B×(1+1))+(1+1);
- the output-variable σ gives (1+1)+(1+(1×(1+1)));
- XOR and AND-like match TS's output;
- every full split out of E and out of B×B gives +_d A(σ̄(d)) literally (24/24).

The cone total over TS's 40 presentations at stages 1, B, E and B×B is 43,594, matching TS. I also recounted it by hand as Σ_σ (n+n²+n³+n⁴), with n = |P_σ| = 2·#σ̄⁻¹(a) + #σ̄⁻¹(b).

**(h) The non-cone claim [refuted: you; computed: ts_copy/ts3_instr.py].**
- **The rerun.** I ran an instrumented copy of TS's own ts3_pullbacks.py, tsgen.py and vh.py. The hashes match TS's report, and the summary is otherwise identical to TS's.
- **The finding.** 81 of the 400 non-cones have an empty mediator m.
  - TS's line `verdict(m, [tpoint(c)]) if m[2] else (False, {})` records them as failing without running the test.
  - On TS's own executor, the point test passes all 81, with 1 class: the point alone.
- **The hand counterpart.** TS §1.0 says "a non-exhaustive arrow gets 0 classes from the point at an uncovered closed point with no consumer". This is false for the empty constellation.
- [computed: v3(e)] Of 274 random non-cones:
  - 118 have an empty m; the bare point test passes all 118, and [−i(c)] ⊎ ε fails all 118;
  - 156 have a non-empty m; the point test fails all 156.
- **What survives.** The Corollary "(τ, u) is a cone iff one executed constellation is a member", with ε as the witness.

### Claim 2: Theorem 4 (TS §1.4)

**Hypotheses:** Theorem 3 and Lemmas A–D. **Equality:** ≃_c on classes, ~ps on presentations.

**(a) The natural model.** Composition is associative and unital on classes, and a congruence, so Ty and Tm are strict presheaves.

**(b) Representability [verified: you; computed: v4].**
- M(Δ, Γ.σ) ≅ Σ_f Tm_Δ(σ∘f) is the pullback property of Theorem 3, read in presheaves.
- Checked for 42 (Γ, σ, Δ) cases, with every composite executed.
- The inverse (f, u) ↦ r°∘⟨f, u⟩ returns m.

**(c) Stability [verified: you; computed: v4].**
- The outer rectangle and the right square are pullbacks, so by pasting the left square is too.
- q(id) ≃_c id and q(ττ′) ≃_c q(τ)q(τ′), by uniqueness.
- 178 (σ, τ) cases over Γ ∈ {B, E, B×B}, 0 failures in:
  - q(τ);
  - both leg equations;
  - the left square as a pullback at stages 1 and B;
  - functoriality;
  - Γ.σ[τ] as a literal object.

**(d) Strict reindexing [verified: you; computed: v4, 200 random triples].**
- 0 failures in:
  - associativity ~ps;
  - the same P from both bracketings;
  - u[τ][ρ] ~ps u[τ∘ρ] and p∘(u∘τ) ~ps (p∘u)∘τ.
- **On the nose on canonical presentations.** The executed composite of two full ground splits is ~ps the full ground split of the composite: 200/200.
  - TS's ts4(4) applied full_split after every composite, so its "0 failures" reduces to equality of functions and does not test this statement.
- **A split structure.** Γ.σ depends on σ's class only through the canonical presentation. So Γ.σ[id] = Γ.σ and Γ.σ[ττ′] = Γ.σ[τ][τ′] hold literally. With q(id) = id and q(ττ′) = q(τ)q(τ′) on classes, this is a split comprehension structure in M_c^gen.

**(e) The terminal context.** 1.A[a] = 1+1 and 1.A[b] = 1 from canonical presentations; 1×(1+1) and 1×1 from one-rule presentations. There are 2 and 1 closed terms.

**The naturality squares the proof needs, all checked:**
- p∘− natural: p∘(u∘τ) = (p∘u)∘τ.
- The representability bijection natural in Δ, both directions: 84 executed checks.
- π₁^σ∘q(τ) = τ∘π₁^{στ}.
- π₂^σ∘q(τ) = π₂^{στ}, which is the generic term's stability.
- Functoriality of q.

### Claim 3: the family and the dependency gate (TS §§1.1–1.2)

**Locations:** L(E, B) for p; L(Θ, E) for u, with p∘u at L(Θ, B). **Equalities:** ~ps and ≃_c.

[verified: you; computed: v12, v0]

**The family p.**
- p is admissible, determinate and exhaustive, and p ~ps [const_a, const_b].
- It passes the S-tests 48/48. Without its inr alternative it fails 12/48. With overlapping guards it is not admissible and passes 0/48.
- p against its full split: 648 tests, 0 separating, 1 overflow.
- β: p∘inl ~ps const_a, with 1 of 2 saturated diagrams correct; likewise p∘inr ~ps const_b.

**Comonoid laws.**
- (p⅋p)∘δ_E ~ps δ_B∘p, with 4 saturated diagrams, 2 correct and 0 frozen.
- (p×p)∘δ^× ~ps δ^×∘p.
- !_B∘p is not ~ps !_E, but ≃_c: 516 tests, 0 separating, 8 overflow.
- ε_B∘p ≃_c ε_E: 16 tests, 0 separating.
- 150 random arrows, nested and non-linear: δ-natural on the nose in both forms, 0 failures. A fresh output is not δ-natural.

**Sections.** 272 executed cuts p∘u (783 correct diagrams, 0 frozen):
- stage 1: 2 and 1;
- stage B: 4, 2, 2, 1;
- stage E: 8, 4, 4, 2, 4, 2, 2, 1;
- also at 1+(1+1) and B×B (all 16 σ);
- 0 mismatches with 2^{#σ̄⁻¹(a)};
- 8,192 battery tests of sections against σ: 0 separating, 0 overflow;
- 272/272 probes separate the non-sections.

**The gate's iff.**
- If the family is a proposition times K, every inhabited F_σ is ≅ C(−, K).
- Otherwise two closed points have inhabited fibres of different sizes, and stage 1 separates them.

**VJ's artefact.**
- 1 is terminal: there is one function into 1 at every stage (4 stages, 7 presentations each), and id_1 against const ⋆ gives 304 tests with 0 separating.
- So ! : E → 1 has one substitution per stage, and the artefact cannot arise.

**Precision: determinacy is load-bearing [computed: v12, v10].**
- Take u = [x ↦ inl(v)] : 1 → E, with v : 1+1. It is not admissible (not determinate), but it is a member: 24/24 S-tests.
- Executed, p∘u ~ps const a.
- Probes separate it from both determinate sections: it passes both (⋆, inl a) and (⋆, inl b).
- So counted over members, Tm_1(a) has at least 3 elements. TS's 2 is right only because TS's arrows are determinate by definition.

### Claim 4: Lemmas A–D against TFb's precisions

**Lemma A (disjointness needs a determinate first factor) [verified: you].**
- TS's own Lemma A already says "Disjointness … uses vars(t_α) ⊆ vars(π_α)", so it agrees.
- Precision: "unital up to ~ps" holds for the one-rule identity only. The η-split identity is only ≃_c (TFb).

**Lemma C [verified: you].**
- TS states it for "admissible, exhaustive f", and TS's admissible includes determinacy. So it is correct as stated.
- TFb's 115 counterexamples lie outside TS's hypothesis. I confirm one: [x ↦ v] passes every probe and is a member.

**"δ-natural on the nose" and Lemma D [gap (wording): you].**
- TS lists "every M_c^gen arrow is a comonoid morphism (§1.1)" under Lemma D's consequences.
- From Lemma D this holds only up to ≃_c, and only for the one-leaf form.
- The ⅋-form is not at a single-leaf location, so Lemma D does not apply to it.
- The on-the-nose fact is an execution fact (J1.2's argument, which needs determinacy and disjoint guards). TS's §1.1(d) cites exactly that, and it holds (150/150).

**Member versus arrow [verified: you; gap (wording)].** Every universal property quantifies over M_c^gen arrows, which are determinate:
- the pullback (existence and uniqueness);
- representability;
- terminality;
- D1;
- Theorem 2.

In the Corollary, m is determinate by construction. Two sentences omit the qualifier:
- the hypothesis line "(TS-H4) Membership ⟺ exhaustive";
- Theorem 4(a): "Terms are interaction-defined: u ∈ Tm_Δ(σ) iff p∘u ≃_c σ".

Read over members, the second is false (claim 3's example).

### Claim 5: Adequacy (TS §1.5)

**The comparison functor [verified: you].** Φ : τ ↦ Ground(τ), f ↦ f̄ is:
- a functor, by Lemma A;
- faithful, by Lemma D;
- full, since every full split is an arrow by (TS-H4);
- essentially surjective onto FinSet_{≠∅}, via 1+(…+1).

**P_σ maps to the FinSet pullback** by the key lemma (bij_bad = 0 on 280 pullbacks).

**FinSet only as an oracle.**
- In the *proofs* of Theorems 3–4, closed points enter only through probes and separation, and the key lemma is syntactic matching. The equivalence is never used to transport the construction.
- Precision: TS's universality *computations* (ts3, ts4) are function-level. They evaluate f̄ by matching, and enumerate cones with the reference function pbar. Stellar execution was used for 908 + 640 samples.

**Differences [computed: v56].**
- Presentations per class of B → B: exactly 9–10 (TS 9–10).
- (1+1)+1 ≠ 1+(1+1).
- No empty object.
- The absolute-point test: pair(v, v) passes with 1 class, and pair(v, w) fails with 2. Reproduced.
- To add: non-determinate members of ⊢ Θ^⊥, Δ exist (TFa; claim 3).

### Claim 6: the mystery of incarnation (TS §1.4(f))

**The source.** Copied to src-terui/terui.pdf (sha256 b2c6ccbf914a, the same file as SA's) and rendered.
- [source: Terui, *Computational Ludics*, author's preprint 17 Nov 2008, PDF p. 40 (printed 40)]: Theorem 4.14(2), |α(P₁,…,P_n)|_α = Σ_α a(x⃗_a).[…]^⊥. Then "In particular, we have: … |&(P,Q)|_& = π₁(x₀).P + π₂(x₀).Q".
- [source: same, PDF p. 41 (printed 41)]: "&(P,Q) = ι₁⟨P^⊥⟩^⊥ ∩ ι₂⟨Q^⊥⟩^⊥ whereas the RHS is a cartesian product. Hence it states that intersection and cartesian product are the same up to incarnation, and is called the *mystery of incarnation* in [9]."
- TS's citation and quote are accurate (TS omits only "Hence it states that" and "in [9]"). The instance is stated just after 4.14's proof, as a consequence of 4.14(2).

**D1 [verified: you; computed: v4].**
- 36 (Δ₁+Δ₂, σ) cases: the bijection with pairs, [u₁,u₂]∘ι ~ps u_i executed, and p∘[u₁,u₂] ~ps [p∘u₁, p∘u₂]. 0 failures.
- u = [x ↦ inl(x)] against [u∘ι₁, u∘ι₂]: 360 tests, 0 separating.
- P_{[σ₁,σ₂]} equals P_{σ₁}+P_{σ₂} up to re-bracketing (36/36).

**The analogy.** incarnation ↔ η-refinement is labelled as an analogy, and it is apt: a section over Δ₁+Δ₂ lives at (Δ₁⊕Δ₂)^⊥ = Δ₁^⊥ & Δ₂^⊥. The labelling is correct.

### Claim 7: Lemma U (TS §1.6)

**(U4) fails, necessarily [verified: you].**
- A single exhaustive guard on a sum type is a variable x : E.
- T_B has no position of sort E, so the output is ground.
- [computed: v56] The one-rule arrows E → B are exactly aaa and bbb.

**Every single-rule display map is a proposition times a constant [verified: you].**
- The output is ground, or inl/inr of a variable of sort 1: the map is constant.
- Or the output is a variable y : B. That y occurs once, since an exhaustive guard shares variables only at singleton sorts, and then both fibres are ≅ the product of the other variables' sorts.
- [computed: v56] 38 single rules over 13 types, including non-linear guards at singleton sorts: all are of this form.

**(U3) fails.** η identifies distinct presentations.
- Precision: §1.6's "8–10, 15–20, 11–37 per class" are lower bounds from a 300-arrow random sample (ts6).
- Exact counts over all linear presentations: 9–10 for B → B and 27–31 for E → B. §1.5 says 9–10 for B → B, so §1.5 and §1.6 disagree.

### Claim 8: the generated-or-supplied table (TS §2) [gap: you]

**Listed as supplied, correctly:**
- the canonical order and the right nesting ("the rule");
- the pairing ⟨τ,u⟩ as a joint refinement, for mediators;
- the canonical presentation;
- the quantification over stages, in the context-category row.

**Supplied but not listed:**
- D = [pair(z,z) ↦ ⋆], a written-down partial recogniser;
- the joint split σ×q (also a written-down joint refinement);
- the wiring K;
- **determinacy**: TFa shows it is not generated, and claim 3 shows it is load-bearing.

**Overstated as "generated by interaction":**
- In the pullback row, "P built by + and × from the pieces' variable sorts" and "legs read off the pieces" are the supplied rule applied to the executed pieces. r° likewise.
- Interaction generates the pieces, the commuting of the square, the mediator's execution, membership, β and uniqueness.
- "P is a generated type" is right in the grammar sense: no type of a given size is supplied.

### Claim 9: dependence on (TS-H4)

**TFa's theorem, re-derived [verified: you].**
- **Root forcing.** Every member of a type at {o} passes ∅ and ε, hence is one star with one − ray. So the members of A are the typed points [−ℓ(t)], t ∈ T_A, including generic, partial and correlated points.
- **Co-points** (TFa's Lemma B; VH's open condition).
  - A − ray in a test, or two + rays at o in one star, breaks H3_c or adds a component.
  - So a test is (G, k), and #classes = [G = ∅ or t ⊔ some g] + k.
  - The generic point forces k = 0, and then G is empty, a total single consumer, or an exhaustive disjoint split.
- **R00's convention.** `placed`/`sequent` = neg of the pretensor of the formulas' `tests` [source: Lean, d2-reading, Interpretation.lean ll. 437, 552–563; BehaviourConnectives.lean l. 81]. So ⊢ A^⊥, B = (A ⊙ B^⊥)^⊥.
- **(⇐).** The skeleton is a path, so there is one shadow. Grounding gives a correct diagram, for *every* typed point.
- **(⇒) [gap: you, in TS §1.0, TFa §1.5 and VH (J-H6)].** "The point at an uncovered c with no consumer gives 0 classes" fails for the empty arrow, which gets 1 class. Use [−i(c)] ⊎ ε, which gives 2.

**[computed: v9]**
- 174 arrows over 9 type pairs (E, B×B, and pullback objects as domains and codomains; 90 exhaustive and 84 not):
  - 115,528 S-tests with all typed points of the domain (capped at 60);
  - member ⟺ exhaustive: 0 mismatches, 0 overflow.
- The empty arrow: the point test passes 9/9, and the ε-test fails 9/9.
- Bounded co-point enumeration at B, E, 2×2 and 1+(1+1): 1,653 candidate tests, 0 mismatches with the classification.

**Conclusion.** (TS-H4) holds for every single-leaf generated type TS uses, at non-closed points too. So TS's results are **no longer conditional on (TS-H4)**. They rest on:
- the supplied regime (typed universe with nested sorts, typed duality, H3_c with bundles, P_sh, interface tests with blank stars);
- R00's sequent convention, applied outside R00;
- determinacy, supplied as part of admissibility.

(TS-H5) is used only in the alternative uniqueness proof, and TFb proved it (R7).

## 2. Repairs
1. **(TS-H4) (⇒), in TS §1.0** (likewise TFa §1.5, VH (J-H6)). "Let c be uncovered. If f has a star, [−i(c)] ⊎ ∅ gives 0 classes; if f is empty, [−i(c)] ⊎ ε gives 2." The statement and the Corollary of Theorem 3 survive.
   - Correct ts3's claim to: "319 non-empty mediators fail [−i(c)]; 81 empty ones fail [−i(c)] ⊎ ε."
2. **Lemma D's consequence.** "Comonoid morphism: δ-natural on the nose by execution (determinacy, disjoint guards); ε-natural up to ≃_c (Lemma D or η-ref). The ⅋-form lies outside Lemma D."
3. **Theorem 4(a).** "Terms are the *arrows* u : Δ → E (determinate: supplied) with p∘u ≃_c σ. The judgment is decided by execution and the pole."
   - The (TS-H4) line should read "for R_c⁺-admissible single-leaf arrows".
4. **The §2 table.**
   - Add to "supplied": D, σ×q, K and determinacy.
   - Move "P built by + and ×", "legs read off" and r° to "a supplied rule applied to executed pieces".
5. **Lemma A.** "Unital up to ~ps for the one-rule identity; up to ≃_c for η-split identities."
6. **§1.6.** The presentation counts are sample lower bounds; exact counts are 9–10 (B → B) and 27–31 (E → B).
7. **§1.5's differences.** Add the non-determinate members.

**What survives:** everything. Theorems 1–4, D1, gates 5–6, and the exit in M_c^gen, now unconditional on (TS-H4) and relative to the supplied regime.

## 3. My independent code, and how it differs
**`vts.py`** is written from H §1.2, VH §2 and the TF briefs, not from any agent's code. It differs from vh.py, tfsorts.py, gvh.py and tsgen.py in these ways:
- **Terms:** ('?', name, sort) and (ctor, args…).
- **Unification:** recursive Robinson.
- **Typing:** checked at every occurrence, so a name with two sorts is rejected.
- **H3_c:** from the definition, with split-shape clauses and "meets each alternative at most once".
- **Shadows:** bundles labelled (site, sign) with no rank, and brute force over label ties.
- **Diagram canonical forms:** breadth-first from every root. VH's are depth-first.
- **The wired cut:** general, with several wires, so the ⅋-form δ cut is executed.
- **Mediators:** always executed, never branchwise.
- **PB:** re-implemented from TS's report text.

**Cross-checks.**
- Calibrated (v0) against known facts: η_B ≃ id_B; VH's cover counts 3 and 4 at VB 6 and 8; p's 48/48; the 4-saturated/2-correct δ cut; TFb's non-determinate Lemma C case.
- **Cross-run (v10).** My S-tests and random tests through my executor and through an unmodified copy of TFa's executor (vh.py + tfsorts.py):
  - members: p, legs, mediators, the empty mediator, non-determinate members;
  - 3,094 pairs, 0 disagreements, 3 overflows excluded.
- TS's own ts3 was rerun from a copy, instrumented (claim 1h).

**Bounds.**
- Verdicts at VB 8; executions at VB 14, asserting no overflow.
- Stages have at most 4 points. Cones at stages 1/B/E are exhaustive; at E and B×B they are sampled, 120 per (σ, stage).
- Random cospans: |Δ||X| ≤ 40.
- Overflows: v12 1/8/4; v11 at most 2 per line; v9 0; v4 0.

## 4. Files, and how to rerun them
Folder (scratchpad, not durable; nothing is on a branch, in a PR or on #58): /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-TF/verifyTs

| File | sha256 prefix (.py / .out) | Content |
|---|---|---|
| vts.py | 95eac4676a03 | Executor, model and PB |
| v3_lib.py | f9a01860c851 | Random arrows |
| v0_calib | c78031bf3c54 / 32260b464557 | Calibration |
| v3_pullbacks | f998a70d691b / fd44a5e78d3d | Theorem 3, non-cones |
| v12_gates | 59208fb18b73 / a551c698c0d5 | Gates 1–2, determinacy |
| v4_comprehension | 6c20ec1cf290 / d68af65af4ad | Theorem 4, D1 |
| v56_adequacy_U | ba26f26fddd3 / e9c0b4e3411a | Gates 5–6 |
| v9_tsh4 | 6f4959398229 / 91b73a513337 | (TS-H4), co-points |
| v10_crossrun | f865e4857295 / 24a9f965287d | Against TFa's executor |
| v11_misc | 5eb16d0ea073 / 31335da63baf | Lemma B (non-linear), β batteries |
| ts_copy/ts3_instr | a2c2d23e284d / 7865759b6bad | TS's ts3, instrumented |

- **Also in the folder:**
  - v3_pullbacks.first.out, a first run with my own malformed inputs (superseded);
  - records/, 14 #58 comments;
  - src-terui/ and renders/terui-39…42.png (pp. 40 and 41: c21c4fd09cdf, b7bdce964a91);
  - tfa_copy/ and ts_copy/, copies of agents' code.
- **Rerun:** `cd <folder> || exit 1`, then `python3 -I vN.py > vN.out`. For the instrumented script, `cd <folder>/ts_copy || exit 1`, then `python3 -I ts3_instr.py > ts3_instr.out`.
- **Running times:** v3 115 s, v56 78 s, v9 72 s, v4 39 s; the others under 15 s; ts3_instr about 90 s.

## 5. Slips
1. **Listings outside my folder.** My first command listed the judgment-TF evidence tree, including briefs/. That showed the names final-verifyTa.md and final-verifyTb.md. I did not open them, or any other verifier's folder.
2. **Read-only access outside my folder:**
   - the evidence worktree: Read, cat, sed, grep, ls, head, tail, diff, sha256sum, and cp of TS's vh.py, tsgen.py and ts3_pullbacks.py and of TFa's vh.py and tfsorts.py;
   - the B4 evidence;
   - d2-reading: grep and sed;
   - the scratchpad's Terui PDF, copied into src-terui/ and rendered with pdftoppm.
3. **GitHub.** 16 read-only `gh api` calls, covering 14 distinct records; two were fetched twice.
4. **Agents' code.** I ran an instrumented copy of TS's ts3 (made with sed in my ts_copy/), and imported copies of TFa's executor in v10. The brief permits both.
5. **The Python form.** Scripts ran as `timeout N python3 -I <script>`: the required form, wrapped in `timeout`.
6. **Bytecode.** Python wrote `__pycache__/` in my folder, in ts_copy/ and in tfa_copy/.
7. **A temporary file.** I created, ran and then deleted dbg1.py in my folder.
8. **Nothing else.** Nothing ran in /root/synthetic/transcendental-syntax: every Bash command began with `cd <my folder> || exit 1` or `cd <my folder>/ts_copy || exit 1`. There were no GitHub writes, no downloads, no agents launched, no contact with other agents, and no `python3 -`, `-c` or `-m`.