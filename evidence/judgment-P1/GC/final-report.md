# Agent GC: compositionality at generic and correlated points (review 32, P1b). Report

All results are in my scratchpad folder only: nothing is committed, on a branch, in a PR or posted. DT relayed nothing during my run, so DT's results enter only as the hypotheses (GC-H1) and (GC-H2).

**Scope of every result unless stated.** R_c⁺ exactly as fixed in final-TFa: typed duality, 𝒰_c with nested sorts and one sort per name, H3_c with bundles, P_sh, VH's repairs, interface tests, blank stars.
- **Fragment ("all-typed"):** single-leaf generated types τ ::= 1 | τ+τ | τ×τ, their ⅋-stages where used, and wired cuts. Every site is case-typed.
- **Equalities:** ~ps (equal sliced presentations up to renaming and order); ≃_c (R_c⁺ verdict equality against typed interface tests at the location); ≃ (the same in my extension 𝒰_c^nd, whose test class is larger).
- **Ground relation GR(v):** for a star, its sort-respecting closed instances, as tuples over its ports (site, sign, rank). For a bundle, the union over its alternatives. For a single-leaf candidate f at {p: A, q: B}, R_f ⊆ CP(A)×CP(B). For a point a, U(a) = ⋃ inst.

## 0. Answers in brief

- **C0, sources: read, labelled (§1.1).**
  - Seiller keeps every pair of slices through execution (Def 17).
  - He observes by a real-valued measurement that is linear in slices, and uses observational equivalence. His closure principle (adjunction) holds for all projects because wagers absorb what execution hides.
  - Locus Solum normalises slice by slice (pull-backs). Its associativity needs no totality hypothesis, and its closure principle follows from associativity plus separation.
  - Basaldella–Faggian's (BF) τ-sums keep the nondeterministic branching through normalisation, but orthogonality to a sum is demonic: total for each choice.
  - P_sh is angelic and idempotent over alternatives. ES2022's Ex keeps no record of alternatives.
- **C1: theorem.** (K1), (K2) and (K3) are one phenomenon: Ex forgets P_sh's identification of diagrams by shadows.
  - Criterion (R5): Ex is exact iff every shadow class of correct saturated diagrams is re-inferred by R_c as one vertex of the result.
  - K1 is a class re-inferred with overlapping + guards. K2 and K3 are classes of at least two producers.
  - Minimal examples were computed on two executors.
- **C2: construction (R6).**
  - Ex_sl = Ex plus one labelled bundle per shadow class.
  - 𝒰_c^nd admits labelled bundles: their guards may overlap ("nondeterministic splits") and they may hold producers. Unlabelled stars keep R_c's inferred splits unchanged.
  - The pole P_sh is unchanged.
  - Supplied: the labels, the relaxed shape, and the grouping rule.
  - The angelic reading is forced by conservativity: BF's demonic reading changes R_c⁺ verdicts.
- **C3: theorem in the all-typed single-leaf fragment** (hand proofs; checked on two executors and against an independent Rel model).
  - (a) Members compose. g∘f has relation R_g∘R_f. Composition is associative and unital up to ~ps (on the nose), and ≃ is a congruence.
  - (b) The closure principle holds at every absolute point that meets at least one guard. For members that is every point: closed, generic (including generic points meeting several guards), partial, correlated, and bundles of points. The arrow form holds for all members against all tests, cyclic ones included. It fails exactly at points that meet no guard of a non-exhaustive candidate.
  - (c) Points up to ≃ are nonempty unions of instance sets. So pair(v,v) ≄ pair(v,w). A correlated term and its decorrelation are separated iff some repeated variable has a sort with at least 2 values; ⅋-points are separated too. Ex_sl acts by relational image, so separation is preserved.
  - (d) Conservativity holds: unlabelled verdicts are unchanged; Ex_sl = Ex on determinate arrows; ≃ on R_c-shaped arrows equals ≃_c; M_c^gen ≃ FinSet_{≠∅} is unchanged.
  - (e) M^sl ≃ Rel_tot^{fin,≠∅}: nonempty finite sets with total relations, which is the Kleisli category of the nonempty-powerset monad P⁺.
    - "Pattern relations" do not compose (R12).
    - + is a coproduct and 1 is terminal.
    - × is a symmetric monoidal product, not a categorical product.
    - The comonoid morphisms are exactly the functions, and they form M_c^gen.
- **C4.** The picture holds in a corrected form: FinSet_{≠∅} (comonoid morphisms) ⊂ Rel_tot^{fin,≠∅} (members under Ex_sl) ⊂ Rel^{fin,≠∅} (candidates, with dead constellations, R13).
  - "Pattern relations" describes the R_c⁺ members; it is not closed under composition.
  - I re-derived the R_c-shaped case of both DT hypotheses (R4, R14). The rest is (GC-H1) and (GC-H2).
- **C5.** The construction does not fail. Three precise obstructions delimit it:
  - (P) inside 𝒰_c, (a) and (b) cannot both hold, even at closed points;
  - (Q) partiality: without a dead object, (b) and associativity break for non-exhaustive candidates;
  - (R) a demonic reading is incompatible with (d).

## 1. Results

### 1.1 C0: the sources (all PDFs copied to src/ and read on renders)
**Seiller, *Interaction graphs: additives*, arXiv:1205.6557v5 (13 Oct 2015).**
- [published: Def 16, p. 13] A sliced graph is a finite family Σ αᵢFᵢ on one carrier, and "the summation sign is merely a notation": A+A ≠ 2A.
- [published: Def 17, p. 13] **Execution keeps the slices.** (ΣαᵢFᵢ)::(ΣβⱼGⱼ) = Σ_{(i,j)} αᵢβⱼ Fᵢ::Gⱼ.
- [published: Def 18, p. 13; Prop 39, p. 17 (text)] The measurement is linear in the slices.
- [published: Prop 19, p. 13] The sliced trefoil carries the coefficients 1_H.
- [published: Defs 21–23, pp. 14–15] **Wagers.** f::g = (⟪f,g⟫, F::G): the wager records the cycles that execution hides.
- [published: Thm 24 and Cor 25, p. 15] The adjunction ⟪f, a⊗b⟫ = ⟪f::a, b⟫ holds for all projects.
- [published: Def 26, p. 15] Orthogonality is ⟪a,b⟫ ≠ 0, ∞.
- [published: Def 66, p. 26] **Equality** is observational equivalence: equal measurements against every test.
- [published: §5.2, p. 33; Props 85–86, p. 34; Prop 93, p. 35] Residue slices survive the cut (f & g against h⊗0 gives two slices). They are invisible only up to observational equivalence, and & is a product only in the quotient category Behav.

**Girard, *Locus Solum*** (MSCS submission; PDF of 2003-10-09).
- [published: Def 12, p. 21] Slices: designs whose negative rules are at most unary.
- [published: Thm 1, pp. 22–23] Pull-backs: every finite slice of [[R]] has a unique balanced pull-back in R. So normalisation is computed slice by slice.
- [published: Cor 1.2, p. 23] A closed net converges iff it contains a balanced slice, and that slice is unique.
- [published: Thm 4, p. 29] Associativity holds "without hypotheses of totality".
- [published: Thm 5, p. 29] The closure principle follows from associativity and separation.
- [published: Exercise 2, p. 30] [[F, E]] = ρ(E) for all E forces F = Fax: the fax keeps all slices.
- [published: Thm 10, p. 39] |G & H| = |G| × |H|.
- [published: Thm 11, p. 40] Disjunction: G ⊕ H = G ∪ H.

**Basaldella–Faggian, LMCS 7(2:13), 2011.**
- [published: §6.4 and (6.3), p. 35; Def 9.1, p. 44] D ⊥ (τE + τF) iff the interaction is total for each choice of τ. That is demonic.
- [published: Remark 7.3, p. 37] Silent actions are never internal.
- [published: Def 8.9, p. 41; p. 45] Normal forms keep their branching on silent actions.
- [published: Def 7.5, p. 37] The τ-sum.
- [published: Lemma 9.2 and Example 9.3, pp. 45–47] The converse of Lemma 9.2 fails.
- [published: Lemma 9.4(b), p. 47] (Eᵢ) ⊥ D₁⊕^τD₂ iff (Eᵢ) ⊥ D₁ and (Eᵢ) ⊥ D₂.

**Eng's thesis v2** (text; pages from the running header).
- [§49.47–49.49, pp. 244–245] Execution "considers all possible choices at once", and a choice is recovered by picking one star of the normal form. Nothing records which stars are alternatives of one choice.
- [§49.45, p. 244] Empty stars are "valuable for quantitative analyses".

**The Studies.**
- [Study 3 §7, ll. 1022–1072] The projection–join identity, and full abstraction for relational existence tests.
- [Study 8, ll. 4705–4737] Δ∘r has 2 results and (r×r)∘Δ has 4.

**Comparison with H3_c's bundles and P_sh's shadows** [hand: me].
- **Where the alternatives live.** Seiller's slices are global formal sums. R_c's splits are local bundles that the skeleton collapses, and a diagram chooses an alternative at each occurrence. P_sh identifies diagrams up to shadows, which is the "forget the slice" map.
- **Observation.** Seiller's observation is linear over slices, with real weights. P_sh's is idempotent within a component, so one correct choice suffices (angelic), and additive across components.
- **Residues.** Seiller's residues are slices with measurement 0, removed only by the observational quotient. In stellar resolution, inactive alternatives give incorrect diagrams: Ex drops them and P_sh ignores them. So ≃ needs no quotient.
- **Wagers.** Because P_sh is idempotent, Seiller's 1_H is in effect 1 and no wager arithmetic is needed. Blank stars play the wager's role for closed components.
- **Ludics.** Ludics and BF keep the branching through normalisation, as Ex_sl does. BF's orthogonality is demonic, where P_sh is angelic.
- Terui's and Pavaux's papers were not needed for this gate.

### R1. Lemma G (ground solvability) [hand: me; re-derives TFb R1 facts (ii)–(iii)]
A finite system of equations between typed terms at matching typed positions is solvable iff it has a closed solution. Reason: the mgu is sort-respecting (nested sorting, one sort per name), and every sort is inhabited.

### R2. Covering lemma [hand: me; re-derives VTb's lemma for uniform bundles]
Take an all-typed union in 𝒰_c(^nd). Partners depend only on (site, sign), and H3_c gives each port at most one partner. Then the saturated diagrams are exactly the connected finite coverings of skeleton components, with an alternative chosen at each vertex, and shadows are the coverings. In particular a tree component has only itself as a covering, which recovers T2.

### R3. Lemma I (invariance) [hand: me]
**Statement.** For an all-typed union in 𝒰_c(^nd), #classes(P_sh) = Σ over components C of κ(C), where:
- κ(C) = [C has a ground realisation] if C is a tree;
- κ(C) = ∞·[some connected covering of C has a ground realisation] if C has a cycle.

A ground realisation assigns to each vertex a tuple of GR(v), agreeing along links.

**Hence the verdict depends only on the skeleton and on the ground relations.**

**Proof.** By R2 and R1. If a covering of a cyclic component is realised, doubling it along a cycle edge gives realised coverings of unboundedly many sheets.

### R4. Classification (C1-equality) [hand: me]
**Statement.** Single-leaf candidates (one vertex with ports (p,+), (q,−): a free star, an inferred split, or a labelled bundle) satisfy f ≃ g iff R_f = R_g.
- (⇐) by R3.
- (⇒) the closed probe [−p(c)] ⊎ [+q(d)], with (c,d) in the symmetric difference, gives 1 class against 0.

**It holds in R_c⁺ alone too.** So R_c-shaped candidates up to ≃_c are their closed-point relations. For members, the fibres are single instance sets R_f(c) = inst(t_kθ_c). This settles TFa's open problem 3 for R_c-shaped candidates. DT's broader classification is (GC-H1).

[computed: g2_invariance]
- 765 equal-relation pairs: the ground bundle, a duplicated alternative, an η-refinement.
- 22,950 decided tests: 0 separations, 0 executor disagreements, 0 'unknown'.
- 245 of 245 different-relation pairs separated by a closed probe.
- Verdicts: 23,975 pass; fails with 0 classes 1,593, with 2 classes 9,896, with ∞ 10,926.
- R_c⁺ alone: 840 tests, 0 separations, 0 disagreements with unmodified VTb.

### R5. C1: one phenomenon [hand: me; computed: g1_phenomenon]
**Statement.** Let a cut union have tree components. A shadow class S is *re-inferred* if its actualisations form exactly one vertex of R_c's skeleton of Ex: one star, or an inferred split (one + guard each at one common typed site, pairwise non-unifiable, equal profiles).
- If every class is re-inferred, Ex = Ex_sl up to relabelling.
- If a class of at least 2 diagrams is not re-inferred, the closure principle fails. Either Ex leaves 𝒰_c (unifiable inferred guards; or two producers facing one consumer), or the class counts at least 2 against ∅ or blank tests, instead of 1.

**Examples, on gcx and vtbnd, ~ps-identical Ex_sl results.**
- **(K1), at {p: 1, q: 2}.** f = [+p(u:1), −c(v:2)] and g = η₂ at {d, q}.
  - The cut has 2 correct diagrams in 1 shadow class.
  - Ex = [+p(w),−q(a)] + [+p(w),−q(b)], which leaves 𝒰_c with unifiable guards. So R9's left side passes [−p(⋆)]⊎ε while the right side fails.
  - Ex_sl gives one bundle, ≃ f.
- **(K1′).** g′ = [a ↦ pair(a,b), b ↦ pair(b,a)]. The composite fibre is {ab, ba}, which is not among the 10 instance sets of T_{2×2}, all enumerated.
- **(K2), at {q: 2}.** The generic point against η₂.
  - Ex = [−q(a)] + [−q(b)]: 2 classes against ∅, and outside 𝒰_c against ε, [+q(a)] or a split.
  - The unexecuted side passes all of these.
  - Ex_sl agrees with it on all 5 tests.
- **(K3).** π₁ ≃_c its ground split: 30 tests, 0 separations.
  - At pair(v,v), Ex gives [−q(w)] (1 class against ∅) and [−q(a)] + [−q(b)] (2 classes).
  - Ex_sl gives U = {a, b} for both, with identical verdicts.
  - The smallest instance is id₂ against η₂ at v:2.

[computed: g3_compose, plain Ex]
- Determinate R_c⁺ f before R_c⁺ g: 0 of 22 composites not re-inferred (T3(b)).
- Non-determinate R_c⁺ f before R_c⁺ g: 21 of 53 not re-inferred.

### R6. C2: the construction [hand: me]
**Derived from the sources:**
- Seiller's Def 17 keeps the family of slice-pair executions;
- Locus Solum's Thm 1 computes normal forms slice by slice;
- BF's silent actions survive hiding;
- Eng's "all choices at once" records no grouping.

**Definitions.**
- **Sliced constellations:** stars with a partial labelling. A label class is a bundle.
- **𝒰_c^nd.** Typing as in 𝒰_c.
  - A labelled bundle needs only a uniform multiset of (site, sign). Its guards may overlap ("nondeterministic splits"), and it may hold producers.
  - Unlabelled stars keep R_c's inferred splits with all of R_c's conditions.
  - H3_c is applied on the skeleton of labelled and inferred bundles.
- **Pole:** P_sh, unchanged.
- **Ex_sl(Φ):** the stars ⇓δ, for δ correct and saturated, grouped by shadow. Each class with at least 2 elements is one labelled bundle, whose label is its shadow. Forgetting labels gives Ex.

**What changes, all supplied:**
- the label layer;
- the relaxed shape for labelled bundles;
- the grouping rule;
- types and sequents gain labelled bundles of points and nondeterministic splits;
- the IC5 form becomes "one typed point or a labelled bundle of typed points".

**The angelic reading is forced.** A BF-style demonic pole, in which every active alternative must succeed, fails η₂ against [−p(v)] ⊎ [+q(a)], which P_sh passes. So it changes R_c⁺ verdicts.

### R7. Theorem A: composition (C3a) [hand: me; computed: g3_compose, g6_structure]
**Statement.** For single-leaf candidates f and g:
- f⊎K⊎g has the path f–K–g as skeleton;
- Ex_sl is one bundle {[+p(π_kψ), −q(u_jψ)] : the chain (k, j) is correct};
- R_{g∘f} = R_g∘R_f (mgu argument, with f and g renamed apart);
- composition is associative and unital up to ~ps (alternatives correspond to correct triples);
- members compose to members;
- ≃ is a congruence (R4).

[computed]
- 250 random triples (labelled or inferred, fresh outputs): Ex_sl agrees ~ps on both executors in 250 of 250.
- Relation equal to the Rel model's composite: 250 of 250.
- Associativity: 250 of 250 on gcx, and 50 of 50 on both executors.
- Units: 250 of 250.
- Congruence: 250 of 250 relations equal, and 0 separations in 1,500 tests.
- All 1,323 pairs of ground bundles 2→3→2 agree with Rel.
- No vtbnd overflow (VB = 12; cut unions have at most 5 skeleton vertices).

### R8. Theorem B: the closure principle (C3b) [hand: me; computed: g4_closure]
**(B1) Absolute points.** For a single-leaf candidate f, a typed point a (a star or a labelled bundle) and a typed interface test T at {q}:
- f ⊥ (a⊎K⊎T) ⇔ Ex_sl(a⊎K⊎f) ⊥ T for all T, iff a meets at least one guard;
- under Ex the condition is "exactly one".

Proof: contract the tree a–K–f by R3; the bundle's GR is R_f[U(a)]. At a point meeting no guard, T = [+q(d)] gives 0 classes against 1.

**(B2) Arrows.** For members f and g and any test T at {p, q}, cyclic tests included: f ⊥ (K⊎g⊎T) ⇔ g ⊥ (f⊎K⊎T) ⇔ (g∘f) ⊥ T. The path lifts to disjoint copies in every covering.

**General form (B\*).** For an executed part whose skeleton components are trees, the class counts agree iff every component linked to the test is realisable. This is the stellar, Boolean analogue of Locus Solum's Thm 4–5, of Seiller's Cor 25, and of Study 3's projection–join identity.

[computed]
- (B1): 4,400 decided tests.
  - Ex_sl: 0 disagreements in the 4,375 tests at points meeting at least one guard: closed, generic and partial, correlated, and bundles, with 0, 1 or at least 2 guards met.
  - Ex_sl: 20 of 25 disagree at points meeting no guard.
  - Plain Ex: 1,887 disagreements.
- (B2): 900 tests, 221 of them cyclic. Ex_sl 0 disagreements, plain Ex 326; the middle term equals the left side in 900 of 900.
- Executor disagreements: 0.

### R9. Theorem C: points and correlation (C3c) [hand: me; computed: g5_points]
**Statement.**
- At {ℓ}, a ≃ b iff U(a) = U(b).
- inst(s) ⊆ inst(decorrelation of s), with equality iff every repeated variable is one-valued.
- U(Ex_sl(a⊎K⊎f)) = R_f[U(a)].
- In 𝒰_c^nd the co-points are exactly ∅ and the covers, with no blank stars. Points up to ≃ are exactly P⁺(CP(τ)).
- X^⊥⊥ = {b : inst(x) ⊆ U(b) ⊆ ⋃ inst(X) for some x}.

[computed]
- 3,000 tests on equal unions: 0 separations. 74 of 74 different unions separated.
- [+ℓ(pair(a,b))]: pair(v,v) fails, pair(v,w) passes, the bundle {aa, bb} fails.
- Correlated terms: 141 with a repeated variable of at least 2 values, all separated; 20 with one-valued repeats, not separated.
- ⅋-points are separated.
- τ = 2: 7 co-points, all ∅ or covers; 3 classes of points, which is 2²−1.
- τ = 2×2: 39 co-points, all ∅ or covers; 15 classes of points, which is 2⁴−1. Members: 8 of 8 single points and 84 of 84 bundles; none of the 57 other candidates (two unlabelled points, two-ray stars, point plus blank star).
- Biorthogonal formula: 920 of 920.

### R10. Theorem D: conservativity (C3d) [hand: me; computed: g7_conserv]
**Statement.**
- Unlabelled unions keep their verdicts, by definition.
- For f determinate and g admissible, Ex_sl's single bundle is R_c's inferred split of Ex (T3(b)).
- ≃ restricted to R_c-shaped arrows equals ≃_c (R4 in both regimes). So M_c^gen and M_c^gen ≃ FinSet_{≠∅} are unchanged.
- Membership of R_c-shaped candidates is still "member iff exhaustive".

[computed]
- 400 unlabelled unions, 125 of them outside 𝒰_c: 0 mismatches against VTb's unmodified vtb.py.
- Determinate composites: Ex_sl ~ps Ex in 150 of 150; 900 tests, 0 disagreements.
- 1,800 tests, labelled ones included: an arrow never separated from its ground split. 75 of 75 pairs with different functions separated.
- Hom-set sizes 4, 16, 8, 9, equal to |B|^|A|.

### R11. Theorem E: the structure (C3e) [hand: me; computed: g6_structure]
**Statement.** [f] ↦ R_f is an equivalence M^sl ≃ Rel_tot^{fin,≠∅}, which is Kl(P⁺) on nonempty finite sets.
- Faithful by R4, functorial by R7.
- Full: the ground labelled bundle realises any total relation.
- Essentially surjective: every size n ≥ 1 is |CP(1+…+1)|.

**Consequences.**
- 1 is terminal.
- + is a coproduct.
- × is not a product: |Hom(1, 2×2)| = 15, while |Hom(1, 2)|² = 9 and 2ⁿ−1 = 9 has no solution. pair(v,v) and pair(v,w) have equal projections and are separated.
- × is symmetric monoidal (f⊗g by joint refinement).
- **Diag∘f ≃ (f×f)∘Diag iff R_f is a function; !∘f ≃ ! always.** So the comonoid morphisms are exactly M_c^gen. The same holds for C_c's δ at {p, q0, q1}.
- Calibration against an independent Rel model (relmodel.py, which knows nothing of stars). The cartesian subcategory is the comonoid morphisms (Fox).

[computed]
- Hom-set sizes 9, 15, 49, 27, 7, equal to (2^|B|−1)^|A|, all pairwise separated.
- Terminal: 50 of 50. Coproduct β 60 of 60 on each side, η 60 of 60.
- Comonoid laws: 57 of 57 functions are Diag-, !- and δ-natural. 0 of 143 non-functions are Diag- or δ-natural; all 143 are !-natural, and a closed probe separates each.

### R12. Proposition P: obstruction inside 𝒰_c (C5) [hand: me; computed: g1]
**Statement.** No execution keeps the R_c⁺ members inside R_c⁺ while satisfying the closure principle at closed points.

**Proof.**
- The principle forces R_{g∘f} = R_g∘R_f, by R3 on the chain and R4.
- f = [+p(u:1), −q(v:2)] and g′ are R_c⁺ members. R_{g′∘f}(⋆) = {ab, ba}.
- An R_c⁺ member 1 → 2×2 is one star (T_1 guards always unify), so its fibre is one instance set.

**So the extension is necessary, and "pattern relations" are not closed under composition.**

### R13. Partiality: obstruction (Q) and a repair [hand: me; computed: g8_dead]
**Without a dead object.**
- For non-exhaustive candidates, (B1) fails exactly at points meeting no guard.
- Composites can be empty; TFa's G7 already shows h∘∅ ≄ ∅.

**The repair.**
- Execute an unrealisable component to the dead constellation [free ports, +k(a)] + [−k(b)], at a fresh internal typed site k. It is the analogue of ludics's Fid and of Seiller's empty family of slices.
- Then (B1) holds at all points, and candidates compose relationally.

**This suggests candidates ≃ Rel^{fin,≠∅}; members stay total. The dead constellation is not located (internal site).**

[computed]
- The dead point behaves as GR = ∅: 200 of 200.
- At points meeting no guard: 165 tests, 0 disagreements with the dead repair, against 136 under Ex_sl.
- Partial composites: 150 of 150 equal to the Rel composite, 24 of them empty.

### R14. Cross-check with DT [hand: me; computed: g6]
In R_c⁺ with plain Ex, for R_c-shaped candidates:
- δ∘f and (f⅋f)∘δ stay in 𝒰_c (60 of 60): the mixed choices are unsolvable;
- they are ≃_c iff every fibre has at most one element;
- ε∘f ≃_c ε iff f is exhaustive.

So copy-and-discard preservation ⟺ R_f is a total function ⟺ f ≃_c an admissible arrow. This is DT's exit for R_c-shaped candidates.

**Hypotheses.**
- **(GC-H1)** [hypothesis, DT]: every member of ⊢ A^⊥, B is ≃_c to an R_c-shaped one.
- **(GC-H2)** [hypothesis, DT]: DT's exit for its broader candidate class.

## 2. What is generated and what is supplied
**Generated, given the supplied regime:**
- actualisations and composite relations, by unification;
- the shadow partition Ex_sl uses, which is the pole's own;
- members and ≃ (relation equality);
- composition, associativity, units and congruence;
- the closure principle and its boundary;
- points as unions of instance sets, the co-points and the biorthogonals;
- coproduct, terminal object, and the failure of × as a product;
- the copy law selecting the functions;
- M^sl ≃ Rel_tot^{fin,≠∅}, as an outcome; Rel is used as an oracle only.

**Supplied:**
- everything R_c⁺ supplies: constructors, sorts, 𝒰_c, typed duality, H3_c, P_sh, interface tests, blank stars, R00's sequent convention, K, the arrow shape;
- new here: the label layer, the relaxed shape of labelled bundles, keeping R_c's conditions for inferred splits, the grouping rule, and the angelic reading (forced by conservativity, though a design choice relative to BF);
- the constructions as syntax: Diag, !, δ, ε, copairing, f⊗f, ground bundles;
- in R13, the dead constellation.

Determinacy is no longer needed to make members compose. The functions are characterised by the supplied copier.

## 3. Open problems
1. **Generated labels.** Can the bundle structure be read off canonically (labels = shadows), so that the extension is definitional rather than supplied?
2. **Infinite types (P3).** The hom-sets would be finitely patterned total relations, which are closed under composition [hand]. Identify the category, and check the pole's finiteness.
3. **The empty object** is still missing (G7). R13 gives the empty relation, not an empty type.
4. **Beyond the all-typed fragment.** Untyped internal sites make bundles non-uniform (VTb's P_u), and R3 fails there. The internal typed sites of TFb's open problem 2 are open.
5. **Broader candidates.** Multi-site and arbitrary-shape candidates: (GC-H1), and conservativity of ≃ beyond R_c-shaped arrows.
6. **Associativity with dead constellations** [hand only]; the status of their non-located form.
7. **The copier.** Is Diag forced by interaction? Fox needs it given.
8. **Which logic** M^sl and C_c under Ex_sl realise. The demonic (BF) variant's semantics.

## 4. Files, and how to rerun them
**Folder:** /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/GC

**Executors and helpers (sha256 prefixes):**
- gcx.py (bdc16fa2449f): my executor. It counts by ground relations, exactly for Betti number ≤ 1; every test in scope has Betti number ≤ 1, and 'unknown' never occurred. It has its own unification and Ex_sl.
- vtbnd.py (b566ca55aa5e): VTb's vtb.py (f4bcf9136291) plus labels and execute_sl. Every change is marked "GC". It is unchanged when labels=None. Its cover counter (K = 4) gave bounded 0-verdicts 708 times in g2 and 32 times in g4, all equal to gcx's exact ones.
- ref/vtb_orig.py: VTb's file, unmodified.
- bridge.py, relmodel.py (the independent Rel model), gcgen.py (seeded generators), gchelp.py.

**Scripts, each with its .out:**
- g0_smoke: 33 of 33 agreements across three counters.
- g1_phenomenon: C1.
- g2_invariance: R3 and R4.
- g3_compose: R7. g3_unitprobe.py diagnosed a canon_ps artefact, since fixed; after the fix it prints nothing.
- g4_closure: R8.
- g5_points: R9.
- g6_structure: R11 and R14.
- g7_conserv: R10.
- g8_dead: R13.

**Rerun:** run `cd <folder> || exit 1`, then `python3 -I gN_name.py > gN_name.out`. The total is about 2.5 minutes, and two full runs gave identical counts.

**Also in the folder:** records/ (the 8 #58 comments), src/ (PDF copies and text), renders/ (the cited pages).

## 5. Slips
1. **Listings.** My first command listed the parent folder target-P1 and briefs/, which showed the other agents' folder and brief names. I opened only final-GC.md.
2. **Read-only access outside my folder:**
   - the evidence worktree (ls, Read, sed -n, grep; cp of vtb.py and gvh.py);
   - the source files (cp of four PDFs; grep and sed on the thesis and studies texts);
   - eight `gh api` reads.
3. **My own folder:**
   - `__pycache__` in GC/ and ref/;
   - `sed -i` edits of my own scripts;
   - one heredoc-written script;
   - a temporary copy created and removed in one command, and a removed .out;
   - `timeout` and `time` wrappers around python3 -I.
4. **A background run.** The harness moved one rerun loop to the background; it finished with exit 0.
5. ref/gvh_orig.py was copied and never run.
6. **None of the following happened:**
   - no command ran in /root/synthetic/transcendental-syntax: every Bash command began with `cd <my folder> || exit 1`;
   - no `python3 -`, `-c` or `-m`;
   - no GitHub writes, no downloads, no agents, no contact with other agents.