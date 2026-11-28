# Verifier VGC: GC's compositional semantics of members (P1b). Report

**Scope, unless a line says otherwise.**
- **Regime:** R_c⁺ as fixed in TFa's brief. That is typed duality D_c, 𝒰_c with nested sorts and one sort per name, H3_c with bundle shadows, P_sh, VH's repairs, interface tests and blank stars.
- **Fragment:** GC's all-typed fragment: single-leaf generated types, every site case-typed, no pads.
- **Extension:** GC's 𝒰_c^nd and Ex_sl, as GC's R6 defines them.
- **Equalities:**
  - ~ps is GC's loose form, which does not distinguish a labelled bundle from an inferred split with the same stars. "Strict" ~ps does distinguish them.
  - ≃_c is verdict equality against R_c⁺ tests; ≃ is verdict equality against 𝒰_c^nd tests.

Everything is in my scratchpad folder only.

## 0. Verdicts in brief

| Claim | Verdict | One-line reason |
|---|---|---|
| R12: the principle forces R_{g∘f} = R_g∘R_f | confirmed | Closed probes plus P⊎∅ and P⊎ε force the composite to be a member with relation R_g∘R_f |
| R12: {ab, ba} is not an instance set of 2×2 | confirmed | Exactly 10 instance sets, by hand and by enumeration |
| R12: an R_c⁺ member 1 → 2×2 is one star | confirmed | DT's D1-a steps, re-derived at this location; bounded pool: 6 of 702 are members, all one star |
| R12: could another execution satisfy the principle inside 𝒰_c? | gap (hidden hypothesis: locatedness) | A non-located partial execution with one internal case-typed split satisfies it on all 400 tests; located composites cannot |
| R6: well defined | confirmed in the single-leaf setting; refuted in general | Singleton classes stay unlabelled and R_c re-infers them: (B*)(i) |
| R6: P_sh unchanged | confirmed | Same definition; shadows now also come from labelled bundles |
| R6: the angelic reading is forced (η₂ example) | confirmed; gap in the argument | Conservativity excludes only a global demonic pole; a demonic reading of labelled bundles alone is excluded by (B1) |
| R6: what is supplied | gap: the list is incomplete | Unlisted: unlabelled singleton classes, label hygiene, the larger test class, membership in 𝒰_c^nd, the ~ps convention |
| R7: the relation of g∘f is R_g∘R_f | confirmed | mgu argument; 120/120, agreeing with gcx and vtbnd |
| R7: associative and unital up to ~ps | confirmed under GC's ~ps | Associativity strict 60/60; units strict only up to relabelling (101/120) |
| R7: ≃ is a congruence | confirmed | ≃ is relation equality (R4) |
| R7: members compose to members | confirmed | Total relations; 480/480 tests |
| R8 (B1) | confirmed (precision on plain Ex) | 0 disagreements at points meeting a guard; GC's own families reproduce exactly |
| R8 (B2) | confirmed | Path contraction; 1,860 tests (531 cyclic), 0 disagreements |
| R8 (B*) | refuted as stated | (i) a realisable-tree union whose Ex_sl leaves 𝒰_c^nd; (ii) the per-test "iff" fails |
| R9: points up to ≃ are nonempty unions of instance sets | confirmed | Count formula; 0 separations, all differences separated |
| R9: co-points and the biorthogonal formula | confirmed | Hand classification; 360/360 |
| R11: M^sl ≃ Rel_tot^{fin,≠∅} | confirmed (one unstated lemma, re-derived) | Faithful, full, functorial, essentially surjective; members in 𝒰_c^nd are single-leaf |
| R11: + is a coproduct and 1 is terminal | confirmed | 40/40 each |
| R11: × is not a product; \|Hom(1, 2×2)\| = 15 | confirmed | 15 ≠ 9, and 2ⁿ − 1 = 9 has no solution, so there is no product object of 2 and 2 |
| R11: Diag-, δ- and !-naturality | confirmed | Diag- and δ-natural exactly for the 75 functions; ! natural for all 120 members |
| R10: conservativity, four parts | confirmed ("Ex_sl = Ex" holds up to relabelling) | Four executors agree on unlabelled unions |
| R2, R3 (covering lemma, Lemma I) | confirmed | Hand proofs; my brute enumerator assumes neither and agrees everywhere |
| R4 | confirmed | Lemma I and a closed probe |
| R5 | confirmed (its list of failure modes is incomplete) | The conclusion is unaffected |
| R13: the dead constellation | confirmed: typed and in 𝒰_c^nd; costs listed | Not located, so it is never a member, and admitting internal sites undoes R12's premise |
| Sources | confirmed, with minor issues | Prop 39 is on p. 18; Cor 25's disjoint-carrier hypothesis is omitted; two glosses read as quotes |
| GC's executors against my Ex_sl | confirmed | 0 ~ps disagreements |
| R14 against DT's D2–D4 | confirmed, consistent | DT also covers ∅ (by freezing); GC's executors refuse frozen rays |

## 1. Details

### 1.1 R12, the obstruction inside 𝒰_c
**Location:** {p: 1, q: 2×2}. **Equality:** P_sh verdicts.

**(a) The principle forces R_{g∘f} = R_g∘R_f** [verified: you]
- Let any execution produce h = E(f⊎K⊎g), typed and located at {p, q}.
- For a closed probe T at {p, q}, f⊎K⊎g⊎T is a path. By R3 it passes:
  - [−p(c)]⊎[+q(e)] iff (c, e) ∈ R_g∘R_f;
  - P⊎∅ and P⊎ε, where P = [−p(⋆)], since R_g∘R_f(⋆) ≠ ∅.
- The principle transfers these verdicts to h. So h passes P⊎∅ and P⊎ε, and its probe relation is R_g∘R_f.

**(b) {ab, ba} is not an instance set** [verified: you; computed: v1 (1), (2)]
- **By hand.** A term of T_{2×2} is either a variable (all 4 values) or pair(t₁, t₂), where each tᵢ is a constant or a variable of sort 2 (sort-1 variables have one value).
  - The same variable twice gives {aa, bb}.
  - Two different variables give all 4.
  - One constant gives a row or a column: 4 sets.
  - Two constants give a singleton: 4 sets.
  - That makes 10 sets. No term expresses the anti-diagonal {ab, ba}.
- **Computed.** 65 terms (depth 3, variables of sorts 1, 2 and 2×2, sharing allowed) give exactly 10 instance sets. All 130 typed single stars at {p: 1, q: 2×2} give the same 10 fibres.

**(c) A member at 1 → 2×2 is one star** [verified: you]
DT's D1-a steps, re-derived with P⊎∅ and P⊎ε only:
1. A +p ray exists.
2. There is no −p ray.
3. Exactly one vertex has a +p port, with one +p ray per star. A split at p is impossible, because any two terms of T_1 unify.
4. A −q port exists, and there is no +q ray.
5. The −q port lies on the +p holder. Otherwise a bystander adds a class against P⊎∅.
6. Any other star is blank, and adds a class.

So h = [+p(π), −q(t)] up to pads, and its fibre is inst(t). This does not need (GC-H1).
[computed: v1 (3)] Of 702 located typed constellations (at most 2 stars of at most 2 rays, 7 typed rays), 6 are members, and all six are one star.

**Conclusion.** For located composites, no execution satisfies the principle for (f, g′), even restricted to P⊎∅, P⊎ε and the four probes.

**(d) [gap: you] Locatedness is an unstated, essential hypothesis**
- 𝒰_c itself admits internal case-typed sites: TFb's R8 setting has one, and GC's own R13 uses one.
- **Counterexample to the unqualified reading.**
  - h = [+p(u:1), −q(pair(y,z)), −k(pair(y,z))] + [+k(pair(a,b))] + [+k(pair(b,a))], with k : 2×2 internal.
  - h is typed. The k-split is a valid R_c split, so h⊎T ∈ 𝒰_c for every interface test T.
  - Contracting the pendant split (Lemma I) gives h ⊥ T ⇔ g′ ⊥ (f⊎K⊎T) for every interface test at {p, q}.
- [computed: v1 (4)]
  - h passes exactly the probes at ab and ba.
  - It passes P⊎∅, P⊎ε and P⊎split.
  - On 400 interface tests (111 cyclic, 200 passing), the closure principle holds on vgx, on gcx and on VTb's unmodified vtb.py, with 0 unknown.
- The trivial execution, which keeps f⊎K⊎g with its internal sites c and d, satisfies the principle tautologically.
- **So:**
  - an execution inside 𝒰_c satisfies the principle if and only if composites may carry internal sites;
  - if composites must be located members, none does.
  - GC's "the extension is necessary" is true only relative to the located convention.
  - The internal-split route needs no labels and no relaxed shape. Its costs are non-located hom-sets that grow under composition.

### 1.2 R6, the construction
**Well defined, in the all-typed single-leaf setting** [verified: you]
- Shadows are coverings (R2). So all diagrams of one class have their free rays at the same ports, and the labelled bundle is uniform.
- Labels are shadow classes, and distinct components give distinct shadows.
- Labels are local names, so they must be renamed apart when constellations are combined on one side. This is supplied and not stated; gcx uses a global counter.
- My H3_c, written in VH's bundle-ray form, agrees with gcx and vtbnd everywhere.

**[refuted: you] In general, the grouping rule leaves singleton classes unlabelled, and R_c then re-infers them** (see (B*)(i)). This does not arise in R7 or R8, where the cut has one component.

**P_sh unchanged** [verified: you]: definitional.

**The angelic reading is forced** [verified: you; gap in the argument; computed: v1 (5)]
- η₂ at {p: 2, q: 2} against [−p(v)]⊎[+q(a)]:
  - P_sh passes: alternative a gives v = a and a = a.
  - A demonic reading, in which every alternative the generic point activates must succeed, fails: alternative b gives v = b and b = a.
  - So η₂ ≄ id₂, which breaks the η-id law. This excludes a global demonic pole, as GC says.
- A demonic reading of labelled bundles only keeps every unlabelled verdict. It is excluded by (B1) instead:
  - Ex_sl(v⊎K⊎η₂) = {[−q(a)], [−q(b)]}_L fails [+q(a)] demonically;
  - the unexecuted union passes it.
- **Repaired reason:** angelic is forced by conservativity and (B1) together.

**What is supplied: GC's list is incomplete** [gap: you]
- GC lists: the labels, the relaxed shape, the grouping rule, keeping R_c's conditions for inferred splits, the angelic reading, labelled bundles in types and sequents, and the IC5 form.
- Also supplied, and not listed:
  - singleton classes stay unlabelled;
  - label hygiene;
  - the larger test class behind ≃, hence S^nd and membership in 𝒰_c^nd;
  - a ~ps that does not distinguish labelled from inferred bundles;
  - Ex_sl is defined only on tree cut components;
  - in R13, an internal site.
- "Derived from the sources" should read "motivated by". Seiller's slices are global sums indexed by slice pairs, while Ex_sl's bundles are local and grouped by shadow. GC's own comparison says so.

### 1.3 R7, Theorem A
**Location:** {p: A, q: C}.

**The relation of g∘f is R_g∘R_f** [verified: you]
- The cut's skeleton is the path f–K–g.
- A diagram is correct iff t_k and ρ_j unify.
- (⊆) Ground the mgu in a sort-respecting way.
- (⊇) Two ground matchers, renamed apart, factor through the mgu.

[computed: v2] On 120 random pairs over the types 1, 2, 3, 2×2 and 1+2 (free, R_c and labelled candidates):
- my Ex_sl agrees ~ps with gcx 120/120 and with vtbnd 120/120;
- the relation equals the Rel composite 120/120;
- 70 composites are labelled, and 51 have overlapping guards.

**Associativity** [verified: you] Both sides are indexed by the correct triples. [computed: 60/60, loose and strict]

**Units** [verified: you, with a precision] If f is an inferred split, f∘id returns it labelled; for example η₂∘id is the labelled η₂. So units hold on the nose only under GC's ~ps, and strictly only up to relabelling. [computed: loose 120/120, strict 101/120; verdicts are unaffected]

**Congruence** [verified: you] [computed: replacing f by its ground bundle gives equal relations 120/120, and 0 separations in 360 tests]

**Members compose to members** [verified: you] [computed: 480/480 point ⊙ co-point tests pass]

### 1.4 R8, Theorem B
**(B1)** [verified: you]
- **Location:** the point at {pt}, K, f at {p, q}, tests at {q}.
- A test at {q} is one consumer vertex X plus blank stars: a −q ray in the test would give f's port two partners.
- When R_f[U(a)] ≠ ∅, both sides count [U ∩ U(X) ≠ ∅] + #blank, with U = R_f[U(a)].
- When R_f[U(a)] = ∅, the test [+q(d)] gives 0 classes against 1.
- "a meets a guard" means R_f[U(a)] ≠ ∅, by Lemma G.

[computed]
- v3: 2,800 decided tests, 0 unknown. 0 disagreements at points meeting at least one guard; 28 of 36 disagree at points meeting none.
- v7: GC's own (B1) families through my executor reproduce GC's table exactly, total [4400, 20, 1887].

**Precision:** under plain Ex, the condition is "exactly one correct diagram". That equals "meets exactly one guard" for single-star points, but not for labelled point bundles: GC's own row ('exh', '1', 'bundle') has 200 plain-Ex disagreements.

**(B2)** [verified: you] Contract the path f–K–g. It lifts to disjoint copies in every covering, and the realisations per copy correspond to R_g∘R_f.

[computed]
- v3: 960 tests (310 cyclic), 0 disagreements among the three forms; plain Ex disagrees 213 times; my brute counter rechecked 918 of them with 0 disagreements.
- v7, GC's families: 900 tests (221 cyclic), 0 disagreements under Ex_sl, 326 under plain Ex.

**(B*)** [refuted: you, as stated; computed: v3]

*(i) Counterexample to (⇐).*
- **Location:** d, e, f, g : 2, test at {e, f}.
- Φ = {[+d(u), −e(a), −g(a)], [+d(u), −e(b), −g(b)]}_L + [+g(a)] + [+d(w), −f(w)], and T = [+e(x), +f(y)].
- Φ⊎T is in 𝒰_c^nd and has one realisable tree component, so 1 class: it passes.
- Ex_sl(Φ) = [+d(w), −e(a)] + [+d(w), −f(w)]: two singleton classes, both unlabelled.
- R_c infers a split at d with unifiable guards, so Ex_sl(Φ)⊎T ∉ 𝒰_c^nd and it fails.
- This is the same on vgx and on gcx. Labelling every class repairs it: then 1 class.

*(ii) The per-test "iff" is false.*
- Φ₂ is the union of two components:
  - C: the point a against [+p(b), −q1(x)]. It meets no guard, so it is unrealisable.
  - C₂: a realisable component whose output is always b, at q3.
- T₂ = [+q1(t), +q3(a)] + [] gives 1 class on both sides, although T₂ is linked to the unrealisable C.
- The for-all-tests form holds: T₃ = [+q1(t)] separates them, 1 against 2.

### 1.5 R9 and R11
**Location:** {ℓ: τ} for points; {p: A, q: B} for arrows.

**Points up to ≃** [verified: you]
- Against a point a, a test is one +ℓ vertex X (one port, no −ℓ rays) plus blank stars, or only −ℓ and blank stars.
- The count is [U(a) ∩ U(X) ≠ ∅] + #blank, or 1 + |T| when there is no X.
- So a ≃ b iff U(a) = U(b).
- [computed: v4 (1)] 1,440 tests on 120 equal-U pairs, 0 separations. All 75 different-U pairs are separated by one closed consumer.

**Correlated and decorrelated terms** [verified: you] [computed: v4 (2)] The predicted pattern holds in all 19 cases, and ⅋-points are separated.

**The image formula** U(Ex_sl(a⊎K⊎f)) = R_f[U(a)] [verified: you] [computed: 150/150]
GC's "so separation is preserved" is imprecise: images of separated points can coincide, for example under !. What holds is the image formula, which makes point application a congruence.

**Co-points, members of τ, and the biorthogonal formula** [verified: you, by hand]
- The co-points are ∅ and the covers, with no blank star.
- The members of τ are single point stars and labelled bundles of one-ray producers. Labelled bundles of closed points realise every nonempty subset, so points up to ≃ are P⁺(V_τ).
- [computed: v4 (4), my own families]
  - τ = 2: 6 co-points among 24 tests, all ∅ or covers; members are single points 6/6 and bundles 1/1, other shapes 0; 3 classes.
  - τ = 2×2: 7 co-points among 120 tests, all ∅ or covers; members are single points 17/17 and bundles 11/11, other shapes 0; 15 classes.
- Biorthogonal formula: [computed: v4 (5)] 360/360 against a test family that is complete by my classification.

**M^sl ≃ Rel_tot^{fin,≠∅}** [verified: you]
- **Gap filled:** GC defines composition only for single-leaf candidates. I re-derived that every member of ⊢ A^⊥, B in 𝒰_c^nd is a single-leaf candidate with total relation: DT's D1-a with "vertex" in place of "split".
- [computed: v5 (1)] There are 9, 15, 49, 27 and 7 total relations for 2 → 2, 1 → 2×2, 2 → 2+1, 2+1 → 2 and 1 → 2+1. Each count equals (2^|B| − 1)^|A|, and the ground bundles are pairwise separated by closed probes.
- Functoriality: 200/200.

**1 terminal, + a coproduct:** 40/40 each, including β and η.

**× is not a product** [verified: you]
- 15 ≠ 3² = 9.
- 2^|P| − 1 = 9 has no solution, so there is no product object of 2 and 2 at all.
- The projections of pair(v,v) and pair(v,w) agree [computed], yet the two points are separated.

**The comonoid laws** [verified: you; computed: v5 (4)]
- Of 120 members (R_c⁺ and labelled), the Diag- and δ-natural ones are exactly the 75 functions.
- All 120 are !-natural.
- Every Diag failure is separated by a closed probe.
- f⊗g has relation R_f × R_g and is bifunctorial: 60/60 [computed: v8 (2)].

### 1.6 R10, conservativity [verified: you]
- **Unlabelled verdicts:** unchanged by definition.
  - [computed: v6 (1)] On 400 unlabelled unions (55 outside 𝒰_c), my two counters, gcx and VTb's unmodified vtb.py agree 400/400.
  - [computed: v8 (1)] TFb's unmodified gvh.py agrees on all 387 of 500 that it decides without overflow.
- **Ex_sl = Ex on determinate arrows** holds up to relabelling: Ex_sl's bundle is R_c's inferred split of Ex, with a label. GC's R10 text says this correctly; §0(d) needs "up to relabelling".
  - [computed: v6 (2)] On 120 pairs: loose ~ps 120, strict 91, plain Ex in 𝒰_c 120; 0 disagreements in 600 tests.
- **≃ restricted to R_c-shaped arrows is ≃_c.**
  - [computed: v6 (3)] 0 separations in 1,200 tests, 464 of them with labelled bundles. All 66 pairs with different relations are separated by closed R_c⁺ probes.
- **M_c^gen ≃ FinSet_{≠∅}:** hom-set sizes 4, 16, 8 and 9, equal to |B|^|A|.

### 1.7 R2–R5 and R13
**R1–R4** [verified: you]
- Lemma G needs Z2: every sort is inhabited.
- The covering lemma: typed duality makes partners depend on (site, sign) only; uniform bundles give each alternative the vertex's ports; ray-injectivity and saturation then make the map a covering.
- Lemma I, and R4.
- **Independent evidence:** my brute enumerator assumes neither H3_c's structure nor coverings. On GC's families it agrees with gcx's ground-relation counter on 16,800 verdicts with 0 disagreements, of which 3,000 were rechecked by brute enumeration, also 0.

**R5** [verified: you, with a precision]
- GC names only unifiable guards as the way R_c rejects a re-inferred split. "An alternative of two splits" and "two + rays at one site" are possible too.
- The conclusion is unaffected.
- K1, K1′, K2 and K3, recomputed on vgx, are identical to GC's [computed: v0].

**R13, the dead constellation** [verified: you]
- The dead point [−q(v), +k(a)] + [−k(b)], with k : 2, is typed and in 𝒰_c^nd.
- Against tests at {q}, its verdict is [exactly one blank star]: 150/150.
- With the repair:
  - (B1) holds at points meeting no guard: 0 of 115 tests disagree, against 101 without the repair;
  - partial composites are relational, 120/120, and associative on relations, 120/120 triples.
- **The costs of its non-located form:**
  1. It is never a member under R00's sequent convention, so it lives only among candidates.
  2. Admitting internal case-typed sites removes R12's premise (1.1(d)).
  3. The dead arrow is not ≃ the empty constellation: it fails [−p(a)], which ∅ passes [computed].
  4. It needs an internal sort with two distinct closed values, and a fresh site name each time it is used in a composition.
  5. Associativity with it is hand-only in GC. My computation supports it, and the hand argument is short: an unrealisable component stays unrealisable under any cut.
- **(Q), associativity breaking without a dead object** [verified: you, by hand only]: if R_g∘R_f = ∅, then (h∘g)∘f = ∅, while h∘(g∘f) = h∘∅ ≄ ∅ (TFa's G7).

### 1.8 Sources (renders in renders/)
**Seiller, arXiv:1205.6557v5, 13 Oct 2015** (copied from S/rd2-ig-add/p.pdf; the first page shows the version):
- Defs 16–18 and Prop 19: p. 13. Confirmed.
- Defs 21–22: p. 14. Def 23, Thm 24, Cor 25 and Def 26: p. 15. Confirmed, with two issues:
  - GC omits Cor 25's hypothesis V^A ∩ V^B = ∅ ("holds for all projects").
  - "The wager records the cycles that execution hides" is GC's gloss. §3.2 on p. 14 says the wager captures the term 1_H⟦F,G⟧_m.
- **Prop 39 is on p. 18,** not p. 17.
- Def 66: p. 26. Confirmed.
- §5.2 starts on p. 32; the two-slice residue is on p. 33. Confirmed.
- Props 85–86 (§5.3): p. 34. Prop 93: p. 35. Confirmed.

**Locus Solum** (PDF of 2003-10-09; the text cannot be extracted, so all of it was read on renders; PDF pages equal printed pages):
- Def 12, p. 21; Thm 1, pp. 22–23; Cor 1.2, p. 23. Confirmed.
- Thm 4, p. 29: "without hypotheses of totality". Confirmed.
- Thm 5, p. 29: its proof is associativity plus separation. Confirmed.
- Exercise 2, p. 30: the statement is confirmed; "the fax keeps all slices" is GC's gloss.
- Thm 10, p. 39. Confirmed. Thm 11, p. 40: confirmed, but it needs a non-empty index set.

**Basaldella–Faggian, LMCS 7(2:13) 2011:**
- §6.4 and (6.3), p. 35. Confirmed, but stated "informally" there; the formal version is Def 9.1 with Def 7.7's totality.
- Remark 7.3 and Def 7.5, p. 37; Def 8.9, p. 41; Def 9.1, p. 44. Confirmed.
- p. 45: "two distinct views ... always branch on silent actions". Confirmed.
- Lemma 9.2 and Example 9.3, pp. 45–47. Confirmed.
- Lemma 9.4(b), p. 47: confirmed. Its hypotheses are a positive interface and negative counter-strategies.

**Eng's thesis v2** (text): §§49.45–49.48 on p. 244, §49.49 on p. 245. Confirmed.

**The Studies:** Study 3 §7 and Study 8 are as cited.

**Are the analogies stated with the right hypotheses?**
- **C0's comparisons:** yes, apart from Cor 25's disjoint carriers.
- **(B*) as an analogue of LS Thms 4–5, Seiller's Cor 25 and Study 3's projection–join identity:**
  - Those sources hold without totality: Locus Solum says so explicitly; Seiller's holds through wagers, given disjoint carriers; Study 3's holds for every relation, the empty one included.
  - (B*) needs every linked component to be realisable.
  - So the analogy holds only under that hypothesis. GC states it in (Q) and R13, not at the analogy.
- **R13 against ludics's Fid and Seiller's empty family of slices:** apt.

### 1.9 GC's executors, and R14
- **GC's executors** [computed: v2, v7]: my Ex_sl has 0 ~ps disagreements:
  - with gcx and vtbnd on 120 compositions;
  - with gcx on 880 point applications and 150 compositions. vtbnd equals gcx on those by GC's g4 assertion, which my rerun passes.
- **R14 against DT's D2–D4** [verified: you; computed: v5 (5)]: consistent for nonempty R_c-shaped candidates. Of 100 such candidates (87 exhaustive):
  - both composites are in 𝒰_c: 100/100;
  - copy holds iff every fibre has at most 1 element: 100/100, with 0 separations in 500 tests;
  - ε∘f ≃_c ε iff f is exhaustive: 100/100.
- **Differences from DT:**
  - DT also covers ∅, by freezing: copy holds and discard fails. GC's executors refuse frozen rays.
  - (GC-H1) is discharged by DT's D1-a, pending VDT.

## 2. Repairs
1. **R12.** "No execution whose composites are typed and located at the interface satisfies the closure principle for the members f, g′, even at closed points. With internal case-typed sites allowed, partial execution satisfies it for every interface test."
   - **What survives:** obstruction (P) for located composites, and Ex_sl as *a* solution.
   - **What changes:** C5's (P) and "the extension is necessary" need the word "located".
2. **Ex_sl and (B*).** Label every shadow class, singletons included. Then:
   - "If Φ is all-typed in 𝒰_c^nd with tree skeleton components, and every component linked to T is realisable, then Φ⊎T and Ex_sl(Φ)⊎T have equal class counts."
   - The converse holds only in its for-all-T form.
   - **What survives:** R7 and R8 unchanged.
3. **The angelic reading:** "forced by conservativity together with (B1)".
4. **R7 and R10:** "unital, and Ex_sl = Ex on determinate arrows, up to relabelling (or up to GC's ~ps)".
5. **(B1) under plain Ex:** "exactly one correct diagram".
6. **R11:** add the re-derived lemma "every member of ⊢ A^⊥, B in 𝒰_c^nd is single-leaf".
7. **R5:** add the other two ways a split is rejected. The conclusion stands.
8. **Sources:**
   - Prop 39 is on p. 18.
   - Add Cor 25's disjoint-carrier hypothesis.
   - Add Thm 11's non-empty index set.
   - Mark the two glosses as glosses.

Everything else in GC's report survives.

## 3. My independent code
**vgx.py (d0e20587138d)** is written from the definitions. It differs from GC's code in these ways:
- **Brute counter.** It enumerates saturated, connected, ray-injective diagrams straight from ES2022 over D_c, up to isomorphism, and assumes neither H3_c's structure, nor coverings, nor ground relations.
  - gcx instead builds Lemma I in, and decides exactly only up to Betti number 1.
  - vtbnd's cover counter builds the covering lemma in.
- **Second counter.** A shadow-first counter uses only uniform bundles. It agrees with the brute counter on all 500 unions of v0b, and on 3,918 rechecks elsewhere.
- **H3_c** in VH's bundle-ray form, (vertex, site, sign).
- **Unification:** my own Robinson unification with triangular substitutions.
- **Ex_sl:** enumerated diagrams grouped by shadow canonical forms.
- **~ps:** in both a loose form (GC's) and a strict form.
- **Helpers:** my own generators (vgen.py, b5abdd4ae22d) and my own Rel functions. vbridge.py (cb8fe3abc678) translates formats.

**Bounds**
- Types: 1, 2, 3, 2×2, 1+2, and small products of these.
- Terms of depth at most 3.
- VB = 8 to 10 for verdicts and 12 for execution.
- Overflow is reported as 'unknown' and counted apart: 0 unknown in every decided count above.

**Other executors used, all from copies in my folder:**
- GC's test families through my executor (v7);
- VTb's unmodified vtb.py (v0, v1, v6);
- TFb's unmodified gvh.py (v8).

## 4. Files, and how to rerun them
**Folder:** /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/VGC

**Scripts** (each with its .out; sha256 prefixes of .py / .out):
- v0_smoke (54871a7d4ec5 / 84105d2098b4): GC's g0 tests on vgx against gcx and vtb; K1, K1′, K2, K3.
- v0b_shadow (3fe89076714e / 3e08410a892b): my two counters against each other and gcx.
- v1_r12 (b2206c3be5cb / 6c47a00b58f1): R12, the non-located realisation h, the demonic variants.
- v2_compose (3f896f4f52a7 / a8a968e12b04): R7.
- v3_closure (a5843ced7dff / ff56286a5e5d): (B1), (B2), (B*)(i) and (ii).
- v4_points (506924650453 / b396b9346f2c): R9.
- v5_structure (0b64fc923a04 / 51e2469e86ee): R11, R14.
- v6_conserv_dead (4c13daf7356c / a7483124012d): R10, R13.
- v7_gcfamilies (a86adef21c3a / ad33138dec05): GC's g4 families on my executor.
- v8_gvh (f47415c3d84b / a146358c220e): TFb's gvh.py on my families; f⊗g.

**Rerun:** run `cd <folder> || exit 1`, then `python3 -I vN_name.py > vN_name.out`. Each script takes under 30 seconds.

**Other files**
- gc_copy/: GC's folder, copied.
- rerun_g*.out: GC's nine scripts rerun from that copy, all identical to GC's outputs.
- rerun/: my ten scripts rerun against the final vgx.py. They are identical apart from fresh-name counters and one timing line.
- src/ (PDF copies), txt/, renders/ (cited pages), records/ (the eight #58 comments).

**State after the interruption:** nothing was partial. The executor and all ten outputs were complete before the usage-limit stop, and I reran everything as above.

## 5. Slips
1. **One command mentioned Python without needing it:** `python3 --version`, together with `which` for the PDF tools. It ran in my folder and executed no code.
2. **First lines of commands.** Two commands began with `cd <my folder>/gc_copy || exit 1`, a subfolder of my folder, rather than my folder itself. They reran GC's scripts from my copy.
3. **Listings outside my folder:**
   - judgment-P1/ and briefs/ showed the other agents' folder and brief names. I opened only final-GC.md and, in judgment-TF, final-TFa.md.
   - The scratchpad's top level showed unrelated file names.
4. **A background run.** The harness moved my first v2_compose run to the background, and wrote its output file in the session's tasks directory, outside my folder. I stopped my own process with `kill` (and checked it with `ps`), then reran the script in the foreground.
5. **My own folder:** a `sed -i` edit of my v2_compose.py, a no-op `sed -i` on v6, `__pycache__` in my folder and in gc_copy/, and `timeout` and `time` wrappers.
6. **Read-only access:** the evidence worktree (ls, Read, sed, grep, cp, cmp), the source files (cp, grep, sed), and eight `gh api` reads.
7. **None of the following happened:** no command ran in /root/synthetic/transcendental-syntax; no `python3 -`, `-c` or `-m`; no downloads, GitHub writes, agents, or contact with other agents.