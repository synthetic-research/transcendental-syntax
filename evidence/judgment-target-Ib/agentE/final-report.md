# Agent E: Target I(b3), display maps and slices: final report

**Labels**
- [hand: E]: my proof. Nobody else has checked it.
- [hand: K], [hand: D]: their proofs, which I read and use. "Re-derived by E" is marked where it applies.
- [Lean main]: a statement I read on main c00059e in the d2-reading worktree. Read only, not elaborated.
- [computed]: my scripts, with bounds stated. A finite check can refute a claim, not establish one.
- [hypothesis]: a conjecture.

## 0. Answers in brief

1. **E1: pullbacks.** [hand: E; computed]
   - **Theorem P.** Let f: A → B and g: C → B be arrows. Their pullback exists iff three conditions hold in every connected component of their *attachment graph*:
     - the payload equations are unifiable;
     - the most general unifier (mgu) is well-typed;
     - the mgu leaves exactly one variable free.
   - The pullback then has one leaf per component.
   - **Three ways a pullback can be missing:**
     - (F0) no cone exists; the pullback would need an empty object;
     - (F1) a forced point; it would need a terminal object with points;
     - (F2) two free variables; it would need a product inside one leaf.
   - **A correction to K's sketch.** K asked for "at least one" free variable. It must be *exactly one in each component*.
   - **Theorem S.** p: E → B is a stable display map iff p is an isomorphism or is isomorphic over B to a product projection B⅋A → B.
   - **Closure.** The class contains the isomorphisms and is closed under composition and pullback. It is a clan in C⁺. In C/B it is a clan only on the B-free part.
2. **E2: a nonconstant family.** [hand: E; computed]
   - **In C, C⁺ and C/B: no.** By Theorem S, only constant families arise.
   - **The coding map κ = [x ↦ r·x]: Y₁ → Y₀ makes the obstruction exact.**
     - Its pullbacks along id_{Y₀} and along the constant σ′ = r·((l·r)·l) exist. They are κ itself and id_{Y₀}, which are not isomorphic over Y₀.
     - σ and σ′ are separated by universe tests in both directions.
     - Along the constant σ₂ = r·l there is no cone. So the only missing piece is an empty object.
   - **With a formal empty object 0 (call it C⁰):**
     - κ is a stable display map, not isomorphic to any projection.
     - Its fibres over id, σ′ and σ₂ are κ, Y₀ and 0.
     - Its truth value at σ is a membership judgement.
   - **But it stays propositional (Theorem R).** For any arrow without constant outputs, the lifts of a generalised point are either none or one fixed set.
     - So every family this route can give is a proposition times a constant type.
     - This holds in C⁰, and even in a finitely complete completion (§3.5). No proof-relevant dependent family arises.
3. **E3: the natural model.** [hand: E; computed]
   - For constant types, the mgu-chosen pullback of Γ⅋A → Γ along f is Δ⅋A → Δ.
   - Reindexing is then strictly functorial on ~ps classes.
   - Representability C(Δ, Γ⅋A) ≅ Σ_f Tm_Δ(A[f]) = C(Δ,Γ) × C(Δ,A) is Fox's theorem. I also checked it concretely.
   - **The only failure is the terminal object** (Theorem T).
   - Strictness fails only if types are taken in arbitrary presentation: then id*p ≠ p. A normal form fixes this.
   - In C⁰ the natural model extends strictly to propositional types such as κ, because the isomorphisms of C are permutations.
4. **E4: slices.** [hand: E]
   - C/B has the terminal object id_B. Pullbacks, stable display maps and Theorem S are as in C.
   - C/B is the base of a category with families with a terminal object, but its types are constant.
   - Closed terms are C(B, A): *B-generalised points*, i.e. typed unary terms in B's variables. Absolute points do not exist.
   - C/B lacks some binary products.
5. **E5: generated versus supplied.** See the table in §6.

## 1. Setting

**R00.** The localised stellar model under H1–H4 and hMGU. 𝐀 is its admissible ∗-polycategory up to ~ps.

**Terms** [Lean main: `signature`, `indexTerm`, `indexTerm_injective`, `Unifiable`, `dual_siteRay_iff`].
- The plain symbols are:
  - one binary symbol ·;
  - the constants l, r and g;
  - unary symbols (I write h for one of them).
- ι_i := indexTerm i, so ι₀ = r and ι_{i+1} = l·ι_i.
- T({x}) is the set of plain terms whose only variable is x. Ground terms are included.

**The basis** [Lean main: `generators`, `basis`, `test_side`, `member_side_basis`]. Ωᵢ(ℓ) = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥.

**What I take from D and K.**
- **C** is the category of commutative ⅋-comonoids in 𝐀 and comonoid morphisms.
- By D4 [hand: D], its objects are exactly the ⅋s of negative literals Y_i = X_i^⊥, each with its unique structure. So C = C_neg. This also settles K's open problem 1.
- By K3 [hand: K; Lemma M and the composition rule re-derived by E], C is equivalent to Fam⁺(M):
  - an object is a nonempty list of sorts (e₁ … e_n);
  - an arrow (e₁…e_n) → (b₁…b_m) is a list of pairs (φ(k), t_k) with t_k ∈ M(e_{φ(k)}, b_k);
  - in 𝐀 this arrow is ⊎_j [+p_j(x), −q_k(t_k) : φ(k) = j];
  - composition is substitution, with the attachments composed;
  - two arrows are equal iff their (φ, t) are equal.
- M(e, i) = {x : e = i} ∪ {ι_i·b : b ∈ T({x})} [hand: K, Lemma M].

**Vocabulary.**
- A **constant output** has t_k ground.
- An output is **attached** to the input star it sits in, which is input φ(k). For a constant, the attachment is the only link to the input. It is observable (§2.4, F2).

**Lemma 1 (facts about M)** [hand: E].
- (a) **Sorts are disjoint.** M(e,i) ∩ M(e,i′) = ∅ if i ≠ i′.
  - x lies in both only if e = i = i′.
  - ι_i·b = ι_{i′}·b′ forces i = i′, by `indexTerm_injective`.
- (b) **Constants.** Every M(e,i) contains infinitely many constants ι_i·c.
  - So every hom-set of C is infinite. This re-derives Theorem T: C has no terminal object.
- (c) **M has no terminal object and no product of two or more objects.**
  - Suppose L represents ∏_{j≤n} M(−, i_j).
  - n = 0 contradicts (b).
  - For n ≥ 2, take the tuple (x, κ₂, …) at stage i₁, with κ₂ ∈ M(i₁, i₂) arbitrary.
  - Its mediator w satisfies u₁[w] = x. A term with a variable instance is a variable, so u₁ = x, w = x and L = i₁.
  - Then u₂ = κ₂ for every κ₂ ∈ M(i₁, i₂), which contradicts (b).
- (d) **Injectivity and index terms.**
  - A term containing x is injective: compare u and v at an occurrence of x.
  - No subterm of an index term lies in any M(e,i). The subterms of ι_j are r, l and ι_{j′} = l·ι_{j′−1}. The left factor l is never some ι_i.
- (e) **Rigidity.** x is the only invertible element of M. So the isomorphisms of C are permutations of leaves.

## 2. E1: pullbacks

### 2.1 Definitions
- **The attachment graph G(f,g)** of f = (φ,t): A → B and g = (ψ,s): C → B.
  - Its vertices are the leaves of A and of C, as distinct variables x_j and y_l with their sorts.
  - Each leaf k of B gives one edge, between x_{φ(k)} and y_{ψ(k)}. Its equation is t_k(x_{φ(k)}) ≐ s_k(y_{ψ(k)}).
- **Per component K:**
  - E_K is the set of its equations;
  - θ_K is an idempotent mgu of E_K;
  - W_K is the set of vertices that θ_K leaves free.
- **Well-typed.** θ_K is well-typed if, for every vertex w, θ_K(w) is either a free variable of w's sort or a term ι_{sort w}·q.

### 2.2 Lemmas
**Lemma 2 (unary values)** [hand: E]. Each θ_K(w) contains at most one variable.
- Solve the equations one at a time.
- Each side of each equation has at most one variable. This stays true after applying the current solution, by induction.
- The mgu of a term in a against a term in b does one of three things: it binds a into T({b}), or binds b into T({a}), or grounds both.
- Composing these solutions keeps one variable per value.

**Lemma 3 (cones)** [hand: E].
- **Shape of a cone.** A commuting square (u, v) from D = (d₁…d_r) chooses one leaf γ(K) of D for each component K. It then chooses, independently for each K, a cone from (d_{γ(K)}) to K.
  - The reason: equal composites have equal attachments, and the edges make the attachment constant on each component.
- **If E_K has no unifier, or θ_K is ill-typed,** no object has a cone to K.
- **Otherwise** the cones from (e) to K are exactly θ_K[τ] with τ ∈ ∏_{w∈W_K} M(e, sort w). τ is unique, and the description is natural in e.

*Proof.*
- A cone is a solution σ of E_K whose values lie in the right hom-sets.
- Since σ = θ_K;σ, it equals θ_K[τ] with τ := σ restricted to W_K.
- Check θ_K(v) for each vertex v. By Lemma 2 it has at most one variable.
  - **θ_K(v) = w, a free variable.** We need τ(w) ∈ M(e, sort v). Since w is itself a vertex, we also need τ(w) ∈ M(e, sort w). By Lemma 1(a), both can hold only if sort v = sort w.
  - **θ_K(v) = ι_{sort v}·q.** Always fine.
  - **θ_K(v) = p·q with p ≠ ι_{sort v}.**
    - If p is ground, never fine.
    - If p contains w, then p[τ] = ι_{sort v} makes τ(w) a ground subterm of an index term, which is excluded by Lemma 1(d).
  - **Any other head.** Never fine, because the elements of M are x or ·-headed.
- So the conditions reduce to τ(w) ∈ M(e, sort w), or are unsatisfiable. ∎

### 2.3 Theorem P (the criterion) [hand: E; computed]
**Statement.** The pullback of f and g exists in C iff every component K of G(f,g) satisfies three conditions:
- E_K is unifiable;
- θ_K is well-typed;
- |W_K| = 1.

The pullback is then P = (sort w_K)_K. Its projections are x_j ↦ θ_K(x_j) and y_l ↦ θ_K(y_l), attached to K's leaf.

**Proof (⇐).**
- By Lemma 3, (sort w_K, θ_K[x/w_K]) is a limit in M of K's diagram.
- Given a cone from D, let the mediator h: D → P attach leaf K to γ(K), with term τ_K.
- Any mediator must attach leaf K to γ(K), because attachments compose. Its term is the cone's value at the vertex w_K.

**Proof (⇒).** Let P be a pullback. Every component has a cone, namely P's own.
- **Each leaf of P serves at most one component.** Suppose two components K ≠ K′ use the same leaf s of P.
  - Take a cone from a two-leaf D that attaches K to one leaf and K′ to the other.
  - Its mediator attaches s to a single leaf, so K and K′ end up on the same leaf. Contradiction.
- **Each leaf of P serves at least one component.** Otherwise the mediator's component at that leaf is free, and M(d, ·) has many elements (Lemma 1(b)). Mediators would not be unique.
- **Each cone functor is representable.** Fix K.
  - Extend any cone c from (e) to K to the other components, through constants into P's leaves.
  - The mediator gives w with λ_K ∘ w = c.
  - Two such w give two mediators of one cone, so w is unique.
  - So P's leaf for K represents the cones on K. By Lemma 3 these form ∏_{W_K} M(−, i_w); the case "no cone" is excluded because P itself is a cone.
- **Exactly one free variable.** By Lemma 1(c) this product is representable only if |W_K| = 1. ∎

**When the mgu leaves no free variable, or several.**
- An edge whose two sides are both non-constant merges its two ends. This is because vars θ(x) = vars θ(y) for such an edge.
- An edge with a constant side merges nothing.
- So |W_K| ≥ 2 needs edges with a constant side that link two non-ground parts.
- |W_K| = 0 means everything in the component is forced to be ground.

### 2.4 The three failure modes [hand: E; computed]
**(F0) No cone.** The pullback would be an empty object. No object of C is empty, by Lemma 1(b). Examples:
- K's cospan r·x versus r·(y·y): the mgu x ↦ y·y is ill-typed;
- two different constants;
- κ along r·l;
- the diagonal along a pair (c, c′) of different constants.

**(F1) A forced point.** The cone functor is constantly 1. A terminal object of M would be needed.
- Example: f = [x ↦ r·(x·(r·l))]: Y₁ → Y₀ and g = [y ↦ r·(((l·r)·l)·y)]: Y₀ → Y₀.
- Every object has exactly one cone: x = (l·r)·l and y = r·l.
- C⁺'s formal 1 does not help, because it has no points.

**(F2) Two free variables.** The cone functor is M(−,a) × M(−,c) on one leaf. A product in M would be needed.
- Example: two equal constants c = [x ↦ r·l]. Every pair (u, v) on one leaf is a cone.
- The concatenation Y₀⅋Y₀ is not a cone, because c∘π₁ ≠ c∘π₂.
  - c∘π₁ = [+p1(x), −o(r·l)] ⊎ [+p2(y)].
  - c∘π₂ = [+p1(x)] ⊎ [+p2(y), −o(r·l)].
  - The universe test [−p2(w₁), +o(w₂)] ⊎ [−p1(w₃)] passes c∘π₁ (one class) and fails c∘π₂ (a cycle) [computed S2]. This is D's case α.
- So identifying the two attachments would contradict D2.
- A second example: the diagonal along (c on z₁, c on z₂).

### 2.5 Theorem S (stable display maps) [hand: E; computed]
**Statement.** p = (φ,t): E → B has a pullback along every σ: Δ → B iff φ is injective and every t_k = x. Equivalently, p is an isomorphism, or is isomorphic over B (by a permutation of E's leaves) to a product projection B⅋A → B.

**Proof (⇐).**
- The components are of two kinds.
  - Each leaf z_s of Δ, together with the B-part leaves x_k that σ attaches to it. Their equations are x_k ≐ σ_k(z_s).
  - Each leaf of A, alone.
- θ binds x_k ↦ σ_k(z_s), which is well-typed since sort x_k = b_k.
- Each component has one free variable. So the pullback is Δ⅋A → Δ, with q = σ⅋id_A.

**Proof (⇒).**
- **Step 1: no output is constant.** Suppose t_k is ground. Take Δ := B⅋Y_{b_k}, and σ := the identity on the old leaves, except that output k is the constant t_k on the new leaf z′.
  - In the component of x_{φ(k)}, edge k reads t_k ≐ t_k.
  - The other edges at x_{φ(k)} only bind Δ-leaves.
  - So W ⊇ {x_{φ(k)}, z′}. This is (F2).
- **Step 2: φ is injective.** Suppose φ(k) = φ(k′) = j with k ≠ k′. Take a constant g ∈ M(·, e_j), and let σ: B → B be the identity except σ_k := t_k[g] and σ_{k′} := t_{k′}[g].
  - By Step 1, t_k contains x, so x_j = g is forced (Lemma 1(d)).
  - Leaves k and k′ of Δ remain free in one component. This is (F2).
  - Using two different constants instead gives (F0).
- **Step 3: every t_k = x.** Otherwise t_k = ι_{b_k}·q with q containing x. Let σ be the identity except output k := the constant ι_{b_k}·l.
  - The equation q ≐ l either has no unifier, or (if q = x) gives x := l, which is ill-typed.
  - This is (F0).
- **Conclusion.** Then e_{φ(k)} = b_k. Reordering E puts the attached leaves first. ∎

**Closure.**
- (B⅋A)⅋A′ → B⅋A → B is B⅋(A⅋A′) → B, up to associativity.
- Pulling back gives Δ⅋A → Δ.
- Isomorphisms compose into the same form.
- **Display-map category:** yes, but the trivial one, with product projections only.
- **Clan:** C has no terminal object. C⁺ (with the formal 1 and ε_A: A → 1) is a clan whose display maps are the product projections. For C/B see §5.

### 2.6 Evidence [computed]
**e1_pullbacks.py, cones (V1).**
- Seeds 58, 59 and 60, with 1,500 random cospans each.
- Bounds: |A|, |C|, |B| ≤ 2; sorts 0 and 1; payloads drawn from a 12-term pool, biased towards unifiable pairs.
- Verdicts: 3,396 no cone, 826 pullback, 278 not representable.
- Components: 4,196 ok, 3,458 no cone, 56 forced points, 242 with two free variables.
- 6,458,980 cones from one-leaf objects were checked, with values from a pool of 16–17 terms per hom-set. Results:
  - every enumerated cone was θ[τ] with τ well-typed;
  - every sampled θ[τ] (up to 400 per case) was a cone, and the ones inside the pool had been enumerated;
  - components reported as having no cone had none;
  - Lemma 2 held everywhere.
  - Mismatches: 0.

**V2, stable display maps.**
- All 2,288 arrows E → B with |E|, |B| ≤ 2 and terms from a 5–6-term pool.
- The 18 projections were pulled back along 12 random σ each. Every pullback existed, with object Δ⅋A.
- For each of the other 2,270, the σ of the proof gives no pullback: 740 by Step 1, 810 by Step 2, 720 by Step 3.

**Named examples.** The script also prints every example of this report. Their verdicts are as stated.

## 3. E2: nonconstant families

### 3.1 In C: no [hand: E]
- By Theorem S, every stable display map is a product projection or an isomorphism.
- Its fibres Δ⅋A → Δ are the same for every σ, so only constant families arise.
- The same holds in C⁺, and in C/B (§5).

### 3.2 The partial family κ: the obstruction made explicit [hand: E; computed]
Let κ = [+in(x), −o(r·x)]: Y₁ → Y₀. It is in M(1,0) and passes K's membership family and the δ and ε checks [computed: e_members].
- **Along σ = id_{Y₀}.**
  - Unification binds z ↦ r·x and leaves x free.
  - The fibre is κ: Y₁ → Y₀ itself, a proper subobject.
- **Along σ′ = the constant r·((l·r)·l): Y₀ → Y₀.**
  - Unification forces x = (l·r)·l and leaves z free.
  - The fibre is id_{Y₀}.
- **The two fibres are not isomorphic over Y₀.** κ is not an isomorphism; Y₁ ≇ Y₀ by Lemma 1(e).
- **σ and σ′ are observationally distinct.** [computed S6]
  - [−in(w)] ⊎ [+o(l)] gives one class with σ and two with σ′.
  - [−in(r·l)] ⊎ [+o(r·((l·r)·l))] gives one class with σ′ and none with σ.
- **The squares commute in 𝐀,** checked with K's executor [computed S1].
- **Along σ₂ = the constant r·l there is no cone.**
  - x := l is ill-typed. In a pool of 220 candidates, no square commutes [computed S1].
  - This is (F0) only. Nothing else stops κ from being stable.

### 3.3 With a formal empty object: C⁰ [hand: E; computed]
**Definition.** C⁰ is C with a strict initial object 0 adjoined: C⁰(0, X) = 1, C⁰(X, 0) = ∅ for X ≠ 0, and 0⅋X := 0.

**Theorem P⁰.** In C⁰ a pullback exists iff one of two things holds:
- some component has no cone; the pullback is then 0, whatever the other components are;
- every component has exactly one free variable.

The proof is Theorem P's.

**Proposition Z.**
- (a) **κ is a stable display map in C⁰.**
  - Any σ: Δ → Y₀ has one output, attached to some leaf z.
  - If σ(z) = z, unification binds z ↦ r·x and leaves x free.
  - Otherwise σ(z) = r·q(z), and unification binds x ↦ q(z) and leaves z free. This is well-typed iff q(z) ∈ M(sort z, 1); otherwise the pullback is 0.
  - κ is not isomorphic to a projection. Projections B⅋A → B are split, since C(B,A) is never empty, and κ has no section.
  - **Fibres of κ:** over id it is κ, a proper subobject; over σ′ it is Y₀; over σ₂ it is 0. These three are pairwise non-isomorphic.
  - **Meaning of the truth value at σ:** σ = r·u for some u with [+in(x), −o(u)] a member of the hom-type into Y₁. By K3 this is decided by tests. So κ is the typing predicate "σ codes an element of sort 1".
- (b) **Steps 1 and 2 of Theorem S still apply.** They produce (F2), which 0 does not repair.
  - So every stable map of C⁰ has injective φ and no constant outputs.
  - Such a map is a ⅋ of injective unary maps, hence a mono, followed by discarding the unattached leaves A.
  - So its fibres are a subobject of Δ, or 0, times A.
- (c) **Not every such mono is stable.** Two maps still meet (F1):
  - r·(x·x) along r·((r·l)·z);
  - r·(x·(r·l)) along r·(z·z).
- **[hypothesis] Full classification.** The stable maps of C⁰ are the ⅋s of terms x or ι_b·q, where:
  - q is linear in x;
  - no ground subterm of q off the path to x contains a subterm ι_d·u.

**[computed] e2_zero.py.** 11 maps, each pulled back along every σ of a family: Δ with 1–2 leaves, 20 payload shapes, about 205 σ per one-leaf target.
- No failure found for: κ, r·x, r·h(x), (l·r)·(r·x), κ⅋id, id and r·(x·l).
- Failures found for: r·(x·x), r·(x·(r·l)), the constant r·l and the diagonal.

### 3.4 Theorem R: the lifts are a proposition times a constant [hand: E]
**Statement.** Let p = (φ,t): E → B be any arrow of C, and σ = (ψ,s): D → B. Split E's leaves into three kinds:
- J_det: leaves with a non-constant output;
- J_const: leaves whose outputs are all constant;
- A_p: the unused leaves.

Then the set Lift(σ) = {u : p∘u = σ} is
- either empty, or
- in bijection with ∏_{j∈J_const} M(d_{s_j(σ)}, e_j) × C(D, A_p),

where s_j(σ) is the common leaf of σ's outputs at j.

**Proof.**
- For j ∈ J_det, choose a non-constant output k. Then u_j is attached to ψ(k), and is the unique solution of t_k[u] = s_k (Lemma 1(d)).
- For j ∈ J_const, the attachment must be s_j(σ), and u_j is free there.
- The unused leaves are free.
- Everything else is a condition on σ alone. ∎

**Consequences.**
- If p has no constant outputs, then Lift(σ) is ∅ or C(D, A_p), for every stage D. Every stable map of C, C⁰ and C_nc^{1,0} (§3.5) is of this kind.
  - So the terms of every reindexed type, Tm_D(p[σ]), are none or one fixed set.
  - The family is a proposition times a constant type. It is not proof-relevant.
- With constant outputs, Lift(σ) can depend on *which leaf carries the constant*: M(d₁,e) versus M(d₂,e). Such maps are never stable (Step 1).

### 3.5 Even a finitely complete completion gives only propositions [hand: E]
**Setup.**
- M_nc ⊂ M is the subcategory of non-constant terms. It is closed under substitution.
- C_nc := Fam⁺(M_nc) is a wide subcategory of C with the same products.
- C_nc^{1,0} adds the empty family, as a terminal object, and a strict 0.

**Claim:** C_nc^{1,0} has all finite limits.
- Every edge has two non-constant sides. So all the values in a component share one variable or are all ground, and |W_K| ≤ 1.
- |W_K| = 0 leaves no non-constant cone, so the pullback is 0.
- Pullbacks over the terminal are products.

**Every arrow is a mono after discarding its unused leaves.** So even its codomain fibration has only propositional families, times constants.

The constants and both formal objects are supplied.

### 3.6 The precise obstruction
- A proof-relevant family needs arrows whose lift sets vary non-trivially.
- In this layer every output depends on one input (K's Lemma S), and non-constant unary terms are injective. Constants are the only exception; they are attached observably, and they are never stable.
- So the display-map route cannot reach a proof-relevant dependent family. It needs one of two things:
  - an arrow with two-input dependence, which Lemma S excludes;
  - a destructor-like input pattern. By K's sketch, input patterns are generalisations of the type, so this is excluded too [secondhand: K].
- This is the candidate obstruction to hand to B4.

## 4. E3: comprehension in the natural-model sense

**Definition.**
- Ty(Γ) := the canonical projections Γ⅋A → Γ, one per object A. This is a constant presheaf.
- Tm(Γ) := pairs (A, a) with a ∈ C(Γ, A). Equivalently, sections of Γ⅋A → Γ, since a section is ⟨id, a⟩.
- U(A, a) = A.
- Γ.A := Γ⅋A.

**Theorem N** [hand: E; Fox's theorem: hand: K, Theorem F].
- (a) **The chosen pullback.** The mgu-chosen pullback of Γ⅋A → Γ along f: Δ → Γ is Δ⅋A → Δ, with q(f) = f⅋id_A.
  - Orient the bindings x_k ↦ f_k(z_s) and leave A's leaves isolated.
  - Another orientation of the mgu is a renaming. It changes neither the sorts (Lemma 3) nor the ~ps classes.
- (b) **Strict functoriality.** A[f] = A, and (A,a)[f] = (A, a∘f).
  - q(f∘g) = q(f)∘q(g) by ⅋-functoriality [hand: K §3.2], and q(id) = id.
  - So reindexing is strictly functorial on ~ps classes.
- (c) **Representability.** h ↦ (π₁h, (A, π₂h)) is a bijection C(Δ, Γ⅋A) ≅ Σ_{f∈C(Δ,Γ)} Tm_Δ(A[f]) = C(Δ,Γ) × C(Δ,A), natural in Δ.

**Concrete check** [computed S4]. Δ = Y₀⅋Y₁, Γ = Y₀, A = Y₁.
- C(Δ, Γ⅋A) = (M(0,0) ⊔ M(1,0)) × (M(0,1) ⊔ M(1,1)).
- On a pool of 42 arrows, the executed projections are as predicted, and all 42 pairs are distinct.
- The pairing (f⅋a)∘δ_Δ gives back h in every case. Mismatches: 0.

**Where it fails.**
- **The terminal object.** C has no empty context (Theorem T, and Lemma 1(b)).
  - C⁺ supplies one formally. Then Tm(1)(A) = C⁺(1, A) = ∅: no closed terms.
  - C/B supplies one internally (§5).
- **Dependent types.** These fail by missing pullbacks: (F0), (F1) or (F2), along the σ of Theorem S.
- **Strictness.** It fails only if Ty is taken to be all stable maps in any presentation.
  - For example p: A⅋Γ → Γ: then id*p = Γ⅋A → Γ ≠ p, though isomorphic over Γ.
  - "Replace Γ's leaves by Δ's" is not defined when σ is not a bijection on leaves. So a normal form must be supplied.

**Proposition N⁰** [hand: E]. In C⁰, let Ty⁰(Γ) be the stable maps in canonical form: one leaf per leaf of Γ, in Γ's order, then A, or 0 → Γ.
- The chosen pullback indexes the components by the leaves of Δ, then by A.
- The sort of each leaf is the unique representing sort (Lemma 3; M is skeletal).
- Pullbacks with canonically indexed leaves are equal on the nose, because the only isomorphisms are permutations (Lemma 1(e)). The pasting lemma then gives (στ)*p = τ*(σ*p) and id*p = p.
- Representability for κ: C(Δ, Y₁) ≅ Σ_{σ∈C(Δ,Y₀)} [σ factors through κ], with σ = r·u ↔ u.

So in C⁰/B there is a strict, representable natural model with a terminal object and a nonconstant type κ. Its terms are arrows of C. It is propositional (Theorem R), and 0 is supplied.

## 5. E4: the slices C/B [hand: E]

**What carries over from C.**
- The forgetful functor C/B → C creates pullbacks. So Theorem P holds verbatim in C/B.
- Every σ: Δ → Γ of C is an arrow (Δ, γσ) → (Γ, γ) of C/B. So the stable display maps of C/B are those of C (Theorem S): the maps (Γ⅋A, γπ₁) → (Γ, γ), with A an object of C.
- Hence only B-constant families arise.

**Terminal object and products.**
- id_B is terminal.
- Binary products in C/B are pullbacks over B, and some are missing. For example, (Y₀, c) × (Y₀, c) for a constant c: Y₀ → Y₀ has two free variables (F2).

**Clan.**
- C/B is not a clan: (Γ, γ) → id_B is a display map only if γ is a projection.
- Its full subcategory C_B on the objects (B⅋A, π₁) and (B, id) is a clan with a terminal object. It is the co-Kleisli category of B⅋−, with C_B(A, A′) ≅ C(B⅋A, A′).

**A category with families.** Yes: base C/B, terminal object id_B, Ty constant, Tm_{(Γ,γ)}(A) = C(Γ, A), comprehension (Γ⅋A, γπ₁). Representability and strictness are as in Theorem N.

**How the terms are read.**
- A closed term of A is a section of B⅋A → B, that is, an arrow B → A of C. It is a *B-generalised point*: one star per leaf of B, sending that leaf's variable to typed unary terms.
- For B = Y_i and A = Y_{i′} the closed terms are M(i, i′). For example, for B = Y₀ and A = Y₀: x, r·x, r·h(x), r·(x·x), and the constants r·c.
- Constants are the points that ignore B, but they still sit in B's star.
- Absolute points 1 → A do not exist, because copying a point would be MIX [hand: K §5.2].
- Some contexts have no global points at all. For example (Y₁, κ) over Y₀ has none: there is no section of κ.

## 6. E5: what interaction generates and what is supplied

| Structure | Generated by interaction | Supplied |
|---|---|---|
| Objects of C | δ and ε, and the uniqueness of the comonoid structure (D4); forced by equations between executed composites | the formulas, sorts and index terms ι_i; addresses (sites) |
| Hom-sets of C | membership by execution against tests; the typing M(i,i′) is cut out by tests (K3) | the restriction to (M1) and (M2), i.e. to comonoid morphisms (whether tests cut it out is open, per K) |
| Composition | the wired cut, executed, which is substitution | freezing at the cut sites (the model's operation) |
| Equality of arrows | ~ps = ~E on C (no plain rays); pass/fail separation (D2). Attachments are observable (S2) | — |
| Products | Theorem F | — |
| Cones (commuting squares) | equalities of executed composites, decidable by tests | — |
| The unification problem E(f,g) | each equation is the payload unification of one link, solved by the same Robinson unification that execution uses | posing it: no arrow of 𝐀 runs it as a cut. The equality star [+a(w), +b(w)] is not a member of ⊢ X₀, X₀: against [−a(r·l)] ⊎ [−b(r·r)] it has no class [computed S3] |
| Existence of pullbacks (Theorem P) | the criterion is decided by this unification and by typing | the universal property (a quantification over all cones) |
| Choice of pullbacks | mgu up to renaming | the orientation, the order and bracketing of leaves, canonical presentations (strictness) |
| Display-map class | — | the decision that types are stable maps, and that reindexing is pullback |
| Terminal object | none; id_B inside a slice | the formal 1 of C⁺ (with no points); the slice organisation C/B |
| Empty object | none (every hom-set is nonempty) | the formal 0 of C⁰ |
| κ's truth values | membership judgements, decided by tests | its false fibre 0 |
| The limits of the route (F0–F2, Theorem R) | constants in every hom-set, observable attachments, unary dependence (Lemma S), points that cannot be copied | — |
| Natural-model packaging | — | Ty, Tm, U; the normal forms |

## 7. Scope
- **Model.** R00 under hMGU; 𝐀 up to ~ps; MLL without units.
- **Categories.** C = C_neg, using D4, and C ≃ Fam⁺(M), using K3. Results are stated for C, C⁺, C/B, C⁰ and C_nc^{1,0}. The last two use formal objects.
- **Sorts.** Theorems P, S and R are hand proofs for all sorts. The computations use sorts 0 and 1 only.
- **Not covered.**
  - Pullbacks in 𝐀 or in the restriction category C_δ (input patterns, f_z-like arrows);
  - the sign-tested sector;
  - PI⚓;
  - Π-types.
- **Equality.** "Isomorphic" means isomorphic in C, or over the base. All equalities are up to ~ps.

## 8. Open problems
1. **Is C cut out by tests?** This is K's open problem; it would move the "restriction to comonoid morphisms" into the generated column.
2. **The full classification of stable maps in C⁰.** I have a [hypothesis] in §3.3.
3. **Can an interaction-motivated extension supply 0?** In this layer no object is empty. Units, additives or the sign-tested sector might.
4. **The attachment dependency of constants.** Over multi-leaf stages it gives M(d₁,e) versus M(d₂,e). Does it become a meaningful proof-relevant family in some completion, such as presheaves on C? [hypothesis]
5. **Does K's restriction structure supply any missing pullback?** Input patterns pairwise unify (K), which suggests there is no nowhere-defined map, hence no 0 [secondhand: K's sketch].
6. **B4.** Do PI⚓ or other execution regimes give arrows with non-unary dependence? §3.6 says this is exactly what proof-relevant dependency would need.

## 9. Evidence and files
**Location.** My scratch folder, which is not durable:
/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-Ib/agentE

Nothing is on a branch, in a PR or on #58.

**Files.**
- `e1_pullbacks.py`: the criterion, V1 and V2, and the named examples. Outputs: `e1_pullbacks_seed58.out`, `e1_pullbacks_seed59.out`, `e1_pullbacks_seed60.out`.
- `e_stellar.py` / `e_stellar.out`: stellar-level checks S1–S7, using K's executor.
  - S1: κ's squares.
  - S2: attachment, and the separating test.
  - S3: the equality star.
  - S4: representability.
  - S5: the forced point.
  - S6 and S7: separation of σ, σ′ and σ₂.
- `e_members.py` / `e_members.out`: K's finite membership family (32–40 tests) and the δ and ε checks on my example arrows. Two non-M controls fail membership.
- `e2_zero.py` / `e2_zero.out`: stability in C⁰.
- `kexec.py` and `k3_morphisms.py`: unchanged copies of K's scripts. Their sha256 hashes match the copies on the evidence branch.

**How to run.** `python3 -I <script>` from the folder. Python 3.14.0, standard library only.

## 10. Slips
1. **A malformed command.** One command started `python3 -I - <<'EOF'` with an empty heredoc. Python read an empty program from stdin, so no code ran. In the same command, `sed -i` edited my own script and ran it. Everything stayed in my folder.
2. **A read-only git command.** One `git log -1` in d2-reading, an allowed directory, to record the commit. I also ran `ls`, `grep`, `sed -n` and `find` there.
3. **Reads of the c3-judgment-evidence worktree.** I used the Read tool, and `ls` and `sha256sum` with absolute paths, from my folder. Nothing was written there. I copied K's scripts from the scratch folder S/target-Ib/agentK, then checked them against the evidence branch by hash.
4. **Nothing else.** No Lean, no `lake`, no worktree edits, no GitHub calls, no contact with other agents, and nothing run in the user's checkout. All Python ran with -I, from my folder.