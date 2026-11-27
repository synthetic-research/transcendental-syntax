# Agent P report: the identity of points (review 27's Target II track)

**What this is.** This is track P of #58 (C3), in the phase "From interaction to mathematical judgment". Review 27 asked for two notions of point: generalised points, and realisers with an identity based on disputes.

I worked read-only. There is no Lean formalisation, and I made no commits, posts or GitHub writes. My files are in `S/target-I/agentP`, a scratchpad folder that is not durable. Nothing is on a branch or in a PR.

**Labels.**
- **[Lean main]:** a statement on main at c00059e that I read. *#checked* means I also elaborated it with `#check` in a scratch file (`CheckNames.lean`, run with `lake env lean` in the d2-reading worktree).
- **[hand: mine]:** my own argument. Nobody else has checked it.
- **[computed]:** my scripts, built on a copy of agent M's evaluator. Each sample is stated. A finite check can refute a claim, not establish one.
- **[reading]:** a source page I read.
- **[hypothesis]:** what it says.

**Two models, kept apart.**
- **R00, the localised stellar model** (`Experiments/LocalisedStellar`).
  - It has the one-class pole, H3 and static saturation. Payloads are plain terms.
  - X ⊥ Y at L means that X ⊎ Y lies in 𝒰ᵒ_L and has exactly one class.
  - The *realisers* of ⊢Γ are the members of its placement (`placed`).
  - The sign-tested sector S lives here.
- **The located linear semantics** (main library, track B), over `oneRayBasis`.
  - Orthogonality is membership of the union in 𝒰_L: H3, and finitely many classes. A union may have many classes.
  - Every selected ray has the form ±ℓ(x), with x a variable. So every diagram is correct, and the classes are the connected components.

**Notation.**
- E erases the plain rays of a constellation.
- ~E is `ErasedEquivalent`: the E-forms are equal up to the sites of plain rays.
- ≅ is equivalence of presentations.
- Gen(t) is the set of plain terms of which t is an instance, up to renaming.
- u ~ v means that u and v unify once renamed apart.
- i·Y is `dot(indexTerm i, Y)`, and indexTerm 0 is r.

## 0. In brief

1. **P1: generalised points.**
   - **What Lean main gives.** The ~E-classes of sign-tested arrows form a ∗-polycategory with units (`erasedArrows_rightStarUnits`, `gnetIso`). So, for each A, the arrows Γ → A, reindexed by composition, form a presheaf of generalised points.
   - **Identity.** M2.9 makes the identity at each stage observational. `orthogonal_context_iff` keeps it stable in every context.
   - **Internal and external.** Everything at a fixed stage is internal. The stages (syntax), the presheaf and the quantification over stages are external.
   - **Where the tests sit.** M2.9's separating tests are constellations of the model, but they are not arrows of S, and they lie outside the type's orthogonal.
2. **P2: disputes have an adequacy theorem (Theorem D1).**
   - **The identity.** In R00, compare the unique class of a member and a test, up to isomorphism fixing the test, reading the member's stars after erasing plain rays.
   - **The theorem.** On every member of every nonempty apart placement, this identity is exactly ~E. That covers members inside and outside the sign-tested sector. It holds for any declared class of tests that contains one generated test, and one such test already suffices [hand: mine, from `placed_test_tree`].
   - **(i)** It is non-trivial outside the sector. The R00 atom X₀ has exactly three realisers up to it. X₀^⊥ has infinitely many. The located atom has three: no selected ray, one positive ray, or one negative ray.
   - **(ii)** On sign-tested members it is ~E, so it agrees with M2.9.
     - Read on raw stars, it becomes presentation equivalence, which sees padding.
     - Outputs (R's E2) are incomparable with ~E: they see padding, and they miss groupings.
   - **(iii)** It is a congruence for R00's wired cut. In the located semantics, it is a congruence for #312's cut.
   - **(iv)** In R00 placement types, every generated test visits every star, so nothing is non-incarnated. Padding sits inside visited stars. Dead stars occur only in other behaviours, and there the disputes ignore them, as LS Prop 16 predicts. The located semantics has an exact analogue of LS Def 48 and Prop 16.
3. **P3: the correspondence.**
   - **Closure.** The wired cut f·γ of a realiser γ of C and an arrow f: C → A is a realiser of A, for arbitrary members (`wiredCut_mem`). The raw execution is not (`naive_cut_repaired`).
   - **Laws.** The action is well defined up to ~E, and it is associative.
   - **Units.** It is unital exactly on admissible realisers (`comp_identity_iff`). For example, id·∅ ≁E ∅ at X^⊥.
   - **Image.** Sign-tested arrows reach exactly the admissible realisers.
   - **What families see.** Codes from S see a realiser only through its *admissible hull* h(γ) = id·γ. So the points that families can see are the admissible realisers up to ~E. They form a functor S → Set [hand: mine].
4. **P4: nondegeneracy.**
   - **Generalised points.** Two fibre-mates p, q: (X^⊥, X, X, X) → X⊗X are separated by a universe test. The identity family separates them; families into a tensor-free target merge them [computed].
   - **Realisers.** The identity family separates the three points of X₀. A sign-tested family of degree 1 with a lone input leaf merges them [computed].
   - **Criterion.** A family X₀ → U separates the three points exactly when its input leaf is not a lone class [hand: mine].
5. **All of these identities are observational.** They are proof-irrelevant equivalence relations, and none gives an identity type.

## 1. (P1) Generalised points

### 1.1 What Lean main gives

All of these are [Lean main], #checked unless noted.
- **`erasedArrows_rightStarUnits`.** `HomE hMGU Γ` is the set of ~E-classes of sign-tested arrows over the root placement of Γ. With `homActE`, `homCompE` (the wired cut after naming) and `homIdentE` (the canonical identity), it satisfies Shulman's Def 7.2 for right-sided sequents, with units. Every law is an equality of ~E-classes.
- **`gnetIso`.** An isomorphism of ∗-polycategories with units from the G-nets up to ~E (`NetE`) to `HomE`.
- **M2.9, `erasedEquivalent_iff_orthogonal`.** On a nonempty apart placement Θ, two sign-tested members are ~E exactly when every T in `Universe (placedSites Θ)` is orthogonal to both or to neither. I read the statement in the source. Its module is not built in the d2-reading worktree, so I could not #check it.
- **`orthogonal_context_iff`.** Suppose Φ ~E Φ′. Take any context: a finite sequence of wired cuts, frozen cuts, relocations and unions with fixed constellations. Then, at every location, the two composites are orthogonal to the same tests.
- **Also used:** `erasedEquivalent_wiredCut`, `signTested_wiredCut` and `signTestedAt_nonneg`.

### 1.2 Generalised points and their identity

**Definition.** For a list Γ = C₁, …, Cₙ and a formula A, let S(Γ; A) := `HomE (C₁^⊥, …, Cₙ^⊥, A)`, with the entries taken up to the ListIso action.
- Its elements are the *generalised points of A at stage Γ*.
- Reindexing along h ∈ S(Δ; Cᵢ) is `homCompE` at Cᵢ.
- S₁ is the unary part: one input and one output.

**Facts** [hand: mine; each combines one or two of the statements above].
- **(a)** S₁(−, A) is a presheaf on S₁, strict up to ~E, by the associativity and unit laws. On the whole of S, S(−; A) is a module in each input slot.
- **(b)** The identity at stage Γ is observational. It is M2.9 at the root placement of (Γ^⊥, A), which is apart and nonempty.
- **(c)** It is stable under reindexing.
  - If p ~E q, then p∘h ~E q∘h (`erasedEquivalent_wiredCut`).
  - The composites are sign-tested (`signTested_wiredCut`), so M2.9 applies again at stage Δ.
  - `orthogonal_context_iff` also gives the agreement of verdicts directly, for every context and every location.
- **(d)** It is extensional: p ~E q exactly when p∘h ~E q∘h for every h. Take h to be the identity.
- **(e)** Global points are scarce.
  - S((); A) is empty when δ(A) < 0 (`signTestedAt_nonneg`). So an atom has no global point.
  - Example: the identity and the symmetry of X⊗X agree on every global point of X⊗X, because there are none (δ = −2).
  - They differ at stage (X, X). Composed with the tensor arrow (X, X) → X⊗X, they give different class partitions, so M2.9 separates them.

### 1.3 What is internal and what is external

| | Internal to the model | External |
|---|---|---|
| Points at a stage | Sign-tested members. Members are orthogonals of generated tests, and the sign test is one constellation per placement | The placement: formulas and addresses are syntax |
| Identity | ~E. M2.9's tests are constellations of 𝒰ᵒ_L | — |
| Reindexing | The wired cut: execution through the polarised wiring, then freezing. Freezing is the model's operation, not ES2022's | The choice of slot, the ListIso permutations and the root addresses |
| Stages and presheaf | — | The objects of the stage category, the Set-valued functor, quantification over all stages, and Yoneda |
| Hypotheses | — | `hMGU` |

Two caveats.
- **M2.9's separating tests are not arrows of S.** By construction they reject some members, so they lie outside the type's orthogonal. The separator for class partitions also uses the blank, that is, acceptance by failure.
- **S has no unit object** through which S's own arrows could state a contextual equivalence.

So the identity of generalised points is observational in the stellar model, but it is not internal to S.

## 2. (P2) Dispute identity for realisers

### 2.1 Definitions

**R00.** Let Θ be a nonempty apart placement, with sites L, and let A = `placed Θ` be its realisers. Fix a declared class 𝒯 of tests in 𝒰ᵒ_L. Examples are the generated tests `placedTests Θ`, the orthogonal A^⊥, or all of 𝒰ᵒ_L.
- **The class.** When Φ ⊥ T, let K(Φ,T) be the unique class of Φ ⊎ T.
  - Under H3, K(Φ,T) is a whole tree component of the dependency graph, with solvable equations.
  - The other components give no class (Lemma A, foundational report A.0, [hand: verified by V]).
- **The dispute.** D(Φ,T) is K(Φ,T) as a labelled diagram.
  - A vertex from T is labelled by its occurrence in T.
  - A vertex from Φ is labelled by its star with the plain rays erased (the *erased dispute*), or by the raw star (the *raw dispute*).
- **Isomorphism over T.** D(Φ₁,T) ≅_T D(Φ₂,T) means there is a bijection of vertices that:
  - is the identity on the vertices of T and on their ports;
  - sends the vertices of Φ₁ to those of Φ₂;
  - matches labels through a bijection of rays and a renaming of each vertex's variables;
  - carries the links along.
- **The identity.** Φ₁ ≡_A Φ₂ when, for every T ∈ 𝒯:
  - Φ₁ ⊥ T exactly when Φ₂ ⊥ T; and
  - in that case, D(Φ₁,T) ≅_T D(Φ₂,T) with erased labels.

  ≡ᴿ is the same with raw labels.
- **Outputs (R's E2).** Two members agree on outputs when, for every T, Ex(Φ₁ ⊎ T) ≅ Ex(Φ₂ ⊎ T). Here Ex is the residual of the unique class.

**Located semantics.** A union may have many classes.
- D^loc(Φ,T) is the set of classes of Φ ⊎ T that contain a vertex of T.
- Labels are as above, with the unselected rays erased; they play the part of plain rays.
- ≡^loc is defined as before.

### 2.2 Theorem D1: disputes are adequate in R00

**Statement.** Let Θ be nonempty and apart, and let 𝒯 contain at least one generated test. For members Φ₁ and Φ₂ of Θ:
- Φ₁ ≡_A Φ₂ exactly when Φ₁ ~E Φ₂;
- Φ₁ ≡ᴿ_A Φ₂ exactly when Φ₁ ≅ Φ₂.

The proof uses neither `hMGU` nor the sign test. So the theorem holds for every member, inside or outside the sign-tested sector.

**Proof** [hand: mine].

(⇐) Suppose Φ₁ ~E Φ₂.
1. EΦ₁ and EΦ₂ are equivalent presentations, because without plain rays ~ps is presentation equivalence.
2. Take any T. Orthogonality to T is the same for Φᵢ and EΦᵢ (`orthogonal_erasePlain_iff`). It is also the same for Φ₁ and Φ₂ (`orthogonal_erasedEquivalent_iff`).
3. Plain rays never link. So Φᵢ ⊎ T and EΦᵢ ⊎ T have the same links, the same equations and the same classes.
4. Extend the presentation equivalence by the identity on T. It keeps links, because duality depends only on sign, site and unifiability, and renaming keeps all three. It also keeps correctness and saturation.
5. So it maps the unique class onto the unique class, and the labels match by construction. Hence D(Φ₁,T) ≅_T D(Φ₂,T).

This direction holds for every T in the universe, not only for T in 𝒯.

(⇒) Take a generated test T in 𝒯.
1. Members are orthogonal to generated tests, because `placed` is the negation of `placedTests`.
2. By `placed_test_tree` [Lean main, #checked], Φᵢ ⊎ T is acyclic and every star reaches every star.
3. So the unique class is the whole union, and every star of Φᵢ is a vertex of the dispute.
4. An isomorphism over T therefore matches all the stars of EΦ₁ with all the stars of EΦ₂, each up to a renaming and a bijection of rays.
5. That is an equivalence of presentations EΦ₁ ≅ EΦ₂, so Φ₁ ~E Φ₂.

The raw case is the same argument without E. ∎

**Remarks.**
- **One test suffices.** A single generated test separates every pair of ~E-distinct members by their disputes. This is a strong form of LS Ex. 10, where the separating test depends on the pair.
- **Relation to agent A.** D1 is the R00 counterpart of agent A's T2(c) for R01, now with a complete proof. I did not check A's R01 version.
- **Evidence [computed].** I took every G-net of five small sequents: 120 G-nets and 3,773 pairs. Disputes against one generic test agreed with ~E in every case (`check_d1.out`).

### 2.3 (i) Points of atoms: the identity is non-trivial

**Proposition A1 (the R00 atom)** [hand: mine, extending Lean main]. Let Xᵢ sit at the leaf ℓ. "Pads" means any plain rays, possibly sharing variables with the rest of the star.
- ⟦⊢Xᵢ⟧ = Ω = {[+ℓ(t)] + pads : t ∈ Gen(i·Y)}.
- ⟦⊢Xᵢ^⊥⟧ = Ω^⊥ = {∅} ∪ {[−ℓ(u), +ℓ(v₁), …, +ℓ(v_k)] + pads : u ~ i·Y, and no vⱼ ~ u}.

**Consequences, by D1.**
- Up to ≡, X₀ has exactly three realisers: [+ℓ(X)], [+ℓ(Z·W)] and [+ℓ(r·W)].
- X₁ has six.
- Xᵢ^⊥ has infinitely many, for example [−ℓ(i·g)] for every ground term g.

**Proof.**
1. **The two equations.** The placement's tests are the atom's tests united with ∅, and negation is triorthogonal. So ⟦⊢Xᵢ⟧ = Ω and ⟦⊢Xᵢ^⊥⟧ = Ω^⊥.
2. **Ω^⊥, "⊆".** Lean main `test_side` (statement read) gives the shape: a test is either ∅, or one star with exactly one negative site ray −ℓ(u), where u ~ i·Y and no positive ray unifies with u.
3. **Ω^⊥, "⊇".** Such a star has exactly one link with each generator, and the link is solvable. So there is exactly one class.
4. **Ω, "⊆", from Lean.** Lean main `member_side_basis` (statement read) gives one star with exactly one positive ray +ℓ(s). It also gives two facts: s unifies with every plain t that unifies with i·Y, and no negative ray unifies with s. By Lemma 0′ (foundational report A.6, [hand: verified by V]), s ∈ Gen(i·Y).
5. **Ω, "⊆", the new step: there is no negative ray at all.**
   - Suppose the star has a ray −ℓ(w). Take a ground instance g of w.
   - If g does not have the form i·h, let u = i·Y. If g = i·h, let u = i·h′, with h′ ground and h′ ≠ h.
   - Then u ~ i·Y and g ≁ u, so τ = [−ℓ(u), +ℓ(g)] lies in Ω^⊥ by step 3.
   - In Φ ⊎ τ, the two stars are joined by two links: s with u (s generalises i·Y and u ~ i·Y), and g with w.
   - Either H3 fails, or the only component is cyclic. In the cyclic case every correct saturated diagram is a cover with an edge on a cycle. So there is either no class or infinitely many (`not_finiteClasses_of_onCycle`), never exactly one.
   - Hence Φ is not orthogonal to τ, and Φ is not a member.
6. **Ω, "⊇".** Let t ∈ Gen(i·Y). Then [+ℓ(t)] + pads has exactly one solvable link with each τ ∈ Ω^⊥, and no link with ∅. ∎

**Evidence [computed].** Against 417 sampled tests of Ω^⊥, exactly six one-ray payloads of depth at most 2 pass. They are the generalisations of 0·Y, that is, the three classes above under renaming. All 360 sampled candidates with two rays or two stars fail (`check_atom.out`).

**Pass/fail on the atom.**
- Against the type's own tests, pass/fail is total on Ω.
- Tests from outside the type separate the three points [computed]. [−ℓ(l)] accepts only [+ℓ(X)], and [−ℓ(l·l)] rejects only [+ℓ(r·W)]. Neither test lies in Ω^⊥.
- So on X₀, pass/fail against the universe equals ~E, as M2.9 says on the sector. Beyond X₀ this is open.

**Proposition A2 (the located atom)** [hand: mine]. Over `oneRayBasis`, R_w = {∅, [+s], [−s]}^⊥⊥ is the set of constellations at s with at most one selected ray. Moreover R_w = R_w^⊥.
- **Proof.** A test T must satisfy H3 against [+s(X)] and against [−s(X)]. A variable payload links with every opposite ray at s. So T has at most one negative ray and at most one positive ray. It cannot have both, or its ray would have two partners. Conversely, two such constellations together have at most two selected rays, hence at most one link: H3 holds and there is no cycle.
- **Agreement with Lean.** This agrees with `single_oneRay`, `single_neg_oneRay` and `oneRayBasis_condition` [Lean main].
- **Classes.** ≡^loc on R_w has exactly three classes: no selected ray, one positive ray, or one negative ray. The tests [−s(X)] and [+s(X)] tell them apart, and erasure hides everything else.

### 2.4 (ii) On sign-tested members

- **Erased disputes: yes.** By D1, ≡_A = ~E on all members. On sign-tested members, ~E is M2.9's observational equivalence. So the type's own disputes and the universe's pass/fail give the same identity there.
- **Raw disputes: no.** ≡ᴿ is presentation equivalence.
  - Over ⊢ Xᵢ, Xᵢ^⊥, the axiom vehicle and the padded vehicle are ~E but not ~ps (`clsE_not_injective`; I read the module header, not the statement).
  - [computed] On 282 generated tests, raw disputes and outputs separate the two vehicles, and erased disputes do not.

**Proposition O (outputs miss groupings)** [hand: mine]. Let Φ₂ be Φ₁ with its rays regrouped into stars, splitting no variable between stars. Then Ex(Φ₁ ⊎ T) ≅ Ex(Φ₂ ⊎ T) for every generated test T.
- **Proof.** By `placed_test_tree`, the unique class is the whole union in both cases. Its residual is the set of unlinked rays under a most general solution of all the link equations. The linked pairs of rays, the free rays and the equations are the same in both cases, up to renaming. ∎
- **Consequences.**
  - Outputs against generated tests see no more of the star partition than the class partition.
  - So they cannot separate fibre-mates of the forgetful map.
  - Nor can they separate agent A's Φ₁ and Φ₂ at ⊢ X⊗X, X^⊥, X^⊥, Y.
- **Evidence [computed].** On 3,456 generated tests, the outputs of Φ₁ and Φ₂ agree, and their erased disputes differ. M2.9's case-1 test, with the block {1, 4}, accepts Φ₁ and rejects Φ₂.
- **Verdict on E2.** With the padding example, R's E2 is incomparable with ~E on the sector. The cause is the one-class pole, which leaves a single residual star.

### 2.5 (iii) Congruence for the cut

**Corollary (R00)** [hand: mine]. Suppose Φ ≡ Φ′ in ⊢ A, Γ and Ψ ≡ Ψ′ in ⊢ A^⊥, Δ, at apart addresses. Then wiredCut(Φ, Ψ) ≡ wiredCut(Φ′, Ψ′) in ⊢ Γ, Δ.
- **Proof.**
  1. Apply D1 (⇒) at the two premises. They are nonempty because each contains A or A^⊥.
  2. Apply `erasedEquivalent_wiredCut` and `wiredCut_mem`.
  3. Apply D1 (⇐) at the conclusion. That direction needs no nonemptiness.
- **Scope.** The same argument works for every context of `ErasureCongruence`.
- **Contrast.** Agent A's T1(vi) showed that pass/fail against the discrete colour tests is not a congruence.

**Proposition L (located semantics, over `oneRayBasis`)** [hand: mine]. Its Lean main inputs:
- #checked: `oneRayBasis_switchingTest`, `LocatedBasis.sequent_flipClosed`, `FlipClosed.negAt`;
- read: `oneRayBasis_flipClosed`, and the definitions of `switchingTest` and `leafRay`.

The proposition has four parts.
- **(a) One ray per leaf.** Every Φ ∈ ⟦⊢Γ⟧ has at most one selected ray at each leaf, and so no links.
  - The switching test lies in ⟦⊢Γ⟧^⊥ and has exactly one ray at each leaf, namely −s(X).
  - By H3, Φ has at most one positive ray there, and no negative ray beside it.
  - ⟦⊢Γ⟧ is flip-closed, and negation keeps flip-closure, so ⟦⊢Γ⟧^⊥ is flip-closed too. The flipped switching test then gives the same bound for negative rays.
- **(b)** Hence [−s(X)] and [+s(X)] are tests of ⟦⊢Γ⟧ for every leaf s.
- **(c) ≡^loc = ≅_sel on ⟦⊢Γ⟧.** Here Φ ≅_sel Φ′ means: the stars that carry a selected ray, with their unselected rays erased, are equivalent presentations.
  - (⇐) Stars without selected rays are isolated in every union.
  - (⇒) The dispute against [∓s(X)] shows the star that holds s. By (a) each leaf is held at most once, so these partial matches glue into one bijection.
- **(d) ≅_sel is a congruence for execution against any fixed constellation.**
  - Stars without selected rays pass through as classes of their own.
  - Erasing unselected rays commutes with taking residuals, because only selected rays link.
  - Execution respects presentations.

  So the located cut Ex(P ⊎ K_A ⊎ Q) respects ≡^loc. Consumption, and membership of the linear base, are also invariant under ≅_sel.

**Scope.** The cut is known to land in ⟦⊢Γ, Δ⟧ only for derivation inputs and correct linking inputs (#324, #326, #330, #351). For arbitrary members, this is Target IV, which is open.

### 2.6 (iv) Non-incarnated parts, compared with Locus Solum

**What LS says** [reading].
- p. 32:
  - Ex. 5: |D|_G = |D′|_G iff the disputes against every E ∈ G^⊥ are equal.
  - (36): incarnation is contravariant.
  - (37): incarnation is total for a principal behaviour, and empty for ⊤.
- p. 59:
  - Def 47: ≡_G means equal normal forms against all partial counter-designs.
  - Def 48: |D|_G is the smallest E ⊆ D with E ≡_G D.
  - Ex. 10.
  - Prop 16: D ≡_G D′ iff |D|_G = |D′|_G.

**R00 placement types: nothing is non-incarnated.**
- By `placed_test_tree`, every star of a member lies in the unique class with every generated test.
- So no member contains a dead star. R01's γ = [+λ(l·V), −λ(V)] is such a star: it would close a loop or stay outside the class.
- Padding is not non-incarnated either, because it sits inside visited stars.
  - Raw disputes and outputs see it.
  - ≡ ignores it only through the choice of labels. That is the choice under which the units hold (§3), and it matches M2.9.
- The analogue of Prop 16 holds trivially, with |Φ| := EΦ.

**Other R00 behaviours: disputes do not see dead stars.** An example [hand: mine]:
- Let L = {λ, μ}, T₀ = [−μ(Z)], G = {T₀}^⊥, φ = [+μ(x)] and γ = [+λ(l·V), −λ(V)].
- φ and φ ⊎ γ both lie in G. The two rays of γ are each other's partners, a loop. Every cover fails the occurs check, so γ contributes no class.
- Every T ∈ G^⊥ is orthogonal to φ ⊎ γ. By H3, it has no ray dual to γ's rays. So the disputes coincide: φ ≡_G φ ⊎ γ.
- Yet φ ≁E φ ⊎ γ. The universe test [−μ(Z), −λ(l·W)] accepts φ and, through H3, rejects φ ⊎ γ.
- No behaviour containing φ ⊎ γ has a test that reaches γ. So the analogue of "incarnation is total in the principal behaviour" fails for constellations with dead stars.
- Whether "≡ iff equal incarnations" holds for every R00 behaviour is open.

**Located semantics: an exact analogue of Defs 47–48 and Prop 16.** Let |Φ| := E(Sel Φ), the stars with a selected ray, with their unselected rays erased.
- |Φ| is the smallest sub-constellation ≡^loc Φ. Deleting a selected ray, or its star, changes a dispute.
- |Φ| is a member, because membership depends only on the links.
- Φ ≡^loc Φ′ iff |Φ| ≅ |Φ′| (Proposition L(c)).
- The non-incarnated parts are the stars without selected rays, and the unselected rays. ≡^loc identifies objects that differ only there.

**Normal forms (Def 47) against disputes (Ex. 5).** In Ludics both routes lead to incarnation. In R00 only disputes do. By Proposition O, normal forms lose groupings, because the one-class pole leaves one residual star.

## 3. (P3) The correspondence

**Definition.** Take γ ∈ ⟦⊢C⟧ at (C, w), and f ∈ ⟦⊢C^⊥, A⟧ at (C^⊥, w′), (A, a), with all addresses apart. Let f·γ := `wiredCut C w w′ γ f`.

**Theorem C (R00, under `hMGU`).**
1. **It is a realiser.** f·γ ∈ ⟦⊢A⟧ for arbitrary members γ and f [`wiredCut_mem`, #checked].
   - The raw execution of γ ⊎ wiring ⊎ f is not a member in general [`naive_cut_repaired`, statement read: ∅ cut against the axiom].
   - So "Ex(γ ⊎ f)" must be read as the wired cut: execution, then freezing at the cut sites.
2. **It is well defined.**
   - It respects ~E in both arguments [`erasedEquivalent_wiredCut`].
   - It does not depend on the addresses, up to ~ps [`wiredCut_independent`].
   - By D1, it is therefore well defined on dispute classes.
3. **It is natural.** g·(f·γ) ≅ (g∘f)·γ at fixed apart addresses [`wiredCut_assoc`], and hence also up to ~E.
4. **Units.** id·γ ~ps γ (after relocation) iff γ is admissible at C [`comp_identity_iff`].
   - The same holds up to ~E [hand: mine]. First, id·γ is always admissible: by `admissibleAt_wiredCut_right` it is admissible at C iff the identity is, and the identity is. Second, admissibility only looks at site rays, so ~E and relocation preserve it.
   - Example: ∅ ∈ ⟦⊢X^⊥⟧ is not admissible. id·∅ is one star with one site ray [`naive_cut_execution`, then freezing]. So id·∅ ≁E ∅.
   - [computed] My own implementation of the wired cut produces this star.
5. **The image is admissible.** If f is sign-tested, then f·γ is admissible at A, for every γ [`admissibleAt_wiredCut_right`, `IsSignTestedArrow.admissible`].

**Corollary** [hand: mine]. Let R_adm(A) be the admissible realisers of A up to ~E. Then R_adm is a functor S₁ → Set. On all realisers, the action is associative but not unital.

**Proposition H (the admissible hull)** [hand: mine]. Let h(γ) := id·γ.
- **(a)** h(γ) is admissible.
- **(b)** h(γ) ~E γ iff γ is admissible.
- **(c)** F·γ ~E F·h(γ) for every sign-tested F.
  - Proof: F·h(γ) ≅ (F∘id)·γ by Theorem C(3).
  - F∘id ~E F, because F is admissible at its input (`identity_comp`, from the UnitLaws header).
- **(d)** Write γ ≈_S γ′ when F·γ ~E F·γ′ for every sign-tested F. Then γ ≈_S γ′ iff h(γ) ~E h(γ′).
  - (⇒) Take F = id.
  - (⇐) Use (c).

So families from S cannot tell a realiser from its hull.
- On the realisers of X^⊥, h sends ∅ and [−ℓ(Z)] to the same generic point.
- h also drops the rays that carry the test sign: h([−ℓ(u), +ℓ(v)]) = [−ℓ(u)].
- ≈_S is strictly coarser than ≡. ≡ equals ~E, and separates ∅ from [−ℓ(Z)]; so does the universe test ∅.

**Evidence [computed].** Take 31 realisers of X^⊥ and 3 sign-tested families. In every case F·g = F·h(g). The 20 classes up to ~E collapse to 8 hulls (`check_action.out`).

**Internal completeness.**
- **The answer.** Up to ~E, the realisers of the form f·γ are exactly the admissible ones. Here f ranges over sign-tested arrows, γ over all realisers, and C over all formulas.
  - (⊆) is Theorem C(5).
  - (⊇) Take C = A and f = id, and use Theorem C(4).
- **What is never reached.** Non-admissible realisers are never reached. These are the realisers that miss the members' ray at some leaf, or carry a ray of the test sign. ∅ at X^⊥ is an example.
- **Not examined.** Whether the admissible realisers are reached from atomic stages in general.

**Contexts with several formulas.**
- A realiser of the context C₁, …, Cₙ is a tuple of realisers, one per formula. It acts by n successive wired cuts.
- Each of these is a cut of two members, so `wiredCut_mem` applies.
- Each γᵢ is used once. There is no diagonal.

**What this gives Target II.**
- **(S2′) holds for realiser points.** Take a code F ∈ S(A; U) and an arrow f ∈ S(A′; A). Over any realiser γ′, admissible or not, the fibre of the reindexed code F∘f is the fibre of F over f·γ′, by Theorem C(3).
- **(Ty-Id) holds,** because units hold in S. The failure of units on realisers shows only as Proposition H(c).
- **The visible points.** The points that code families can see are R(A)/≈_S ≅ R_adm(A). Their identity is ~E, and disputes justify it by D1.
- **Global points.** S((); A) ⊆ R_adm(A).
- **Internality.** Each point and each identity is internal. Only the indexing by formulas is syntactic.

**Verdict on the strongest outcome.** We have:
- an inclusion: sign-tested arrows ⊆ admissible members ⊆ members;
- the same composition on all three (the wired cut), and the same identity (~E);
- M2.9 (pass/fail against universe tests) and D1 (disputes against the type's own tests) agree on S.

We do not have three things:
- a terminal stage, at which realisers would be generalised points;
- global points for atoms;
- a contravariant presheaf of realisers: realisers form a covariant functor.

**Located semantics.** Here the same action needs the denotational cut. That cut is proved only for derivation inputs and correct linking inputs (#324, #326, #330, #351). For arbitrary members over `oneRayBasis` it is Target IV, which is open.

## 4. (P4) Nondegeneracy

**Generalised points (E1)** [computed]. Composition here is agent M's static fusion, which equals execution by `netCompP_eq_netCompE`.
- **The points.**
  - At ⊢ X⊗X, X, X^⊥, X^⊥, X^⊥ there are 12 linear G-nets. Leaves 0 and 1 are under ⊗, leaf 2 is X, and leaves 3–5 are X^⊥.
  - Six linkings each have two groupings.
  - Take p and q over the linking {0,5}, {1,3}, {2,4}. p has stars {0,2,4,5} | {1,3}, and q has stars {0,5} | {1,2,3,4}.
- **They are distinct.**
  - Both are points of X⊗X at stage (X^⊥, X, X, X).
  - They are fibre-mates, and they are ~E-distinct.
  - M2.9's case-1 test separates them. It puts one colour on the block {1, 2} and singletons elsewhere. It accepts p and rejects q.
- **Families.**
  - The identity of X⊗X separates p and q.
  - Both G-nets F₂ ∈ S(X⊗X; X ⅋ X) merge them. The reason [hand]: the composite sequent has no tensor, so a G-net on it has one star (`member_count` with d = 0). Its class partition is the composed linking, which fibre-mates share (path composition, A.5 [hand: checked]).
- **Lesson.** A family separates fibre-mates only if it keeps enough tensors.

**Realisers (E2)** [computed and hand].
- **The points.** The three points of X₀ from Proposition A1.
- **Families.**
  - The identity family separates the three points. Their outputs carry the payload.
  - F₃ = [−0(y), −1(x), +2(x)] ∈ S(X₀; X₁^⊥ ⅋ X₁) merges them. It is the only G-net of ⊢ X₀^⊥, X₁^⊥ ⅋ X₁, and its X₀^⊥ leaf is a lone class. F₃·γ = [−1(x), +2(x)] for all three points.
- **Criterion** [hand: mine]. A G-net F: X₀ → U separates the three points iff the variable at its input leaf also occurs at another leaf of its star.
  - The cut sends that variable to the point's payload t, and leaves the star's other variables free.
  - So t, up to renaming, appears in the result. No renaming of the star can match two different payloads t.
- **Degree.**
  - At degree 0 every class is a dual pair. So every family of degree 0 separates the three points.
  - A family that discards the payload needs positive degree. Lone leaves are atomic weakening. There is still no terminal object.
- **An aside for Target I** [hand: mine, not checked by script].
  - A class may hold one positive leaf and several negative leaves.
  - So [−0(x), +1(x), −2(x)] ∈ S(X; X ⅋ X^⊥) copies a point's payload to a positive leaf and a negative leaf.
  - It is not a diagonal X → X⊗X.

## 5. Observational identity against proof-relevant identity

Every identity in this report is an equivalence relation defined by an observation: ~E, ≡, ≡ᴿ, outputs, ≈_S and pass/fail.
- The isomorphisms over T that witness ≡ are chosen test by test.
- They are not natural in the test, and they form no higher structure.

Nothing here is proof-relevant, and nothing gives an identity type. Extending these identities, M2.9 included, gives at most an extensional identity.

## 6. Open problems

1. **M2.9 beyond the sector.** Does pass/fail against universe tests equal ~E on all members? It holds on X₀ [hand + computed].
2. **Outputs against all of A^⊥.** Proposition O covers only the generated tests.
3. **LS Prop 16 in R00.** Is ≡ equivalent to equal incarnations for an arbitrary behaviour?
4. **Located semantics.**
   - The action of arrows on arbitrary realisers is Target IV.
   - Proposition L for bases unlike `oneRayBasis`: it uses the switching tests and flip-closure.
5. **Internal completeness from atomic stages.**
6. **Reading a dispute internally,** as the output of some interaction. Generated tests cannot do it in R00 (Proposition O).
7. **Which codes separate fibre-mates,** in general. I have two examples only.
8. **Theorem C(4) and Proposition H(b) up to ~E** are hand results. Lean has the ~ps form.

## 7. Files

All files are in S/target-I/agentP, which is scratchpad and not durable.
- `evalM/`: a copy of agent M's evaluator.
- `disp.py`: disputes (erased and raw) and outputs.
- `terms_util.py`: helpers for terms.
- `check_atom.py`, `check_sector.py`, `check_d1.py`, `check_p4.py`, `check_action.py`, `check_atomstage.py`: the checks, each with its `.out` file.
- `dbg_c.py`: a debugging helper.
- `CheckNames.lean`: the #check file.

## 8. Slips

1. Two Bash commands began with `cd` into folders other than my folder, S or the d2-reading worktree. They were the milestone-1 evidence folder (`ls`, `wc`) and agent M's folder in the c3-judgment-evidence worktree (`ls`, `head`). Both were read-only.
2. I ran one read-only `git -C <d2-reading> log -1`, inside a command that began with `cd` into the d2-reading worktree.
3. Four `python3 -I -` runs read their program from a heredoc rather than from a script file. All ran from my folder. Three edited my own scripts, and one imported them.
4. My first sample of tensor tests shared variables between the two rays, so it contained non-tests. The orthogonality check caught this, and I corrected the sample.
5. My first P4 script used [+0(r·W)] as a point of X₁, which it is not. I re-based the example on X₀. The outputs did not depend on the payload, so no conclusion changed.
6. During the analysis I briefly reversed the convention for witness partitions at pars, and thought that ⊢ Y^⊥, X^⊥ ⅋ X had no G-net. The enumeration corrected this before I wrote any claim.
7. The d2-reading build lacks the oleans for `ErasedSeparation` and `LinearPairings`. So I read M2.9 in the source and could not #check it.

Nothing ran in the user's checkout, and nothing was written to any worktree. There were no GitHub writes, no Lean formalisation and no contact with other agents.