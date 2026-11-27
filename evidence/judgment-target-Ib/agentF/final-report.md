# Agent F: B3, interaction-defined codes and the stage-indexed witness construction (final report)

**Labels**
- [Lean main]: a statement on main c00059e (the d2-reading worktree) that I read. "#checked" means it also elaborated in my scratch file `CheckF.lean` (16 names, `lake env lean`, exit 0).
- [hand: F]: my argument. Nobody else has checked it. [hand: K], [hand: D] and [hand: P] are theirs; I say where I re-derived them.
- [computed]: my scripts. They are evidence only, and their bounds are stated.
- [secondhand]: a standard fact I did not re-read in a source. [hypothesis]: a conjecture.

**Scope of everything below**
- R00 (`Experiments/LocalisedStellar`) under hMGU, MLL without units, at the root addresses.
- 𝐀 is the admissible ∗-polycategory, with arrows up to ~ps; ~E is used where stated.
- C is the category of commutative ⅋-comonoids and comonoid morphisms. C⁺ adjoins a formal terminal object 1. C⁰ (new here) adjoins a formal initial object 0.
- This is not ES2022 as printed. It does not cover the sign-tested sector or PI⚓.
- I did not read agent E's folder.

## 0. Answers in brief
1. **F1: the witness construction.**
   - W(Γ, A) := 𝐀(Γ, A) is exactly the hom-functor of 𝐀's unary category. Both actions are the wired cut, and the laws are `admissible_category`.
   - It restricts to a presheaf on C and on every slice C/B. On C it is not representable (F1.3): it has too many terms.
   - **Theorem F1.4.** No presheaf extending W(−, A) can be nonempty at a stage that receives the counits. So W(−, A) extends to C⁺ only with W(1, A) = ∅.
   - By the same argument, every full extension of C that has a terminal object gives it no points. K's choice C⁺(1, N) = ∅ is therefore forced.
   - **Where realisers fit.**
     - They are the arrows of 𝐀 with an empty input list.
     - They make [] a source-only stage of a category (a collage), on which W(−, A) is a presheaf.
     - Predicates cannot see them: the scalars are a single point up to ~E.
     - Their pairs are not unique.
     - In a slice, the terminal stage id_B carries the B-relative realisers, which are sections.
2. **F2: codes.**
   - A code is K ∈ 𝐀(Γ, U), and its fibre over σ is K∘σ. Reindexing is strict on 𝐀's classes. Fibres are well defined on ~E classes, and on C each point is its own observational class.
   - Three decodings:
     - **(beh), the behaviour the cut generates.** By D2's T₁ form this is the cut itself, so the fibres are singletons.
     - **(acc), acceptance by a predicate.** On C these families are classified: each asks, componentwise, whether the point is "not a bare projection". One hub test per stage decides them.
     - **(match), matching against a second code.** The terms are sections of that code.
   - In a cartesian stage, interaction cannot correlate a point with a term (F2.6):
     - arrows out of ⅋-stages are separable;
     - no predicate decides equality;
     - joint use exists only out of ⊗-stages, which cannot copy.
   - Nonconstant examples: E1 (a predicate) and E2 (matching against r·x).
3. **F3: comprehension.**
   - Constant families have comprehension by Fox (K's Theorem F), provided the terms are comonoid morphisms. With terms taken from W, comprehension fails.
   - E1 is not representable. Minimal witness: stage Y₀, with the points r·l and r·(x·x).
   - E2 is representable at its base, by Y₀ via r·x, but its substitution along r·(x·x) has no comprehension.
   - **Main theorem F3.4.** In C, C⁺ and every slice, the carrable maps are exactly the product projections, up to isomorphism.
   - So every family that has comprehension at all its substitution instances is isomorphic to a constant family. **The target has no solution in C, C⁺ or the slices.**
   - **In C⁰** (a formal empty object), r·x is carrable, and E2 reaches the target in propositional form (F3.6).
   - Every such family in C⁰ is "a proposition times a constant type" (F3.8). So C⁰ has no proof-relevant dependency.
4. **F4: display maps.**
   - A code family's total space is a stable display map exactly when it is a product projection.
   - Matching codes and display maps give the same families. Predicate codes give families with no total space.
   - E2's total space is K's missing pullback.
5. **F5: scope.** Interaction generates:
   - the cuts and strict reindexing;
   - the verdicts;
   - the two mechanisms of the obstruction: the tree condition, and the ground typed constants.

   Supplied from outside:
   - the codes and decodings;
   - the equation in matching terms;
   - the restriction to comonoid morphisms;
   - the stages and the quantification over them;
   - the universal property;
   - the formal 1 and 0.

## 1. Setting and the facts I use
- Yᵢ = Xᵢ^⊥. indexTerm 0 = r and indexTerm(i+1) = l·indexTerm i [Lean main, #checked]. The constants of the signature are l, r and g, and · is binary [Lean main, read].
- **C as Fam_×(M)** [hand: K (K3), D (D4), K §4.5]. I re-derived K3(i)–(ii).
  - Objects are nonempty lists of sorts (δ₁…δₘ), standing for Y_{δ₁}⅋…⅋Y_{δₘ}. D4 shows that C has no other objects, and that each carries a unique structure.
  - A map (δ_j)_{j≤m} → (γ_k)_{k≤n} is h_{φ,t} = ⊎_j [+p_j(x), −q_k(t_k) : φ(k) = j], with φ: [n] → [m] and t_k ∈ M(δ_{φ(k)}, γ_k). I say that output k *comes from* component φ(k).
  - Composition is substitution. Distinct (φ, t) are distinct up to ~ps and up to ~E. Comonoid morphisms have no plain rays, so ~ps = ~E on C.
  - M(i, i′) = {x : i = i′} ∪ {(indexTerm i′)·b : b ∈ T({x})}. Three facts about it:
    - (M-a) Every M(i, i′) contains the two distinct constants (indexTerm i′)·l and (indexTerm i′)·(l·l). So every hom-set of C is nonempty.
    - (M-b) An element of M is either x or has the form dot(indexTerm i′, b). It is never l or l·l, because indexTerm i′ is never the constant l.
    - (M-c) If t contains x, then w ↦ t[w/x] is injective.
- **Lemma S** [hand: K; re-derived from `placed_starPartition_orth` and `admissible_starCount`, both #checked].
  - Every admissible arrow between negative ⅋-products has one star per input leaf. Each output lies in exactly one of these stars.
  - More generally, in any admissible member of ⊢ X, A, the star that holds the input leaf also holds a leaf of A. Otherwise the block {input} would be its own component of the tree G(W, P), where W is the dual witness family.
- **Also used:** Theorem F [hand: K]; D2 and Fact 0 [hand: D]; Theorem C [hand: P]; N9's (Y, δ, ε).

## 2. F1: the witness construction
**F1.1 Theorem (W is the hom-functor of 𝐀)** [Lean main #checked: `admissible_category`, `isAdmissibleArrow_comp_iff`, `wiredCut_assoc`, `comp_identity_iff`, `identity_comp`; computed].
- **Definition.** W(Γ, A) is the set of admissible members of ⊢ Γ^⊥, A at the roots, up to ~ps. For σ ∈ 𝐀(Δ, Γ) and g ∈ 𝐀(A, B), set W(σ, g)(a) := g∘a∘σ (root composition, that is, the wired cut).
- **Proof.** Closure is `isAdmissibleArrow_comp_iff`. Well-definedness on classes is `rootComp_congr`. Associativity, which also makes the two actions commute, is `rootComp_assoc` (`wiredCut_assoc` at the roots). The units hold because every arrow of 𝐀 is admissible (`comp_identity_iff`, `identity_comp`). Together these are the fields of `admissible_category`. ∎
- The same holds up to ~E (`erasedEquivalent_wiredCut`; D3).
- **Lists.** W(Γ₁,…,Γₙ; A) = P(; Γ₁•,…,Γₙ•, A) is a module in each input slot. Through the cotensor (K §3.2) it equals W(Γ₁⊗…⊗Γₙ; A). That is a multiplicative stage. The cartesian stage of C is the single formula Γ₁⅋…⅋Γₙ, so on C, W takes one input formula.
- [computed, `f1_witness`: 10 arrows Y₀→Y₀, including f_z, partial identities, pads and constants. 1,000 associativity triples and 10 unit checks, with no failure.]

**F1.2 Restrictions** [hand: F]
- **To C.** W(ι−, A) is a presheaf on C for every A; ι: C → 𝐀 is a subcategory inclusion (K5).
  - On C^op × C, W is a C-bimodule that strictly contains C(−,−): f_z and g lie in W(Y,Y) but not in C(Y,Y).
- **To slices.** W(dom −, A) is a presheaf on C/B. Its value at the terminal stage id_B is W(B, A).
  - *Relative form:* for (A, a) ∈ 𝐀/B, set W_B((Δ,d),(A,a)) := {w ∈ W(Δ,A) : a∘w = d}. It is contravariant in (Δ,d) and covariant in (A,a), by associativity.
  - At id_B its elements are the sections of a: the **B-relative realisers**.

**F1.3 Proposition (W is not representable on C)** [hand: F; uses Lemma S and K3]
- **Statement.** For no E ∈ C and q ∈ W(E, Y₀) is the map q∘−: C(Y₀, E) → W(Y₀, Y₀) onto.
- **Proof.**
  - By Lemma S, q has one star S_j for each input leaf, carrying the ray +q_j(s_j). Exactly one star S_{j₀} carries the output, as −o(t).
  - A point τ ∈ C(Y₀, E) is one star [+p(x), −q_j(u_j)]_j, with u_j ∈ M(0, e_j).
  - The cut q∘τ is a tree. The result is [+p(xθ), −o(tθ)] plus plain rays, where θ is the mgu of {u_j = s_j}.
  - **Case 1:** t has a variable z not in s_{j₀}. Then z lies outside every equation, so z survives in tθ and does not occur in xθ. So id = [+p(x), −o(x)] is never of the form q∘τ.
  - **Case 2:** vars(t) ⊆ vars(s_{j₀}). Then vars(tθ) ⊆ vars(u_{j₀}θ) ⊆ vars(xθ). So f_z = [+p(x), −o(z)] is never of the form q∘τ.
  - Both properties survive any renaming star by star. ∎
- **Consequences.**
  - W(−, Y₀)|_C is not representable. Indeed, by Yoneda, a representation would be q∘− for some q.
  - Comprehension with W-terms fails: C(−,Γ) × W(−,Y₀) is not representable, since its second projection would be some surjective q∘−.
  - So the terms of a type over C must be comonoid morphisms. That restriction is made by the equations (M1) and (M2).

**F1.4 Theorem (no terminal stage carries witnesses)** [hand: F; computed]
- **Statement.**
  - Let 𝒟 be a category with an object ⋆, arrows e: Y→⋆ and e′: Y⅋Y→⋆ with e∘π₁ = e′ = e∘π₂, and the arrows π₁, π₂: Y⅋Y → Y of C.
  - Let F be a presheaf on 𝒟 with F(Y) = W(Y,A), F(Y⅋Y) = W(Y⅋Y,A) and F(π_i) = (−)∘π_i.
  - Then F(⋆) = ∅.
- **Proof.**
  - For γ ∈ F(⋆), let h := F(e)γ. Then h∘π₁ = F(e∘π₁)γ = F(e′)γ = h∘π₂.
  - But h∘π₁ ≁E h∘π₂ for every h ∈ W(Y, A):
    - by Lemma S, the star of h holding the input also holds a leaf a of A;
    - so in h∘π₁ the leaf p₁ shares a star with a while p₂ is alone, and in h∘π₂ it is the other way round;
    - ~ps and ~E keep star partitions (Fact 0). ∎
- **Corollaries.**
  - (a) On C⁺, W(−, A) extends only with W(1, A) = ∅. However the restriction along ε_Γ is defined (gluing, MIX or anything else), realisers cannot sit at the terminal stage.
  - (b) If C is a full subcategory of 𝒟 and 𝒟 has a terminal object 1, then 𝒟(1, N) = ∅ for every N ∈ C. Indeed, for γ: 1→N, the map h := γ∘!_Y ∈ C(Y,N) would satisfy h∘π₁ = h∘π₂. In Fam_×(M) those two maps send every output to component 1, respectively to component 2, so they differ. **So K's choice C⁺(1,N) = ∅ is forced.**
  - (c) Slices escape this. There π₁ and π₂ are arrows over B between the different objects (Y⅋Y, d∘π₁) and (Y⅋Y, d∘π₂).
- [computed: for 13 maps h ∈ W(Y₀, A), with A = Y₀ or Y₀⅋Y₀, h∘π₁ and h∘π₂ have different partitions and are not ~E. Also ε_Y∘π_i = ε_{Y⅋Y}.]

**F1.5 Proposition (the collage)** [hand: F; Lean #checked: `wiredCut_assoc`, `comp_identity_iff`, `admissibleAt_wiredCut_right`; computed 400 cases]
- **Construction.** Let 𝐀_[] have as objects the formulas and the empty list [].
  - Arrows: 𝐀_[](A,B) := 𝐀(A,B); 𝐀_[]([],A) := P(; A), the admissible realisers; 𝐀_[]([],[]) := {id}. There are no arrows A → [].
  - Composition is P's action f·γ.
- **Claim.** 𝐀_[] is a category, and W(−,A) = 𝐀_[](−,A) is a presheaf on it. Restriction along a realiser γ: [] → Γ is a ↦ a·γ.
- **Proof.** Associativity is `wiredCut_assoc`, whose contexts may be empty. The composite f·γ is admissible by `admissibleAt_wiredCut_right`. id·γ = γ on admissible γ by `comp_identity_iff`. ∎
- So [] is a **source-only** stage. By F1.4 it cannot also receive the counits.

**F1.6 Proposition (predicates cannot see realisers)** [hand: F; reading: EmptySequent header; `emptyStar_mem_sequent_nil` #checked; computed 12 cases]
- **Statement.** Up to ~E, P(;) has one element, the empty star. So P·γ ~E emptyStar for every predicate P ∈ 𝐀(Γ;) and every realiser γ.
- **Proof.** A member of ⊢ is located at no site, so it has no site rays and no links. Its classes are therefore its stars, and having exactly one class means being one star of plain rays. Erasing the plain rays leaves the empty star. ∎

**F1.7 Proposition (realiser pairs are not unique)** [hand: F, after K §7; computed on 18 tests]
- [−a(r·V), −b(r·V)] and [−a(r·V), −b(r·W)] are members of ⊢ Y₀, Y₀.
- They are not ~E, yet they have the same projections.
- The map R(Y₀⅋Y₀) → R(Y₀)², ρ ↦ (π₁·ρ, π₂·ρ), is onto but not injective.

## 3. F2: interaction-defined families through codes
**Definitions**
- **Family over Γ ∈ C.** A presheaf A on C/Γ, given by (Δ, σ) ↦ Tm_Δ(A[σ]) and restriction maps a ↦ a[τ].
  - A[σ] is the family (Δ′, τ) ↦ Tm_{Δ′}(A[στ]) over Δ.
  - The *constant* family on B ∈ C is C(Δ, B). The *unit* family has singleton fibres.
  - **Genuinely dependent** means not isomorphic, over C/Γ, to a constant family or to the unit family.
- **Code.** K ∈ 𝐀(Γ, U), where U is a formula or []. The **fibre** over σ ∈ C(Δ,Γ) is K[σ] := K∘σ ∈ 𝐀(Δ, U), up to ~E.
- **Decodings:**
  - **(beh)** Tm_Δ is the set of admissible elements of {K∘σ}^⊥⊥.
  - **(acc)** For U = []: Tm_Δ = {∗} if K∘σ ~E ε_Δ, and ∅ otherwise.
  - **(match)** For a second code L ∈ C(B, U): Tm_Δ = {b ∈ C(Δ,B) : L∘b ~E K∘σ}. The terms are b ↦ b∘τ.

**F2.1 Strict reindexing** [Lean main #checked; computed 108 cases]
- K[σ][τ] = K[στ] in 𝐀, by associativity. On representatives this holds only up to presentation, at fixed addresses (`wiredCut_assoc`).
- Terms are reindexed correctly:
  - (acc): K∘σ ~E ε_Δ implies K∘στ ~E ε_Δ∘τ = ε_{Δ′}, by (M2) for τ.
  - (match): L∘bτ = (L∘b)∘τ ~E K∘στ.
- Over realisers: K·(f·γ) = (K∘f)·γ (Theorem C).

**F2.2 Observational well-definedness** [hand: F, from D2 and K3]
- On C, ~ps = ~E, so by D2 the observational class of a point is the point itself.
- For points of 𝐀, σ ~E σ′ implies K∘σ ~E K∘σ′ (`erasedEquivalent_wiredCut`).
- Fibres are ~E classes of admissible arrows. So their identity is decided by pass/fail (D2), or by the dispute against one generated test (D1).
- Up to ~ps fibres would not be well defined, because pads survive the cut.

**F2.3 (beh) gives the graph** [hand: F, from D2(b)]
- **Statement.** For admissible K∘σ, the admissible elements of {K∘σ}^⊥⊥ are exactly the ~E class of K∘σ.
- **Proof.** Suppose Φ is admissible on the same placement, so it has the same star count (`admissible_starCount`). If Φ ≁E K∘σ, D2's T₁ form gives a test that K∘σ passes and Φ fails. ∎
- So (beh) gives the unit family: its comprehension is Γ itself, with p = id.

**F2.4 Classification of predicate codes on C** [hand: F; computed: 18 cases for sort 0, 24 for sort 1, 648 for two components]
- **(a)** Up to ~E, 𝐀(Γ;) = {⊎_k [+e_k(s_k)] : s_k ∈ Gen(γ_k·Y)}.
  - The count is n stars, by `admissible_starCount`. Each star holds a site, with one ray per leaf.
  - The test stars [−e₁(u₁),…] with independent u_k ~ γ_k·Y force s_k ∈ Gen(γ_k·Y), as in step 4 of P's Prop A1.
- **(b)** K∘h_{φ,t} ~E ε_Δ iff t_k ≠ x for every k ∈ S := {k : s_k is not a variable}.
  - For each input component j, the cut is a tree whose result is [+p_j(xθ_j)].
  - The variable x stays free iff every t_k with φ(k) = j is an instance of s_k.
  - The variable x itself is an instance of s_k only when s_k is a variable. Every term (indexTerm γ)·b is an instance of every element of Gen(γ·Y).
- So the accepted points are P_S(Δ) = {σ : t_k ≠ x for k ∈ S}. The patterns V·W and r·W are indistinguishable on typed points.

**F2.5 One test decides acceptance** [hand: F; computed 342 cases]
- **Statement.** Let H_Δ := [−p₁(l), …, −p_m(l)], a single star. For every Q ∈ 𝐀(Δ;): Q ⊥ H_Δ iff Q ~E ε_Δ.
- **Proof.** Write Q = ⊎[+p_j(q_j)] with q_j ∈ Gen. Each q_j unifies with l iff it is a variable. If all of them do, the union is a solvable tree. Otherwise some star is isolated, and the union has at least two classes. ∎
- Separate pendants would give m classes instead of one.
- H_Δ lies outside the type, since l is untyped. One hub per stage is chosen from outside.

**F2.6 Separability and no internal equality** [hand: F; computed]
- **(a)** Every arrow of 𝐀 between negative ⅋-products is separable: each output depends on one input component (Lemma S). A predicate on Γ⅋B is P_Γ ⊎ P_B, and it accepts ⟨σ,b⟩ iff P_Γ accepts σ and P_B accepts b.
- **(b)** No predicate in 𝐀(Yᵢ⅋Yᵢ;) accepts exactly the diagonal pairs ⟨a,a⟩. If it accepts ⟨x,x⟩, both its patterns are variables, so it also accepts ⟨x, (indexTerm i)·x⟩.
  - [computed: none of the 9 two-star predicates accepts exactly the diagonal of 36 pairs. None of the 10 one-star candidates is a member.]
- **(c)** Joint use lives on tensor stages.
  - [+a(x), +b(y), −o(r·(x·y))] is an admissible member of ⊢ X₀, X₀, Y₀, that is, an arrow Y₀⊗Y₀ → Y₀ [hand; computed, 256 tests].
  - But Y₀⊗Y₀ carries no comonoid (K §4.5), and the contraction [+a(x), +b(x), −o(x)] is not a member [computed].
- **So:** in a cartesian stage, a dependency between σ and b can enter only through a relation between two separately computed cuts, compared from outside: decoding (match).

**Examples: nonconstant families** [computed]
- **E1 (a predicate).** Γ = Y₀, K = [+e(r·W)].
  - Over id the fibre is K∘id = [+p(r·W)], which is rejected. Over r·x it is [+p(x)] = ε, which is accepted.
  - The points id and r·x are separated by [−p(w)] ⊎ [+o(g)]. The two fibres are separated by [−p(l)].
  - The fibres are ∅ and {∗}, so E1 is genuinely dependent.
- **E2 (matching).** Γ = B = U = Y₀, K = id, L = r·x. The fibre is Tm_Δ = {u : r·u ~E σ}.
  - Over id it is ∅; over r·x it is {x}; over r·(r·x) it is {r·x}.
  - The terms are sections of r·x.
- **E3 (matching with a free component).** L = (r·x)∘π₁ on Y₀⅋Y₀. The fibres are ∅ or ≅ C(Δ, Y₀).

## 4. F3: the comprehension equation
**F3.1 Constant families** [hand: K (Theorem F); assembly F]
- Take A ∈ C, Tm_Δ(A[f]) := C(Δ,A), Γ.A := Γ⅋A, p := π₁ and q := π₂.
- Then C(Δ,Γ⅋A) ≅ C(Δ,Γ) × C(Δ,A), naturally in Δ, and substitution is strict.
- On C⁺ the closed types have no closed terms. With W-terms instead, comprehension fails (F1.3).

**F3.2 E1 is not representable** [hand: F; computed]
- **Minimal witness:** stage Δ = Y₀, with r·l and r·(x·x) in P_S(Y₀).
- **Proof.**
  - Suppose (E, m) represents P_S. Then the term of m at k ∈ S is (indexTerm γ_k)·b.
  - Reaching r·l forces b[w/x] = l for some w ∈ M. So b is the ground term l, by (M-b).
  - Then r·(x·x) cannot be reached. ∎
- The same holds in C⁺ and in C⁰: P_S is nonempty, and it is not a singleton.
- [computed: no m among 147 typed candidates reaches both points.]

**F3.3 E2: comprehension at the base, but not under substitution** [hand: F; computed]
- At the base, Σ_σ Tm = {(σ,u) : r·u = σ} ≅ C(Δ, Y₀). It is represented by Y₀, with p = r·x and q = id.
- Under the substitution τ = r·(x·x), Σ_{τ′} Tm(A[ττ′]) needs r·u = r·(τ′·τ′), that is, u = τ′·τ′ ∈ M. This is impossible by (M-b), so the presheaf is empty at every stage.
- Every object of C, and the 1 of C⁺, receives an arrow from Y₀. So nothing represents the empty presheaf.
- [computed: 0 solutions among 13 × 13 typed pairs.]

**Standard lemma** [secondhand]. If A has comprehension at id, with p: Γ.A → Γ, then Tm_Δ(A[σ]) ≅ {u : p∘u = σ}. Moreover A has comprehension at σ iff the pullback of p along σ exists. This is Yoneda.

**F3.4 Theorem (carrable maps in C are product projections)** [hand: F; computed sample]
- **Statement.** A map p ∈ C(E,Γ) has pullbacks along every σ ∈ C(Δ,Γ) iff p ≅ π₁: Γ⅋B → Γ over Γ, or p is an iso. The same holds in C⁺ and in every slice C/B₀.
- **Proof of ⇐.** Pullbacks of product projections exist (Theorem F).
- **Proof of ⇒.** Write p = h_{φ,t}.
  - **Step 1: every t_k = x.**
    - Suppose t_{k₀} ≠ x. Let c := (indexTerm γ_{k₀})·l, or (indexTerm γ_{k₀})·(l·l) if t_{k₀} equals the former. Let σ ∈ C(Y₀,Γ) be the constant map with c at k₀ and constants elsewhere.
    - A cone needs w ∈ M with t_{k₀}[w/x] = c.
    - If t_{k₀} contains x, this fails by (M-b). If t_{k₀} is ground, it differs from c by the choice of c.
    - So no cone exists at any stage, and hence no pullback exists.
  - **Step 2: φ is injective.** Suppose φ(k₁) = φ(k₂) = j. Take σ with the two distinct constants of (M-a) at k₁ and k₂. A cone would need u_j to equal both.
  - **Step 3.** So p is a projection onto im φ, and E ≅ Γ⅋B.
- **C⁺.** It has no cones at the stage 1, and no maps 1 → E.
- **Slices.** Cones in C/B₀ are the cones in C. ∎
- [computed: for none of 147 non-identity typed terms t does any of 21,613 typed u give t[u] = c.]

**F3.5 Corollary (no genuinely dependent comprehension).**
- Every family over C, C⁺ or C/B₀ with comprehension at every σ, as a category with families requires, is isomorphic to a constant family or to the unit family.
- **So the target is impossible there.** Every candidate fails at some substitution: E1 already at id, E2 at r·(x·x).

**F3.6 Theorem (the formal empty object)** [hand: F; computed 13 σ]
- **Setting.** Let C⁰ := C ⊔ {0}, with 0 strict initial and Γ⅋0 := 0.
- **Statement.** In C⁰, r·x is carrable. So E2 is a genuinely dependent family with comprehension at every σ, strict substitution, and terms given by interaction (sections, whose equations are observational by D2). This is **the target, in propositional form, in C⁰.**
- **Proof.**
  - Write σ = (k, s) with s ∈ M(δ_k, 0). A cone needs src(u) = src(τ_k) and r·u = s[τ_k].
  - If s = x, set τ_k := r·u. The pullback is Δ.
  - If s = r·b with b = x and δ_k = 0, or with b = r·b′, then u := b[τ_k] is typed. The pullback is Δ.
  - Otherwise no typed u exists, by (M-b), and the pullback is 0. ∎

**F3.7 Lemma (no ground component is carrable, even in C⁰)** [hand: F]
- **Statement.** If some t_{k₀} is ground, then p is not carrable in C, C⁺ or C⁰.
- **Proof.**
  - Let Δ := E⅋Y₀, with an extra component ★. Let σ_k := t_k on E's component φ(k) for k ≠ k₀, and σ_{k₀} := t_{k₀} on ★.
  - Suppose a pullback (R; u⁰, τ⁰) exists. Since cones exist at Y₀, R ≠ 0. The k₀-th equation makes u⁰_{j₀} and τ⁰_★ come from the same component l₀ of R.
  - For every u ∈ C(Y₀,E) and every τ_★, the pair (u, (u, τ_★)) is a cone. It factors through a unique ρ, so u_{j₀} = u⁰_{j₀}[ρ_{l₀}] and τ_★ = τ⁰_★[ρ_{l₀}].
  - If u⁰_{j₀} is not ground, then u fixes ρ_{l₀} by (M-c), and hence fixes τ_★. But M(0,0) ∋ x, r·x, so τ_★ can vary.
  - If u⁰_{j₀} is ground, then u_{j₀} is constant. But M(0, e_{j₀}) has two elements, so u_{j₀} can vary. ∎

**F3.8 Corollary (C⁰ allows only propositional dependency).**
- Every comprehension-stable family over C⁰ is isomorphic to P × B, for a subpresheaf P ⊆ C(−,Γ) and a constant type B: Tm_Δ(A[σ]) ≅ C(Δ,B) if σ ∈ P(Δ), and ∅ otherwise.
- **Reason.** All t_k are non-ground (F3.7) and therefore injective (M-c). So the components u_{φ(k)} of a section are fixed by σ, and the components outside im φ are free.

**What C⁰ does not repair.**
- Pullbacks of two equal constants need binary products in M, that is, pairs from one component.
- Ground solutions need a terminal object with points, which F1.4(b) rules out.

## 5. F4: comparison with the display-map route
- Every p ∈ C(E,Γ) is the matching code (id, p). Conversely, a matching code (K, L) has as total space the pullback of L along K, when it exists. So the two routes have the same families.
- **A code family's total space is a stable display map iff it is a product projection** (F3.4). In that case the family is constant.
- E2's total space is r·x: Y₀ → Y₀. This is not stable in C (it is K's missing pullback), but it is stable in C⁰.
- Predicate codes define subpresheaves that are not representable (F3.2). They have no total space at all, except for the trivial predicate.
- Any class of display maps in C that is closed under pullback consists of product projections. This applies directly to agent E's route.

## 6. F5: generated and supplied
| Item | Generated by interaction | Supplied from outside |
|---|---|---|
| W and its actions | the wired cut; closure; associativity; units on admissible arrows | formulas, addresses, the root naming; admissibility (a sign filter); ~ps |
| Stages | — | C, C⁺, C⁰, C/B and the collage; the presheaf; the quantification over stages |
| Terminal stage | — | the formal 1. That it has no points is forced (F1.4), not chosen |
| Empty object | none: every hom-set has ground points (M-a) | the formal 0 |
| Points | the comonoid laws, as equations between cuts | the restriction to (M1) and (M2); whether tests cut it out is open (K) |
| Codes | the cut K∘σ and its strict reindexing | the choice of K, of U, and of the decoding |
| Fibre identity | verdicts (D2), or one dispute (D1) | the quantification over tests, or the comparison of disputes |
| Acceptance | one verdict against H_Δ | the hub, one per stage, with the untyped constant l |
| Matching terms | the two cuts L∘b and K∘σ | the equation between them; no arrow decides equality (F2.6) |
| Comprehension | — | the universal property, over all stages |

**The precise obstruction (for a B4 decision)**
- **(O1)** In C, comprehension-stable families are constant (F3.4). The causes:
  - there is no empty object, because ground typed constants fill every hom-set;
  - there is no pointed terminal object, because constants are attached to components (Lemma S, F1.4).
- **(O2)** In a cartesian stage, interaction cannot correlate a point with a term (F2.6). Copying lives on ⅋, joint use on ⊗.
- A formal 0 repairs O1 only for propositions (F3.8).

## 7. Open problems
1. **Restriction route.** Split the idempotents g_s = [+p(s), −o(s)]; ε∘g_s is the predicate [+e(s)].
   - [computed] g∘σ = σ iff σ is non-variable, so the object (Y₀, g_{r·W}) captures P_S at stages in C.
   - Is the result a category with families? That depends on K's hypothesis that C_δ,neg ∪ {[]} is a cartesian restriction category.
   - g_{V·W} and g_{r·W} differ: the test [−p(l·l)] ⊎ [+o(l·l)] separates them. Yet no typed point tells them apart.
2. **Proof-relevant dependency.** Is it possible in any full extension of C? In C⁰ it is not.
3. **Products in M.** Is the presheaf of "pairs from one component" representable in 𝐀?
4. **Comprehension for realisers,** given F1.7. Not examined.
5. **B4.** Which of O1 and O2 would PI⚓ or addressed copies change?
6. **Checks needed.** My hand results F1.3–F1.7 and F2.3–F3.8 are unchecked by anyone else.

## 8. Where results live
- **Location.** My scratch folder, which is not durable: /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-Ib/agentF
- Nothing is on a branch, in a PR or on #58.
- **My files:**
  - `flib.py`;
  - `f0_points.py` (the points are comonoid morphisms);
  - `f1_witness.py`, `f2_codes.py`, `f3_checks.py`, `f4_karoubi.py`, each with its `.out`;
  - `CheckF.lean` and `CheckF.out`;
  - `rec_review28.md` (fetched with a read-only `gh api` call).
- **Copies of K's files.** All the scripts in his folder (unchanged); I used only `kexec.py`, `k3_morphisms.py` and `k2_fox.py`.
- **A limitation of K's executor.** It reports a cyclic component with unsolvable equations as not orthogonal. I used no cyclic tests.

## 9. Slips
1. One command ran `ls $S/..` with S unset, so it listed the root directory `/`. It was read-only and started from my folder.
2. One `python3 -I -` run took its program from a heredoc instead of a script file. It patched my own `f1_witness.py`. Separately, a one-line `python3 -I -c "print('ok')"` ran from my folder.
3. I ran one read-only `git -C . log -1` in d2-reading.
4. My first `f1_witness` run failed on a site clash in my script, which reported `notamop`. I fixed it before taking any result.
5. My first E2 reindexing check was trivial. I replaced it with the composite-based search before reporting.
6. The files of the c3-judgment-evidence worktree were read only with Read, or with `cat`, `ls` and `cp` from my folder.
7. Nothing ran in the user's checkout. I made no worktree edits, no GitHub writes and no contact with other agents, and wrote no Lean beyond `#check`.