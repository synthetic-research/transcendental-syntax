# Higher structure from interaction: a design study (agent HS)

2026-12-04. Repository read at main `e4b29ddb` (open PRs #573, #575 read through their bodies only). Labels: [Lean: module, declaration], [hand], [script] (`claims_check.py`, output `claims_check.out`, in this folder), [published: quote, place], [sec] (a source I could not read, quoted by a document that did), [hypothesis], [analogy], [to do]. "R_c⁺" is the case-typed regime; "fragment" is #564's case-defined arrows between generated types.

## 0. Summary

- **R_c⁺ is set-level by construction, for two independent reasons.** [hand]
  - Disjoint guards (`SplitsWellShaped.disjoint`) exclude repeated stars, the only syntactic source of symmetry, and overlapping faces, which Kan systems need.
  - Closed-value extensionality (`≃_c`, exhaustiveness on closed values) makes any interval sort isomorphic to `2`.
- **Three sources of identification data exist in the library; one comes from execution itself.**
  - W0: symmetries of presentations. Transport along them is functorial, and they act nontrivially on classes [Lean: `PresentationExecution`, `transport_trans`; `Calibration/PresentationClasses`, `duplicate_transport_exchanges`].
  - W1: isomorphisms of generated types, a set-level group.
  - W5: symmetries of execution witnesses, the deck transformations of cyclic covers. Only these are produced by execution [Lean for the covers; hand for the symmetries].
- **W2, proof-relevant observational equivalence, is thin on the fragment** under the only naturality the existing operations ground. I conjecture that natural W2 witnesses are exactly W0's.
- **Free unification on `{0, 1, variables}` gives exactly the cartesian cube maps and equality cofibrations** [hand + published]. Execution commutes with the injective cube maps, but not with faces or diagonals unless the constellation is dimension-oblivious.
- **Execution only instantiates supplied rays.** So a Kan filler is a degenerate cap or a supplied formal constructor. Systems need their own layer, because counting classes double-counts overlaps.
- **Verdicts.**
  - Claim 1: holds, given closed outputs.
  - Claim 2: holds for chains of cuts, with the separating post-factor corrected (codomain `2` suffices). It fails for pairing contexts.
  - Claim 3: holds, with refinements.

## 1. The three equalities

**1.1 Roles in R_c⁺ as it stands.**
- **Presentation equivalence (PE).**
  - It is data: `RawConstellation.PresentationEquiv` with `refl`, `symm`, `trans`. "It is data, so it can be inverted and composed" (`TranscendentalSyntax/ConstellationIdentity.lean` ll. 302–303).
  - `PresentationEquivalent` truncates it to `Nonempty`.
  - Execution is invariant under it [Lean: `PresentationExecution`, `rayInjectiveExecution_presentationEquiv`].
  - Role: the identity of syntax, below judgment.
- **`≃_c` is the judgmental equality.**
  - Definition: `EquivC`, the same `P_sh` verdict at every interface test. It equals equality of the closed-point relation [Lean: `ArrowRelations`, `equivC_iff_arrowRel`].
  - The hom-sets of `ArrowQuotient` are its classes, and composition by cut is well defined on them [Lean: `ArrowQuotientProofs`, `arrowQuotientClasses_holds`].
  - "Extensional equality stays the equality for functional substitution (`≃_c`, the function's kernel)" (`ContextualSufficiencyFull.lean` ll. 135–136).
  - Substitution is cut; conversion is up to `≃_c`.
- **The observational equalities** are B1.5's agreements: class multiplicity, `⊥1`, `⊥R`, `⊥fin` and entries.
  - At direct tests their kernels are not congruences [Lean: `ContextualCutsCalibration`, `splitCutSeparator_holds`, `entryCutSeparator_holds`].
  - Under chains of cuts, #575 proves the guarded partition sound for its relation `∼_O` (open PR).
- **Order.**
  - PE ⊊ guarded-partition equality ⊊ `≃_c`.
    - `[(x,x)]` and `[(⋆,⋆)]` at `1 → 1` share a guarded partition but are not PE [Lean: `ContextualCutsCalibration`, `entryCutSeparator_holds`].
    - `[(z,z)]` and the split identity of `2` are `≃_c` with different partitions.
  - The counting equivalence (class multiplicity under chains of cuts) is **incomparable** with `≃_c`.
    - It separates `[(z,z)]` from the split identity by star count [Lean: `multiplicityContract_holds`].
    - It identifies the split identity with the swap (§9, claim 2).

**1.2 Why there are no identity types.**
- Every equality is an external proposition on constellations, not a type of witnesses.
- **An identity family has empty fibres, and the category has none** [Lean: `FibreComprehensionProofs`, `admittedFibres_holds`, `d1Test_holds`, `noConeDisjoint_holds`; `ArrowQuotientProofs`, `arrowQuotientNoInitial_holds`].
  - Every fibre of a carrable class over a closed value is inhabited, and there is no empty object.
  - The diagonal recogniser is "not a case-defined arrow: a supplied recogniser" (`FibreComprehension.lean` l. 69).
- **There is no universe.** The sorts are supplied: "That interaction generates the sorts or the constructors: they are supplied (TFa §4)" (`Sorts.lean` ll. 89–90).

**1.3 What promoting each equality to the judgmental role would collapse.**
- **PE: not a collapse, a loss of the universal properties.**
  - `f = [(z,z)]` and `f′ = [(inl x, inl x), (inr y, inr y)]` agree up to PE after each injection: `f ∘ inl` and `f′ ∘ inl` are both `[(x, inl x)]`.
  - But `f` and `f′` are not PE, so copairing is not unique, and `2` is no coproduct [hand].
- **`≃_c`, the present choice, forgets three things.**
  - Multiplicity and provenance: the split identity is the one-star identity.
  - Generic behaviour: `[(x,x)]` and `[(x,⋆)]` at `1 → 1` are `≃_c`, yet differ at the generic point [Lean: `ContextualSufficiencyFullTableCalibration`, `varPointEntriesSeparator_holds`]. This is what collapses an interval (§4.3).
  - Loop structure: `Aut(2) = {id, swap}` is a set of classes, never a loop space.
- **The counting equivalence would collapse the type `2` itself.**
  - It identifies the split identity with the swap [script: 14,952 chain contexts with one or two holes].
  - It identifies all global points of `2` and of `1+(1+1)` [script], so `2` would have one point.
  - It is no congruence for pairing: `⟨−, id⟩` followed by some `q : 2×2 → 2` separates the swap from the identity, 2 classes against 3 [script].
  - Being incomparable with `≃_c`, it would break functional substitution.

## 2. Origin of paths: candidate witnesses

**What the existing operations give as maps between classes** (the further review's item 3).
- **(a) Transport along PE.** It is canonical and functorial [Lean: `RayInjectiveCorrectSaturatedDiagram.transportBijection`, `transport_refl`, `transport_trans`]. For fragment presentations it is *unique*.
  - A star's variant map carries a global variable permutation, so automorphisms must be read modulo agreement on occurring variables.
  - Modulo that, every PE automorphism of a fragment presentation is trivial.
  - Reason: two stars of one split are never variants, their guards being non-unifiable, and a star's self-variant fixes its own variables [hand].
- **(b) The Lemma A decomposition.** Each composite star corresponds to one unifiable pair of factor stars [Lean: `ContextualCutsProofs`, `compositeStars_holds`]. Iterated, this is canonical.
- **(c) Partial pre-execution.** It gives a bijection of classes where B0's noninterference hypotheses hold, and fails otherwise (#175, #178, #180, #192, #194; #58 body).
- **(d) The census bijections are existential only.**
  - They come from #571's `splitMultiplicityAt` and #573's mixed census.
  - When `f` and `g` share blocks, matched and leg classes match canonically through the blocks.
  - Lone consumers never match canonically. That part must be supplied.

**(W1) Type level.**
- **Definition.** `Iso(A,B)`: pairs of classes `(f,g)` of `ArrowQuotient` with `g∘f = id` and `f∘g = id`.
- **Computation.** The category is well-pointed and its relations compose [Lean: `ArrowRelations`, `equivC_iff_arrowRel`, Result S]. So isomorphisms are exactly the case-definable bijections of closed values.
  - For finite generated types every bijection is case-definable, by its discrete split.
  - Hence `Aut(2) = {id, swap} ≅ ℤ/2` and `Aut(1+(1+1)) ≅ S₃`, all six pairwise `≄_c` [hand].
- **Operations.**
  - refl: the identity class.
  - Composition: by execution [Lean: `arrowQuotientClasses_holds`].
  - Inversion: the transpose `[+i(t), −o(g)]`, after grounding the variables of one-valued sorts [hand]. For example `swapᵀ = swap`; by Lemma A, `swap∘swap` gives `[(inl⋆,inl⋆),(inr⋆,inr⋆)] ≃_c id`.
  - Witness equality: `≃_c`, a proposition.
  - Substitution: transport of a point is execution on it, "f ∘ ⌜c⌝ ≃_in ⌜f(c)⌝" (record 7283809000, §1.2). Arrows are transported by conjugation.
- **Supplied:** the types, the decision that identifications of types are isomorphisms, and the collection of types.
- **From execution:** composition, the inverse laws and transport. Inversion is the stellar exchange of the two locations. Beyond that, interaction adds nothing to the category.
- **A universe.** It needs codes `U`, a family `El` that is nonconstant over an infinite base (D1 has one nonconstant family: `FibreComprehensionUniform`), and `Id_U(u,v) = Iso(El u, El v)`.
  - In a set-level category `Id_U` is a proposition, so `U ∋ 2` cannot be univalent. Compare "universe extensionality is inconsistent with UIP(U) if U contains the natural numbers" [published, Hofmann–Streicher p. 24, via `lit-earlier.md` l. 284].
  - So `U`'s paths must be programs, not `≃_c`-equalities: the ambient must be groupoid-enriched [hand].

**(W2) Program level: proof-relevant observational equivalence.**
- **Definition.**
  - Contexts are #575's lists of pre- and post-factors, with fillings by actual cuts.
  - Tests are `SplitOrVarPointTestClass` (#573 adds mixed tests).
  - A witness `w : f ⇝ g` is a family of bijections `w_{C,T}: Cl(F ⊎ T) ≅ Cl(G ⊎ T)`, for fillings `F` of `C` by `f` and `G` of `C` by `g`, preserving the observation of each class.
- **Proposed naturality (N), grounded in (a) and (b) only.**
  - (N1) `w` commutes with transport along PE of contexts, fillings and tests.
  - (N2) `w` acts on the hole only. It fixes every context star and test star of a class (read through (b)) and relabels `f`'s stars by one bijection `π : stars(f) → stars(g)`, the same at every `(C,T)`. This is whiskering: the context and the test are the same on both sides.
- **Proposition W2-thin** [hand]. On the fragment, with these tests and class multiplicity, an (N)-witness `f ⇝ g` exists iff `f` and `g` have one guarded partition, and is then unique.
  - Sketch: at a closed point `c`, (N2) keeps the matched class's consumer, so `f(c)` and `g(c)` lie in one block of every split; hence `f ≃_c g`.
  - `π` keeps the star matched at each closed point, so it keeps blocks. Blocks are disjoint and nonempty, so `π` is unique.
  - Conversely, the block bijection works, and #575's soundness gives the counts.
- **Computations.**
  - **Split identity against the swap of `2`.**
    - With no naturality, under multiplicity: the counts agree in every chain context [script]. The witnesses form `∏_{(C,T)} Sym(n_{C,T})`, for example 2 bijections at `(inl⋆, discrete split)`, so they mean nothing.
    - Under entries: none. The `∅` test gives `[−o(inl⋆)]` against `[−o(inr⋆)]`; with a constant pre-factor the lone consumer differs (the coordinator's note 6, confirmed [hand]).
    - Under (N): none, since the matched classes use different consumers.
  - **`id` against `(q r)` on `1+(1+1)`:** no witness even with no naturality. The context `p: 2→3` (`a↦p, b↦q`), `h: 3→2` (`p,q↦a; r↦b`) gives 3 classes against 2 at `(inl⋆, discrete split of 2)` [script].
  - **Self-witnesses:** `{refl}` under (N), and `∏ Sym` without naturality.

**(W3) Execution histories.**
- **They are not paths** [hand].
  - A history runs from a union to an output, not from `f` to `g`. "Same result" gives a cospan `f ⇝ e ⇜ g`.
  - Fusion instantiates, so histories cannot be inverted.
  - They are too fine.
- **Their quotient is the classes.** All edge orders of one diagram reach its actualisation (#140), and adjacent independent contractions commute (confluence of most general unifiers). So a diagram's history complex is the permutohedron of its edge orders, which is contractible, and its 0-truncation is the class [hypothesis, sketch].
- **The thesis's view** [sec]: "§52.3: two different producing diagrams can contribute two occurrences of equal-valued output", and §51.19 reports duplicate histories (`docs/eng-thesis-hal-v2-primary-source-audit.md` ll. 126–140).
- **So no quotient of histories gives W1, or W2's witnesses**, only W2's carrier.

**(W4) Maps out of an interval sort:** treated in §4.

**(W5, the further review's item 2) Symmetries of execution witnesses.**
- **Definition.** `Wit(X)` is the groupoid whose objects are the correct saturated diagrams of `X` and whose morphisms are diagram isomorphisms keeping star labels and ray incidences. `π₀` is the classes that execution indexes; `π₁(δ) = Aut(δ)`.
- **Example.** `Φloop = [+b(X), −b(X)]` has the covers `loopCover k`. `loopCover_one` is "#207's cycle through two copies" [Lean: `Calibration/CyclicCoversExamples`].
  - The level shift is an automorphism of order `k+1`. Reflections would exchange `+b` and `−b` ends, so `Aut = ℤ/(k+1)` [hand].
  - `Φloop` itself has trivial PE automorphisms, so **these symmetries are produced by execution**.
  - Counter-consideration: here `Aut` is a function of the class (`ℤ/n` for `n` levels). Whether witness symmetries ever separate executions that agree on `π₀` is open [to do].
- **Propagation.** With a free ray, `Φ⁺ = [+b(X), −b(X), +e(X)]`, the 2-cover's entry is `[+e(X), +e(X)]` (one copy per level: `rayInjectiveExecution_cyclicCover_size`). The shift induces its ray swap, a PE automorphism that then acts on later classes by (a) [hand].
- **In R_c⁺, against B18's tests, every class is a path of distinct occurrences, so `Aut` is trivial** [hand, from the census shapes]. Cycles need feedback tests `[+o(z), −i(z)]`, which lie outside B18's tests.
- **The item 2 probes.**
  - *Different decompositions* (#575's cut orders, `composeGuarded_assoc`): the two composites are PE, since the most general unifier of a union is computed incrementally and is unique up to renaming. So the bijection at a test is transport along the unique PE, which is canonical. For three cuts the five bracketings commute (a pentagon) by `transport_trans` and uniqueness [hand]. *Coherent but thin: syntactic redundancy.*
  - *Transformations between diagrams:* W5. This is genuine information, absent from the program, but it consists of 1-cells only.
  - *Rearranging independent interactions:* contractible (W3). No information.
- **Truncation level.** W0, W1, W2 and W5 are 1-groupoids, and W3 truncates to sets.
  - For W1, the witnesses between witnesses are W2-witnesses between isomorphisms. These are thin, so the bicategory is locally thin.
  - `Wit` is 1-truncated by definition.
  - Compare thin spans: "Thin(A) is locally discrete, i.e. all 2-cells are identities" [published, CF23 Prop. 3, via `lit-earlier.md` l. 258].
  - No `B²(ℤ/m)` arises from execution [hypothesis].

## 3. Higher equality

- **W1.**
  - Positive: `[(inl x, inr x), (inr y, inl y)]`, `[(inl⋆,inr⋆),(inr⋆,inl⋆)]` and `swap∘swap∘swap` are one witness: equal relations [Lean: `ArrowRelations`, `equivC_iff_arrowRel`, Result S].
  - Negative: `id₂` and `swap₂`, separated by `≃_c` [Lean: `equivC_iff_arrowRel`, their relations differing] and by entries at #564's `∅` test [hand].
- **W2.**
  - Positive: two fillings of one context by one arrow are related by a unique (N)-witness, transport along the unique PE. Two such witnesses through different PEs are equal, automorphisms being trivial [hand; #575 reflexivity].
  - Negative, outside the fragment: on `twice = [+c]+[+c]` the identity and the swap must not be identified. At `T = ∅` the swap exchanges `single 0` and `single 1` [Lean: `Calibration/PresentationClasses`, `duplicate_transport_exchanges`, `single_ne`].
  - No raw observation separates them, entries and counts being transport-invariant [Lean: `rayInjectiveExecution_transport`]. Only transport does, as loops of `BG` are separated only by transport in a family [analogy].
- **W5.**
  - Positive: the shift of `loopCover 1` composed with itself is the identity [hand].
  - Negative: the identity and the shift, separated by their action on the vertex family. With a free ray, they are also separated downstream [hand].

## 4. Dimensions

**4.1 Free unification on `I = {0, 1, variables}`** [hand + published].
- **Substitutions are exactly cartesian cube maps.** A substitution is a map assigning each name `0`, `1` or a name, as in CHTT I's "total dimension substitution ψ : Ψ′ → Ψ assigns to each dimension name in Ψ either 0, 1, or a dimension name in Ψ′" (Def. 6, p. 11).
- **Each mgu of `r = r′` is a face, a diagonal, the identity, or failure.** This matches "r = r′ is (the Yoneda embedding of) a face, diagonal, or identity, or the unique map out of ∅" (ABCHHL p. 438).
- **The connectives.**
  - Conjunction: unification of the union.
  - `0 = 1`: a clash.
  - Disjunction: several stars, not one unifier.
  - `∀x`: syntactic elimination.
  - No connections are needed, the category being cartesian.

**4.2 Scope.**
- **(a) Star-local dimension variables confuse dimensions with term variables.**
  - `Φ = [−a(x)]` against `T = [+a(u),−o₁(u)] + [+a(w),−o₂(w)]` gives `[−o₁(x₁)] + [−o₂(x₂)]`: a line becomes a square.
  - CHTT III requires "evaluation does not introduce new (free) dimension names" (p. 5).
  - `⟨0/x⟩` on the output needs provenance [hand].
- **(b) An external context `Ψ ⊢ Φ`** (the further review's item 4A): term variables are star-local, dimension names are rigid and global, and `θ` acts on the whole of `Φ ⊎ T`.
  - **Statement.** If `θ` preserves and reflects solvability of every diagram's equations, then `Ex(Φ⊎T)θ ≅ Ex(Φθ⊎Tθ)` class by class: links, correctness and saturation are transported [hand]. This holds for every injective `θ` (renaming, weakening).
  - **It fails for faces** [hand]. `Φ=[−a(x)]`, `T=[+a(0),−o(⋆)]`, `θ=⟨0/x⟩`: before, two lone classes; after, the one class `[−o(⋆)]`, a created link.
  - **It fails for diagonals** [hand], with `T=[+a(y),−o(⋆)]` and `⟨y/x⟩`.
  - **It fails even up to re-execution** [hand]. `X=[+a(y),+c(y)]+[−a(1)]+[−c(x)]`, `θ=⟨1/x⟩`:
    - before `θ`, the only saturated diagram has the equations `y=1, y=x`, unsolvable with `x` rigid, so `Ex(X)=∅`;
    - after `θ`, one closed class, so `Ex(Xθ)=[]` while `Ex(Ex(X)θ)=∅`.
  - **Flexible names destroy links instead.** `[+a(x),−o(⋆)]+[−a(0)]` under `⟨1/x⟩` leaves two lone classes. The complement of a face is no cofibration, so lone classes cannot be face-indexed [hand].
  - **Positive.** *Dimension-oblivious* constellations, where no unification compares a dimension name with a constant or with another name, commute with every `θ`: lines are carried as passive data, and their faces are taken by substitution [hand]. This matches "The evaluation relation is oblivious to dimension" (CHTT I p. 3) and "Cubically-stable values and steps are significant because they are unaffected by the cubical apparatus" (CHTT III p. 5).
  - **Boundary-inspecting steps are where CHTT imposes coherence.** Examples are `V₀(A,B,E) ↦ A` and `loop_ε ↦ base` (CHTT III pp. 5, 8). The condition: "dimension substitutions can be taken simultaneously or sequentially, before or after evaluating a term, without affecting the outcome, up to PER equality" (CHTT I p. 11).
  - **Supplied:** `Ψ`, the action of `θ`, and coherence.
- **(c) External indexing `X: □ᵒᵖ → Const`.** Levelwise execution commutes when the restriction maps preserve execution, for example PE [Lean: `rayInjectiveExecution_presentationEquiv`]. Then faces cannot change interaction, and every cube is degenerate. Everything here is supplied [hand].

**4.3 `≃_c` and the interval.**
- **`I` collapses to `2`.** Take a base sort `I` with constructors `0` and `1`. The splits `[(0, inl⋆), (1, inr⋆)]` and `[(inl x, 0), (inr y, 1)]` are mutually inverse classes, so `I ≅ 1+1`. Hence `Hom(I,A)/≃_c ≅ V_A × V_A`, and every pair of points is joined by a path [hand; Lean-ready].
- **This violates Orton–Pitts.** Their non-degeneracy, "there is no path from inl ∗ to inr ∗ in 1 + 1" (p. 5), rests on ax1: "any decidable subset of its elements is either empty or the whole of I" (p. 5).
- **Global points miss connectedness.** In Uemura's model, "Bord(1, I) ≅ 2 only contains end-points" (p. 15), and `I` is still connected, because the representable presheaf `yI` (p. 10) carries the generic element.
- **An equality that keeps paths nontrivial: `≃_□`.** Agreement at every `θ` of executions against values closed in term variables but open in dimension names. Compare CHTT's "terms are not to be understood solely in terms of their dimensionally-closed instances" (CHTT I p. 6).
  - It comes with the stellar ax1: no case analysis at `I`-sites.
  - It is a congruence for dimension-oblivious arrows [hypothesis; to do].
- **Then the generated types are discrete.** With no case analysis at `I` and with determinacy, every arrow `I → A` with `A` generated is constant [hand]. Compare "Discrete Kan types, such as nat and bool, are not only Kan but also strict sets" (CHTT III p. 69).
- **So nontrivial paths need supplied dimension-dependent constructors:** `loop_x`, `notel_x`, `Vin_x`.

**4.4 Checklists.**
- **Orton–Pitts (Fig. 1, p. 4)** [hand, item by item].
  - ax1: fails under `≃_c`; holds if case analysis at `I` is forbidden.
  - ax2 (`¬(0=1)`): ✓, a unification clash.
  - ax3 and ax4 (connections): absent and not needed for the cartesian cube category (ABCHHL).
  - ax5 and ax7: ✓.
  - ax6 (`∨`): needs the systems layer (§5).
  - ax8 (`∀`): elimination [hand].
  - ax9 (strictness): needs a universe ✗.
- **Awodey** [hand, against the quoted conditions].
  - Representability, "all of its fibers are representable objects" (p. 2), fails for `Id`.
  - A stable class needs "the pullback of a map in D along any map in C always exists" (p. 34), which `noConeDisjoint` refutes.
  - Π needs exponentials, which are limited.
  - Factorisation: no candidate.
- **Uemura.** The interval and the Kan structure come from the cube category, the presheaf model on `Bord`, and not from the realizers. "The category Asm satisfies the hypotheses of Theorem 14 with impredicative universe PER, propositional universe 2 and the internal category Bord" (p. 13).

## 5. Kan operations (the further review's item 4B: systems as a layer)

**5.1 Partial elements.**
- **Definition.** A system over `Ψ` is a family `(α_i, Φ_i)`: `α_i` a finite set of equations, `Φ_i` a constellation with `mgu(α_i)` applied.
- **Compatibility:** `Φ_iθ_ij ≃ Φ_jθ_ij` for `θ_ij = mgu(α_i ∪ α_j)`, as in CHTT II Def. 17(b) and the premise of ABCHHL's `∨`-rule.
- **Gluing is a pushout**, which "encodes an idea of coherence when α1 and α2 are both true" (ABCHHL p. 438), and not a union.

**5.2 Disjointness.**
- **One constellation breaks the arrow discipline.**
  - The guards `(0,y)` and `(x,0)` unify at the corner, which violates `SplitsWellShaped.disjoint`.
  - Only opposing faces are disjoint: "every pair of tubes must be equal where they coincide (vacuous here, as x = 0 and x = 1 are disjoint)" (CHTT III p. 2).
- **At the corner the two readings part.** The point gives two classes with equal entries. Sets of entries give the glued value, a pushout; class multiplicity gives 2, a coproduct. This is exactly B0's "equality of sets of entries does not establish multiplicity-preserving equality" (#58 body).
- **Proposition** [hand]. For a union of face-guarded stars against a closed point of its domain:
  - the point lies in as many classes as there are faces through it, so every point lies in exactly one ⟺ the faces are pairwise disjoint;
  - the entries of those classes coincide ⟺ compatibility.
- **So keep arrows disjoint, and give systems their own layer with entry-based gluing.**

**5.3 Filling.**
- **Instance closure** [hand, nearly definitional]. Every ray of an entry is `σ(r)` for a ray `r` of an input star and the diagram's solution `σ`.
- **Consequences.**
  - Under `≃_c`, filling is vacuous: the tubes cover the missing face's closed points.
  - Against the generic point `[−d(x,1)]`, the box made of the cap `[+d(x,0),−o(M(x))]` and the tubes `[+d(0,y),−o(N₀(y))]`, `[+d(1,y),−o(N₁(y))]` never reaches the interior of the missing face: **the smallest obstruction**.
    - With `x` flexible, only the tubes match (`x:=0`, `x:=1`), which gives the missing face's boundary.
    - With `x` rigid, nothing matches.
  - In discrete types the filler is the cap degenerated in `y`, `[+d(x,y),−o(M(x))]`, as in CHTT III's `hcom_bool(M;…) ↦ M` (p. 7).
  - With nontrivial lines, the composite must be an instance of a supplied ray: a formal composite, as in "Homogeneous compositions of Kan types are types whose elements are formal boxes" (CHTT III p. 3). With boundary-reduction stars, execution then *builds* each filler by instantiating it, without supplying the square.
- **Coercion** along a V-line is the execution of the equivalence: `coe^{0⇝r′}_{x.V_x(A,B,E)}(M) ↦ Vin_{r′}(M, coe^{0⇝r′}_{x.B}(app(fst(E⟨0/x⟩), M)))` (CHTT III p. 8, checked on the rendered page). The equivalence `E` is supplied with the line.

## 6. Experiments, specified

**E1, `B(ℤ/2)`. Recommended candidate: W5.**
- **Why W5 over W0 and W1.** It is the only candidate whose two self-identifications are produced by execution. Those of W0 come from syntax, and those of W1 from the decision that identifications of types are isomorphisms. W1 serves as the control.
- **The data.**
  - The point is the class `loopCover 1` of `Φloop`, one point up to diagram isomorphism.
  - `refl` is the identity automorphism; `p` is the level shift.
  - `p ≠ refl`: `p` moves both vertices, so it acts nontrivially on the vertex family.
  - `p·p = refl` and `p⁻¹ = p`; composition is composition of automorphisms.
  - Witness equality: equality of the vertex and edge bijections.
- **Substitution.** The cover has no free port. So it is a class of `Φloop ⊎ T` for every `T`, with the same automorphisms. In E1b, `Φ⁺`'s shift swaps the two rays of the entry `[+e(X), +e(X)]`.
  - Against `T = [−e(a)] + [−e(a), f]`, that swap exchanges two of the four classes (W0) [hand].
- **The review's point, transposed.** The library's diagram classes, `π₀`, are exactly the quotient that loses `ℤ/2`.
- **Success:** `|Aut(loopCover 1)| = 2`; `Aut(loopCover k) = ℤ/(k+1)`; and in E1b, the induced action downstream is faithful.
- **Negative:** `Aut` is trivial under the library's notion of diagram isomorphism, or the action downstream is trivial, so that W5 is inert.
- **First Lean step, as statements.**
  - The automorphisms of a diagram, from the library's isomorphisms (the ones `sourceDiagram_eq_of_iso` takes).
  - `loopCoverShift`, of order `k+1`, not the identity for `k ≥ 1`.
  - Every automorphism is a power of `loopCoverShift`.
  - For E1b, the shift induces on the entry a variant self-map that is not the identity on rays.
  - About 300–450 lines, using `TranscendentalSyntax.CyclicCovers`, `Calibration.CyclicCoversExamples` and `ConstellationIdentity`.
- **Control, W1.**
  - The isomorphism classes `2 → 2` are exactly those of `splitIdTwo` and `splitSwapTwo`.
  - `swap∘swap = id`, `id ≠ swap`, and transport of points.
  - About 150 lines, using `ArrowQuotient(Proofs)`, `ContextualSufficiencyFull`'s fixtures and `equivC_iff_arrowRel`.

**E2, the smallest Kan experiment, in two parts.**
- **E2a, representing: coercion along the swap line.**
  - A supplied `(A,B,E) = (2,2,swap)` with CHTT III's V-rules.
  - Executing `[−i(inl⋆)]` against `coe^{0⇝1}` gives `[−o(inr⋆)]`, and `coe^{0⇝0} = id`.
  - The lines `(2,2,swap)` and `(2,2,id)` agree at both ends, yet coerce differently. So lines must carry `E`, since "judgmentally equal types must be assigned the same Kan operation" (ABCHHL p. 442).
  - Success: the three facts. Negative: if `coe` could not be stated on lines identified by their endpoints.
- **E2b, justifying: the two-dimensional target of item 4B.**
  - An open box in a sort with one supplied nondegenerate line, a constructor `seg(x)` with boundary-reduction stars, and a formal composite with reduction stars.
  - Success: executing the box against the generic point of the missing face builds the instantiated composite, and its faces reduce to the tubes' ends coherently under every `θ` (faces and diagonals), up to the systems' entry gluing.
  - Negative: incoherence at the corners, or under a diagonal.
- **First Lean step, as statements.**
  - `dimensionSortCollapses`: `I ≅ 1+1` in `ArrowQuotient`, and `Hom(I,A) ≅ V_A × V_A`. About 150 lines, using `Sorts` and `ArrowQuotient(Proofs)`.
  - `entriesAreInstances`, instance closure for `rayInjectiveExecution`. About 250 lines, using `Execution` and `PresentationExecution`.
  - `openBoxBoundaryOnly`: every class of the three-star box at the missing face's generic point sets `x` to `0` or `1`. About 250 lines.

## 7. Constraints from what exists

1. **Empty fibres** [Lean, §1.2]. `Id` over `A×A` needs an object `0` and carrable display maps with empty fibres.
   - Empty *behaviours* already exist [Lean: `NegativeGuardProofs`, `fixtureC2Fibres_holds`], but they are not objects.
   - Without `0`, the trivial `Id := 1` is not refuted; the code family needs `0` and a large elimination [hypothesis].
2. **Exponentials:** `Y^X` exists iff `X` is finite or `Y` has one closed value (records 7283809000, 7284614656). A finite `I` gives `A^I = A × A`, which is the collapse, so path types must be primitive abstractions [hand].
3. **H8 is supplied.** "*What is supplied*: the tables, the cyclic coefficients `Z/m`, …" (`CentralTables.lean` l. 20). The pole only classifies members of guarded behaviours. H8 can serve as a target for comparison, never as evidence.
4. **No universe** (§2, W1).
5. **What B1.5's observations can and cannot see.**
   - They see the guarded partition.
   - They see `Aut(2)` through entries and through pairing contexts.
   - They are blind to `Aut(2)` and to global points under chains of cuts by counting.
   - They are blind to PE symmetries, by transport invariance, and to witness symmetries, since classes are `π₀`.
6. **Disjointness** excludes W0, systems, and, at B18's tests, W5 [hand].
7. **Closed-value extensionality** collapses `I` (§4.3).
8. **Instance closure:** execution builds no new terms (§5.3).
9. **Commutation:** only for injective `θ` or for dimension-oblivious constellations (§4.2).

## 8. Conjectures, each with its smallest refuting test

- **K1 (W2 = W0).** Every (N)-witness between arbitrary constellations is induced by a PE.
  - Refuted by a pair of non-variant stars whose relabelling preserves all correct saturated diagrams.
  - Test: search constellations of at most 2 stars with at most 2 rays over one binary symbol and constants, against tests of at most 3 stars.
- **K2 (what counting sees).** Take fragment arrows with closed outputs and one partition. They are counting-equivalent under one-hole chains iff `ker f = ker g` and one of these holds: `f = g`, `|im f| = 1`, or `|im f| = |im g| = 2` with `im f = im g`.
  - [script: 471 pairs, 0 disagreements, `A, B ∈ {2,3}`]
  - Refuted at a domain or codomain with 4 or more values, or at `N`.
- **K3 (commutation).** A constellation commutes with every `θ` iff it is dimension-oblivious.
  - Refuted by a non-oblivious constellation that commutes, for example a dimension position facing constants with all faces covered.
- **K4 (propagation).** For every cyclic cover with a free coloured ray, the deck group acts faithfully on the classes of the entry `⊎ T` for some `T`.
  - Test: the 2-cover of `Φ⁺` against all tests of at most 2 stars.
- **K5 (the systems layer).** Entry gluing is preserved by execution against tests and by every `θ`, for compatible systems of oblivious stars.
  - Test: the corner system of two stars under `⟨0/x⟩` and under `⟨y/x⟩`.
- **K6 (formal composites suffice).** One formal composite per type former, with boundary-reduction stars, makes E2b's filling computable and coherent.
  - Test: the box over `seg(x)` under the diagonal `⟨x/y⟩`.

## 9. Verdicts on the coordinator's claims

- **Claim 1: confirmed, given closed outputs** [hand, from Lean `splitCensus_holds`; script: 6,630 cases].
  - The index is `Option(Legs ⊕ Lone)`. A closed output of an unmatched star is a closed value of `B`, so it is an instance of exactly one guard of an exhaustive disjoint split. Hence `|Legs| = n−1`, and the count is `n + |Lone|`.
  - The hypothesis is necessary. `[(pair(inl x, y), y), (pair(inr x, y), inl⋆)] : (1+1)×(1+1) → 2` at `pair(inr⋆, inl⋆)` against the discrete split gives 3 classes, not `2 + 0`.
  - The formula holds at #573's mixed tests too, by its census (open PR) [hand].
- **Claim 2: confirmed for class multiplicity in chains of cuts, with corrections.**
  - **The swap is invisible at `2`**, also with several holes and at mixed tests (the coordinator's note 6) [hand; script].
    - Every pattern partition of `2` is swap-invariant, so the fillings' blocks agree.
    - Fully split middle factors make every filling's outputs closed, so the count is `N + |Lone|` (claim 1).
    - Images of subsets of `2` keep their size.
  - **Beyond `2` the separation needs a corrected post-factor.** The construction "merges `σ(S)`" fails: for `σ = (ab)(cd)` and `S = {a,c}`, `S ↦ 0`, `σS ↦ 1` gives 3 classes against 3 [script].
    - Correct: `h` the indicator of one point `v ∈ σ(S)∖S`. Then `|h(S)| = 1` and `|h(σS)| = 2`, so 3 classes against 2.
    - So codomain `2` always suffices, for every nontrivial `σ` on 3 or more values [hand]. This is checked for all nontrivial permutations of 3 and 4 values [script].
    - The reviewer's example (`σ=(ab)`, `{a,c}`, `h(a)=h(c)=0`, `h(b)=1`) gives 3 classes against 2 [script].
    - For types with `N`, the indicator of a closed value is case-definable [hand].
  - **The inner swap `(q r)` of `1+(1+1)` needs a post-factor**, since it keeps every pattern set [script].
  - **"Every context" is false.** A pairing context separates the swap [script]. A feedback test would too, since cycles count fixed points [hand].
- **Claim 3: confirmed, with refinements.**
  - The invisibility comes from cardinality. The same equivalence identifies all global points of `2` and of `1+(1+1)` [script], so it collapses the type `2`, not just `Aut(2)`.
  - Entries keep `Aut(2)`.
  - In a univalent universe the self-identifications of an `n`-element type form `Aut(n)`, which has `n!` elements, since "Id(U, A, B) corresponds to the set of isomorphisms between A and B" [published, Hofmann–Streicher §3.4 p. 7, via `lit-earlier.md` l. 284; hand for `n!`].
  - The family of bijections behind the invisibility is canonical on matched classes and legs, but not on lone consumers (§2 (d)). So even the invisibility has no natural witness [hand].

## 10. Is the stellar calculus sufficient? (the further review's item 5)

- **It suffices as the 0-dimensional fragment and for dimension-oblivious lines**, and it already produces 1-dimensional symmetry data (W5, and transport in W0).
- **It is insufficient in three places** [hand]:
  - boundaries, since inspecting a dimension breaks commutation;
  - filling, by instance closure;
  - gluing, since counting doubles overlaps.
- **The smallest addition is a boundary-coherent reduction layer above constellations,** keeping ordinary arrows disjoint. It consists of rigid dimension names (§4.2 (b)), dimension-dependent constructors with boundary-reduction stars, and one formal composite per type former. It must satisfy:
  - (i) coherence: `Ex(Φ⊎R)θ` is related to `Ex(Φθ⊎R)` for every cube map `θ`, up to entry gluing;
  - (ii) compatibility on overlaps;
  - (iii) the stellar ax1;
  - (iv) for identity types and univalence, an empty sort and V-data.
- **What remains of "emerging from interaction".** Execution selects, instantiates, transports and *produces symmetries of witnesses*. Boundaries, fillers and type-lines are supplied.

## 11. Sources actually read

- CHTT I, Angiuli, Harper and Wilson, arXiv:1604.08873v2: §§1–4 and the rules on p. 10 (rendered). https://arxiv.org/pdf/1604.08873
- CHTT II, Angiuli and Harper, arXiv:1606.09638v3: §§2–3 and §4.5. https://arxiv.org/pdf/1606.09638
- CHTT III, Angiuli, Hou (Favonia) and Harper, arXiv:1712.01800v1: §§1–2, Defs. 17–22, §5.4, §5.5, the univalence rules (p. 8, rendered) and p. 69. https://arxiv.org/pdf/1712.01800
- Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, MSCS 31(4), 2021: §1.1, §§2.3–2.4 and §2.7, journal pages as printed. https://research.chalmers.se/publication/547296/file/547296_Fulltext.pdf
- Orton and Pitts, LMCS 14(4:23), 2018: Figure 1 and §3. https://arxiv.org/pdf/1712.04864
- Uemura, arXiv:1803.06649v3: §§2, 4.2–4.4 and 5. https://arxiv.org/pdf/1803.06649
- Awodey, arXiv:1406.3219v4: §1, §§2.3–2.4, §3 and Theorem 32. https://arxiv.org/pdf/1406.3219
- Girard, *Transcendental syntax III: equality* (dated 25 February 2018), §§1–2.4, and searched in full.
  - "equality reduces to linear equivalence" (p. 4).
  - "In presence of repetitions, a proof of equality has therefore a non trivial contents, namely the two unrelated bijections ϕ and ψ" (p. 6); "ψ need not be the inverse of ϕ".
  - No occurrence of "homotop", "groupoid" or "univalen".
  - https://girard.perso.math.cnrs.fr/trsy3.pdf
- Hofmann–Streicher and Clairambault–Forest: through `lit-earlier.md`.
- **Not read: Eng's thesis.** https://hal.science/tel-04179276v2/document returned an anti-bot proof-of-work page to curl and to WebFetch, and theses.fr's document endpoint was empty. Thesis statements here are [sec], from `docs/eng-thesis-hal-v2-primary-source-audit.md` at `e4b29ddb`.
