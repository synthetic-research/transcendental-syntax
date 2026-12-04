# D3S: what each framework needs to obtain what stellar resolution could not

Research agent D3S, 2026-12-04, for #58's gate D3. No Lean, no commits.

## 0. How to read this

**Labels.**
- [published]: with an exact quote, its source and PDF page. Formula glyphs are transcribed into Unicode.
- [Lean]: module and declaration on main `e4b29ddb`, read with `git show` and `git grep`.
- [record]: a #58 comment id.
- [hand]: my argument, written out.
- [hypothesis], [analogy]: not established.
- [not found]: not in the sources I read; this does not mean absent from the literature.

**Sources** (full list in §4): IG-M, IG-G and IG-F are Seiller's three interaction-graph papers (multiplicatives, graphings, full linear logic); GoI5 is Girard's "Geometry of interaction V"; LS is Locus Solum; BT is Basaldella–Terui; KR is Krivine's Luminy notes; MQ is Miquel; BA is Bauer's thesis; IN is "A calculus of types in Isbell nuclei"; LPS is "Linear realisability and implicative algebras"; CH1–CH3 are the three computational higher type theory papers; UE is Uemura; CF23 and CF24 are Clairambault–Forest; LE is lit-earlier.md.

**Columns.**
- (G) geometry of interaction and interaction graphs;
- (L) ludics;
- (R) realizability: Krivine, Miquel, PCAs and modest sets;
- (N) the 2026 Isbell-nuclei and linear-realisability papers (IN, LPS);
- (C) computational higher type theory and cubical assemblies, rows 4–6 only;
- (S) Clairambault–Forest's thin spans of groupoids.

## 1. The matrix

### 1.0 At a glance

| Row | (G) | (L) | (R) | (N) | (C) | (S) |
|---|---|---|---|---|---|---|
| 1 compositionality | yes, if no point is in three carriers | yes, a locus in at most two bases | yes, by binary application and extensional maps | associative execution supplied; type products need two-sided types | — | up to canonical iso |
| 2 observable equality | congruence from the trefoil, real values | separation: equivalence is identity | extensional; realizers only witness | real-valued profiles | — | witnesses and 2-cells as data |
| 3 recursion, 2^N | ! from continuous dialects; recursion not found | infinite designs supplied | Y derived in every PCA; all exponentials | ! supplied as combinators | — | cartesian closed; recursion not found |
| 4 empty fibres | empty behaviour; wagers, daimons | daimon in every behaviour | least truth value; daimon-like realizers; Set carriers | ∅ is a type, A ⊸ C = ⊤ | empty PER; coproducts supplied | not found |
| 5 automorphisms | not found | separated, not witnessed | separated, not witnessed | not found | witnessed (univalence) | symmetries as data |
| 6 higher coherence | not found | strictness chosen instead | not found | a two-of-three coherence | Kan derived, interval supplied | bicategory, coherence derived |
| 7 finite evidence | ethic lemma, by linearity | internal completeness; finite tests only when linear | adequacy lemma | not found | typing undecidable | not found |

### Row 1. Interference breaks compositionality

**Stellar baseline.**
- [Lean] `Calibration.AssociativityCounterexample.associativity_fails` and `trefoil_fails`: Φ1 = `[+c]`, Φ2 = Φ3 = `[−c]`, three constellations meeting at one ray.
- [Lean] `TranscendentalSyntax.LinearAssociativity.tensorAt_assoc_linear` and `parAt_assoc_linear`: the indexed connectives associate in the linear base, with at most one partner per ray and sites pairwise apart.

**(G): obtained, under a supplied three-way disjointness** [published].
- *The exact assumption.*
  - IG-M Prop. 12 (p. 7) asks for "three graphs with V0 ∩ V1 ∩ V2 = ∅".
  - IG-G Thm. 24 (p. 18) asks for "λ(V^F ∩ V^G ∩ V^H) = 0".
  - The trefoil, IG-G Thm. 40 (p. 27), has the same condition.
  - The adjunction, IG-M Thm. 15 (p. 9), asks "V_G ∩ V_H = ∅ and V_G ∪ V_H ⊆ V_F".
- *The counterexample without it has the stellar shape* (IG-M p. 8): "because of the locativity of our framework, associativity is true only under an additional assumption on how the three graphs intersect. To get a counterexample, just take three graphs F, G, H with V_F = V_G = V_H = {1} such that F, G have no edges and H has only one edge … then F ::(G :: H) = F and (F :: G) :: H = H."
- *Categorical composition is repaired by renaming* (p. 8): "we will get a genuine associativity when defining our category, since composition will be defined up to delocation".
- *Unification is an instance.* Flows u ⇜ t over a first-order signature compose by most general unifiers. IG-G Thm. 71 (p. 41): "The map W ↦ [W] commutes with execution". On p. 41: "two terms u, v are unifiable if and only if the open sets O(u) and O(v) have a non-trivial (of strictly positive measure) intersection".
- *Derived:* associativity and the trefoil, from alternating paths.
- *Supplied:* the disjointness of carriers, and delocation.
- GoI5 (p. 6) likewise: "In the invertible case, application is associative".

**(L): obtained "without hypotheses of totality"** [published].
- *The exact assumption.* Cut-nets are defined so that "Every locus occurs in at most two bases" (LS Def. 8, p. 16), and the cut graph is connected and acyclic.
- *Derived:*
  - Thm. 4 (Associativity, LS p. 29): "the result holds without hypotheses of totality";
  - the closure principle, Thm. 5: "That ℜ satisfies the condition follows from associativity, and unicity is guaranteed by separation".
- *With duplication.* BT Thm. 1.12 (p. 9) proves associativity for designs with contraction. The cut there is substitution, ⟦D[N1/y1, …, Nn/yn]⟧ = ⟦⟦D⟧[⟦N1⟧/y1, …, ⟦Nn⟧/yn]⟧: each variable has one provider, which any number of occurrences may call.

**(R): obtained by construction** [published; the associativity step is hand].
- *Interaction is binary application*, so no third party can compete.
- *Morphisms are functions.* In BA (p. 42), "T^S = {f : |S| → |T| | f is A-realized}". So composition is that of functions [hand].
- *Krivine's machine* is deterministic by fiat (KR p. 1): "the execution strategy is deterministic".
- *Supplied:* the application structure, and the extensional notion of morphism.

**(N): associative execution supplied; associative type products not derived from it** [published].
- *The assumptions.*
  - IN Def. 11 (p. 10): "Ex : C × C → C is an associative execution product, and p : C → R is a function … no compatibility between p and execution is assumed".
  - LPS Def. 10 (p. 3) asks "an associative operation" and also supplies the trefoil, or 2-cocycle, property.
- *Derived:* IN derives the trefoil (Prop. 12, p. 10): "Associativity gives p((ab)c) = p(a(bc)) = p(abc)".
- *The second layer.*
  - "Binary closed products need not be associative" (IN abstract, v2). Example 27 (p. 18) is a four-element monoid.
  - The reason (p. 20): "What is missing from a binary left or right type is information about an element placed between a left context and a right context."
  - The repair: middle types, from the ternary measurement p(xbz) − p(x) − p(b) − p(z). Prop. 36 (p. 23): "the middle closed product restricts to an associative product on middle types."
- *Relevance to stellar resolution.* LPS (p. 3) states that models "are moreover localised, in the sense that each object has an assigned location", and that "transcendental syntax [6, 20] can be understood as examples of the above". Its [6] is Eng–Seiller.

**(S): obtained up to canonical isomorphism** [published].
- CF23 (p. 3): "This composition need not be associative on the nose, but the universal property of pullbacks entails that it is associative up to canonical isomorphism – forming a bicategory".
- *Supplied:* typed two-sided spans A ← S → B, and a base with pullbacks (CF23 Thm. 1, "If C has pullbacks").
- *Derived:* associativity up to iso.

### Row 2. Extensional equality loses observable information

**Stellar baseline.**
- [Lean] `Calibration.ContextualSharingCensus.sharing_decides_orthogonalOne`: the sharing of a variable decides `⊥1`.
- [Lean] `Experiments.CaseTyped.ContextualCuts.splitCutSeparator` and `entryCutSeparator` (proved in `ContextualCutsCalibration`): "neither is a congruence for composition".
- PR #574 (open, head 67a40629, not on `e4b29ddb`): "this is invariance of the representation under cut, not a compression."

**(G): obtained; observational equivalence on real values is a congruence** [published].
- *The equivalence.* GoI5 (31), p. 13: "a ≡_A b :⇔ ∀c ∈ ∼A ⟨a | c⟩ = ⟨b | c⟩". Thm. 4: "The quotient ℓA := ℘A/≡_A is a real vector space."
- *Why it is a congruence.* IG-G (p. 8): "A consequence of the trefoil property is that this category can be quotiented by an observational equivalence while conserving its structure of ∗-autonomous category."
- *Equality is too fine.* IG-F (p. 8), on a cut-elimination step: "this elimination step is not soundly represented by the execution". Thm. 9 gives it only up to ≅.
- *Derived:* the congruence, from the trefoil.
- *Supplied:*
  - a real-valued measurement, compared exactly rather than thresholded;
  - row 1's disjointness;
  - wagers.

**(L): obtained by separation; the congruence for all observations is identity** [published].
- *Separation.* LS Thm. 2 (p. 26): "⪯ is a partial order, i.e., the topology is T0".
- *The separating tests are partial.* Opp_c follows one chronicle "together with an appropriate daimon" (Def. 19, p. 25). Partial designs are allowed, though "the pseudo-design is orthogonal to nobody !" (p. 25).
- *Within a behaviour,* the incarnation |D|_G picks "one design … in each class" (p. 31).
- *Supplied:* the daimon, and partial anti-designs.
- *Derived:* separation; the closure principle, which is "nothing but a combination of separation and associativity" (p. 25).
- [analogy] This is #574's finding: testing everything compresses nothing.

**(R): not obtained intensionally; equality is extensional and the realizer is a witness of existence** [published].
- *Modest sets.* Morphisms are A-realized functions (BA p. 42).
- *Implicative structures.* MQ Rem. 2.19 (p. 12): "an implicative structure is in general not a denotational model of the λ-calculus, since the inequalities of Prop. 2.18 are in general not equalities". So β-steps become an order, not an equation.
- *The tripos* quotients by entailment (MQ Thm. 4.11).
- *Supplied:* extensional equality.

**(N): quantitative** [published].
- IN p. 1: "The additivity defect of the measurement defines weighted orthogonality between weighted elements".
- A type is recovered from its real profile (Def. 17, Thm. 21, p. 15).
- An equivalence on elements: [not found].

**(S): obtained as data** [published, CF24 §3.1.1, p. 5, as quoted in LE B5.3].
- "βη-equivalent terms map to positively isomorphic thin spans".
- Identifications are 2-cells and symmetries.
- *Supplied:* groupoids interpreting types.
- *Derived:* the collapses to Rel and WRel, which are functors (CF24 Thms. 4.2 and 4.9, in LE).

### Row 3. Case analysis cannot recurse

**Stellar baseline.**
- [Lean] `Experiments.CaseTyped.Naturals.Parity.parity_no_caseArrow` and `parityNoMember_holds`.
- [record] 7283809000 (DG), verified in 7284614656 (VDG): in M^rec, "Y^X exists iff X is finite or Y has one closed value". DG §3.2: "Classical: the whole contradiction."
- The untyped substrate does recurse: ES2022 Example 2.9's 2+2 uses "repeated recursion-template occurrences" (issue58-body.md, A4).

**(G): exponentials obtained, with supplied infinite structure; recursion not found** [published / not found].
- *Duplication needs dialect-free projects* (IG-F p. 5): ctr "actually implements contraction … only if the graphing G is dialect-free". Hence perennisation over the continuous dialect [0, 1].
- *The result:* a model of full second-order linear logic (IG-F p. 1).
- *Not found:* a fixpoint, NNO or 2^N theorem.

**(L): infinity supplied** [published].
- LS Rem. 1 (p. 8): "No assumption of finiteness, well-foundedness, recursivity, is made ; designs can therefore be badly infinite."
- *Function behaviours exist:* "A → B is a behaviour" (Sironi, thesis Lemma 31, in LE A1.3). But Pavaux's higher-order behaviours are impure (Prop. 43, LE A2.3).
- *Inductive types* need "simple regular" hypotheses (Pavaux Thm. 30, LE A2.1).
- *BT supplies* contraction, and "universal nondeterminism" on the model side.
- Terui's design generators: [not found] (full text not read).

**(R): recursion derived; all exponentials** [published].
- BA p. 24: "In a PCA we can define functions by recursion by using the fixed point combinators Y and Z". Y is obtained from combinatory completeness and self-application.
- BA p. 42 gives T^S for all modest sets. Thm. 1.3.8 (p. 49): "In modest sets all inductive types exists."
- *Krivine.* KR Thm. 13: every total recursive function f realizes "∀x1 … ∀xk {Int[x1], …, Int[xk] → Int[f(x1, …, xk)]}". But KR Thm. 12: "There is no proof-like term and even no instruction which realizes ∀x Int(x)".
- *Supplied:* the PCA, a partial, untyped, duplicating application.
- [hand] *Why Lawvere does not bite.* The points of 2^N are total recursive functions, and their realizers are the codes that compute them. N enumerates codes, but the map from a code to the function it computes is partial. Equality of elements is "the two codes compute one total function", which is undecidable. Theorem D's hypothesis (a) — every type enumerated from N by a total arrow — fails here, and DG §4 lists exactly this exit: "an E that N does not enumerate point-surjectively".

**(N): duplication supplied; recursion not found** [published].
- LPS Def. 50 (p. 8): an exponential separator "contains the combinators K!, W!, D, δ, F".

**(S): exponentials; recursion not found** [published / not found].
- CF23 Thm. 4 (p. 12): "We have Thin_!, a cartesian closed bicategory".
- The papers interpret "the simply-typed λ-calculus" (CF23 p. 2).

### Row 4. Empty fibres obstruct comprehension

**Stellar baseline.**
- [Lean] `Experiments.CaseTyped.FibreComprehension.admittedFibres` and `d1Test` (`admittedFibres_holds`, `d1Test_holds`). The same module's `noConeDisjoint` docstring: "every object has a closed value, so an empty fibre has no apex".
- [record] 7237443079 (ET): "Under the identity law id_B ∘ ∅ ≃_c ∅, that says ∅ ⊥ ∅, which fails: there is no class."
- [record] 7238094827 (VET): "The only located arrows that meet all three requirements fail every observation."

**(G): obtained; empty interactions are rescued by wagers** [published].
- *The empty behaviour.* IG-G (p. 45): "the empty behavior with carrier V as the empty set 0_V, and the full behavior with carrier V as its orthogonal T_V". Out of it, LPS (p. 7): "If A is empty, A ⊸ C = ⊤ (= Π)".
- *Excluded in the first framework.* IG-M Def. 21 (p. 13) excludes it: "A non-empty set of projects … is called a conduct".
- *The wager.* The empty interaction is measured with the wagers: "≪a, b≫ = a + b + ≪A, B≫" and "orthogonal when ≪a, b≫ ∉ {0, ∞}" (Defs. 19–20, p. 13). The tensor unit is "{(a, (∅, ∅)) | a ⩾ 0}" (Prop. 25, p. 14).
  - [hand] (0, ∅) ⊥ (0, ∅) fails: the measurement is 0. This is stellar's ∅ ⊥ ∅. A nonzero wager makes it pass. The wager was introduced "to compensate for the additional term ≪F, G≫ of the adjunction" (p. 13).
- *Shift-invariance.* Behaviours are closed under wager shifts (IG-G p. 44).
- *GoI5* calls "the void conduct" the unit of ⊕ (p. 17). But positive conducts must contain "all proper daimons Daiₐ, a ≠ 0" (Def. 17). Polarisation "tames wagers — roughly speaking, forces them to be 0" (p. 3).
- *Supplied:* the real wager, or the daimon. Dependent families: [not found].

**(L): no behaviour is empty, by the daimon** [published].
- LS p. 31: "The set {Dai^ε}, is a behaviour, the Daimon, indeed the smallest one, equal to ∅^⊥⊥", and "every behaviour contains the daimon of the right polarity. The nightmare of empty types is definitely fixed."
- *Logical emptiness* is separate: no winning design (LS §8).
- *Empty fibres.* Sironi's identity type I_{a,b} (thesis Lemma 37, p. 131, in LE A1.4): "𝔄 = 𝔅 iff |{𝔄}^⊥⊥ ∩ {𝔅}^⊥⊥|_{✠-free} ≠ ∅". So an empty fibre is a behaviour with no daimon-free material design.
- *Families are indexed externally* (LE A1.2).

**(R): obtained; the empty type is the least truth value, and the same daimon device appears** [published].
- KR p. 5: "‖⊥‖ = Π and |⊥| is the least truth value".
- *The daimon device.* MQ Fact 2.36 (p. 20): "Given a fixed (t0, π0) ∈ ⊥⊥, we have k_π0 t0 ⊩ a for all a ∈ 𝒜". Hence Krivine's "set of proof-like (𝒦)-terms PL", and MQ Def. 3.1: a separator is "consistent when ⊥ ∉ S".
- *Families* are maps from any set: MQ Thm. 4.11, "P_I = A^I/S[I]".
- *Modest sets.* BA p. 40: "A modest set is an initial object if, and only if, its underlying set is empty". BA p. 108: "any category of modest sets is locally cartesian closed". So comprehension with empty fibres is derived.
- *Supplied:* carriers from Set, and the pole or separator.

**(N): obtained** [published].
- LPS p. 7: "⊥ = ∅ ∉ Π \ ∅, so if Π \ ∅ is a linear separator, it is coherent".
- In IN Def. 17 (p. 14), "each fibre is either empty, a closed lower ray (−∞, r] with r ∈ R, or all of R".

**(C): obtained by a supplied empty carrier** [published].
- CH3 p. 12: "Void = {(Ψ, void, void, {})}".
- UE's setting assumes "disjoint finite coproducts" (p. 2). Thm. 4 (p. 6) keeps "finite coproducts preserved by the forgetful map".
- [hand] A family with an empty fibre is a type family taking the empty relation at a point.

**(S):** [not found].

### Row 5. Counting erases automorphisms

**Stellar baseline.**
- [Lean] `Experiments.CaseTyped.ContextualSufficiencyFull.splitKernelCoarser` (`splitKernelCoarser_holds`): the split identity and the swap of `2` have "equally many classes against every test of `ClosedTestClass`".
- That this holds "in any context" is [hand].
- Why: shadows identify alternatives (plan l. 120: "Alternatives are not told apart"), and co-points must be exhaustive.

**(G):** [not found]. [hypothesis] Weighted tests could separate them: a co-point accepting both values with different weights changes the real measurement.

**(L): distinguished, not witnessed** [published + hand].
- [hand] The identity and the swap of the booleans are distinct designs, so Thm. 2 separates them, with a partial Opp_c test that accepts one branch.
- *No witnessed equivalence.* Sironi's identity type has "only one canonical term" (LE A1.4).

**(R): distinguished, not witnessed** [hand]. The two are different functions. In a tripos or a 1-topos, equality is a proposition, so there are no witnessed equivalences.

**(N):** [not found].

**(C): obtained; the swap is an identification** [published].
- CH3 p. 3: "Every equivalence E between A and B gives rise to the V_x(A, B, E) type whose x-faces are A and B"; "The Kan universes U_j^Kan are both Kan and univalent".
- CH1 abstract: "An identification witnesses that two types or elements are explicitly interchangeable in all contexts by an explicit transport, or coercion, operation."
- *Supplied:* dimension names, the V-type former, Kan operations.
- *Derived:* univalence.
- [hand] Transport along the swap's line sends true to false, so it is not reflexivity. The observation that tells them apart returns a value; it does not count.

**(S): symmetries are data** [published].
- CF23 p. 6 (LE): "We often refer to morphisms in groupoids as symmetries".
- *Counts must divide by symmetry groups.* CF24 abstract: "counts witnesses … divided by the cardinal of a group of positive symmetries". CF24 p. 9 (LE): "It is tempting to count symmetry classes in S, however … it is not what the weighted relational model counts".

### Row 6. Higher structure is supplied

**Stellar baseline.**
- [Lean] `Experiments.CaseTyped.CentralComparison` (`centralComparison_decode`, `centralComparison_reconstruction`, proved in `CentralComparisonProofs`): "the supplied central tables, checked, decoded as a strict finite 2-groupoid with a strict action on groupoids".

**(G):** [not found]: the categories are 1-categorical.

**(L): strictness instead of coherence** [published]. LS p. 39: "we make the choice of the strict, but partial operations : an equality is nicer than an isomorphism". Locativity strictifies.

**(R):** [not found] in the 1-categorical texts read.

**(N): a coherence of three closure arrangements, derived** [published; analogy only].
- IN Thm. 56 (p. 37), "Two-out-of-three coherence": "The three iterated ternary constructions have the same pairwise intersection".
- It is derived from the ternary measurement. It is not higher-dimensional.

**(C): coherence derived from computation; the interval supplied** [published].
- *Supplied:*
  - the interval: "Our programs are parametrized by dimension names x, y, … ranging over an abstract interval" (CH3 p. 1);
  - coherence as a demand: "We also demand that pretypes and their elements have coherent aspects" (CH2 p. 8).
- *Derived:* types are "cubical and equally Kan" (CH2 Def. 18), and this is proved type by type from the operational semantics, e.g. "Kan bool pretype [Ψ] is Kan" (CH2 p. 17).
- *UE.* The fibration structure is data: "A fibration is a type Γ ⊢ A equipped with a global section ⊢ α : Fib(A)" (p. 6). Closure under type formers (Thm. 4) is derived from Orton–Pitts axioms, which supply an interval with connections, Cof, and "a dependent right adjoint to the exponential functor (I → −)" (p. 2).

**(S): two-dimensional, with coherence derived** [published].
- Thin is a bicategory (CF23 Thm. 2). The ! comonad satisfies "the additional coherence laws for a pseudomonad" (CF23 p. 11, Prop. 4).
- The tower stops: "Thin(A) is locally discrete, i.e. all 2-cells are identities" (Prop. 3, in LE).
- *Supplied:* groupoids.
- *Derived:* coherence, from pullbacks.

### Row 7. Unrestricted tests against finite evidence (record only)

**(G): equivalence testable on a generating set, by linearity** [published].
- GoI5 Thm. 5 (p. 14), the Ethic lemma: "If α(I_A) = β(I_B), one can replace in (31) ∀d ∈ ∼A with ∀d ∈ E, where E is any ethics for ∼A". The proof uses real-linear combinations of projects.
- LS §4.3 (p. 39) seeks "complete ethics for the connectives & and ⊕".

**(L): internal completeness; finite tests only when linear** [published].
- BT p. 19: internal completeness describes behaviours "without using the orthogonality".
- The positive case needs "linear and deterministic" designs (Thm. 2.19), and p. 20 says "this is no more true with nonlinear designs".
- *Finiteness.*
  - In MALL, "one can always assume that the countermodel M is finite" (p. 2).
  - With contraction, "we cannot anymore assume the finiteness of models, since they are not sufficient to refute infinite proof attempts" (p. 3).

**(R): adequacy** [published].
- KR Thm. 3 (p. 5): "if A is a closed formula and ⊢ t : A is provable, then t ⊩ A", for every pole.
- KR Thm. 12: the recurrence axiom is not realized.
- MQ Thm. 4.13: the forcing triposes are exactly those where "The separator S ⊆ A is finitely generated and t^A ∈ S".

**(N):** [not found].

**(C): typing is undecidable** [published]. CH3 p. 1: "programs do not have unique types, nor are typing judgments decidable".

**(S):** [not found].

## 2. Per row: intrinsic, or specific to stellar resolution

**Row 1. The need for a two-party locality discipline looks intrinsic.**
- *No column derives compositionality from interaction alone.* Each supplies a rule on who may meet whom:
  - IG: no point in three carriers;
  - ludics: a locus in at most two bases;
  - realizability: binary application;
  - CF: two-sided spans.
- *The published failure without the rule has the stellar shape* [analogy]. IG-M's counterexample is three graphs on one shared vertex; Φ1 = `[+c]`, Φ2 = Φ3 = `[−c]` is three constellations at one location.
- *A second layer is also intrinsic:* even with associative execution, one-sided closed type products need not associate (IN Example 27). Two-sided "middle" types are needed.
- *Specific to stellar resolution:*
  - Linking by unification makes "the same location" semantic, an overlap of instance sets (IG-G p. 41 states this equivalence for flows). Competition therefore arises without shared names.
  - ES2022's execution consumes the providing ray. BT's associativity with contraction suggests that one provider with many callers is enough. [hypothesis]
- *Published versus Lean.* LPS's Remark 40 counts transcendental syntax among models "induced by a linear realisability situation", which presupposes associative execution. [Lean] `associativity_fails` shows that the printed ES2022 execution does not supply it.

**Row 2. That a congruence needs either a cocycle or no compression looks intrinsic.**
- Congruent observational equivalence is obtained in two published ways:
  - an exact real-valued measurement with the trefoil, which IN derives from associativity (G, N);
  - testing against all partial tests, where the equivalence collapses to identity (ludics separation).
- *Specific to stellar resolution:*
  - the threshold "exactly one class", which is not additive under execution;
  - the exhaustive test class.
- #572 (direct-test kernels are no congruence) and #574 (only the sharing, i.e. identity, survives cuts) match these two published horns. [analogy]

**Row 3. The no-2^N part is intrinsic; the parity part is specific.**
- *Intrinsic.* Lawvere's diagonal is substrate-independent (DG §3.2; plan l. 694). Every framework that has 2^N has objects not enumerated by N through total arrows:
  - PER-classes of codes, with partial application (R);
  - infinite designs (L);
  - groupoid families (S).
- *Specific.* Parity fails only for case-defined arrows (one input leaf per star, no internal sites). The substrate itself recurses (2+2), and M^rec recurses with supplied internal sites and SCT.
- *Only realizability derives recursion*: Y from S and K. It does so only because its application is untyped, duplicating and partial.

**Row 4. Not intrinsic.**
- *Two published routes avoid the trilemma:*
  - a supplied success token: the ludics daimon, GoI5's daimons, IG's wagers, Krivine's non-proof-like realizers. Behaviours are then never empty, and logical emptiness becomes a separate predicate (winning, proof-like, the separator);
  - a supplied external carrier: assemblies, triposes, cubical assemblies, CHTT's empty PER.
- *The trilemma's root is stellar-specific:* the empty interaction yields zero classes, and `⊥1` wants exactly one.
- *IG's pole meets the same zero.* (0, ∅) ⊥ (0, ∅) fails there [hand], and IG fixes it with the wager.
- *What looks intrinsic* [hypothesis]: interaction alone does not certify emptiness. Every column that has empty types gets them from a token or from an external carrier.

**Row 5. Witnessed equivalence looks intrinsically supplied.**
- Where automorphisms are data, the data are supplied: CF's groupoids, CHTT's interval with V-types.
- Separation without witnesses needs value-returning or partial observations: ludics' Opp_c, realizability's functions.
- CF24 states that counting classes is not even the right count.
- *Specific to stellar resolution:* exhaustive co-points, and shadows that merge alternatives.

**Row 6. Paths are supplied everywhere; coherence is derived in two columns.**
- Coherence is derived from a universal property (CF's pullbacks) or from computation over a supplied interval (C).
- *Specific to stellar resolution:* H8 supplies the laws as well as the cells, which is more than the published routes need.

**Row 7.** Finite evidence suffices only in the linear or adequacy-proved cases:
- GoI's ethics, by linearity;
- MALL's finite countermodels;
- Krivine's adequacy, from derivations.

Contraction, and unrestricted induction (KR Thm. 12), break it.

## 3. Mechanisms the cells suggest, each with its cost

**M1. Two-party located execution, with renaming apart.**
- *Content:* at most two constellations per ray location, as LS Def. 8 has it, or no closed instance in three carriers, as IG-G Thm. 24 has it with the counting measure on B(Σ). Composition runs after delocation.
- *Gives:* associativity [published elsewhere]. It extends `LinearAssociativity` [Lean] from behaviours to execution [hypothesis].
- *Cost:*
  - it excludes ES2022's competition, Fig. 32;
  - located universes are needed (#290–#294);
  - delocation becomes an explicit operation.

**M2. One provider, many callers** [hypothesis, from BT Thm. 1.12].
- *Content:* a ray location is provided once and the provider is replicated, instead of strict linearity.
- *Cost:* the providing star is no longer consumed, so ES2022's Ex changes, and duplication needs its own semantics (row 3).

**M3. A quantitative pole with a cocycle measurement.**
- *Content:* a real measurement on diagram classes, compared exactly, with orthogonality "∉ {0, ∞}" as in IG-M Def. 20.
- *Gives, given M1:*
  - the trefoil, derived as in IN Prop. 12 [published];
  - [hypothesis], by transfer from IG:
    - the adjunction;
    - a congruent observational equivalence (IG-G p. 8);
    - the blank star as a wager (row 4);
    - weighted tests that separate the identity from the swap (row 5).
- *Given M1, the measurement is free.* By IN Prop. 12, once execution associates, any real p gives a trefoil measurement M(a, b) = p(ab) − p(a) − p(b) [published]. So the only extra choice is p.
- *Cost:*
  - It replaces the calibrated `⊥1`, so the C3 results would have to be redone.
  - Which p, if any, reproduces `⊥1`'s verdicts on M1's fragment is [hypothesis], testable there. IG-M Prop. 13's count of alternating cycles is the published model.

**M4. A daimon with partial tests** [published package, LS].
- *Supplied:* a success token in every positive type, and partial anti-designs.
- *Derived in ludics:* separation and the closure principle (LS Thms. 2 and 5).
- *For stellar resolution* [hypothesis]: these would replace GC's supplied (B2), and the trilemma would dissolve.
- *Cost:*
  - every type is inhabited, so proofhood is a separate predicate;
  - the full congruence is identity, with no compression.

**M5. Two-sided types** (IN §6). Types are tested by left and right contexts, which gives associative type products and residuals. *Cost:* a ternary measurement, and types become pairs of profiles.

**M6. Objects with non-generated points, plus partiality.**
- *Content:* promote a behaviour such as ⟦⊢ N^⊥, 2⟧ to an object, with membership tested against all tests, as in (R) and (L), and let execution diverge (infinitely many classes).
- *Gives:* an escape from Lawvere through DG's own listed exits.
- *Recursion:* via template reuse, which the substrate already has, certified by SCT or by a meaning explanation.
- *Cost:* membership and equality become undecidable (CH3 p. 1), and there is no `decide` at N.

**M7. A supplied path structure, with derived laws.**
- *Content:* an interval sort with Kan composition as stars (C), or groupoid-valued sites with thinness (S). The H8 laws are then derived, not tabulated.
- *Cost:*
  - a new primitive and dimension substitution on constellations;
  - a proof of the Kan property for each former;
  - counts weighted by automorphism groups.

**Changing substrate instead.** IG graphings over B(Σ) already contain first-order unification as flows (IG-G Defs. 69–70, Thm. 71), with associativity and the trefoil proved.
- *Cost:* flows are binary (u ⇜ t), whereas stars are n-ary; and the GoI execution formula replaces diagram counting.
- [hypothesis] Stellar resolution under M1 and M3 is a linear realisability situation, so IN's and LPS's theorems would apply to it directly.

**The D3 bridge, stated falsifiably** [hypothesis].
- *Content:* on located constellations where no ray location meets three constellations, (Φ, Ψ) ↦ Ex(Φ ⊎ Ψ) is associative wherever both sides have finitely many classes, up to the library's equality.
- *If it holds:* with p any real function, such as the logarithm of the class count, the fragment is an IN Def. 11 situation, partial as in IG-M Def. 24. Then IN Thm. 21 (types as nucleus points) and Prop. 36 (associative middle products) apply.
- *Refuted by:* three located constellations whose two bracketings differ. The printed calculus is already refuted ([Lean] `associativity_fails`).

**Strongest candidate:** M1, completed by M4 (the ludics package).
- *Why M1 is the linchpin.* Given associative execution:
  - any real p yields the trefoil (IN Prop. 12);
  - in IG's construction, the trefoil yields a congruent observational equivalence (IG-G p. 8). Its transfer to IN's weighted orthogonality, and to stellar resolution, is [hypothesis];
  - IN's type calculus applies.
- *Two supplied items:* a two-party locus rule, and a daimon with partial tests.
- *Four derived results:*
  - associativity without totality;
  - separation;
  - the closure principle;
  - inhabited behaviours.

  These hold in ludics [published]. Transferred to stellar resolution they would address rows 1, 2, 4 and the separating half of row 5 at once [hypothesis].
- *Cost:* proofhood becomes a predicate, and nothing is compressed.

## 4. Sources read

Full text, with the sections actually used:
- Seiller, "Interaction graphs: multiplicatives", arXiv:1205.6558v1: https://arxiv.org/pdf/1205.6558 (§§1–3, Prop. 12–Def. 29).
- Seiller, "Interaction graphs: graphings", arXiv:1405.6331: https://arxiv.org/pdf/1405.6331 (pp. 2–8, 18–28, 40–45).
- Seiller, "Interaction graphs: full linear logic", arXiv:1504.04152: https://arxiv.org/pdf/1504.04152 (pp. 1–8).
- Girard, "Geometry of interaction V", copy dated 17 Dec 2009: https://girard.perso.math.cnrs.fr/GdI5.1.pdf (pp. 3–17).
- Girard, "Locus Solum": https://girard.perso.math.cnrs.fr/0.pdf. The text layer is unreadable, so I read rendered pp. 1–2, 8, 16, 25–26, 29–31, 39 and 67.
- Basaldella, Terui, "On the meaning of logical completeness", arXiv:1011.1625: https://arxiv.org/pdf/1011.1625 (pp. 1–3, 9, 15, 18–24).
- Krivine, "Realizability in classical logic" (Luminy 2004, revised 2005): https://www.irif.fr/~krivine/articles/Luminy04.pdf (pp. 1–11).
- Miquel, "Implicative algebras", arXiv:1802.00528: https://arxiv.org/pdf/1802.00528 (Defs. 2.1, 2.28, 3.1; Fact 2.36, rendered p. 20; Thms. 4.11, 4.13).
- Bauer, PhD thesis (CMU 2000): https://www.andrej.com/assets/papers/thesis.pdf (pp. 24, 38–52, 108).
- van Oosten, "Realizability: a historical essay": https://webspace.science.uu.nl/~ooste110/realizability/history.pdf (skimmed; nothing quoted).
- Gastaldi, Jarvis, Seiller, Terilla, "A calculus of types in Isbell nuclei", arXiv:2606.03369v2: https://arxiv.org/pdf/2606.03369 (§§1, 3–6, Thm. 56).
- Lucquin, Pellissier, Seiller, "Linear realisability and implicative algebras", arXiv:2602.06576v1: https://arxiv.org/pdf/2602.06576 (whole).
- Angiuli, Harper, Wilson, CHTT I, arXiv:1604.08873: https://arxiv.org/pdf/1604.08873 (abstract, intro).
- Angiuli, Harper, CHTT II, arXiv:1606.09638: https://arxiv.org/pdf/1606.09638 (§3, pp. 8–22).
- Angiuli, Favonia, Harper, CHTT III, arXiv:1712.01800: https://arxiv.org/pdf/1712.01800 (pp. 1–5, 12).
- Uemura, "Cubical assemblies…", arXiv:1803.06649v3: https://arxiv.org/pdf/1803.06649 (§§1–3, 5).
- Clairambault, Forest, arXiv:2301.11860 and arXiv:2401.17483: https://arxiv.org/pdf/2301.11860 and https://arxiv.org/pdf/2401.17483. I re-read the passages on associativity, closure and fixpoints; other quotes come from LE.

Not read:
- Terui, "Computational ludics", TCS 412 (2011). The author's link https://www.kurims.kyoto-u.ac.jp/~terui/cludics.pdf returns 404, no archived PDF exists, and the publisher's open copy refused automated access.
- Hyland, "The effective topos" (1982).
- GJST's companion arXiv:2601.07900, and their 2025 preprint cited as LPS [8].
- IG additives; Girard's GoI I–IV.
