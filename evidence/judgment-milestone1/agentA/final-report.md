# Agent A2 final report (contextual adequacy), relayed from the transcript; model output, not user text

# A2 report: contextual adequacy and open objects (R1, R5)

This is milestone 1 of "From interaction to mathematical judgment" (#58, C3). I worked read-only: no Lean, no git or GitHub writes, nothing run in the checkout.

**Labels**
- **[reading: read]:** I read it in the source this session. Pages are printed pages, or "PDF p." for arXiv texts; "statement only" means I read the statement but not the proof.
- **[secondhand: via X]:** I know it only through X.
- **[Lean main]:** a declaration on `main` at c00059e. "Statement read" means I read it in the d2-reading worktree.
- Repository statuses ([hand: checked] and so on) are quoted as recorded.
- **[hand: A2, unchecked]:** my own argument in this report. Nobody has checked it.
- **[hypothesis], [analogy]:** what they say.

## 0. In brief

1. **One template across the literature.**
   - Every framework I read states adequacy the same way: soundness ("contextuality") plus completeness ("discrimination"), relative to an observation and a class of contexts (Mazza 2009, §4.3, p. 42).
   - Strict structure then comes for free in the observational quotient (HO Prop 3.1, p. 319; IG-A Prop 91, p. 35).
   - What each framework needs first is that observational equivalence be a **congruence**. Each gets it from an associative composition (Ludics' closure principle, LS p. 25; BT Lemma 2.8) or from an adjunction (IG-A Prop 86), with observables closed under precomposition (HO Def 3.1).
   - For us, B1.5's positive half and D1's coherence therefore both rest on B1.4.
2. **Typed pass/fail testing is degenerate.**
   - In any biorthogonal type, every member passes every test of the type's orthogonal. So contextual equivalence relative to the type's own tests is total on the type.
   - A non-trivial identity inside a type always uses a richer observation: Ludics disputes (LS Ex. 5, p. 32) or the IG measurement (IG-A Def 66, p. 26). In game semantics, types are not defined by their tests at all.
3. **Separation needs linearity.**
   - "A design is determined by its orthogonal" is LS Thm 2 (p. 26), for affine designs.
   - It fails once contraction is admitted (BT Remark 2.4, p. 14).
   - M2.9 is the stellar analogue, up to `~E`, inside the H3 universe.
4. **Comprehension is not native.** In the one interaction model of dependent types I read (AJV), comprehension fails (Thm 4, p. 8). It is adjoined by a formal construction of context games (Thm 5). Reindexing, by contrast, is strict, because families are functions on strategies (Thm 3, p. 7).
5. **The repository already has a positive half of B1.5, in the localised model.**
   - M2.9, together with O4's soundness, gives a sound and complete compact interface: the pair (star partition, class partition).
   - Its scope: the sign-tested sector, R00's pole, all tests of the universe.
   - The negative half (#281, #70) is in SourceStellar and at the level of equations, not in the localised model.
6. **A precision on "generated tests" in R00** [hand: A2, unchecked; built on Lean main statements]. Which tests are admitted decides the minimal interface:
   - **Witness-partition tests and the sign test** see only the class partition. On Lin that is exactly the forgetful map F.
   - **The discrete colour tests `placedTest Θ c`** also see what each star holds. So they see groupings, by acceptance by failure.
   - **Only tests of the whole universe** see where lone leaves (atomic weakenings) are attached.
   - The middle level is not a congruence for cut, and the context lemma fails at positive degree. A concrete witness is in T1.
7. **R01.** Girard's generated tests are blind to groupings, but only in the degenerate sense of point 2: every fibre-mate is a design. With disputes as the observation, the same tests see everything.
8. **D1.** In my reading, its first open theorem-or-counterexample is the semantic substitution lemma (closure principle) for arbitrary members over flip-closed located bases. It is the adjunction that D3 asks for.

## 1. The frameworks, against R1–R5

### 1.1 Game semantics: Hyland–Ong (HO, *Inf. Comput.* 163, 2000), AJM (arXiv 1311.6125), AJ94 (arXiv 1311.6057), AJV (arXiv 1508.05023)

| | What it provides, and under which hypotheses | Status | Source |
|---|---|---|---|
| R1 | **Contexts:** PCF program contexts C[−] of program type; observation C[M]⇓n (AJM p. 40).<br>**Model tests:** all strategies α: A → Σ, giving the intrinsic preorder (AJM §4.1); or HO's observables R_f = {a ∣ a;f⇓} (HO §6, p. 356).<br>**In general:** observables O_A ⊆ P(C(I,A)) closed under f* (HO Def 3.1, p. 315), with the induced preorder on homsets (p. 318).<br>**Theorems:**<br>• intensional full abstraction: every compact strategy is definable (AJM Thm 3.23);<br>• full abstraction of the quotient (AJM Thm 4.15; HO Thm 7.2, p. 375);<br>• context lemma: applicative tests suffice (HO Thm 6.1, p. 356, whose hard direction uses definability, p. 357; AJM Cor 4.16, "intrinsic = pointwise", p. 35);<br>• universality (AJM Thm 5.8, statement only).<br>The bridge between model tests and syntactic contexts is definability. AJM p. 2: failures of full abstraction are "calibrated in terms of definability". | proved | HO pp. 315–318, 356–357, 375; AJM PDF pp. 2, 34–35, 40–41, 47 [reading: read] |
| | **AJ94:** atoms are variable types, functors on games and embeddings; a strategy is uniform when it is natural in the atoms (p. 24, statement only). Thm 1 (pp. 5, 32): every MLL+MIX proof net denotes a uniform, history-free, winning strategy, and every such strategy is the denotation of a unique cut-free proof net. The contexts are instantiations of the atoms. | proved | AJ94 PDF pp. 5, 24, 32 [reading: read] |
| R2 | **Composition** is parallel composition plus hiding, and associative (HO Prop 5.1, p. 344, statement only; AJM Prop 2.9: G is a category, with strategies up to ≈).<br>The observational preorder is a precongruence because observables are closed under precomposition. The quotient inherits the symmetric monoidal closed and cartesian closed structure (HO pp. 318–319, Prop 3.1); see also AJM's Congruence Lemma 4.8 (statement only).<br>**Equality:** ≈ intensionally; the kernel of ≲ extensionally. | proved | as above |
| R3 | Dependent games form a strict indexed ccc, but it fails the comprehension axiom (AJV Thm 4, p. 8): there are no additive Σ-types.<br>Context games, i.e. lists of mutually dependent games (Def 11), give a CwF (Thm 5, p. 9). Comprehension is adjoined formally, like the syntactic category of contexts. | proved | AJV PDF pp. 7–9 [reading: read] |
| R4 | **Families:** a game depending on A is a continuous map from strategies on A to subgames of a fixed game; Π-games (Def 10, p. 6).<br>**Reindexing** is precomposition and strict (Thm 3, p. 7).<br>**Types:** 1, Σ and Π with β and η (Thm 6); Id with its I, E and β rules (Thm 7).<br>**Completeness:** the abstract claims full and faithful completeness without Id, and with one strictly positive Id. | Thms 3–7 proved; completeness claimed in the abstract (proof not read) | AJV PDF pp. 1, 6–10 |
| R5 | Identity is the kernel of the observational preorder; full abstraction equates it with contextual equivalence.<br>AJV's Id-types: UIP holds (Thm 10) and function extensionality is refuted (Thm 9). No higher structure. | proved | HO p. 318; AJV PDF p. 11 (statements only) |
| D3 | **Associative operation:** yes. **Measurement:** convergence, or a value at a ground type, pulled back along maps. **Closure:** none needed (types are games); AJ94's uniformity is closure under instantiation. | | |

### 1.2 Ludics: Girard's *Locus Solum* (LS), Curien's Part II (C2, arXiv cs/0501039), Fouqueré–Quatrini (FQ, LMCS 9(4:6)), Basaldella–Terui (BT, LMCS 6(4:11))

| | What it provides, and under which hypotheses | Status | Source |
|---|---|---|---|
| R1 | **Open object:** a design on a base Ξ ⊢ Λ; the loci are its interface. **Contexts:** families of anti-designs on the anti-bases. **Observation:** the normal form is the daimon (LS Def 17, p. 25). All anti-designs are tests.<br>**Separation** (LS Thm 2, p. 26): the precedence relation D ≼ D′ ⇔ D^⊥ ⊆ D′^⊥ (Def 18) is a partial order, characterised syntactically ("more defined than"). The separating anti-designs Opp_c are finite slices built from one chronicle (Def 19, and the proof).<br>**Closure principle** = separation + associativity (LS p. 25; C2 Ex. 4.20, p. 42): [[φ,ψ]] is the unique φ′ with [[φ′,ψ′]] = [[φ,{ψ,ψ′}]] for all ψ′. The normal form is a complete interface for all later contexts.<br>**BT:** contexts of behaviours x₁:P₁, …, xₙ:Pₙ act as typing environments, with entailment by substituting every Kᵢ ∈ Pᵢ^⊥ (Def 2.7, p. 15). The closure principle becomes a substitution lemma (Lemma 2.8), derived from associativity (Thm 1.12, p. 9, statement only).<br>**Hypothesis: linearity.** The proof of separation uses affinity (C2 Remark 4.15, p. 40). With contraction, separation fails even for deterministic designs (BT Remark 2.4, p. 14). | proved (LS, BT); C2 sketches proofs | LS pp. 25–26; C2 pp. 36, 39–40, 42; BT pp. 9, 14–15 [reading: read] |
| R2 | Normalisation of cut-nets is associative: [[ [[φ,Ψ₁]], Ψ₂ ]] = [[φ, Ψ₁ ∪ Ψ₂]] when φ and Ψ₁ ∪ Ψ₂ form a net. This is a **literal** equality of designs (C2 Thm 4.16; BT Thm 1.12). Stability: C2 Thm 4.13. | proved | C2 pp. 39–40 |
| R3 | Loci and delocation (C2 Ex. 5.14–5.15, p. 46).<br>Internal completeness, i.e. connectives without the biorthogonal (C2 Remark 5.11 and Prop 5.10, p. 44; BT Thm 2.17 and Remark 2.18, p. 19).<br>No categorical comprehension. | proved | |
| R4 | Quantifiers as intersections and unions of behaviours. Girard's full completeness for polarised MALL with quantifiers needs behaviours with partial equivalence relations, "to cope with the uniform, or parametric nature of proofs". | claimed in expositions; LS's proof not read | C2 p. 45; FQ p. 3, fn. 1 [secondhand: via C2 and FQ] |
| R5 | **Untyped identity:** a design is its orthogonal (separation).<br>**Typed identity in G:** incarnation (LS Thm 8 and Def 21, p. 31). D and E are equivalent in G iff they have equal incarnations, and \|D\|_G = \|D′\|_G iff the disputes against every E ∈ G^⊥ are equal (LS Ex. 5, p. 32). The observation is the **dispute**, not convergence.<br>Incarnation is contravariant (LS (36)). \|G&H\| ≅ \|G\| × \|H\| for disjoint G and H (C2 Prop 5.8, p. 44).<br>FQ compute the incarnation of E^⊥⊥ from E's visitable paths (Prop 5.17, p. 32). | proved (Ex. 5 is an exercise) | LS pp. 31–32; C2 pp. 42–44; FQ p. 32 |
| D3 | **Associative operation:** yes, literally. **Measurement:** convergence, refined by disputes. **Closure:** biorthogonal behaviours; internal completeness removes the need for it at the connectives. | | |

### 1.3 Geometry of interaction: Seiller's IG-M (arXiv 1205.6558v1) and IG-A (arXiv 1205.6557v5); Haghverdi–Scott (HS, *MSCS*)

| | What it provides, and under which hypotheses | Status | Source |
|---|---|---|---|
| R1 | **Open object:** a project (a, A) on a carrier V. **Contexts:** projects on the same carrier, and execution :: on shared vertices. **Observation:** the measurement ⟪F,G⟫ of alternating 1-circuits, valued in ℝ≥0 ∪ {∞} (IG-M Def 14, p. 9).<br>**Typed observational equivalence:** a ≅_A b iff ⟪a,c⟫ = ⟪b,c⟫ for every c ∈ A^⊥ (IG-A Def 66, p. 26).<br>On E^⊥, ≅ is decided by the generators E alone (Lemma 68). Its proof uses sums and real scalings of projects, i.e. a linear measurement.<br>No separation or full-abstraction theorem in what I read. | proved | IG-M p. 9; IG-A p. 26 [reading: read] |
| R2 | **Associativity:** G₀::(G₁::G₂) = (G₀::G₁)::G₂ when V₀ ∩ V₁ ∩ V₂ = ∅ (IG-M Prop 12, p. 7). There is a counterexample when three graphs share a vertex (p. 8). In the category, composition is taken up to delocation (p. 8).<br>**Adjunction:** ⟪F, G ∪ H⟫ = ⟪F,G⟫ + ⟪F::G, H⟫ (Thm 15, p. 9).<br>**Congruence:** ≅ is a congruence, from ⟪f::g, c⟫ = ⟪f, g::c⟫, a consequence of the trefoil property (IG-A Prop 86, Cor 87–89, pp. 34–35).<br>**Soundness and cut invariance:** IG-M Thms 55 and 57 (p. 28). HS prove soundness, and invariance of the execution formula "under some restrictions" (abstract, p. 1). | proved | IG-M pp. 7–9, 27–28; IG-A pp. 34–35 |
| R3 | Carriers and delocation; no comprehension. | | |
| R4 | none in what I read | | |
| R5 | ≅_A, as above. The additives exist only up to it: & is a product up to ≅ (Prop 85). The quotient Cond is ∗-autonomous (Prop 91), and Behav has products and coproducts (Prop 93). | proved | IG-A pp. 34–35 |
| D3 | All three of D3's hypotheses, in their original setting: associativity under locativity, a measurement with the adjunction, and conducts. The congruence of observational equivalence is a corollary of the adjunction. | | |

### 1.4 Linear realisability: RST (arXiv 2411.17486), Beffara (*MFPS XXI*, preliminary version)

| | What it provides | Status | Source |
|---|---|---|---|
| R1 | **RST:**<br>• objects are nets with daimon links; a context is a net cut against the conclusions; S ⊥ T iff S :: T reduces to ✠₀ (Def 42);<br>• tests(A), built from switchings (Def 74);<br>• a testable cut-free net is correct iff it is orthogonal to tests(A₁) ∥ … ∥ tests(Aₙ) (Thm 76);<br>• every test proves A^⊥ (Thm 77), so ⟦Γ⟧ ⊆ tests^⊥ (Remark 81);<br>• adequacy over approximable bases (Thm 64); completeness (Thms 85, 88).<br>**Beffara:**<br>• processes with interfaces, i.e. sets of names; composition is (νx)(P∣Q) (Def 2.7);<br>• observation: no infinite internal reduction (Def 3.1);<br>• testing preorder: {P}^⊥ ⊆ {Q}^⊥ (Def 3.4). | proved | RST PDF pp. 10, 12–14 (Thm 88 statement only); Beffara pp. 6–7 [reading: read] |
| R2 | **RST:** cut elimination is confluent and strongly normalising (Props 21, 30; statements only). **Beffara:** composition is associative up to ≡ for pairwise disjoint interfaces (Prop 2.8). | proved | |
| R3–R4 | none | | |
| R5 | RST defines no observational equivalence, as far as I read. Beffara's testing preorder is untyped identity by all tests; behaviours are closed under reduction and bisimulation (Prop 3.5). | proved | |
| D3 | **Associative operation:** yes (up to ≡ in Beffara). **Measurement:** reaching ✠₀, or termination. **Closure:** biorthogonal types. | | |

### 1.5 Interaction nets: Mazza (LMCS 5(4:6), 2009)

These are the nearest precedent for open graph objects with port interfaces.

| | What it provides | Status | Source |
|---|---|---|---|
| R1 | **Open object:** a net with numbered free ports. **Contexts:** any net with enough ports, plugged in (Def 1.5, p. 8). **Tests:** one tree per port.<br>**Observation:** an *observable axiom*, a wire between **two** free ports (Defs 2.1, 2.4, pp. 17–19). This is a joint observation of two ports. Equivalences are taken over all contexts (Def 2.5).<br>**Theorems:**<br>• separation by tests (Thm 1.18, p. 13, cited from Mazza 2007);<br>• a net is observable iff some test solves it (Prop 2.22);<br>• full abstraction of edifices (Thm 4.14, p. 42; Thm 4.18, p. 44, statement only), with a test as the separating context. | proved | [reading: read] |
| R2 | strong confluence (Prop 1.8); edifices are contextual (Prop 3.20, p. 37) | proved | |
| R3–R4 | untyped | | |
| R5 | axiom-equivalence, characterised by edifices | proved | |

### 1.6 The source's own position (ES2022)

[reading: read, pp. 44–45]
- Def 5.3 makes a type a label with a *finite* set of tests.
- The text adds that testing must be "w.r.t. a specific class of objects (for instance the universe of proof-structures) so to prevent such tricks" (p. 45): the source itself restricts the admissible contexts.
- Lemma 5.2, invariance of orthogonality under execution, is the source's closure principle. It fails as printed (#194, #278, #291) and holds in located linear universes under ColourSeparated (#292).

## 2. Obstacles

- **O1. Typed pass/fail is degenerate.** Members of A = 𝒯^⊥ pass all of 𝒯 by definition. Any typed B1.5 statement must first name an observation richer than pass/fail: disputes, measurement, or class count. In our regimes the answer flips with the observation (T2).
- **O2. The class of contexts fixes the minimal interface, and not every class gives a congruence.**
  - HO needs observables closed under precomposition (Def 3.1).
  - In R00 the discrete colour tests are complete for "class partition plus star contents", but they are not closed under cut, and their equivalence is not a congruence (T1 (vi)).
- **O3. Congruence needs associativity or an adjunction.**
  - Ludics: separation + associativity (LS p. 25; BT Lemma 2.8).
  - IG: congruence from the trefoil property (IG-A Prop 86), with associativity only when no vertex is shared by three operands (IG-M Prop 12, counterexample p. 8).
  - ES2022's Thms 5.20–5.21 and Cor 5.22 fail through exactly this three-way competition for a ray (#282, #283).
  - So B1.5's congruences and D1's coherence are confined to the domains of B1.4's positive theorem: located, linear, apart sites.
- **O4. The normal form is not a sufficient interface under competition.**
  - Ground one-port no-go, Thm 4 (hand + script), even for ⊥¹.
  - O_L is not a function of Ex(X ⊎ Y) (#309, hand).
  - Freezing transfers O_L only one way (#320).
  - There is no closure principle outside the linear base.
- **O5. Separation needs linearity** (C2 Remark 4.15; BT Remark 2.4). Repetition is recovered only quantitatively [secondhand: via C2 p. 46]. M2.9 lives in the H3 universe, and Lemma A fails without H3 (foundational §2.7). Nothing we have covers reusable assumptions: exponentials, or PI⚓'s instantiation unions.
- **O6. Definability.** Full abstraction for a syntax needs the model's separating tests to be definable (AJM Thm 3.23; HO §6.3). For interaction combinators, tests suffice (Mazza Thm 1.18). In R00 they do not: the witness-partition tests cannot separate groupings or weakening attachment (T1). This resembles PCF's full-abstraction problem [analogy].
- **O7. Observations must first be well defined.** ⊥^R depends on the presentation (B1.6; #247's `roots_orthogonality_no_quotient_test`). Entry sets lose class multiplicity (#175 and its follow-ups).
- **O8. Open first-order variables need joint interfaces** (#70, #281, #75). The reverse common instance on actual output support is open. Mazza's observable is likewise a two-port connection [analogy].
- **O9. Comprehension is not native** (AJV Thm 4). Ludics' substitute is internal completeness. For constellations it is open (agent C's area).

**Not the obstacle: strictness itself.** Once a congruence exists, the quotient carries strict structure (HO Prop 3.1; IG-A Prop 91). AJV get strict reindexing by defining families on objects (Thm 3).

## 3. How the repository's results bear on this scope

### 3.1 The B1.5 work (#6, #7, and the five docs)

**Negative, established:**
- Per-port value sets do not decide joint solvability: #70, equation level, Lean.
- No interface that reads each ray on its own decides ES2022's ⊥¹, counting classes or on sets of entries: #281, `ContextualSharingCensus` and `PortwiseShape`, Lean.
- The normal form is not sufficient: ground one-port no-go, hand + script.
- Roots do not descend to the quotient: B1.6; #247, closed unmerged.

**Positive, established:**
- `~E` is a sound congruence in every context built from the model's operations: O4, `orthogonal_erasePlain_iff` and `orthogonal_context_iff` (with hMGU) [Lean main].
- M2.9 makes it complete on the sign-tested sector [Lean main, via #446].
- Joint external realisability is invariant under the choice of principal solution, and decides shared against independent support (#75; `externalPair_all_of_distinct_vars`, `externalPair_shared_iff`, Lean).
- Execution invariance holds in located linear universes under ColourSeparated (#292).
- OneAt tests reduce to smaller locations (#342).

**Open:**
- The positive half in SourceStellar, for ES2022's own observations.
- Restricted (admissible) contexts.
- Sectors beyond the sign-tested members ("beyond this sector, completeness stays open").
- Open-variable outputs.
- Multiplicity.

**What the negatives show.** An interface must:
- relate ports jointly (sharing);
- keep resource incidence, i.e. which star holds which ports (M2.9's case 1);
- not be the normal form when contexts compete for resources;
- rest on an observation fixed first.

**M2.9 against B1.5's contract** [derived]:
- interface I: the star and class partitions of the erased G-net;
- operation: union with a test, and the contexts of O4;
- admissible tests: all of `Universe L`;
- observation: R00's pole, a located ⊥¹ counting classes;
- minimality: relative to the forgetting maps (erasure, `pairPart`, contents), with matching negative tests `exists_test_of_starPartition` and `exists_test_of_pairPart`.

So B1.5's positive half holds there. It is not source-qualified: the localised model is "not ES2022 as printed".

### 3.2 The foundational phase

- **M2.9** is a separation theorem in LS's sense, up to `~E` [analogy]. Ludics' separation is literal. Ours erases padding and variable names, which no context can observe (`paddedVehicle_context_iff`, `not_separatesDefinable`).
- **Generated tests against all tests** (§3.4, §9.3): see §3.3 below and T1/T2.
- **The forgetful map F.**
  - On Lin, F is the observational quotient by witness-partition tests (T1 (i)).
  - Composition on fibres is not injective: typed contexts identify `~E`-distinct objects.
  - It is not onto: the groupings over a composite are not all generated by substitution. For the object-indexed family π ↦ fibre(π) = 𝒦(π)^⊥, this looks like a failure of comprehension [hypothesis; cf. AJV Thm 4].
- **I_cl.** Closing the tests changes no pass set. On designs, pass/fail equivalence is degenerate anyway (O1). The non-degenerate analogue, where the generators decide equivalence, is IG-A Lemma 68, and it needs a linear measurement.
- **Units are not observably definable.** The multiplicative report's O3: admissibility is not a behaviour (`admissible_biorthogonal_ne`, `not_exists_tests`). So the domain where composition has units is not cut out by tests, and coherent substitution in D1 presupposes a sector.

### 3.3 A precision on §3.4 [hand: A2, unchecked; every input is recorded]

- A.4(b)'s free-star route [hand: checked] separates any two sign-tested members that have equal class partitions but different star contents. It does so with `placedTest Θ c`, which is defined from the placement and a colouring, independently of the objects.
- Lin has no lone leaves, so fibre-mates always differ in contents. **Groupings are therefore visible to the discrete colour tests, through acceptance by failure** (the blank).
- What is blind to groupings is the family of witness-partition tests (`T_{W,c}` and `blank ⊎ T_{W,c}` on `DualWitFamily`) together with the sign test. On sign-tested members their verdicts depend only on the class partition (LinearTests.lean header; `frame_colourTree_singleClass`, `frame_colourTree_noClass`, `orthogonal_colourTreeTest_iff_split` [Lean main, statements read]).
- So §3.4's sentence is right if the discrete colour tests do not count as "generated", and the separator need not be the colour tree on tqPart.

## 4. Candidate statements and targets

### 4.1 The schema

**Data:**
- a sector S of constellations located at L (the sites are the ports);
- an interface I;
- a class 𝒞 of contexts, with an operation Φ ⊙ C (union, possibly followed by execution);
- an observation O: the pole's verdict, the class count, Ex up to presentation, the roots on presentations, or the unique class as a dispute.

**Properties:**
- **(A1) Soundness:** I(Φ) = I(Ψ) ⇒ ∀C, O(Φ⊙C) = O(Ψ⊙C).
- **(A2) Completeness:** the converse.
- **(A3) Congruence under cut:** sufficient conditions are 𝒞 closed under absorbing arrows (HO Def 3.1), plus associativity or an adjunction.
- **(A4) Context lemma:** product contexts suffice.
- **(A5) Typed form:** an observation richer than pass/fail against A^⊥.

B1.5 is (A1) with minimality given by (A2). D1 needs (A3), and (A4) if function types are read extensionally.

### 4.2 Targets

**T1: the test family fixes the interface in R00.**
- **Gates:** B1.5's positive half; the plan's first experiment; §9.3; D1 through (A3)–(A4).
- **Checkable now.**

*Setting:* Θ nonempty and apart; sign-tested members. Three test families:
- 𝒯_W = {`T_{W,c}`, `blank ⊎ T_{W,c}` : `DualWitFamily Θ W`, any c, any key bound N} ∪ {`signTest`};
- 𝒯_D = 𝒯_W ∪ {`placedTest Θ c`};
- 𝒰 = `Universe L`.

*Claims:*
1. (i) ≡_{𝒯_W} is equality of class partitions. On Lin it is equality of pairings, i.e. ker F.
2. (ii) ≡_{𝒯_D} is equality of class partitions and of star contents.
3. (iii) ≡_𝒰 is `~E` (M2.9).
4. (iv) On Lin, (ii) = (iii) ≠ (i) as soon as a fibre has two points.
5. (v) At positive degree, (ii) ≠ (iii). Witness at ⊢ X⊗X, X^⊥, X^⊥, Y, with leaves 0 and 1 under the ⊗, 2 and 3 the two X^⊥, and 4 the Y:
   - Φ₁ = [+0(x), −2(x), +4(y)] + [+1(z), −3(z)];
   - Φ₂ = [+0(x), −2(x)] + [+1(z), −3(z), +4(y)].
   - Both are G-nets, hence sign-tested (`GNet.signTested` [Lean main]). The dual witness family is {{0,1},{2},{3},{4}}, and both star partitions are trees with it.
   - They have the same classes and contents; only the lone leaf moves. M2.9's case-1 test with q₀ ∋ 1, 4 separates them.
6. (vi) Congruence for wired cut:
   - (iii) is a congruence (O4).
   - (i) is a congruence on Lin (F is a strict morphism, A.5).
   - (ii) is not. Cut leaf 4 against ρ = [−y′(u), +z(v), −z̄(v)] at ⊢ Y^⊥, Z, Z^⊥, a sign-tested member; the composites stay members by `signTested_wiredCut`. They have stars {0,2,z,z̄}, {1,3} and {0,2}, {1,3,z,z̄}. Their contents differ, so the colour test that colours {1,3} with l and splits the other pairs separates them.
7. (vii) Context lemma:
   - On Lin, tests that are unions of tests located on each formula suffice; the separators of (i) and (ii) are of this form.
   - At positive degree they do not. For the split (X⊗X, X^⊥, X^⊥ ∣ Y), a test located at {4} can only hang a pendant, with a fresh variable, on the star holding 4. So no product test separates Φ₁ and Φ₂.

*Evidence:*
- (i): `orthogonal_colourTreeTest_iff_split`, the frame lemmas and `exists_test_of_pairPart` [Lean main].
- (ii): `orthogonal_placedTest_iff` [Lean main] and the free-star lemma [hand: checked].
- (iii): Lean main.
- (v)–(vii): [hand: A2, unchecked]. What decides them is condition (e) for Φ₁, Φ₂ and ρ, and the computation of the two wired cuts. The phase's evidence scripts can do both, with no new formalisation.

*Falsifiers:*
- a 𝒯_W test that separates two members with the same class partition;
- a discrete colour test that separates two members with the same classes and contents;
- a product test that separates Φ₁ and Φ₂.

No novelty claimed: the invisibility of weakening attachment may be known in proof-net theory (cf. the units literature [analogy; not read]).

**T2: in R01, typed identity depends on the observation.**
- **Gates:** B1.5; §9.3 item 3 and §9.5 question 3; R5.
- **Checkable by hand from recorded lemmas.**

*Claims:*
- (a) Pass/fail against 𝔗(Γ) is total on Des(Γ), by definition.
- (b) Every R00 linear fibre-mate over a correct linking, with member signs and without padding, lies in Des(Γ):
  - it holds each leaf once and has k⊗ + 1 stars (B4);
  - its star partition is a tree with every switching partition (the fibre criterion and T3), and by Lemma B these are exactly the generated tests' star partitions;
  - typed wires solve each dual pair independently (the repaired Lemma T leaves dual pairs untouched).

  So the hypothesis holds, but only degenerately. Placing the fibre-mates in Des_cl(Γ) needs the same argument through (S1) and (S3)–(S7).
- (c) Take as observation the dispute: the unique class of Φ ⊎ G, up to isomorphism fixing G. Every star of Φ occurs in it (Lemma G), so dispute-equivalence is equality of the star and class partitions, and groupings are visible. Incarnation is trivial here, because MLL designs have no unvisited (additive) branches [analogy].
- (d) Open: are the typed instantiation tests 𝔗(Γ[v]) blind to groupings? L2 covers only the generic tests.

*Status and falsifiers:* (a)–(c) are [hand: A2, unchecked]. Each is refuted by one of:
- a fibre-mate outside Des(Γ);
- a design in Des(Γ) with a star outside the unique class;
- a typed test at some Γ[v] that splits a pair of fibre-mates.

**T3: the semantic substitution lemma.**
- **Gates:** D1 first; D3's adjunction; B1.4.
- **Needs Lean, or a counterexample.**

*Statement:* take a flip-closed located basis of the linear base that realises the atomic axioms (`oneRayBasis`). For all members P ∈ ⟦⊢A,Γ⟧ and Q ∈ ⟦⊢A^⊥,Δ⟧ such that P ⊎ K_A ⊎ Q is in the linear base and consumes both interfaces:

  Ex(P ⊎ K_A ⊎ Q) ∈ ⟦⊢Γ,Δ⟧.

Stronger, in BT Lemma 2.8's form: the converse membership criterion, i.e. internal completeness of ⅋.

*What is known:*
- True for derivation inputs (#324, #326, #330) and for correct linking inputs (#351).
- False for arbitrary members over a basis that is not flip-closed (#317, Lean).
- Open over flip-closed bases. The recorded gap is freezing without OneVariable, or a reduction of members to one-variable form.

*Why it is D1's first target:*
- It is the judgment-level coherence of substitution, stated as the contextual adequacy of the type as an interface.
- Ludics derives it from associativity (BT Thm 1.12), and IG from the adjunction (IG-M Thm 15). ES2022 would need Cor 5.22, which fails as printed (#283).

*Decided by:* a Lean proof, or a non-one-variable member over `oneRayBasis` whose execution against K_A leaves ⟦A⟧^⊥.

**T4: a calibration in the located semantics.**
- **Gate:** B1.5, paired with #281.
- **Small Lean.**

*Statement:* for linkings L₁ and L₂ of a nonempty ⊢Γ, with vehicles V₁ and V₂ at the leaf sites L,

  (∀τ ∈ 𝒰_L: OneAt L V₁ τ ↔ OneAt L V₂ τ) ⇔ L₁ and L₂ are equivalent under LinkEquiv.

Against #307's located switching tests alone, the equivalence is total on CorrectMLL linkings (#337).

*Sketch* [hand: A2, unchecked]:
- Soundness: presentation invariance and #348.
- Completeness: M2.9's case-1 test, transposed. One negative star on a pair of L₁ that is not a pair of L₂, and on one leaf of every other pair of L₂, with one-ray stars elsewhere. With V₂ it gives a tree, hence one class (#337). With V₁ it gives a double link, which leaves the linear base.

*Falsifiers:* a located τ that separates two LinkEquiv vehicles, or two non-equivalent linkings that no τ separates.

## 5. Sources

**Read this session:**
- *Game semantics:*
  - HO, *Inf. Comput.* 163, 2000, from Oxford's ORA: pp. 285–287, 315–319, 324–325, 356–357, 373–375; Prop 5.1 statement only.
  - AJM, arXiv 1311.6125: PDF pp. 1–3, 34–35, 40–41; statements at pp. 11, 37, 47.
  - AJ94, arXiv 1311.6057 (local copy): PDF pp. 5, 24, 32.
  - AJV, arXiv 1508.05023: PDF pp. 1, 6–9; statements at pp. 10–11.
- *Ludics:*
  - *Locus Solum*: pp. 25–26 from page images I rendered, and pp. 31–32 from page images an earlier phase rendered (the PDF's text layer is garbled).
  - Curien Part II: pp. 36, 39–40, 42–46.
  - Fouqueré–Quatrini, LMCS 9(4:6): pp. 1, 3, 32.
  - Basaldella–Terui, LMCS 6(4:11): pp. 1–2, 14–15, 19, 24; statement at p. 9.
- *Geometry of interaction:*
  - IG-M: pp. 7–9, 27–29.
  - IG-A: pp. 1, 26, 34–36.
  - HS: abstract and theorem list.
- *Interaction nets and realisability:*
  - Mazza, LMCS 5(4:6): pp. 1, 8, 13, 17–19, 26–27, 37, 42–44.
  - RST: PDF pp. 12–14, statements at pp. 6, 8, 10.
  - Beffara: pp. 1–2, 6–7.
- *The source:* ES2022, pp. 44–45.
- *Repository:*
  - the plan comment; #58; #6, #7, #20; #247;
  - the phase reports §§0–3, 6, 8–9 and A.4–A.6, A.12;
  - the multiplicative report's abstract, §§1, 6.3, 8.3 and 10, and its corrections note;
  - the five B1.5 docs; literature-first-post23-2026.md and references.md;
  - Lean statements in LinearTests, ColourTests, ErasedSeparation, GNets, VariableMembers, SignTestedCut, CellNetPartitions and PartitionOrthogonality.

**Secondhand:**
- LS's full completeness with PERs (via C2 p. 45 and FQ p. 3);
- Maurel's quantitative designs (via C2 p. 46);
- Mazza 2007's separation (via Mazza 2009, Thm 1.18);
- Milner's context lemma (via AJM p. 41).

**Unavailable:** nothing was refused.

**Not consulted:**
- Vákár's thesis; Yamada; Terui's *Computational Ludics*;
- Girard's GoI I–V; Seiller's IG papers on full linear logic and graphings beyond keyword searches;
- the Isbell-nuclei and implicative-algebra papers (agent R's scope);
- HO §8 (universality); the literature on proof nets with units.

## 6. Slips

- **A misreading, corrected.** I first took `DualWitFamily` to apply witness partitions in the opposite direction. Reading `SitePartition.DualWitFamily` and `Wit` in Lean corrected it before I used it.
- **Statement-only citations.** Several theorems are cited from their statement lines, located by searching the text, without reading the proofs. They are marked "statement only".
- **T1's witnesses are unchecked by script.** I checked conditions (a)–(e) by hand only.
- **Commands run inside download folders.** I ran `curl`, `pdfinfo` and `pdftotext` inside download folders. No interpreter ever ran there.
- **Where commands ran.** Every Bash command began with `cd` into `S/next-phase-2/agentA` or into the d2-reading worktree, and nothing ran in the checkout.
- **Files written.** Downloads are in `S/next-phase-2/agentA/dl-*` and `S/next-phase-2/agentA/render-ls`, my helper script is `S/next-phase-2/agentA/tools/pg.py`, and the fetched issue texts are in `S/next-phase-2/agentA/`.
