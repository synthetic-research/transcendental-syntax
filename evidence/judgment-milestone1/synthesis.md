**Milestone 1 of "From interaction to mathematical judgment": the synthesis of the four reports, my checks, and ranked targets for your choice of experiment**

All four reports are in: G (Girard's later TS and Ludics), R (realisability and orthogonality), C (categorical semantics of dependent types, and HoTT), A (contextual adequacy). I checked their load-bearing claims myself. Nothing has been implemented. §6 says where the files are.

**Labels.**
- (G), (R), (C), (A): the agent's reading of a source, at the page the agent gives.
- [quote checked]: I found the wording in the source text.
- [Lean main]: a declaration on `main` at c00059e whose statement I read.
- [computed]: my scripts in agent M's evaluator (validated against Lean in the foundational phase). Finite checks only.
- [hand: X]: a hand argument by X, marked checked or unchecked.
- [hypothesis]: what it says.

## 0. In brief

1. **One pattern runs through every source the agents read.** Wherever a construction reaches dependent types, its indexing layer comes from outside interaction. By indexing layer I mean the category of contexts, strict reindexing and comprehension. Interaction supplies only the fibres: types as biorthogonals, entailment, and the identity of realisers. The outside source differs by framework:
   - Set, for triposes (Miquel Thm 4.11) (R);
   - underlying sets, for assemblies (Uemura §5) (R);
   - closed syntactic instances, for meaning explanations (CHTT III Defs 23–25) (R);
   - formal context lists, for games (AJV Thms 4–5) (A, C);
   - a cartesian base under the linear fibres (Vákár) (C);
   - external index sets, in Ludics (LS Defs 42–44; Sironi) (G);
   - ZF, for Girard's second-order superego (ヲ pp. 39–40) (G) [quote checked].

   None of these sources derives the indexing layer from interaction. So the phase question is open in this literature, and we now know where.
2. **Strictness is not the obstacle by itself.** Once observational equivalence is a congruence, the quotient carries strict structure (HO Prop 3.1; IG-A Prop 91) (A). Our sign-tested sector already has this:
   - `gnetIso` makes the sign-tested arrows up to `~E` a ∗-polycategory with units;
   - M2.9 identifies `~E` with observational equivalence.

   This is C's composition of the two Lean main results; I checked it. What the sector lacks is a terminal object.
3. **The decisive gate is comprehension, which needs a context layer with copying and discarding.** *(Corrected after review 27: the earlier wording, "comprehension needs copying and discarding", suggested that every object must be copyable.)* Linear resources can sit beside such a layer, as in Vákár's Γ;Δ. The question is whether interaction can generate that layer internally. R00 is linear twice over:
   - H3 forbids reusing a star;
   - the finite-class condition forbids solvable cycles, so a term copied into two stars can never be recombined in one star (§3.3) [computed].

   In the sign-tested sector no object is terminal and there is no arrow X → X⊗X (C's argument from `defect_nonneg`; checked). Every precedent brings the copying in from outside: !-types, a cartesian base, pairing realisers, or formal context lists.
4. **A type's own tests cannot give a non-trivial identity by pass/fail.** Every member of A = 𝒯^⊥ passes all of 𝒯, so typed pass/fail equivalence is total. A and R found this independently. A non-trivial identity inside a type uses either tests outside the type, as M2.9 does, or a richer observation:
   - disputes (LS Ex. 5);
   - normal forms against the partial counter-designs (LS Def 47, Prop 16);
   - a measurement (IG-A Def 66).

   In R00 the class of admissible tests fixes the interface. The intermediate class is not a congruence: A's witness, now computed (§3.1).
5. **D3: the measurement is free; associativity, identities and indexing are not.**
   - With a coboundary measurement, the trefoil property is just associativity (GJST Prop 12). With canonical weights, ES2022's ⊥¹ and ⊥ᶠⁱⁿ become LPS orthogonalities with poles {1} and ℕ (R's argument; I checked the computation).
   - LPS's main theorem needs an identity element, and located models have none. So LPS's Remark 40 does not follow for TS as it stands. That remark says the types of transcendental syntax form a linear implicative algebra. LPS's introduction itself names "the existence of identity" as an assumption [quote checked].
6. **My recommendation: Target I (§4).** First the linear no-go for duplication, then the least departure from R00 that escapes it.

## 1. The comparison across R1–R5

| | What the sources provide, and under which hypotheses | Where we stand |
|---|---|---|
| **R1** open objects and contexts | **One template:** adequacy is soundness plus completeness, relative to an observation and a class of contexts (Mazza §4.3; HO; LS) (A).<br>**Separation:** LS Thm 2, for affine designs; Mazza Thm 1.18, for interaction combinators (A).<br>**The closure principle** is separation plus associativity (LS p. 25; BT Lemma 2.8) (A).<br>**Hypotheses:**<ul><li>linearity;</li><li>associativity or an adjunction;</li><li>observables closed under precomposition (HO Def 3.1).</li></ul> | **B1.5's positive half holds in the localised model** [derived: A; I agree]. M2.9 with O4 gives a sound and complete interface: the star and class partitions, for every test of the universe, on the sign-tested sector, under R00's pole. It is not source-qualified.<br>**The test class fixes the interface** (§3.1) |
| **R2** substitution | **Strict only for located, partial operations.** Total ones give only canonical isomorphisms (LS pp. 38–39 (G); ヲ p. 3, "n'obtient que des isomorphismes" [quote checked]).<br>**Execution is associative only when no location is shared by three operands.** This is IG-M Prop 12, with its counterexample [quote checked]. ES2022 Thm 5.20 cites Prop 12 but states the premise on variables [checked].<br>**Identities are delocations** (IG-M p. 16) (R).<br>**The coherence constructions** (Hofmann's (−)\*, the local universes' (−)!, natural models) presuppose a category of contexts with laws on the nose, and reindexing fixed by universal properties (C §2.2) | **Associativity:** `wiredCut_assoc`, at apart addresses, up to presentation.<br>**Units:** only on admissible arrows (`admissible_category`; `identity_law_fails_morphism`).<br>**On the sign-tested sector:** a ∗-polycategory with units on observational classes (`gnetIso` with M2.9) [Lean main].<br>**No reindexing of families:** `IndexedBehaviours` indexes by locations, not by points |
| **R3** comprehension | **Never native** in the sources read.<ul><li>Dependent games fail it; context lists adjoin it formally (AJV Thms 4–5) [Thm 4 quote checked].</li><li>Vákár ties it to !-types (Thm 11), and restricts dependency to intuitionistic types (p. 7) (C).</li><li>For constant types, comprehension is a cartesian product (CCD Remark 5) (C).</li><li>Realisability pairs realisers through a non-linear tracker (C, R).</li><li>TS and Ludics have none (G).</li></ul> | **No terminal object, and no arrow X → X⊗X.**<br>**No duplication in R00:** execution cannot output two separate copies of a star (§3.3) [hand sketch: mine, unchecked] |
| **R4** dependency | **Girard:**<ul><li>quantification "is a matter of propositional logic" (TS III p. 20);</li><li>first order is given at the usine level only (p. 14);</li><li>"holds pointwise but … the proofs do not proceed from a common design" (TS IV p. 19) [quotes checked].</li></ul>**Ludics:**<ul><li>∀ is an intersection over an external set (LS Defs 42–44);</li><li>Sironi gives Π and Σ over one variable (Props 9–11);</li><li>"first order in Ludics is still an open question" (Sironi p. 2) (G).</li></ul>**Realisability:** Π by uniform trackers over underlying sets (R, C) | **Theorem P is second order:** it quantifies over every instantiation, with reuse under control (H3 dropped in the instantiation unions).<br>**Nothing first-order or point-indexed** |
| **R5** identity | **Typed pass/fail is degenerate** (A, R).<br>**IG:** the type-relative ≅_A is a congruence, by the trefoil property (IG-A Prop 86) (A).<br>**Every source:** at most an extensional, proof-irrelevant identity by observation.<br>**Intensional Id** needs a stable choice of J.<br>**Univalence** needs Kan or cubical structure over a cartesian, topos-like base (C §1.7).<br>**Girard:** transport is "definitely faulty" beyond the linear case, and the proposed fix "rather sketchy" (TS III §5.6) [quotes checked] | **M2.9's `~E`:** an extensional, proof-irrelevant identity at a fixed placement, relative to every test of the universe.<br>**Not covered:** realisers outside the sign-tested sector, which include every point of an atom (O5) |

## 2. The obstacles

- **O1. The indexing layer is external** in every source read (§0, point 1).
- **O2. Comprehension needs duplication, and R00 is linear at both levels:**
  - stars, by H3;
  - the link graph, by the finite-class condition, which extends linearity to terms (§3.3).
- **O3. Separation needs linearity.**
  - LS Thm 2 is for affine designs.
  - BT Remark 2.4: "when the constraint of linearity is removed, this property no more holds", even for deterministic designs [quote checked].
  - M2.9 lives under H3.
  - So the observation that justifies identity and the copying that dependency needs pull in opposite directions.
  - The precedents trade one against the other:
    - quantitative or non-deterministic tests (Basaldella–Faggian; BT p. 28) (G);
    - coherence annotations on uses (Seiller's habilitation, PDF p. 183) (R);
    - a separate non-linear layer (Vákár; LPS Thm 52) (C, R).
- **O4. Associativity holds only under locality, units only on admissible arrows, and there is no identity element.**
  - LPS Thm 39 needs an id with Ex(id, p) = p for every p (R).
  - Seiller's habilitation reads TS as a realisability situation whose execution "is associative" (printed p. 181, per R) [quote checked]. That is a claim. As printed it fails (#282), and it holds on restricted domains: #341's, and apart sites.
- **O5. Points are scarce exactly where identity is proved.** [mine; it bears on C's T1 and R's T3]
  - A global point of Γ is a sign-tested member of ⊢ Γ.
  - These exist only when δ(Γ) ≥ 0 (`signTestedAt_nonneg` [Lean main]), so an atom has none.
  - The realisers of atoms come from `oneRayBasis` = {∅, [+s], [−s]}^⊥⊥, and they lie outside the sector where M2.9 holds.
  - So a point-indexed family must first fix its points: generalised points (the presheaf route), or realisers with a new identity theorem.
- **O6. The sources stop before an interaction-justified substitution law** (G) [quotes checked]:
  - first-order usage is skipped (TS III p. 14);
  - second-order explicit substitution is "bien pénible … je m'en dispense" (ヲ p. 37);
  - substitution among witnesses "n'a nullement besoin d'être internalisée" (ヲ p. 39);
  - Church–Rosser with invisible stars: "je n'ai pas vérifié les détails" (ヲ p. 7);
  - condition (20) is "sensible à la substitution" (ヲ p. 18).

## 3. My checks, corrections and one precision

### 3.1 What I checked
- **Quotes.** Every quotation above, and G's others (epidictics, the ordeals' converse, the battery of tests, the non-linear part of the context), appear in the extracted texts of TS III, TS IV, ヲ and the thesis. Page numbers are the agents'.
- **Rendered pages:** LS pp. 32 and 59, as rendered by G.
- **Statements read in the extracted texts:**
  - IG-M Prop 12 and its remark;
  - ES2022 Thm 5.20, and the thesis's §69.43;
  - AJV Thm 4;
  - BT Remark 2.4;
  - LPS Defs 10–11, Remark 40 and its introduction;
  - the passage in Seiller's habilitation.
- **Lean.** I looked up 39 declarations that the reports cite.
  - All are on main c00059e except one: A's `roots_orthogonality_no_quotient_test` comes from #247, which was closed unmerged. Main's result is `roots_depends_on_presentation`.
  - Statements read:
    - `defect`, `defect_nonneg` and `signTestedAt_nonneg`;
    - `placedTest`, `signTest`, `SignTested`, `placed` and `orthogonal_placedTest_iff`;
    - `gnetIso` and `netIsoPE`;
    - `orthogonal_context_iff` and `erasedEquivalent_iff_orthogonal`.
- **Issues.** I looked up the 29 issue and PR numbers the reports cite. Their titles fit the descriptions.
- **Hand.**
  - C's §3.5, from δ = n − 2(k⊗+1): checked.
  - R's coboundary computation: checked.
  - C's derivation of "G1 modulo observation" on the sign-tested sector: checked as a composition of the statements.
  - A's T1 (vii), that product tests do not separate Φ₁ and Φ₂: re-derived. At most one negative ray at leaf 4 can link. So a test located at {4} only hangs a solvable pendant on whichever star holds 4.
- **Computed.**
  - **A's T1 (v).**
    - Φ₁ and Φ₂ at ⊢ X⊗X, X^⊥, X^⊥, Y are G-nets.
    - They get equal verdicts on all 96 tests of 𝒯_D: T_{W,c} and blank ⊎ T_{W,c} for every c, and placedTest c for every c. The sign test is one of these.
    - M2.9's lone-leaf test separates them.
  - **(vi).**
    - ρ = [−y′(u), +z(v), −z̄(v)] is a G-net.
    - The two cuts are G-nets, and 16 colour tests separate them.
    - So 𝒯_D-equivalence is not a congruence for cut.
  - **A's T1 (i), (ii) and (iv)**, on every sequent over two atoms, up to commutativity, order and renaming of atoms:
    - all G-nets with up to 5 leaves: 14,743 nets, 73,527 pairs;
    - all linear G-nets with 6 leaves: 14,437 nets, 24,012 pairs.

    No exception:
    - 𝒯_W-equivalence is equality of class partitions.
    - 𝒯_D-equivalence is equality of class partitions and of star contents.
    - On the 6-leaf linear sector, all 3,655 fibre-mate pairs are invisible to 𝒯_W and separated by 𝒯_D.
    - At 5 leaves, the 1,042 pairs that differ only in where a lone leaf is attached are all invisible to 𝒯_D.
  - **The term-level cycle** of §3.3.

  So A's T1 is essentially settled. I suggest recording it as a B1.5 result rather than running it as the experiment.

### 3.2 Corrections, mine first
- **My plan said the groupings are "hypothesised invisible to the generated ones."**
  - In R01 that holds only degenerately: every fibre-mate is a design, and pass/fail cannot separate members of a type (A's T2 (a)–(b)) [hand: A, unchecked].
  - With disputes as the observation, the generated tests do see the groupings (T2 (c)).
  - In R00 the answer depends on the test class (§3.1).
- **My plan said "the likely central obstacle is the strictness of substitution."** That needs refining. Strictness reduces to a congruence plus G1, and the sign-tested sector has both. The obstacle is comprehension, and behind it the external indexing layer.
- **My brief to G labelled TS III "exponentials".** TS III is about equality and first-order quantification. The exponentials are in TS I §5, TS II §4 and ヲ §§2.2.4, 2.4.2 and 4.3, all of which G read.
- **G, on LS Prop 16.** "Equal verdicts against G^⊥" should read "equal normal forms against the *partial* counter-designs G^{⊥p}" (Def 47), for partial designs of G (p. 59). Against total tests the observation has to be the dispute (Ex. 5, p. 32), as A reports. [checked on the rendered pages]
- **G, on inner colours being "totally useless".** That is Girard's oral answer, "Ça ne sert à rien du tout", reported and translated by Eng in a footnote of the thesis (§48.10, footnote a). It is not Girard's text.
- **R, on "the thesis's §64.7".** The vertex form of the premise is in the proof of the thesis's §69.43, with ⋒ defined in §64. It reads "no ray is shared by the three constellations".

### 3.3 A precision of mine: R00 is linear at the term level too
- **Inside one star, unification copies terms freely.** A star may share a variable among several rays.
- **Across stars it cannot.**
  - Take S = [−q(y), +p₁(y), +p₂(y)] and F = [−p₁(u), −p₂(v), +r(g(u,v))]. They are linked twice, which is a solvable 2-cycle, so there are infinitely many classes. That is outside R00's universe (`not_finiteClasses_of_onCycle` [Lean main]) [computed].
  - Sending the terms through separate stars, with nothing recombined, gives one class.
- **Members cannot share a variable between two leaves of the same sign either.**
  - At ⊢ X^⊥, X, X, the star [−0(x), +1(x), +2(x)] passes the sign test, but only by acceptance by failure [computed].
  - It is not a member. If it were, it would be sign-tested, and `GNet.ofSignTested` would give a G-net `~E` to it, with the same shared variable. But `VariableClasses`, which every G-net satisfies, allows at most one positive ray per variable in a star [Lean main statements; my argument].
  - It also fails every colour-tree test with a non-constant colouring [computed].
- **With H3, execution is class-linear** [hand sketch: mine, unchecked].
  - In a union in the universe, each class is the only class of a tree component, so each star of an object lies in at most one class.
  - Hence no single constellation d sends every member of a sector to two separate copies, up to `~E`, once the sector has two members with different star partitions. The copies of a star would have to lie in that star's class, which gives one output star.
- **So R00 has no native cartesian layer, not even through terms.** This turns C's hypothesis for its T2(b), that duplication is incompatible with the finite-class pole, into an exhibited mechanism.
- **A literature gap.** First-order MLL proof nets handle shared eigenvariables with jumps, or replace witnesses by unification: Hughes, *Unification nets: canonical proof net quantifiers*, LICS 2018, arXiv 1802.03224.
  - Its abstract says that Girard's MLL1 nets are not canonical, because of redundant existential witnesses.
  - I have not read it; this is a bibliographic pointer only. None of the agents covered first-order nets.
  - It should be read before Target III.

## 4. Ranked targets

### Target I (recommended first): duplication and comprehension
The linear no-go, and the least departure from R00 that escapes it.
- **Sources:** C's T2; R's T3 (its predicted obstruction) and T4; G's obstacle 5; A's O9; §3.3.
- **Gates:**
  - #20 work item 3 (the minimal example);
  - D1, the comprehension half;
  - D3 (closure and coherence);
  - R3.
- **(a) The no-go in R00.**
  - **(a1)** Under H3 and finitely many classes, no single d sends every member of a sector to two separate copies up to `~E`, as soon as two members differ in their star partition.
  - **(a2)** On the sign-tested sector S, no object represents S(−,X) × S(−,X).
  - **Known:** no terminal object; no X → X⊗X; the sketch and the cycle of §3.3.
  - **To do:** write (a1) as a complete hand proof, and decide (a2). C's route is degree additivity under cut.
- **(b) The least departure.** Find the weakest relaxation of R00 under which some sector has a natural diagonal, while finitely many classes and a separation theorem of M2.9's kind survive. The candidates:
  - H3 dropped for designated stars, as in PI⚓'s instantiation unions;
  - addressed copies (TS I §5; ヲ's non-linear part of the context, Λ);
  - coherence annotations on the uses of rays (Seiller's habilitation; R's T4);
  - non-uniform tests (Basaldella–Faggian).
- **Exit:**
  - positive: a regime, with its diagonal and its separation checked;
  - negative: for each candidate, a minimal witness that it loses finitely many classes or loses separation. The expected forms are the copycat guardians, dead stars and repeated anchors of the H3 investigation.
- **Cost:** (a) by hand, in days; (b) by hand, with scripts in agent M's evaluator. No Lean.
- **Prior:**
  - (a) holds [hypothesis; Vákár, AJV, BT Remark 2.4, §3.3].
  - (b) is open. PI⚓ is the one regime we have in which reuse is controlled and observation still decides (Theorem P), so it is the first candidate.
- **Why first:** all four reports locate the gap here, and the outcome decides whether the investigated stellar regimes can host an indexing layer. *(Corrected after review 27: this item first said that a negative (b) would show that the indexing layer "must be presupposed, as in every source". That was too strong.)* If (b) is negative, the conclusion is scoped: within the investigated regimes and their stated observations, no internally generated reusable context structure satisfying the required laws has been established. It would not show that every interaction-generated indexing layer is impossible.

### Target II: interaction-defined families and their substitution laws
This is the strict half of a natural model.
- **Sources:** C's T1; R's T3; for the identity of points, A's T2 (c) and R's T2.
- **Gates:** D1, the substitution half (#20 work items 1–2); R2, R4 and R5; B1.5's typed form.
- **Statement.** First fix the points (O5). There are two options:
  - generalised points: every arrow Δ → Γ of S;
  - realisers, modulo a type-relative identity whose observation is the unique class up to isomorphism over the test (A's disputes; R's E2).

  Codes over Γ, reindexed by cut, should then give presheaves modulo that identity:
  - (S1) a category;
  - (S2) strict reindexing;
  - (S2′) internal and external reindexing agree on points;
  - (S3) closure.
- **Known:**
  - associativity at apart addresses, and units on admissible arrows [Lean main];
  - in R01, dispute identity on designs is equality of the star and class partitions [hand: A, unchecked].
- **Exit:** a hand proof. Or one of these counterexamples:
  - a triple whose two bracketings differ modulo the identity;
  - a reindexing that differs from execution (B0's boundary).
- **Prior:** it holds, with the quantification over points external (C, R). That is the two-layer pattern again, so success gives only the substitution half.
- **Cost:** medium; by hand, with some scripts.

### Target III: Girard's own first-order case, executed (TS III §5)
- **Sources:** G's T2; §3.3; Hughes 2018, to be read first.
- **Gates:** D1; R2 and R4 at first order; D2, through G's colour sub-check.
- **Statement.**
  - Execute the cut ∀β/∃β, with witness τ, for Girard's example σ = β⊗β (TS III p. 17). The output's moulds should be those of σ[τ/β], and the relays should compose with a unit, up to a stated equality.
  - Since β occurs twice in σ, the witness is duplicated. Does execution stay within finitely many classes (§3.3), or does it need addressed copies?
  - G's prediction: it holds for an actual-negation mould pair, and fails for a partial pair that passes the ordeal ("the converse cannot be checked", TS III §6.1).
- **Exit:** one executed cut, or a cut whose output fails the ordeals of its conclusion.
- **Cost:** small to medium. Reading TS III §5 (pp. 15–18, a greyscale PDF), then one computation.

### Target IV: the semantic substitution lemma over flip-closed bases
- **Sources:** A's T3; C's T4 (internal completeness).
- **Gates:** D1 (closure); D3 (the adjunction); B1.4.
- **Statement.** Over `oneRayBasis`, take members P ∈ ⟦⊢A,Γ⟧ and Q ∈ ⟦⊢A^⊥,Δ⟧ such that P ⊎ K_A ⊎ Q lies in the linear base. Then Ex(P ⊎ K_A ⊎ Q) ∈ ⟦⊢Γ,Δ⟧.
- **Known:**
  - true for derivation inputs and linking inputs (#324, #326, #330, #351);
  - false over a basis that is not flip-closed (#317).
- **Exit:** a Lean proof, or a member not in one-variable form whose execution leaves the type.
- **Cost:** Lean, which would be the experiment's own decision.

### To record now, with no experiment
- **D3's measurement** (R's T1 (a)) [hand: R; checked]. On #341's domain, execution with p = the number of stars is a partial linear realisability situation. Its orthogonalities with poles {1} and ℕ are ES2022's ⊥¹ and ⊥ᶠⁱⁿ. The extension to apart sites is R's T1 (b).
- **A's T1** (§3.1).

### Not ranked (optional, source fidelity)
- ヲ's Church–Rosser claims (G's T3).
- Sironi's Π and Σ in two-variable contexts (G's T4).
- The OneAt calibration (A's T4).
- An internal extensional identity type (C's T3), after Target II.

## 5. Recommendation
- **Target I: (a) first, then (b), starting from PI⚓.**
  - (a) is short, and it supplies #20's minimal example.
  - (b) is the real test of whether interaction can supply the indexing layer.
- **Optionally, in parallel:** the identity of points for Target II (the dispute observation). It is independent and cheap.
- **How I would run it:** one agent per track, and a verifier at the end. No Lean unless you choose Target IV.

## 6. Where the files are
- The reports: `next-phase-2/agent{G,R,C,A}/final-report.md`.
- My checks: `next-phase-2/mainchecks/`.

Both are in my session scratchpad, which is not durable. With your approval, I can push them to a research branch, as for the foundational evidence. Nothing is in Lean, on a branch or in a PR; this note is the record.

## 7. Slips
- **Mine:**
  - the TS III slip in G's brief (§3.2);
  - read-only `git log -1` and `grep` in the d2-reading worktree.
- **The agents':**
  - **C:** one `mkdir` before its `cd`, into its own folder.
  - **G:** one read-only `git log` in the d2-reading worktree.
  - **R:**
    - ran `python3 -I` from inside a download subfolder that held only arXiv API XML;
    - named a folder with a Cyrillic letter, then renamed it;
    - requested one guessed URL;
    - reached an anti-bot page at HAL three times, retrying none.
  - **A:** ran `curl`, `pdfinfo` and `pdftotext` inside download folders.

None of us ran anything in the user's checkout, wrote to a repository, or used Lean.
