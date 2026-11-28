**Agent SC: source map for P2–P4 (the empty type, inductive behaviours, recursion). No construction proposed; the conditions any construction must meet are in the table in §2**

**Labels**
- [published: …]: read on my own render of that page, with page and version.
- [verified: SC]: a claim I checked myself (the brief's [verified: you]).
- [computed: n_check (k)]: part k of my bounded run on a copy of VH's executor (bounds in §1.7).
- [hypothesis].
- Other agents' results keep their own labels.
- Pages are printed page numbers. The thesis's printed page is its PDF page minus 1; my BDS render files are named by PDF page, which is the printed page minus 548.

**Scope of every R_c⁺ statement**
- The regime is TFa's: H's R_c with VH's repairs, generated types with nested sorts, the typed universe 𝒰_c, the pole P_sh, tests at the interface with blank stars, and equality ≃_c.
- N is H's sort (constants 0 and s, N-sorted variables), added as a sort.

## 0. Answers in brief

**Q1, the empty type.**
- **Ludics has no empty behaviour.**
  - 0 = {✠} = ∅^⊥⊥ is the least positive behaviour, and ✠ belongs to every behaviour (LS p. 31; Terui p. 34; BDS Def 19, p. 557; Pavaux p. 13).
  - "Empty" there means an empty pure incarnation. Terui's empty connective gives ‖↑∅̄‖ = ∅ (p. 42).
  - Seiller's interaction graphs have a genuinely empty conduct, 0_V = ∅ (Prop 28, p. 16), as R_c⁺ has (∅^⊥⊥ = ∅).
- **What makes 0 initial there.**
  - **Ludics.** The maps out of 0 form ⊢ ⊤, B. Its only test is ✠, so every design is a member.
    - The material part is one design, Ω⁻, which is BDS's interpretation of the ⊤ rule (Fig. 3, p. 558) [verified: SC].
    - Post-composition leaves it unchanged: composition substitutes into occurrences of x, and Ω⁻ has none.
    - Leaf coverage is replaced by the negative rule with an empty directory (LS Def 3, p. 8): a node that occupies the locus and has no branches.
  - **Interaction graphs.** 0 ⊸ A = T (Prop 61, p. 23). The maps out of 0 have no tests, so they are all equal under the conduct-relative equivalence (Def 66, p. 26). Composition respects that equivalence, by the trefoil property (Prop 86, p. 34). The carrier, not the edges, declares the interface (Defs 27, 32, p. 16).
- **What R_c⁺ would need for an initial object** (§2, rows E6–E9):
  1. **Arrows at an uninhabited leaf.** R00's leaf coverage (`AdmissibleAt.complete`) must be relaxed, so that a location, not a ray, declares the interface. Then the empty arrow at {i, o} can serve as id_0.
  2. **Uniqueness.** All arrows out of 0 must be identified, while equality between inhabited types stays ≃_c.
     - ≃_c itself fails: h∘∅ ≄_c ∅ [verified: VTa].
     - Seiller's conduct-relative equivalence cannot be transported as it is. P_sh is binary, and every member passes every test of its sequent, so it would identify every member of every type.
     - Evidence: TFb's separating probes for admissible arrows all place a closed point at the input (row E7).
  3. **Composition closed and congruent.** h∘(0 → B) must be typed and equal to the canonical arrow. That needs either a closure principle or trefoil property for P_sh (H's open problem 1), or an execution in which the arrow out of 0 absorbs post-composition.
  4. **Strictness.** Automatic under Z2.
- **Dependent families with empty fibres** need all of that, and also:
  - the empty sum as a generated type;
  - 0 among the contexts, with stable reindexing;
  - the copairing [f, !].
  
  The total spaces are already generated, by A + 0 ≅ A (TFa). The adequacy target becomes FinSet, not FinSet_{≠∅}.

**Q2, inductive behaviours.**
- **How the sources build them.**
  - BDS: least and greatest fixed points by Knaster–Tarski, existence only.
  - Pavaux: Kleene iteration from ✠, first with the closure kept (Cor 26). Theorem 30 and Prop 34 then remove the closure.
  - Terui: M* = (⋃Mⁿ)^⊥⊥ with ‖M*‖ = ⋃‖M‖ⁿ, at the level of pure incarnation, for data only.
  - Locus Solum: infinite designs are directed unions of finite designs. A ⊕ over any non-empty family of disjoint behaviours is their union (Thm 11).
- **Pavaux's numbering** [verified: SC].
  - Theorem 30 has the same number, statement, standing hypotheses and proof in arXiv:1707.08925v1 and in CSL 2017. Only the appendix lemmas are renumbered (90–92 become 53–55).
  - SA's claim that Props 33–34 are identical in both versions is right.
  - The only substantive change in the main text is Lemma 32's added hypothesis "simple and regular" (footnote 4).
- **The hypotheses.** Theorem 30 needs an infinite sequence of simple, regular behaviours with increasing incarnations, |A_n| ⊆ |A_{n+1}|. Prop 34 needs σ simple and regular.
- **In R_c⁺, every analogue of these hypotheses holds, but the conclusion fails.**
  - From R_c⁺'s least behaviour ∅, the iterates are the finite sets of numerals, and their union is the set of closed numerals. Its biorthogonal T_N adds v and every sⁿ(v) [computed: n_check (2)–(3)].
  - The conclusion does hold for the chain started at {v}, with v in ✠'s place [computed: n_check (4)].
  - It also holds in the untyped universe, where Bas_N^⊥⊥ is the numerals [verified: VH].
- **Terui's form holds** for every set of numerals: the closed points of the closure are exactly the union [verified: SC].
- **TFa's results for N.**
  - TFa's Theorem 1 holds for N [computed: 2,010 pairs, 0 mismatches].
  - Theorem 2's formula extends to every set of N-points [verified: SC], but fails for N × N at infinite X [verified: SC, counterexample].
- **The hypothesis map onto R_c⁺.**
  - The typed universe puts v in, and that is what makes the closure do work.
  - H3_c and P_sh carry Theorem 1, which stands in for regularity.
  - The interface convention keeps v: TFa's cyclic extra-site test would reject it.
  - Determinacy plays no role for points.

**Q3, recursion.**
- **How the sources justify recursive execution.**
  - **Recursion is an infinite design:** BDS's G_{F,d}, given by a productive equation (Def 24, p. 559), or Terui's finite cyclic generators, where cuts are essential (Prop 2.19 and Remark 2.20, pp. 17–18).
  - **Legitimacy:**
    - orthogonality is convergence to ✠ along one deterministic path, and divergence, infinite chattering included, counts as failure (LS pp. 16, 20; BDS Def 13, p. 555 and p. 565);
    - the (ν)/μL rule is sound by a post-fixed-point argument through the closure principle (BDS Prop 28);
    - cut elimination terminates because each step consumes a μ rule (p. 553);
    - circular pre-proofs need the parity validity condition (Def 39, p. 562).
  - **No source proves an initial-algebra property for behaviours.** BDS cite Santocanale's μ-bicomplete categories (p. 565); I did not read them.
  - **The thesis** runs its recursive constellation (cyclic and branching) against closed inputs only (§§61.3, 62.11), and states "there is no termination analysis for constellations" (p. 383).
- **The R_c⁺ obstacles are two, and the pole is only one of them.**
  1. The admissible shape (no internal sites), and H3_c's even-split clause, which rejects is-even [verified: VH].
  2. The generic point.
     - Under typing, v is a member of N, so it is among the tests of ⊢ N^⊥, B.
     - Against it, the recursion unfolds into unboundedly many correct diagrams with distinct shadows (H: 4 to 10 classes at vertex bounds 6–12). Against each closed input there is one class.
     - In ludics the partial input is ✠, which ends the interaction. v is not ✠ (SB); against recursion it acts like the limit design d_ω (SA).
- **What a construction must supply:**
  - internal sites, and a split shape that admits them;
  - finiteness per closed instance rather than per generic test (H's "inst" pole, with its costs), or generic points kept out of the sequent's tests, at the price of internal completeness at generic points;
  - a termination criterion.
- P1 (solvable cycles inside one diagram) is a different phenomenon and can stay.
- The initial-algebra property: uniqueness would follow from TFb's separation, if that extends to recursive arrows. Existence is the gate.

**Q4, the conditions:** §2.

## 1. Source by source

### 1.1 Pavaux, *Inductive and Functional Types in Ludics*: arXiv:1707.08925v1 and CSL 2017
**The versions** [verified: SC].
- **arXiv.** It lists one version, v1 (27 Jul 2017), "Extended version of the paper accepted for publication in CSL 2017, 46 pages".
  - My download into a new folder is byte-identical (sha256 25eab55b…) to S/src31/dl-pavaux/pavaux.pdf, so that file is v1, as believed.
  - The PDF's 22 Aug 2021 date is arXiv's regeneration date.
- **CSL 2017.** LIPIcs 82, art. 34, pp. 34:1–34:20, DOI 10.4230/LIPIcs.CSL.2017.34. My download from DROPS is byte-identical (c8b9d4af…) to SA's copy.

**The comparison: Theorem 30 in detail, and SA's claims checked** [verified: SC]. I read renders of arXiv pp. 11–12 and 39–43 and of CSL 34:11–34:12 and 34:18–34:20, and ran a word-level diff of both main texts and of both proofs of Theorem 30.
- **Theorem 30.** Same number and statement: "The set ⋃_{n∈N} A_n is a behaviour" [published: arXiv v1 p. 11; CSL 34:11].
  - The standing hypotheses are the same: "(A_n)_{n∈N} is an infinite sequence of simple regular behaviours such that for all n ∈ N, |A_n| ⊆ |A_{n+1}|".
  - The remark is the same: counterexamples are "easily found" without incarnation inclusion or simplicity (none is given), and the proof "relies strongly on regularity".
  - The proof is the same: arXiv App. C.2 (pp. 39–41, Lemmas 90–92) and CSL App. A.4 (34:18–34:20, Lemmas 53–55) differ only in lemma numbers, cross-references and typesetting.
- **Props 33 and 34: SA's claim holds.** Same numbers and statements in both versions [published: arXiv pp. 11–12; CSL 34:11–34:12].
  - Prop 33: "For all A ∈ P and simple regular environment σ, ⟦A⟧^σ is simple regular".
  - Prop 34: "If A ∈ P, X ∈ V, and σ : FV(A)∖X → B⁺ is simple regular, ⟦μX.A⟧^σ = ⋃_{n∈N}(φ^A_σ)ⁿ(✠)".
  - Prop 33's proof is the same too.
- **Lemma 32 carries the correction.**
  - arXiv: "σ : FV(A)∖{X} → B⁺ simple and regular⁴". Footnote 4: "The hypothesis 'simple and regular' has been added, compared to the CSL version of this article, for correction" [published: arXiv p. 11].
  - CSL: the same lemma without that hypothesis [published: CSL 34:11].
  - The arXiv proof (C.3, pp. 41–42) is a joint induction of five items; item (4) is Prop 34.
  - Every use of Lemma 32 in the main text (Props 33, 34 and 39) already assumes σ simple and regular. So the correction affects neither Theorem 30 nor Prop 34.
- **Everything else in the main text** differs only in references renumbered by one (the arXiv adds [4], Basaldella–Terui), punctuation and layout. So the correction concerns Lemma 32 only, as the earlier record (SA) says.

**Statements used** [published: arXiv v1; CSL pages added where I also cite them].
- **Connectives.**
  - Daimons belong to every behaviour (p. 8).
  - Thm 8, internal completeness for ↓, ↑, ⊕ and ⊗, each "∪ {✠}" (p. 5; CSL 34:6).
  - Regular (Def 16) and pure (Def 17), p. 8.
- **Data patterns and the fixed point.**
  - Data patterns, Def 22 (p. 9). ⟦μX.A⟧^σ = lfp(φ^A_σ), with existence credited to BDS's Knaster–Tarski.
  - "Abusively, we denote the positive behaviour {✠} by ✠" (p. 9).
  - On p. 10: Thm 24 (Kleene); "B⁺ ordered by ⊆ is a CPO, with least element ✠"; Prop 25 (φ is Scott-continuous); and Cor 26, ⟦μX.A⟧^σ = (⋃(φ^A_σ)ⁿ(✠))^⊥⊥.
  - Degenerate patterns (p. 10): Nat′ = μX.X gives ⟦Nat′⟧ = ✠, and List′_A lacks a base case. Steady patterns (Def 27) exclude them.
- **Theorem 30's mechanism.**
  - Def 29, simplicity (p. 11): every incarnated design has finitely many maximal slices, and each positive action is justified by the immediately preceding negative action.
  - The proof of Thm 30 (pp. 40–41) refutes non-members with infinite-chattering counter-designs ⌜⌜∼v⌝⌝^c, built from views. Simplicity is what makes these designs.
- **Remarks.**
  - On μMALL (p. 13; CSL 34:13): "1 is interpreted as a constant behaviour C_a, 0 is the daimon ✠".
  - Further work (p. 15): Knaster–Tarski gives ν-types, but Kleene does not apply. Greatest fixed points add "limit" designs, e.g. |⟦Nat_ω⟧| = |⟦Nat⟧| ∪ {d_ω} with d_ω = succ(d_ω).
- No recursion and no initial-algebra statement anywhere in the text.

### 1.2 Terui, *Computational Ludics*, preprint of 17 Nov 2008 (45 pp., sha256 b2c6ccbf…), read on renders
**Data, functions and generators** [published].
- **Data and functions.**
  - Data designs are negative and coinductive: d ::= ↑ā⟨d₁, …, d_n⟩ (Def 2.16, p. 14).
  - Examples (p. 15): n*, and ω* = ↑suc⟨ω*⟩. Function designs: Def 2.17. "↑(x).Ω … is called skunk".
  - "An arbitrary function f : N → N can be represented by a c-design Σ_N n.f(n) … But this does not admit a finite generator" (p. 14).
- **Generators.**
  - A generator is a labelled, possibly cyclic, directed graph; ω* has a finite cyclic generator (Def 2.9, Fig. 1, pp. 9–10).
  - Finitely generated designs: Def 2.10 and Prop 2.11 (p. 11).
  - Thm 2.12: corecursive definitions exist uniquely, "by a standard bisimulation argument" (p. 11).
- **Operations on data.** Discriminators and Pred (p. 16). The linear duplicator copies finite data and "will diverge when applied to an infinite one" (pp. 16–17).
- **Recursion.**
  - Prop 2.19, linear general recursion: F̂[d⃗] = F[F̂[d⃗], d⃗] for all finite data designs. F̂'s generator sends a state back to the initial state, which is a cycle (pp. 17–18).
  - Remark 2.20: "It is essential to use cuts in duplicator, general recursion, and function designs in general for finite generation" (p. 18).
  - §2.5: standard (cut-free) designs "are indeed very weak due to the absence of cuts" (p. 18).
- **Expressive power.**
  - Thm 2.23: DFAs correspond to finitely generated positive standard designs (p. 19).
  - Thm 3.3: Turing machines are simulated by finitely generated linear designs, through composition and general recursion (p. 23).

**Behaviours, the empty connective, Lemmas 4.17 and 4.18** [published].
- **The extreme behaviours** (p. 34): 0⁺ = {✠} = {atomic negative l-designs}^⊥, ⊤⁺ = ∅^⊥, and dually 0⁻ = {✠⁻} and ⊤⁻. So ∅^⊥⊥ = 0⁺.
- **Incarnation.** |U|_T = ⋂{U′ ⊑ ⟦U⟧ : U′ ∈ T} (Def 4.7, p. 35). Material and pure (✠-free) designs form |T| and ‖T‖ (p. 36).
- **Connectives.**
  - A logical connective is a finite set of negative actions (Def 4.11, p. 38), so ∅ is one.
  - Its counter-designs α^c require 1 ≤ k ≤ m (p. 39).
  - Lemma 4.13 and Thm 4.14 (pp. 39–40); the "mystery of incarnation" (pp. 40–41); Cor 4.15 (p. 41).
- **The empty set:** "Consider the empty logical connective ∅. We have ‖↑∅̄‖ = ∅" (p. 42).
- **Lemmas 4.17 and 4.18** (p. 42).
  - Prop 4.16.
  - Lemma 4.17: "Let D be a set of data designs. Then ‖D^⊥⊥‖ = D", proved through the counter-design c(D) and Thm 3.20.
  - Lemma 4.18: (M[N/x])^⊥ = (M^⊥⊥[N^⊥⊥/x])^⊥.
- **Union, composition and iteration** (p. 43).
  - Iteration: M⁰ = ↑Nil, M^{n+1} = (M[Mⁿ/x])^⊥⊥, and M* = (⋃Mⁿ)^⊥⊥, with ‖M*‖ = ⋃‖M‖ⁿ.
  - These "only work for behaviours arising from data designs, since the latter rely on the strong separation property (Theorem 3.20)".
  - Thm 3.20 is stated for sets of *finite* data designs (p. 32).
- No fixed-point operator on behaviours and no initial-algebra statement.

**SA's audit claims, checked** [verified: SC].
- Lemma 4.13(1) is false for α = ∅ and for nullary names. Their α^c is empty, so the head-normal part of α^c(…)^⊥ contains every head-normal design (p. 39).
- Thm 4.14(1) still holds for α = ∅: ∅̄⟨⟩ = ∅^⊥⊥ = 0⁺ = {✠}, whose head-normal part is empty.
- Lemma 4.17 is stated for data designs, which are coinductive (Def 2.16), while Def 3.17 and Thm 3.20 are stated for finite ones.

**The maps out of 0 in Terui's terms** [verified: SC, for l-designs]. I used Def 3.4 (Ω ⊑ every positive design), Def 4.7 and p. 34.
- ⊤⁻ contains every negative design, and its orthogonal is {✠}.
- For every U, |U|_⊤ = Σ a(x⃗).Ω (BDS's Ω⁻). So |⊤| = ‖⊤‖ = {Ω⁻}: exactly one material map out of 0.

### 1.3 Girard, *Locus Solum*, author's preprint (192 pp., sha256 625db358…), read on renders. The journal numbering may differ
- **Designs** (p. 8).
  - Def 3: the negative rule has a directory 𝒩, "perhaps infinite". With 𝒩 = ∅ it is a rule with no premises, ludics's ⊤ axiom.
  - Remark 1: "No assumption of finiteness, well-foundedness, recursivity, is made; designs can therefore be badly infinite. However infinite designs can naturally be approximated by means of finite designs … the directed union of finite designs".
  - Example 1: the daimon 𝔇𝔞𝔦.
- The fax is infinite, with directory ℘_f(N); the pseudo-fax is a finite restriction of it (p. 9).
- **Normalisation.**
  - It "may diverge, i.e., yield no result, or equivalently the partial design 𝔉𝔦𝔡. This (possibly) infinite — but locally finite — process" (p. 16).
  - It "can only end with a daimon". "Infinite failure, which corresponds to an endless dialogue", is conceptually identified with immediate failure, as associativity forces (p. 20).
  - Def 17: orthogonality means the normal form is 𝔇𝔞𝔦; divergence gives 𝔉𝔦𝔡 (p. 25).
- **0, ⊤ and the daimon** (p. 31).
  - Example 15: the Skunk ⊤ = ∅^⊥ (all designs); the Daimon 0 = {𝔇𝔞𝔦} = ∅^⊥⊥, "indeed the smallest" behaviour.
  - "Since the daimons are orthogonal to all designs, every behaviour contains the daimon … The nightmare of empty types is definitely fixed."
  - Incarnation: Thm 8 and Def 21.
- **Additives.**
  - Prop 8 (p. 38): positive behaviours are disjoint iff G ∩ H = 0 = {𝔇𝔞𝔦}.
  - Thm 11 (p. 40): "If the index set is non-empty, then ⊕_k G_k = ⋃_k G_k".
  - Remark 10: G_I = 0 or ⊤ when I is outside the directory.
- **Winning** (pp. 67–69).
  - Def 57: stubborn means not using the daimon.
  - Def 60: winning means uniform, stubborn and parsimonious.
  - Def 61: G is true when it contains a winning design. So 0 contains no winning design.

### 1.4 Baelde–Doumane–Saurin, *Least and Greatest Fixed Points in Ludics*, CSL 2015 (LIPIcs 41, pp. 549–566, sha256 d1f60d88…), read on renders
- **Rules and cut elimination.**
  - "The induction principle (μL) behaves in cut elimination as a recursive process" (p. 550).
  - μX.X and νX.X are excluded as degenerate (p. 551).
  - μMALLP (Fig. 1, p. 552) has a (⊤) rule with no premise and no rule for 0. Its (ν) rule is Park's rule with a cut on the co-invariant.
  - The key μ–ν step goes through functoriality. "This process terminates because each application of this reduction consumes a (μ) rule" (p. 553).
  - Footnote 3: induction and coinduction "become the same" (p. 553).
- **Designs, orthogonality, behaviours.**
  - Designs are coinductive (Def 4, p. 554).
  - The pole is ⫫ = {d : d →* ✠} (Defs 9 and 13, p. 555). Behaviours form a complete lattice, and Knaster–Tarski applies (p. 555).
  - Closure principle: Prop 18 (p. 556).
- **Interpretation of formulas** (p. 557). Def 19: ⟦0⟧ = ∅^⊥⊥ and ⟦μX.P⟧ = lfp(Φ). Prop 20: unfolding. Prop 21: ⟦νX.N⟧ = gfp(Φ).
- **Interpretation of proofs.**
  - Fig. 3 (p. 558): (⊤) is interpreted by Ω⁻, and (ν) by ⌊G_{N,n}[m/x₀]⌋. Def 23 gives functoriality F_{F,d}.
  - Def 24 (p. 559): "G_{F,d} coinductively defined by the following (productive) equation: G_{F,d} = F_{F,G_{F,d}}[d[x₀/x]/x₀]".
- **Soundness** (p. 559).
  - Thm 26: soundness.
  - Prop 28: (ν) is sound, because S₁ = {⌊G_{F,d}[m/x₀]⌋ : m ∈ S^⊥}^⊥⊥ is a post-fixed point, shown through the closure principle.
  - Thm 30: invariance under cut elimination.
- **Completeness and validity.**
  - "Not all designs are interpretations of proofs, since some designs are not even recursive" (p. 560). Then essentially finite designs (Def 31) and completeness, Thms 32–33.
  - Def 39 (p. 562): an infinite branch is valid if min_l is a least fixed point or min_r a greatest one.
  - Decidability: Prop 49 and Thm 50 (p. 564).
- **Related work** (p. 565): Santocanale's circular proofs denote morphisms in μ-bicomplete categories. "The usual orthogonality (i.e., interaction) of ludics is sufficient to forbid infinite chatterings that were causing the loss of totality in Clairambault's framework."
- No initial-algebra statement (text search for "initial", "unique" and "algebra").

### 1.5 Eng, *An Exegesis of Transcendental Syntax*, thesis v2 (tel-04179276v2)
Read on renders of S/rd2-eng-thesis/p.pdf (443 pp.), which I copied. Its text layer is byte-identical to S/thesis-check/thesis.txt.
- **Infinite constellations.**
  - §48.14 (p. 231): a constellation is "a countable indexed family of stars … with a possibly infinite set of indexes".
  - §48.17–48.18 (p. 231): numerals; the addition program with a query; Φ_N, "an infinite chain".
- **Unbounded execution.**
  - §49.1 (pp. 231–232): abstract execution "is *always defined*. Even when there are infinitely many diagrams, they do not appear at all in the result."
  - Fig. 49.3 (p. 234): in the diagrams of Φ^{2+2}_N, "the number of occurrences of ϕ2 corresponds to the number of recursive calls".
  - §50.8 (p. 251): concrete execution is defined only when the construction of diagrams terminates. Abstract execution "can compute infinite constellations".
- **Computing with constellations.**
  - §61.2 (p. 293): stellar resolution is Turing-complete, "for the wrong reasons", through infinite normal forms; "we are usually interested in finite constellations".
  - §61.3 (pp. 293–294): Φ computes f : N^k → N when Ex(Φ + [+i(n̄₁, …)]) = [f(…)]. Closed inputs only.
- **Termination.**
  - §62.2–62.4 (p. 294): visible normalisation (|CSatDiags| < ∞) versus strong normalisation. [−c(X), +c(f(X))] has no saturated diagram, so its abstract execution is empty.
  - §62.5 (pp. 294–295): "there is no generic black hole: they necessarily depend on the shape of Φ".
  - §62.6–62.8 (p. 295):
    - "termination occurs in converging cycles *consuming* terms";
    - a loop stopped by a ray "is the same idea as in recursion/induction where a base case is needed";
    - "only cycles make iteration/loops possible".
  - §62.11 (p. 296): the addition program is "connected, cyclic and branching (non-deterministic)".
  - §62.13 (p. 297): finite and acyclic implies finitely many correct saturated diagrams.
- **Orthogonality.** §69.4 (p. 323): three relations, ⊥fin (|Ex| < ∞), ⊥¹ (|AEx| = 1) and ⊥R.
- **Open problems** (p. 383): "there is no termination analysis for constellations … by looking for size-decreasing cycles".
- No fixed points of types, no empty type and no recursion theory (text search).

### 1.6 Seiller, *Interaction Graphs*
**Additives** (arXiv:1205.6557v5, 70 pp., sha256 0980a5e7…, read on renders).
- **The units.**
  - Prop 28 (p. 16): a conduct containing a project with infinite wager has an empty orthogonal. 0_V is "the empty conduct", and T_V contains all projects.
  - Remark 29 (p. 16): infinite wagers make application total, which gives 0_V ⊸ A = A^⊥ ⊸ T_V.
  - Def 32 (p. 16): the empty graph on the vertex set V is a project.
  - Prop 54 (p. 22): & has the neutral element T_∅.
- **Behaviours.**
  - Prop 60 (p. 23): a behaviour is proper, 0_V = ∅, or T_V.
  - Prop 61 (pp. 23–24): "if either A = 0 or B = T, … A ⊸ B = T". For proper A, T ⊸ A = 0, and A ⊸ 0 = 0.
- **Observational equivalence.**
  - Def 66 (p. 26): a ≅_A b ⇔ ∀c ∈ A^⊥, ⟪a, c⟫_m = ⟪b, c⟫_m. It compares real-valued measurements.
  - Prop 77 (p. 30): T_∅ ⊕ T_∅ = T_∅.
  - Prop 85 (& is a product up to ≅) and Prop 86 (composition respects ≅, from the trefoil property), p. 34.

**Exponentials** (LMCS 15(3:25), 2019 = arXiv:1312.1094v5; downloaded; 58 pp., sha256 1f25b14c…).
- The model is of ELL only: digging and dereliction cannot be interpreted (Thms 5.18 and 5.21).
- !A is a product with [0, 1], a "potential infinity", where other models use a product with N, an "actual infinity" (p. 25:5).
- "Working with infinite graphs induces unwanted divergences"; graphings over finite-measure spaces avoid them (p. 25:25).
- The arXiv author listing shows no Seiller paper on fixed points.

### 1.7 The R_c⁺ evidence used, and my computation
**From the records and evidence files.**
- **TFa §1.6** [verified: VTa]:
  - ∅^⊥⊥ = ∅;
  - the conventions Z1 (variables of empty sorts allowed) and Z2 (excluded);
  - A + 0 ≅ A under Z2;
  - 0 has no identity, by leaf coverage;
  - h∘∅ ≄_c ∅, where h∘∅ is h fed B's generic point with frozen cut rays, untyped under VH's pad sorting.
- **VH** (B4 verifyH, report §1.5):
  - 5b: is-even "is rejected by H3_c (uneven splits), not by its class count";
  - 5d: in the untyped universe, basis^⊥⊥ for N is the numerals.
- **H** §§1.4 and 1.6:
  - the instance-wise pole ("inst") admits recursion by per-instance finiteness, but it is asymmetric;
  - against the generic test, is-even has 4, 6, 8 and 10 classes at vertex bounds 6 to 12, with overflow;
  - against each ground test it has one class.
- **J1.6** [verified: VJ, conditional on (J-H6), which TFa closed for N by hand]: maps out of N are finitely patterned, i.e. eventually constant or eventually a shift.
- **TFb R2**: separation uses three probe shapes, and the third, [] alone, is used only for the empty arrow.

**My run: scripts/n_check.py** on an unchanged copy of VH's executor.
- Bounds: vertex bound 10; points s^{≤5}(0) and s^{≤3}(v); guards s^{≤5}(0) and s^{≤4}(y), at most 3 per test; 0 to 2 blank stars; 201 well-formed and 112 malformed tests.
- (1) **Theorem 1 holds for N:** 2,010 point–test pairs, 0 mismatches, 0 overflow. No point passes any malformed test.
- (2) **Bas_N^⊥⊥ is all ten points:** closed, v, and s, s², s³ of v. Bas is taken as the numerals 0 to 7, deeper than every guard, so the result is exact within the family. Every non-point candidate fails. Bas^⊥ within the family is ∅ and the exhaustive splits {y}, {0, s(y)} and {0, s0, s²(y)}.
- (3) **X_n^⊥⊥ = X_n** for X_n = {0, …, s^{n−1}(0)}, n = 1 to 4.
- (4) {0, s(v)}^⊥⊥ = {0, v, s(v)}; {0, s0, s²(v), s(v)}^⊥⊥ = {0, s0, v, s(v), s²(v)}; and {v}^⊥⊥ = {v}.
- (5) **Theorem 2's formula** holds on 60 random finite X: 0 mismatches.

## 2. The conditions table

**The empty type (P2)**

| # | Exact condition (source) | R_c⁺: met? (record) | A construction must supply |
|---|---|---|---|
| E1 | 0 = {✠} = ∅^⊥⊥, and ✠ belongs to every behaviour (LS Ex 15, p. 31; Terui p. 34; BDS Def 19, p. 557; Pavaux p. 13) | No, by design: ∅^⊥⊥ = ∅. No constellation passes every test, with or without blank stars (SB; TFa G7, verified by VTa) | Nothing, unless a ludics-style 0 is wanted. That would need a point orthogonal to every test, which the current tests exclude |
| E2 | The empty connective: ∅̄ = 0⁺ with an empty head-normal part (Thm 4.14(1) holds directly; Lemma 4.13(1) fails, p. 39); ‖↑∅̄‖ = ∅ (Terui p. 42) | Yes, as an analogue: T_0 = ∅ = Bas_0^⊥⊥ under Z2 (TFa) | — |
| E3 | An empty conduct exists, 0_V = ∅; behaviours are proper, 0 or T (Seiller Props 28 and 60, pp. 16, 23) | Yes: ∅^⊥⊥ = ∅ (TFa) | — |
| E4 | Initiality in ludics: maps out of 0 are ⊢ ⊤, B; the only test is ✠; the material part is {Ω⁻} (BDS Fig. 3, p. 558; my check from Terui Defs 3.4 and 4.7); the empty-directory negative rule occupies the locus (LS Def 3, p. 8); h∘Ω⁻ = Ω⁻, since Ω⁻ has no occurrence of x | No analogue. No arrow exists at a 0-leaf, because leaf coverage (`AdmissibleAt.complete`) needs a ray there (TFa G7) | An arrow that occupies an uninhabited leaf with no alternative, i.e. relaxed leaf coverage |
| E5 | Initiality in interaction graphs: 0 ⊸ A = T (Prop 61); all such maps equal under ≅ relative to the conduct (Def 66, with T^⊥ = ∅); composition respects ≅ (Prop 86, trefoil); the carrier declares the interface (Defs 27, 32) | Partly. ⊢ 0^⊥, B = ∅^⊥ makes membership vacuous (TFa). But arrows are compared by global ≃_c, and P_sh is binary, so a conduct-relative equality would identify every member of every type | An equality coarser than ≃_c on arrows out of 0, equal to ≃_c on arrows between inhabited types, and a congruence |
| E6 | Gate: arrows out of 0, and id_0 | Fails (TFa G7, verified by VTa) | Relaxed leaf coverage: the location declares the interface, and no ray is required at an uninhabited leaf; the empty arrow at {i, o}, both of sort 0, as id_0 |
| E7 | Gate: uniqueness of the arrow 0 → B | Fails under ≃_c. Under Z1 the arrows [+i(z), −o(c)] are pairwise separated; under Z2, h∘∅ ≄_c ∅ (TFa, verified by VTa). For h = id_2, the empty test ∅ separates them (my hand check) | The equality of E5. Evidence that it can be conservative: TFb R2's separating probes for admissible arrows all present a closed point at the input; the one point-free shape, [] alone, is used only against the empty arrow. So an equality using only observers anchored at an input point agrees with ≃_c on determinate admissible arrows between inhabited types [verified: SC, from TFb R2 (verified by VTb)] |
| E8 | Gate: composition. h∘(0 → B) must be an arrow 0 → C, equal to the canonical one, and the equality must be a congruence | Fails: h survives the cut with frozen rays, untyped under VH's pad sorting (TFa) | Composites that stay typed, and either a congruence theorem (a closure principle or trefoil property for P_sh, H's open problem 1; TFb has only a fragment), or an execution that drops the post-composite's diagrams with unlinked cut rays (the thesis knows only shape-dependent "black holes", §62.5). Conservativity on inhabited types must be checked |
| E9 | Gate: strictness, i.e. arrows A → 0 exist only when A ≅ 0 | Met under Z2: there is no output term of sort 0 [verified: SC] | — |
| E10 | Gate: dependent families with empty fibres | Total spaces are met (A + 0 ≅ A, TFa). Fibres, pullbacks and comprehension involving 0 fail | 0 as an object (E6–E8); the empty sum as a generated type (TS's rule gives an empty sum of pieces when the executed cut has none); 0 among the contexts, with stable reindexing; the copairing [f, !]; adequacy against FinSet including ∅ |

**Infinite formation (P3)**

| # | Exact condition (source) | R_c⁺: met? (record) | A construction must supply |
|---|---|---|---|
| I1 | Least and greatest fixed points by Knaster–Tarski in the complete lattice of behaviours (BDS p. 555; Def 19; Prop 21) | Met [verified: SC]. Closure under ^⊥⊥ gives a complete lattice. For N at one leaf, lfp = gfp = T_N among point sets: every fixed point contains Bas_N, hence its biorthogonal T_N, which is the top. This confirms SA's hypothesis "lfp = gfp at one leaf" for N | — |
| I2 | Kleene: ⟦μ⟧ = (⋃φⁿ(✠))^⊥⊥, from the least element ✠ (Pavaux Prop 25, Cor 26, p. 10) | Met in this form, from R_c⁺'s least element ∅: (⋃φⁿ(∅))^⊥⊥ = Bas_N^⊥⊥ = T_N = lfp [computed: n_check (2)–(3)] | — |
| I3 | Thm 30 and Prop 34: (A_n) simple, regular and with increasing incarnations implies that ⋃A_n is a behaviour; ⟦μX.A⟧ = ⋃φⁿ(✠) when σ is simple and regular. Identical in both versions | The analogues hold: members are finite single stars (IC5); Theorem 1 replaces regularity [computed (1)]; the iterates increase. The conclusion fails from ∅: ⋃φⁿ(∅) is the set of closed numerals, not T_N, and the closure adds v and sⁿ(v) [computed (2)–(3)]. It holds from {v} [computed (4)] and in the untyped universe (VH) | For a closure-free statement: iterate from the generic point (v in ✠'s place), which is not R_c⁺'s bottom, or give up the generic points. Otherwise keep the closed form I2 |
| I4 | Terui: ‖(⋃Mⁿ)^⊥⊥‖ = ⋃‖M‖ⁿ for data designs, by strong separation (p. 43; Thm 3.20 is for finite data, p. 32) | Met in closed-point form: ClosedPts(X^⊥⊥) = X for every set X of numerals, infinite ones included. Each excluded value c has the finite counter-test ({c}, 1), SB's non-exhaustive-basis test, so no strong-separation theorem is needed [verified: SC] | — |
| I5 | LS Thm 11: ⊕ over any non-empty index set of disjoint behaviours is their union (p. 40) | Binary sums: TFa's (+) formula, the union plus Var exactly when both components are exhaustive (verified by VTa). Infinite index sets: no analogue, since constellations and splits are finite | Infinite tests (infinite constellations, which the thesis allows, §48.14), or indexing by a finitely patterned sort |
| I6 | Limit designs are excluded by infinite-chattering counter-designs (Pavaux pp. 40–41; ⟦Nat⟧ excludes d_ω, p. 15) | Met trivially: terms are finite, and passing ∅ and ε forces one finite star (IC5). There are no limit points (SA) | — |
| I7 | ν as a greatest fixed point adds limit designs (BDS Prop 21; Pavaux p. 15) | No analogue. With finite terms and Z2, a sort such as νX. A × X has no closed value, so it is uninhabited, an empty type [verified: SC; SA had "no point-level analogue"] | Infinite terms or infinite constellations |

**Internal completeness for N (P3)**

| # | Exact condition (source) | R_c⁺: met? (record) | A construction must supply |
|---|---|---|---|
| C1 | The members are the type's terms, generic points included (G1, IC5) | Met at the interface, in 𝒰_c: Bas_N^⊥⊥ = T_N, and every member is one star [computed (2); TFa by hand] | — |
| C2 | The co-points are ∅, ε and the exhaustive splits; up to ≃_c only ∅ and ε (G2′) | Met within the family [computed (2)]; η-ref covers N (H; VH) | — |
| C3 | Theorem 2: X^⊥⊥ = {t : some x ∈ X has ⟦x⟧ ⊆ ⟦t⟧, and ⟦t⟧ ⊆ ⋃⟦X⟧} | Met for every set X of N-points [verified: SC; computed (5) for finite X]. The transversals and avoiding sets needed can be chosen finite or cofinite, and finite splits realise those. Fails for N × N: X = {closed off-diagonal points} ∪ {pair(x, y)} has pair(v, v) in X^⊥⊥, though no ⟦x⟧ lies inside the diagonal, because N² minus the diagonal is no finite union of pattern instance sets [verified: SC by hand, with TFa's lemmas for N × N] | An exact description sort by sort. IC3, ClosedPts(X^⊥⊥) = X for sets of closed points, holds for every sort [verified: SC] |
| C4 | Membership: an admissible arrow is a member iff it is exhaustive ((J-H6)) | Met for N by TFa's lemmas (by hand). H computed pred, pred∘pred and succ at 30 of 30, and partial maps at 25 of 30 | — |

**Infinite categorical structure (P3)**

| # | Exact condition (source) | R_c⁺: met? (record) | A construction must supply |
|---|---|---|---|
| K1 | & is a product only up to incarnation (Terui pp. 40–41) or up to observational equivalence (Seiller Prop 85). Only finite connectives; no source states universal properties for μ-types | Finite types: met (TFb G3 and G5, verified by VTb) | — |
| K2 | Gate: + and × with N components, and their universal properties | Not computed. B4's (O4) (N ⊔ N and N × 2 are not objects) came from the absence of type formers in that regime. With N as a sort, N + N and N × 2 are generated types [hypothesis; also TS's §7] | TFb's G3 and G5, and TS's Theorem 3, run with N components |
| K3 | Gate: families over N | Pullbacks along σ : N → B exist iff σ is eventually b (J, B4, verified by VJ) | Type formers would make N × A(b) a type [hypothesis]. Families whose fibre sizes are not eventually constant need projections that are not finitely patterned, i.e. recursion [hypothesis] |

**Recursion (P4)**

| # | Exact condition (source) | R_c⁺: met? (record) | A construction must supply |
|---|---|---|---|
| R1 | Recursion is an infinite design given by a productive equation (BDS Def 24, p. 559), or a finite cyclic generator (Terui Defs 2.9–2.10, Prop 2.19) | No. Constellations are finite with bounded support (R00), and admissible arrows have no cycle through an internal site | Finite constellations with cycles through internal sites ("only cycles make iteration/loops possible", thesis §62.8), or infinite constellations (§48.14) |
| R2 | Cuts are essential (Terui Remark 2.20). The hierarchy: finite cut-free designs, below finitely generated cut-free ones (DFA, Thm 2.23), below finitely generated ones with cuts (r.e., Thm 3.3) | R_c⁺ arrows are the finitely patterned maps (J1.6): eventually constant or eventually a shift. That is below the eventually periodic predicates of Terui's cut-free generated designs [verified: SC for the automata fact; hypothesis that admissible arrows are Terui's finite cut-free designs with identities] | Internal sites, i.e. cuts, in arrows. This changes the admissible shape ("one input leaf per star") |
| R3 | Orthogonality is convergence to ✠ along one deterministic path; divergence, infinite chattering included, is failure (LS pp. 16, 20; BDS Def 13, p. 555; p. 565) | P_sh requires one class and finitely many classes. Infinite chains that never saturate do not count (thesis §62.4). is-even against each closed input has one class; the overflow comes from unsaturated chains (H). VH's executor counts overflow as failure | Finitely many correct saturated diagrams per closed input, in one class (visible normalisation per instance, thesis §62.2). Computed evidence would need an overflow policy that separates non-saturation from failure |
| R4 | Partial inputs: the daimon ends the interaction, so a partial argument never drives a recursion forward | Fails. v is a member of N (typing), hence among the tests of ⊢ N^⊥, B. It acts as the fax (SB) and like d_ω against recursion (SA). is-even has unboundedly many correct classes against the generic test (H) | One of: (a) count classes per closed instance of the test's generic variables (H's inst; its costs are asymmetry and a universal reading of generic tests); (b) keep v as a member of N but not as a test of the sequent, which needs a convention other than R00's pre-tensor; (c) the untyped universe, which loses the generic points |
| R5 | No ludics counterpart of H3_c: designs are linear and alternatives are free | is-even is rejected by H3_c's even-split clause (VH 5b): its recursive alternative exits at the internal site k | A split shape that lets alternatives exit at internal sites, keeping shadows by bundles (η-ref needs them: H §1.8, VH) |
| R6 | Soundness of the (ν)/μL rule by a post-fixed point and the closure principle (BDS Prop 28); invariance under cut elimination (Thm 30) | The closure principle holds only in TFb's fragment. It fails at generic points that meet several guards (TFb R10) | A closure principle (adjunction or trefoil) for P_sh that covers recursive constellations: H's open problem 1 |
| R7 | Termination and validity: each key step consumes a μ rule (BDS p. 553); circular pre-proofs need the parity condition (Def 39, p. 562; decidable by Prop 49). The thesis has no such criterion (p. 383) | None. P1 (a solvable cycle inside one diagram gives 2ⁿ-fold covers, hence infinitely many classes) is a different phenomenon: is-even's diagrams against closed inputs are finite chains | A termination criterion for cyclic constellations: size-decreasing cycles (thesis §62.6, p. 383) or a parity-style condition. P1 can stay |
| R8 | The initial-algebra property: proved in no source (BDS cite Santocanale, p. 565; not read) | Fails. For the algebra (2, a, not), the mediating map would be parity, which is not finitely patterned, so N is not an initial algebra of 1 + X among the R_c⁺ arrows [verified: SC, from J1.6] | Existence: rows R1–R7. Uniqueness: TFb R2's separation by closed points, extended to recursive arrows, would give it by induction on the numerals [hypothesis] |
| R9 | The thesis judges a constellation computing f by closed inputs only (§61.3); its Turing-completeness rests on infinite normal forms (§61.2) | R_c⁺ judges arrows against every typed test, generic points included | Consistent with R4(a): in the source, computation is judged on closed inputs |

## 3. Corrections to earlier records
1. **Review 32's assessment (7235747978 §2, "Recursion") and the synthesis (7231008759 §7.1)** say "P_sh rejects recursion". They should be more precise:
   - per VH 5b (B4 evidence, verifyH §1.5), is-even is rejected first by H3_c's even-split clause, which is part of 𝒰_c, not by the class count;
   - against the generic test its class count is also unbounded (H).

   So P4 needs a change to the universe (the split shape and the admissible shape) as well as to the pole.
2. **7235747978 §2, "The empty type. The obstruction is R00's leaf coverage, not orthogonality"** is incomplete.
   - Leaf coverage blocks id_0.
   - Even with leaf coverage relaxed, the empty arrow does not compose up to ≃_c: h∘∅ ≄_c ∅ (TFa G7, verified by VTa).
   - That second obstruction comes from the global equality ≃_c, together with an execution that keeps the post-composite. TFa's record and the synthesis §4.3 state it; the assessment names only the first obstruction.
3. **SA (7228541421 §3, "Inductive types")**: "H's N … coincides with Pavaux's union of iterates, from below, only because R_c has no limit points". It should be more precise:
   - from R_c⁺'s least behaviour ∅, the union of the iterates is the set of closed numerals, and the closure adds v and every sⁿ(v) [computed: n_check (2)–(4)];
   - the coincidence holds for the chain started at {v}, which matches SA's own mapping of v to ✠, and in the untyped universe.

   So it depends on the starting point and on typing, not only on the absence of limit points.
4. **TFa (7230024791 §5; TFa's report §3, item 7)**: "Theorem 2's exact formula needs finite V_τ".
   - This is false for N: the formula holds for every set of N-points. It is right for N × N (row C3).
   - TFa's "G1, G2′ and (J-H6) for N by the same lemmas, not computed": Theorem 1, G1, IC5 and the co-points are now computed for N, within bounds.
5. **Checked and confirmed, no correction needed:**
   - S/src31/dl-pavaux/pavaux.pdf is arXiv:1707.08925v1, the only arXiv version;
   - Theorem 30 and Prop 34 have the same numbers and statements in both versions, so review 32's citations hold for either;
   - SA's claim that Props 33–34 are identical;
   - the CSL correction concerns Lemma 32 only;
   - SA's Terui findings: Lemma 4.13(1) for α = ∅ and nullary names, and the finiteness gap in Lemma 4.17.

## 4. Open problems
1. Whether the CSL Lemma 32, without "σ simple and regular", is actually false. SA left it undetermined, and I did not settle it.
2. Exact biorthogonals for infinite sorts other than N (N × N, N + N, lists), where Theorem 2's formula can fail.
3. Whether a pole counting classes per closed instance (H's inst, or a variant) keeps η-ref, the D2 analogue, (TS-H4) and internal completeness at generic points. H checked only η-id (0 separations in 9,877 tests).
4. Whether any sequent convention keeps generic points as members of N without making them tests of ⊢ N^⊥, B (row R4(b)). R00's pre-tensor puts every member there.
5. Universal properties of + and × with N components, and pullbacks along σ that is eventually a, once N × A is a type (rows K2, K3). Not computed.
6. Whether an equality with only input-anchored observers (row E7) is a congruence beyond admissible arrows (partial, non-determinate, ⅋-stages), and whether composites with the empty arrow can stay typed.
7. The calibration "admissible arrows correspond to Terui's finite cut-free designs with identities" (row R2) is only a hypothesis.
8. Families over N whose fibre sizes are not eventually constant (row K3).
9. The initial-algebra literature that BDS cite (Santocanale, Fortier, Clairambault) was neither obtained nor read.

## 5. Files
**My folder** (scratchpad, not durable; nothing is on a branch, in a PR or on #58): /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/SC

**Contents:**
- `records/`: the six #58 comments (read-only gh api), each with an empty .err file.
- **Downloads**, each in its own new folder, with nothing executed from them:
  - `dl-arxiv-abs/`: the arXiv abstract page;
  - `dl-pavaux-arxiv/` and `dl-pavaux-lipics/`: the two Pavaux PDFs;
  - `dl-seiller-exp/`: the exponentials PDF;
  - `dl-arxiv-seiller-query/`, `…query2/`, `…query3/`, `…query4/`: arXiv API listings.
- `src/`: copies of the PDFs, with sha256 prefixes: pavaux-arxiv-v1 25eab55b, pavaux-csl2017 c8b9d4af, terui-2008 b2c6ccbf, locus-solum 625db358, bds-csl2015 d1f60d88, seiller-ig-additives 0980a5e7, seiller-ig-exponentials-v5 1f25b14c, eng-thesis-v2 dee1bd3c.
- `renders/`: 109 page renders covering every page cited (pav-arxiv-*, pav-csl-*, terui-*, ls-*, bds-pdf*, igadd-*, igexp-*, thesis-pdf*).
- `sheets/` and `tmp-pgm/`: low-resolution contact sheets and page images, used to locate sections.
- `text/`: pdftotext extractions; the word-level diffs pavdiff-body.out (sha256 156fece3) and pavdiff-thm30.out (551806e0); refs-*.txt.
- `scripts/`:
  - pavdiff.py (3f92bd0d): the word-level diff;
  - contact.py (092d0759): contact sheets;
  - vh.py (1ff310de): VH's executor, copied unchanged;
  - n_check.py (c83a0446) and its output n_check.out (951a95d1).

**To rerun**, `cd` into the folder (`|| exit 1`), then:
- `python3 -I scripts/n_check.py > scripts/n_check.out` (about 7 s);
- `python3 -I scripts/pavdiff.py text/pavaux-arxiv-plain.txt text/pavaux-csl-plain.txt Introduction References References`.

## 6. Slips
- **The coordinator's restart message.** I checked my folder before continuing.
  - Both Pavaux downloads had already completed: each ends in %%EOF, parses at 46 and 20 pages, and matches SA's copies by sha256. I downloaded neither again.
  - The only incomplete download was an empty arXiv API response over http (`dl-arxiv-seiller-query/q.xml`, 0 bytes). I had already repeated it over https in new folders: query2 returned no results, and query3 and query4 succeeded.
- **Listings outside my folder:**
  - the evidence worktree's judgment-TF and judgment-B4 folders, which showed other agents' file names;
  - S/target-B4/sourceSA and sourceSB, with their subfolders;
  - one `find` over the scratchpad for PDFs over 2 MB. It printed paths in other folders (rd2-bcst, lit-numdam-mbb-pdf, rd3-tan); I opened only rd2-eng-thesis.
- **Read-only access outside my folder:**
  - six `gh api` calls;
  - Read, sed and grep on evidence reports, briefs and scripts, and on SA's report;
  - `cp` of vh.py and of the source PDFs into my folder;
  - sha256sum and pdftotext on the scratchpad's source files.
- **Code that is not mine:** I ran an unchanged copy of VH's executor, imported by my script from my folder.
- **Python wrote bytecode** in my folder (`scripts/__pycache__/vh.cpython-314.pyc`).
- **One pointless run:** inside a tool-availability check, `python3 -I scripts/../scripts/pavdiff.py` with no arguments. It stopped on the missing arguments.
- **Network:** arXiv (the abstract page, the API and two PDFs) and DROPS (one PDF), with a generic user agent and no personal data.
- **The rest:** nothing ran in /root/synthetic/transcendental-syntax; every Bash command began with `cd <my folder> || exit 1`. There were no GitHub writes, no `python3 -`, `-c` or `-m`, no agents launched, and no contact with other agents.